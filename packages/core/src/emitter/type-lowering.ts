import { Effect, Option } from "effect";
import ts from "typescript";
import { type UnsupportedSyntaxError } from "../errors.js";
import {
  type EmitEffect,
  isNamespaceCall,
  leanIdent,
  propertyNameText,
  type StructInfo,
  type UnionInfo,
  type UnionVariant,
  unsupported,
  type VariantField,
} from "./types.js";

export interface ParsedEffectType {
  readonly mode: "pure" | "except" | "effectM";
  readonly leanReturnType: string;
  readonly valueTypeName?: string;
  readonly errorTypeName?: string;
  readonly serviceProjections: ReadonlyMap<string, string>;
}

const JS_PROTOCOL_PROPS = new Set(["_op", "valueOrUndefined", "pipe", "toJSON", "toString"]);

export const collectTypeAlias = Effect.fnUntraced(function* (
  stmt: ts.TypeAliasDeclaration,
  sourceFile: ts.SourceFile,
  unions: Map<string, UnionInfo>,
  structs: Map<string, StructInfo>,
  interfacesByName: ReadonlyMap<string, ts.InterfaceDeclaration> = new Map(),
  options?: TypeLoweringOptions,
): Effect.fn.Return<void, UnsupportedSyntaxError> {
  const name = stmt.name.text;
  const typeParams = stmt.typeParameters?.map((tp) => tp.name.text);

  if (ts.isUnionTypeNode(stmt.type)) {
    const variants = new Map<string, UnionVariant>();
    let allTaggedObjects = true;

    for (const member of stmt.type.types) {
      if (ts.isTypeLiteralNode(member)) {
        const parsed = yield* parseTaggedVariant(member.members, sourceFile, undefined, options);
        if (Option.isNone(parsed)) {
          allTaggedObjects = false;
          break;
        }
        variants.set(parsed.value.tag, parsed.value);
      } else if (ts.isTypeReferenceNode(member)) {
        const refName = member.typeName.getText(sourceFile);
        const iface = interfacesByName.get(refName);
        if (!iface) {
          allTaggedObjects = false;
          break;
        }
        const parsed = yield* parseTaggedVariant(
          iface.members,
          sourceFile,
          iface.heritageClauses,
          options,
        );
        if (Option.isNone(parsed)) {
          allTaggedObjects = false;
          break;
        }
        variants.set(parsed.value.tag, parsed.value);
      } else {
        allTaggedObjects = false;
        break;
      }
    }

    if (allTaggedObjects && variants.size > 0) {
      unions.set(name, {
        typeName: name,
        ...(typeParams && typeParams.length > 0 ? { typeParams } : {}),
        variants,
      });
      return;
    }
  }

  if (ts.isTypeLiteralNode(stmt.type)) {
    const parsed = yield* parseTaggedVariant(stmt.type.members, sourceFile, undefined, options);
    if (Option.isSome(parsed)) {
      unions.set(name, {
        typeName: name,
        ...(typeParams && typeParams.length > 0 ? { typeParams } : {}),
        variants: new Map([[parsed.value.tag, parsed.value]]),
      });
      return;
    }
    const fields = yield* parseStructMembers(stmt.type.members, sourceFile, options);
    structs.set(name, {
      typeName: name,
      ...(typeParams && typeParams.length > 0 ? { typeParams } : {}),
      fields: fields.fields,
      hasFunctionField: fields.hasFunctionField,
    });
  }
});

export const collectInterface = Effect.fnUntraced(function* (
  stmt: ts.InterfaceDeclaration,
  sourceFile: ts.SourceFile,
  structs: Map<string, StructInfo>,
  checker?: ts.TypeChecker,
  options?: TypeLoweringOptions,
): Effect.fn.Return<void, UnsupportedSyntaxError> {
  const own = yield* parseStructMembers(stmt.members, sourceFile, options);
  const fields: Array<VariantField> = [];
  let hasFunctionField = own.hasFunctionField;
  const seen = new Set(own.fields.map((f) => f.name));

  // Inherit fields from `extends BaseInterface` (e.g. `Reducer<A> extends Combiner.Combiner<A>`)
  if (checker && stmt.heritageClauses) {
    for (const clause of stmt.heritageClauses) {
      for (const exprWithTypeArgs of clause.types) {
        const baseType = checker.getTypeAtLocation(exprWithTypeArgs);
        for (const propSym of baseType.getProperties()) {
          if (seen.has(propSym.name)) continue;
          const decl = propSym.valueDeclaration;
          if (!decl || !ts.isPropertySignature(decl) || !decl.type) continue;
          if (ts.isComputedPropertyName(decl.name)) continue;
          const declSf = decl.getSourceFile();
          if (ts.isFunctionTypeNode(decl.type)) hasFunctionField = true;
          fields.push({
            name: propSym.name,
            leanType: yield* typeNodeToLean(decl.type, declSf),
          });
          seen.add(propSym.name);
        }
      }
    }
  }

  fields.push(...own.fields);
  const typeParams = stmt.typeParameters?.map((tp) => tp.name.text);
  structs.set(stmt.name.text, {
    typeName: stmt.name.text,
    ...(typeParams && typeParams.length > 0 ? { typeParams } : {}),
    fields,
    hasFunctionField,
  });
});

const parseTaggedVariant = Effect.fnUntraced(function* (
  members: ts.NodeArray<ts.TypeElement>,
  sourceFile: ts.SourceFile,
  heritageClauses?: ts.NodeArray<ts.HeritageClause>,
  options?: TypeLoweringOptions,
): Effect.fn.Return<Option.Option<UnionVariant>, UnsupportedSyntaxError> {
  let tag: string | undefined;
  const fields: Array<VariantField> = [];

  if (heritageClauses) {
    for (const clause of heritageClauses) {
      for (const expr of clause.types) {
        for (const ta of expr.typeArguments ?? []) {
          if (ts.isLiteralTypeNode(ta) && ts.isStringLiteral(ta.literal)) {
            tag = ta.literal.text;
          }
        }
      }
    }
  }

  for (const member of members) {
    // Strip JS-only method signatures (e.g. `[Symbol.iterator]()`) and computed protocol symbols (`[TypeId]`, `[Unify.*]`)
    if (!ts.isPropertySignature(member) || !member.type) continue;
    if (ts.isComputedPropertyName(member.name)) continue;

    const propName = propertyNameText(member.name);
    if (JS_PROTOCOL_PROPS.has(propName)) continue;

    if (propName === "_tag") {
      if (ts.isLiteralTypeNode(member.type) && ts.isStringLiteral(member.type.literal)) {
        tag = member.type.literal.text;
      } else {
        return Option.none();
      }
    } else {
      fields.push({
        name: propName,
        leanType: yield* typeNodeToLean(member.type, sourceFile, options),
      });
    }
  }

  return tag ? Option.some({ tag, fields }) : Option.none();
});

const parseStructMembers = Effect.fnUntraced(function* (
  members: ts.NodeArray<ts.TypeElement>,
  sourceFile: ts.SourceFile,
  options?: TypeLoweringOptions,
): Effect.fn.Return<
  { fields: Array<VariantField>; hasFunctionField: boolean },
  UnsupportedSyntaxError
> {
  const fields: Array<VariantField> = [];
  let hasFunctionField = false;

  for (const member of members) {
    if (!ts.isPropertySignature(member) || !member.type) continue;
    if (ts.isComputedPropertyName(member.name)) continue;
    const propName = propertyNameText(member.name);
    if (ts.isFunctionTypeNode(member.type)) {
      hasFunctionField = true;
    }
    const baseLean = yield* typeNodeToLean(member.type, sourceFile, options);
    fields.push({
      name: propName,
      leanType: member.questionToken ? `Option ${wrapIfCompound(baseLean)}` : baseLean,
    });
  }

  return { fields, hasFunctionField };
});

export function extractContextServiceType(expr: ts.Expression): string | undefined {
  if (!ts.isCallExpression(expr)) return undefined;
  if (isNamespaceCall(expr, "Context", "Service")) {
    const typeArg = expr.typeArguments?.[0];
    if (typeArg && ts.isTypeReferenceNode(typeArg)) {
      return typeArg.typeName.getText();
    }
  }
  return undefined;
}

export function emitInductive(union: UnionInfo): string {
  const typeParamsStr =
    union.typeParams && union.typeParams.length > 0
      ? ` (${union.typeParams.join(" ")} : Type)`
      : "";
  const variantLines = [...union.variants.values()].map((variant) =>
    variant.fields.length === 0
      ? `  | ${variant.tag}`
      : `  | ${variant.tag} ${variant.fields.map((f) => `(${leanIdent(f.name)} : ${f.leanType})`).join(" ")}`,
  );
  return [
    `inductive ${union.typeName}${typeParamsStr} where`,
    ...variantLines,
    `  deriving Repr, DecidableEq`,
  ].join("\n");
}

export function emitStructure(struct: StructInfo): string {
  const typeParamsStr =
    struct.typeParams && struct.typeParams.length > 0
      ? ` (${struct.typeParams.join(" ")} : Type)`
      : "";
  const fieldLines = struct.fields.map((f) => `  ${leanIdent(f.name)} : ${f.leanType}`);
  const deriving = struct.hasFunctionField ? [] : [`  deriving Repr, DecidableEq`];
  return [`structure ${struct.typeName}${typeParamsStr} where`, ...fieldLines, ...deriving].join("\n");
}

function buildServiceProjections(serviceNames: ReadonlyArray<string>): {
  leanEnvType: string;
  projections: ReadonlyMap<string, string>;
} {
  if (serviceNames.length === 1) {
    return {
      leanEnvType: serviceNames[0]!,
      projections: new Map([[serviceNames[0]!, "env"]]),
    };
  }

  const { entries } = serviceNames.reduce<{
    readonly prefix: string;
    readonly entries: ReadonlyArray<readonly [string, string]>;
  }>(
    (state, svc, idx) =>
      idx === serviceNames.length - 1
        ? { prefix: state.prefix, entries: [...state.entries, [svc, state.prefix]] }
        : { prefix: `${state.prefix}.2`, entries: [...state.entries, [svc, `${state.prefix}.1`]] },
    { prefix: "env", entries: [] },
  );

  return {
    leanEnvType: `(${serviceNames.join(" × ")})`,
    projections: new Map(entries),
  };
}

function extractServiceNames(
  rNode: ts.TypeNode,
  sourceFile: ts.SourceFile,
): EmitEffect<ReadonlyArray<string>> {
  if (ts.isUnionTypeNode(rNode)) {
    const members = rNode.types.filter((t) => t.kind !== ts.SyntaxKind.NeverKeyword);
    return Effect.forEach(members, (t) => typeNodeToLean(t, sourceFile));
  }
  return typeNodeToLean(rNode, sourceFile).pipe(Effect.map((s) => [s]));
}

export interface TypeLoweringOptions {
  readonly numberType?: string;
}

export function resolveTypeLoweringOptions(
  plugins?: ReadonlyArray<{ readonly numberType?: string }>,
): TypeLoweringOptions | undefined {
  const numberType = plugins?.find((p) => p.numberType !== undefined)?.numberType;
  return numberType !== undefined ? { numberType } : undefined;
}

export function parseReturnType(
  typeNode: ts.TypeNode | undefined,
  sourceFile: ts.SourceFile,
  options?: TypeLoweringOptions,
): EmitEffect<ParsedEffectType> {
  return Effect.gen(function* () {
    if (!typeNode) {
      return { mode: "pure" as const, leanReturnType: "Unit", serviceProjections: new Map() };
    }

    if (ts.isTypeReferenceNode(typeNode)) {
      const typeName = typeNode.typeName.getText(sourceFile);
      if (
        typeName === "Effect.Effect" ||
        typeName === "Effect" ||
        typeName === "Effect.fn.Return"
      ) {
        const args = typeNode.typeArguments ?? [];
        const aNode = args[0];
        const eNode = args[1];
        const rNode = args[2];

        const aLean = aNode ? yield* typeNodeToLean(aNode, sourceFile, options) : "Unit";
        const eLean = eNode ? yield* typeNodeToLean(eNode, sourceFile, options) : "Empty";
        const hasR = rNode !== undefined && rNode.kind !== ts.SyntaxKind.NeverKeyword;

        const valueTypeName =
          aNode && ts.isTypeReferenceNode(aNode) ? aNode.typeName.getText(sourceFile) : undefined;
        const errorTypeName =
          eNode && ts.isTypeReferenceNode(eNode) ? eNode.typeName.getText(sourceFile) : undefined;

        if (hasR) {
          const svcNames = yield* extractServiceNames(rNode, sourceFile);
          const { leanEnvType, projections } = buildServiceProjections(svcNames);
          return {
            mode: "effectM" as const,
            leanReturnType: `EffectM ${leanEnvType} ${eLean} ${aLean}`,
            serviceProjections: projections,
            ...(valueTypeName !== undefined ? { valueTypeName } : {}),
            ...(errorTypeName !== undefined ? { errorTypeName } : {}),
          };
        }
        return {
          mode: "except" as const,
          leanReturnType: `Except ${eLean} ${aLean}`,
          serviceProjections: new Map(),
          ...(valueTypeName !== undefined ? { valueTypeName } : {}),
          ...(errorTypeName !== undefined ? { errorTypeName } : {}),
        };
      }
    }

    const valueTypeName = ts.isTypeReferenceNode(typeNode)
      ? typeNode.typeName.getText(sourceFile)
      : undefined;
    return {
      mode: "pure" as const,
      leanReturnType: yield* typeNodeToLean(typeNode, sourceFile, options),
      serviceProjections: new Map(),
      ...(valueTypeName !== undefined ? { valueTypeName } : {}),
    };
  });
}

export function typeNodeToLean(
  node: ts.TypeNode,
  sourceFile: ts.SourceFile,
  options?: TypeLoweringOptions,
): EmitEffect<string> {
  return Effect.gen(function* () {
    switch (node.kind) {
      case ts.SyntaxKind.BigIntKeyword:
        return "Int";
      case ts.SyntaxKind.NumberKeyword:
        return options?.numberType ?? "Int";
      case ts.SyntaxKind.BooleanKeyword:
        return "Bool";
      case ts.SyntaxKind.StringKeyword:
        return "String";
      case ts.SyntaxKind.VoidKeyword:
        return "Unit";
      case ts.SyntaxKind.NeverKeyword:
        return "Empty";
      case ts.SyntaxKind.UnknownKeyword:
        return "String";
    }

    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
      return yield* typeNodeToLean(node.type, sourceFile, options);
    }

    if (ts.isTupleTypeNode(node)) {
      const elemTypes = yield* Effect.forEach(node.elements, (el) => {
        const inner = ts.isNamedTupleMember(el) ? el.type : el;
        return typeNodeToLean(inner, sourceFile, options).pipe(Effect.map(wrapIfCompound));
      });
      if (elemTypes.length === 0) return "Unit";
      if (elemTypes.length === 1) return elemTypes[0]!;
      return `(${elemTypes.join(" × ")})`;
    }

    if (ts.isTypePredicateNode(node)) {
      return "Bool";
    }

    if (ts.isTypeReferenceNode(node)) {
      const name = node.typeName.getText(sourceFile);
      if (
        name === "ReadonlyArray" ||
        name === "Array" ||
        name === "NonEmptyArray" ||
        name === "NonEmptyReadonlyArray" ||
        name === "Iterable"
      ) {
        const elem = node.typeArguments?.[0];
        return elem
          ? `List ${wrapIfCompound(yield* typeNodeToLean(elem, sourceFile))}`
          : "List Unit";
      }
      if (name === "Option.Option" || name === "Option") {
        const elem = node.typeArguments?.[0];
        return elem
          ? `Option ${wrapIfCompound(yield* typeNodeToLean(elem, sourceFile))}`
          : "Option Unit";
      }
      if (name === "Result.Result") {
        const ok = node.typeArguments?.[0];
        const err = node.typeArguments?.[1];
        const okLean = ok ? wrapIfCompound(yield* typeNodeToLean(ok, sourceFile)) : "Unit";
        const errLean = err ? wrapIfCompound(yield* typeNodeToLean(err, sourceFile)) : "Empty";
        return `FelsenEffect.Generated.Result.Result ${okLean} ${errLean}`;
      }
      if (name === "Predicate.Predicate" || name === "Predicate") {
        const elem = node.typeArguments?.[0];
        const elemLean = elem ? wrapIfCompound(yield* typeNodeToLean(elem, sourceFile)) : "Unit";
        return `(${elemLean} → Bool)`;
      }
      if (name === "Brand.Branded" || name === "Branded") {
        const inner = node.typeArguments?.[0];
        return inner ? yield* typeNodeToLean(inner, sourceFile, options) : "Unit";
      }
      if (name === "LazyArg") {
        const elem = node.typeArguments?.[0];
        return elem ? `(Unit → ${yield* typeNodeToLean(elem, sourceFile)})` : "(Unit → Unit)";
      }
      if (name === "Cause.Reason" || name === "Reason") {
        const elem = node.typeArguments?.[0];
        return elem
          ? `Reason ${wrapIfCompound(yield* typeNodeToLean(elem, sourceFile))}`
          : "Reason Empty";
      }
      if (name === "Cause.Cause") {
        const elem = node.typeArguments?.[0];
        const target = sourceFile.fileName.endsWith("Exit.ts") ? "FelsenEffect.Core.Cause" : "Cause";
        return elem
          ? `${target} ${wrapIfCompound(yield* typeNodeToLean(elem, sourceFile))}`
          : `${target} Empty`;
      }
      if (name === "NoInfer") {
        const elem = node.typeArguments?.[0];
        return elem ? yield* typeNodeToLean(elem, sourceFile) : "Unit";
      }
      if (name === "Map" || name === "ReadonlyMap" || name === "Record") {
        const k = node.typeArguments?.[0];
        const v = node.typeArguments?.[1];
        const kLean = k ? wrapIfCompound(yield* typeNodeToLean(k, sourceFile, options)) : "String";
        const vLean = v ? wrapIfCompound(yield* typeNodeToLean(v, sourceFile, options)) : "Unit";
        return `Std.ExtHashMap ${kLean} ${vLean}`;
      }
      if (name === "Set" || name === "ReadonlySet") {
        const elem = node.typeArguments?.[0];
        const elemLean = elem ? wrapIfCompound(yield* typeNodeToLean(elem, sourceFile)) : "String";
        return `Std.ExtHashSet ${elemLean}`;
      }
      if (name === "Float64" || name === "UInt64" || name === "BitVec64") {
        return "BitVec 64";
      }
      if (name === "UInt32" || name === "BitVec32") {
        return "BitVec 32";
      }
      if (name === "UInt8" || name === "BitVec8") {
        return "BitVec 8";
      }
      if (name === "Ordering" || name === "Ordering.Ordering") {
        return "Int";
      }
      if (name === "Effect.Effect" || name === "Effect" || name === "Effect.fn.Return") {
        return (yield* parseReturnType(node, sourceFile)).leanReturnType;
      }
      if (node.typeArguments && node.typeArguments.length > 0) {
        const args = yield* Effect.forEach(node.typeArguments, (ta) =>
          typeNodeToLean(ta, sourceFile).pipe(Effect.map(wrapIfCompound)),
        );
        return `${name} ${args.join(" ")}`;
      }
      return name;
    }

    if (ts.isFunctionTypeNode(node)) {
      const paramTypes = yield* Effect.forEach(node.parameters, (p) =>
        p.type ? typeNodeToLean(p.type, sourceFile) : Effect.succeed("Unit"),
      );
      const retType = yield* typeNodeToLean(node.type, sourceFile);
      return [...paramTypes, retType].join(" → ");
    }

    if (ts.isParenthesizedTypeNode(node)) {
      return yield* typeNodeToLean(node.type, sourceFile);
    }

    if (ts.isUnionTypeNode(node)) {
      const hasUndefined = node.types.some((t) => t.kind === ts.SyntaxKind.UndefinedKeyword);
      const nonUndefined = node.types.filter((t) => t.kind !== ts.SyntaxKind.UndefinedKeyword);
      if (hasUndefined && nonUndefined.length === 1) {
        const inner = yield* typeNodeToLean(nonUndefined[0]!, sourceFile);
        return `Option ${wrapIfCompound(inner)}`;
      }
      // Collapse monomorphic error unions like `E | E2` to the first type parameter `E`
      const first = node.types[0];
      if (first) return yield* typeNodeToLean(first, sourceFile);
    }

    return yield* unsupported(sourceFile, node, "TypeScript type node");
  });
}

function wrapIfCompound(leanType: string): string {
  return leanType.includes(" ") ? `(${leanType})` : leanType;
}

export function formatParams(
  params: ts.NodeArray<ts.ParameterDeclaration>,
  sourceFile: ts.SourceFile,
  options?: TypeLoweringOptions,
): EmitEffect<string> {
  return Effect.forEach(params, (p) =>
    Effect.gen(function* () {
      // Support destructured object parameters like `{ onFailure, onSuccess }: { readonly onFailure: ...; readonly onSuccess: ... }`
      if (ts.isObjectBindingPattern(p.name) && p.type && ts.isTypeLiteralNode(p.type)) {
        const typeByProp = new Map<string, ts.TypeNode>();
        p.type.members.forEach((m) => {
          if (ts.isPropertySignature(m) && m.type) {
            typeByProp.set(propertyNameText(m.name), m.type);
          }
        });
        const expanded = yield* Effect.forEach(p.name.elements, (el) =>
          Effect.gen(function* () {
            const propKey = el.propertyName ? propertyNameText(el.propertyName) : el.name.getText(sourceFile);
            const localName = leanIdent(el.name.getText(sourceFile));
            const propType = typeByProp.get(propKey);
            const ty = propType ? yield* typeNodeToLean(propType, sourceFile, options) : "Unit";
            return `(${localName} : ${ty})`;
          }),
        );
        return expanded.join(" ");
      }

      const name = leanIdent(p.name.getText());
      const ty = p.type ? yield* typeNodeToLean(p.type, sourceFile, options) : "Unit";
      return p.questionToken
        ? `(${name} : Option ${wrapIfCompound(ty)} := none)`
        : `(${name} : ${ty})`;
    }),
  ).pipe(Effect.map((parts) => parts.join(" ")));
}
