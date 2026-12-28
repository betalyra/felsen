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

export const collectTypeAlias = Effect.fnUntraced(function* (
  stmt: ts.TypeAliasDeclaration,
  sourceFile: ts.SourceFile,
  unions: Map<string, UnionInfo>,
  structs: Map<string, StructInfo>,
): Effect.fn.Return<void, UnsupportedSyntaxError> {
  const name = stmt.name.text;

  if (ts.isUnionTypeNode(stmt.type)) {
    const variants = new Map<string, UnionVariant>();
    let allTaggedObjects = true;

    for (const member of stmt.type.types) {
      if (!ts.isTypeLiteralNode(member)) {
        allTaggedObjects = false;
        break;
      }
      const parsed = yield* parseTaggedVariant(member, sourceFile);
      if (Option.isNone(parsed)) {
        allTaggedObjects = false;
        break;
      }
      variants.set(parsed.value.tag, parsed.value);
    }

    if (allTaggedObjects && variants.size > 0) {
      unions.set(name, { typeName: name, variants });
      return;
    }
  }

  if (ts.isTypeLiteralNode(stmt.type)) {
    const parsed = yield* parseTaggedVariant(stmt.type, sourceFile);
    if (Option.isSome(parsed)) {
      unions.set(name, {
        typeName: name,
        variants: new Map([[parsed.value.tag, parsed.value]]),
      });
      return;
    }
    const fields = yield* parseStructMembers(stmt.type.members, sourceFile);
    structs.set(name, {
      typeName: name,
      fields: fields.fields,
      hasFunctionField: fields.hasFunctionField,
    });
  }
});

export const collectInterface = Effect.fnUntraced(function* (
  stmt: ts.InterfaceDeclaration,
  sourceFile: ts.SourceFile,
  structs: Map<string, StructInfo>,
): Effect.fn.Return<void, UnsupportedSyntaxError> {
  const fields = yield* parseStructMembers(stmt.members, sourceFile);
  structs.set(stmt.name.text, {
    typeName: stmt.name.text,
    fields: fields.fields,
    hasFunctionField: fields.hasFunctionField,
  });
});

const parseTaggedVariant = Effect.fnUntraced(function* (
  lit: ts.TypeLiteralNode,
  sourceFile: ts.SourceFile,
): Effect.fn.Return<Option.Option<UnionVariant>, UnsupportedSyntaxError> {
  let tag: string | undefined;
  const fields: Array<VariantField> = [];

  for (const member of lit.members) {
    if (!ts.isPropertySignature(member) || !member.type) return Option.none();
    const propName = propertyNameText(member.name);
    if (propName === "_tag") {
      if (ts.isLiteralTypeNode(member.type) && ts.isStringLiteral(member.type.literal)) {
        tag = member.type.literal.text;
      } else {
        return Option.none();
      }
    } else {
      fields.push({
        name: propName,
        leanType: yield* typeNodeToLean(member.type, sourceFile),
      });
    }
  }

  return tag ? Option.some({ tag, fields }) : Option.none();
});

const parseStructMembers = Effect.fnUntraced(function* (
  members: ts.NodeArray<ts.TypeElement>,
  sourceFile: ts.SourceFile,
): Effect.fn.Return<
  { fields: Array<VariantField>; hasFunctionField: boolean },
  UnsupportedSyntaxError
> {
  const fields: Array<VariantField> = [];
  let hasFunctionField = false;

  for (const member of members) {
    if (!ts.isPropertySignature(member) || !member.type) continue;
    const propName = propertyNameText(member.name);
    if (ts.isFunctionTypeNode(member.type)) {
      hasFunctionField = true;
    }
    fields.push({
      name: propName,
      leanType: yield* typeNodeToLean(member.type, sourceFile),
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
  const variantLines = [...union.variants.values()].map((variant) =>
    variant.fields.length === 0
      ? `  | ${variant.tag}`
      : `  | ${variant.tag} ${variant.fields.map((f) => `(${leanIdent(f.name)} : ${f.leanType})`).join(" ")}`,
  );
  return [`inductive ${union.typeName} where`, ...variantLines, `  deriving Repr, DecidableEq`].join("\n");
}

export function emitStructure(struct: StructInfo): string {
  const fieldLines = struct.fields.map((f) => `  ${leanIdent(f.name)} : ${f.leanType}`);
  const deriving = struct.hasFunctionField ? [] : [`  deriving Repr, DecidableEq`];
  return [`structure ${struct.typeName} where`, ...fieldLines, ...deriving].join("\n");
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

export function parseReturnType(
  typeNode: ts.TypeNode | undefined,
  sourceFile: ts.SourceFile,
): EmitEffect<ParsedEffectType> {
  return Effect.gen(function* () {
    if (!typeNode) {
      return { mode: "pure" as const, leanReturnType: "Unit", serviceProjections: new Map() };
    }

    if (ts.isTypeReferenceNode(typeNode)) {
      const typeName = typeNode.typeName.getText();
      if (
        typeName === "Effect.Effect" ||
        typeName === "Effect" ||
        typeName === "Effect.fn.Return"
      ) {
        const args = typeNode.typeArguments ?? [];
        const aNode = args[0];
        const eNode = args[1];
        const rNode = args[2];

        const aLean = aNode ? yield* typeNodeToLean(aNode, sourceFile) : "Unit";
        const eLean = eNode ? yield* typeNodeToLean(eNode, sourceFile) : "Empty";
        const hasR = rNode !== undefined && rNode.kind !== ts.SyntaxKind.NeverKeyword;

        const valueTypeName =
          aNode && ts.isTypeReferenceNode(aNode) ? aNode.typeName.getText() : undefined;
        const errorTypeName =
          eNode && ts.isTypeReferenceNode(eNode) ? eNode.typeName.getText() : undefined;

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
      ? typeNode.typeName.getText()
      : undefined;
    return {
      mode: "pure" as const,
      leanReturnType: yield* typeNodeToLean(typeNode, sourceFile),
      serviceProjections: new Map(),
      ...(valueTypeName !== undefined ? { valueTypeName } : {}),
    };
  });
}

export function typeNodeToLean(node: ts.TypeNode, sourceFile: ts.SourceFile): EmitEffect<string> {
  return Effect.gen(function* () {
    switch (node.kind) {
      case ts.SyntaxKind.BigIntKeyword:
        return "Int";
      case ts.SyntaxKind.BooleanKeyword:
        return "Bool";
      case ts.SyntaxKind.StringKeyword:
        return "String";
      case ts.SyntaxKind.VoidKeyword:
        return "Unit";
      case ts.SyntaxKind.NeverKeyword:
        return "Empty";
    }

    if (ts.isTypeReferenceNode(node)) {
      const name = node.typeName.getText();
      if (name === "ReadonlyArray" || name === "Array") {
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
      if (name === "Effect.Effect" || name === "Effect" || name === "Effect.fn.Return") {
        return (yield* parseReturnType(node, sourceFile)).leanReturnType;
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

    return yield* unsupported(sourceFile, node, "TypeScript type node");
  });
}

function wrapIfCompound(leanType: string): string {
  return leanType.includes(" ") ? `(${leanType})` : leanType;
}

export function formatParams(
  params: ts.NodeArray<ts.ParameterDeclaration>,
  sourceFile: ts.SourceFile,
): EmitEffect<string> {
  return Effect.forEach(params, (p) =>
    Effect.gen(function* () {
      const name = leanIdent(p.name.getText());
      const ty = p.type ? yield* typeNodeToLean(p.type, sourceFile) : "Unit";
      return `(${name} : ${ty})`;
    }),
  ).pipe(Effect.map((parts) => parts.join(" ")));
}
