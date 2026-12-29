import { Effect, Option } from "effect";
import ts from "typescript";
import { type UnsupportedSyntaxError } from "../errors.js";
import { emitEffectfulExpr, emitExpr } from "./expr-lowering.js";
import { emitStructure } from "./type-lowering.js";
import {
  type EmitContext,
  type EmitEffect,
  isNamespaceCall,
  leanIdent,
  propertyNameText,
  type VariantField,
} from "./types.js";

export const tryEmitSchemaContract = Effect.fnUntraced(function* (
  name: string,
  init: ts.Expression,
  ctx: EmitContext,
): Effect.fn.Return<Option.Option<string>, UnsupportedSyntaxError> {
  // Codec / bidirectional transform: `Schema.transform(from, to, { decode, encode })`
  // or fallible `Schema.transformOrFail(from, to, { decode, encode })`
  if (
    (isNamespaceCall(init, "Schema", "transform") ||
      isNamespaceCall(init, "Schema", "transformOrFail")) &&
    init.arguments.length >= 3
  ) {
    const codecMode: CodecMode = isNamespaceCall(init, "Schema", "transformOrFail")
      ? "except"
      : "total";
    const fromType = inferSchemaBaseLeanType(init.arguments[0]!, `${name}From`).leanType;
    const toType = inferSchemaBaseLeanType(init.arguments[1]!, `${name}To`).leanType;
    const codecObj = init.arguments[2]!;
    const emitted = yield* tryEmitCodecObject(name, fromType, toType, codecObj, ctx, codecMode);
    if (Option.isSome(emitted)) return emitted;
  }

  if (
    ts.isCallExpression(init) &&
    ts.isPropertyAccessExpression(init.expression) &&
    init.expression.name.text === "pipe" &&
    isSchemaExpr(init.expression.expression)
  ) {
    const baseLeanType = inferSchemaBaseLeanType(init.expression.expression, name);
    const parts: Array<string> = baseLeanType.structDef ? [baseLeanType.structDef] : [];

    // Check for `Schema.decodeTo(toSchema, { decode, encode })` inside `.pipe(...)`
    for (const arg of init.arguments) {
      if (isNamespaceCall(arg, "Schema", "decodeTo") && arg.arguments.length >= 2) {
        const toType = inferSchemaBaseLeanType(arg.arguments[0]!, `${name}To`).leanType;
        const codecArg = arg.arguments[1]!;
        const codecMethod =
          ts.isCallExpression(codecArg) && ts.isPropertyAccessExpression(codecArg.expression)
            ? codecArg.expression.name.text
            : "";
        const codecMode: CodecMode =
          codecMethod === "transformOptional"
            ? "optional"
            : codecMethod === "transformOrFail" || codecMethod === "transformEffect"
              ? "except"
              : "total";
        const codecObj =
          ts.isCallExpression(codecArg) && codecArg.arguments.length >= 1
            ? codecArg.arguments[0]!
            : codecArg;
        const emitted = yield* tryEmitCodecObject(
          name,
          baseLeanType.leanType,
          toType,
          codecObj,
          ctx,
          codecMode,
        );
        if (Option.isSome(emitted)) {
          parts.push(emitted.value);
        }
      }
    }

    const rawPredicates = init.arguments.flatMap((arg) => {
      if (!isNamespaceCall(arg, "Schema", "check")) return [];
      return arg.arguments.flatMap((checkArg): ReadonlyArray<
        | { readonly kind: "expr"; readonly paramName: string; readonly body: ts.Expression }
        | { readonly kind: "prop"; readonly prop: string }
      > => {
        if (isNamespaceCall(checkArg, "Schema", "makeFilter")) {
          const fnArg = checkArg.arguments[0];
          if (!fnArg || !ts.isArrowFunction(fnArg) || ts.isBlock(fnArg.body)) return [];
          const paramName = fnArg.parameters[0]?.name.getText(ctx.sourceFile) ?? "x";
          return [{ kind: "expr", paramName, body: fnArg.body }];
        }
        if (isNamespaceCall(checkArg, "Schema", "isNonEmpty")) {
          return [{ kind: "prop", prop: "(x.length > 0)" }];
        }
        if (
          (isNamespaceCall(checkArg, "Schema", "isGreaterThan") ||
            isNamespaceCall(checkArg, "Schema", "isGreaterThanOrEqualTo") ||
            isNamespaceCall(checkArg, "Schema", "isLessThan") ||
            isNamespaceCall(checkArg, "Schema", "isLessThanOrEqualTo") ||
            isNamespaceCall(checkArg, "Schema", "isMinLength") ||
            isNamespaceCall(checkArg, "Schema", "isMaxLength")) &&
          checkArg.arguments.length >= 1
        ) {
          const method = (checkArg.expression as ts.PropertyAccessExpression).name.text;
          const boundText = checkArg.arguments[0]!.getText(ctx.sourceFile).replace(/n$/, "");
          if (method === "isGreaterThan") return [{ kind: "prop", prop: `(x > ${boundText})` }];
          if (method === "isGreaterThanOrEqualTo") return [{ kind: "prop", prop: `(x ≥ ${boundText})` }];
          if (method === "isLessThan") return [{ kind: "prop", prop: `(x < ${boundText})` }];
          if (method === "isLessThanOrEqualTo") return [{ kind: "prop", prop: `(x ≤ ${boundText})` }];
          if (method === "isMinLength") return [{ kind: "prop", prop: `(x.length ≥ ${boundText})` }];
          if (method === "isMaxLength") return [{ kind: "prop", prop: `(x.length ≤ ${boundText})` }];
        }
        return [];
      });
    });

    if (rawPredicates.length > 0) {
      const firstExpr = rawPredicates.find((p) => p.kind === "expr");
      const paramName = leanIdent(firstExpr ? firstExpr.paramName : "x");
      const propExprs = yield* Effect.forEach(rawPredicates, (p) =>
        p.kind === "expr"
          ? emitPropExpr(p.body, ctx)
          : Effect.succeed(paramName === "x" ? p.prop : p.prop.replace(/\bx\b/g, paramName)),
      );
      parts.push(
        `/-- Auto-generated Lean boundary precondition from Effect \`${name}\` -/\ndef ${leanIdent(`${name}Valid`)} (${paramName} : ${baseLeanType.leanType}) : Prop :=\n  ${propExprs.join(" ∧ ")}`,
      );
    }

    return Option.some(parts.join("\n\n"));
  }

  return isSchemaExpr(init) ? Option.some("") : Option.none();
});

type CodecMode = "total" | "optional" | "except";

const tryEmitCodecObject = Effect.fnUntraced(function* (
  name: string,
  fromType: string,
  toType: string,
  codecObj: ts.Expression,
  ctx: EmitContext,
  codecMode: CodecMode,
): Effect.fn.Return<Option.Option<string>, UnsupportedSyntaxError> {
  if (!ts.isObjectLiteralExpression(codecObj)) return Option.none();
  let decodeFn: ts.ArrowFunction | ts.FunctionExpression | undefined;
  let encodeFn: ts.ArrowFunction | ts.FunctionExpression | undefined;

  for (const prop of codecObj.properties) {
    if (!ts.isPropertyAssignment(prop)) continue;
    const key = propertyNameText(prop.name);
    if (
      key === "decode" &&
      (ts.isArrowFunction(prop.initializer) || ts.isFunctionExpression(prop.initializer))
    ) {
      decodeFn = prop.initializer;
    } else if (
      key === "encode" &&
      (ts.isArrowFunction(prop.initializer) || ts.isFunctionExpression(prop.initializer))
    ) {
      encodeFn = prop.initializer;
    }
  }

  if (!decodeFn || !encodeFn || ts.isBlock(decodeFn.body) || ts.isBlock(encodeFn.body)) {
    return Option.none();
  }

  const decParam = leanIdent(decodeFn.parameters[0]?.name.getText(ctx.sourceFile) ?? "x");
  const encParam = leanIdent(encodeFn.parameters[0]?.name.getText(ctx.sourceFile) ?? "x");
  const bodyCtx: EmitContext = codecMode === "except" ? { ...ctx, effectMode: "except" } : ctx;
  const decBody =
    codecMode === "except"
      ? yield* emitEffectfulExpr(decodeFn.body, bodyCtx)
      : yield* emitExpr(decodeFn.body, bodyCtx);
  const encBody =
    codecMode === "except"
      ? yield* emitEffectfulExpr(encodeFn.body, bodyCtx)
      : yield* emitExpr(encodeFn.body, bodyCtx);

  const decIn = codecMode === "optional" ? `Option ${fromType}` : fromType;
  const decRet =
    codecMode === "optional"
      ? `Option ${toType}`
      : codecMode === "except"
        ? `Except String ${toType}`
        : toType;
  const encIn = codecMode === "optional" ? `Option ${toType}` : toType;
  const encRet =
    codecMode === "optional"
      ? `Option ${fromType}`
      : codecMode === "except"
        ? `Except String ${fromType}`
        : fromType;

  return Option.some(
    [
      `/-- Auto-generated Lean codec decoder from Effect \`${name}\` -/`,
      `def ${leanIdent(`${name}_decode`)} (${decParam} : ${decIn}) : ${decRet} :=`,
      `  ${decBody}`,
      ``,
      `/-- Auto-generated Lean codec encoder from Effect \`${name}\` -/`,
      `def ${leanIdent(`${name}_encode`)} (${encParam} : ${encIn}) : ${encRet} :=`,
      `  ${encBody}`,
    ].join("\n"),
  );
});

function isSchemaExpr(expr: ts.Expression): boolean {
  if (ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression)) {
    return expr.expression.text === "Schema";
  }
  return ts.isCallExpression(expr) ? isSchemaExpr(expr.expression) : false;
}

function inferSchemaBaseLeanType(
  expr: ts.Expression,
  schemaName: string,
): { readonly leanType: string; readonly structDef?: string } {
  if (
    ts.isPropertyAccessExpression(expr) &&
    ts.isIdentifier(expr.expression) &&
    expr.expression.text === "Schema"
  ) {
    switch (expr.name.text) {
      case "BigInt":
        return { leanType: "Int" };
      case "String":
      case "NonEmptyString":
        return { leanType: "String" };
      case "Boolean":
        return { leanType: "Bool" };
    }
  }

  if (isNamespaceCall(expr, "Schema", "Struct")) {
    const objArg = expr.arguments[0];
    if (objArg && ts.isObjectLiteralExpression(objArg)) {
      const typeName = schemaName.endsWith("Schema")
        ? schemaName.slice(0, -"Schema".length)
        : `${schemaName}Data`;
      const fields: ReadonlyArray<VariantField> = objArg.properties
        .filter(ts.isPropertyAssignment)
        .map((prop) => {
          const fieldName = propertyNameText(prop.name);
          return {
            name: fieldName,
            leanType: inferSchemaBaseLeanType(prop.initializer, `${typeName}_${fieldName}`).leanType,
          };
        });
      return {
        leanType: typeName,
        structDef: emitStructure({ typeName, fields, hasFunctionField: false }),
      };
    }
  }

  return isNamespaceCall(expr, "Schema", "Literal") ? { leanType: "String" } : { leanType: "Int" };
}

function emitPropExpr(expr: ts.Expression, ctx: EmitContext): EmitEffect<string> {
  return Effect.gen(function* () {
    if (ts.isParenthesizedExpression(expr)) {
      return `(${yield* emitPropExpr(expr.expression, ctx)})`;
    }
    if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
      return `(¬${yield* emitPropExpr(expr.operand, ctx)})`;
    }
    if (ts.isBinaryExpression(expr)) {
      const kind = expr.operatorToken.kind;
      if (kind === ts.SyntaxKind.AmpersandAmpersandToken) {
        return `(${yield* emitPropExpr(expr.left, ctx)} ∧ ${yield* emitPropExpr(expr.right, ctx)})`;
      }
      if (kind === ts.SyntaxKind.BarBarToken) {
        return `(${yield* emitPropExpr(expr.left, ctx)} ∨ ${yield* emitPropExpr(expr.right, ctx)})`;
      }
      const left = yield* emitExpr(expr.left, ctx);
      const right = yield* emitExpr(expr.right, ctx);
      switch (kind) {
        case ts.SyntaxKind.EqualsEqualsEqualsToken:
          return `(${left} = ${right})`;
        case ts.SyntaxKind.ExclamationEqualsEqualsToken:
          return `(${left} ≠ ${right})`;
        case ts.SyntaxKind.LessThanToken:
          return `(${left} < ${right})`;
        case ts.SyntaxKind.LessThanEqualsToken:
          return `(${left} ≤ ${right})`;
        case ts.SyntaxKind.GreaterThanToken:
          return `(${left} > ${right})`;
        case ts.SyntaxKind.GreaterThanEqualsToken:
          return `(${left} ≥ ${right})`;
      }
    }
    return `(${yield* emitExpr(expr, ctx)} = true)`;
  });
}
