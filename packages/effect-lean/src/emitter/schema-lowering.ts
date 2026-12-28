import { Effect, Option } from "effect";
import ts from "typescript";
import { type UnsupportedSyntaxError } from "../errors.js";
import { emitExpr } from "./expr-lowering.js";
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
  if (
    ts.isCallExpression(init) &&
    ts.isPropertyAccessExpression(init.expression) &&
    init.expression.name.text === "pipe" &&
    isSchemaExpr(init.expression.expression)
  ) {
    const baseLeanType = inferSchemaBaseLeanType(init.expression.expression, name);
    const predicates = init.arguments.flatMap((arg) => {
      if (!isNamespaceCall(arg, "Schema", "check")) return [];
      return arg.arguments.flatMap((checkArg) => {
        if (!isNamespaceCall(checkArg, "Schema", "makeFilter")) return [];
        const fnArg = checkArg.arguments[0];
        if (!fnArg || !ts.isArrowFunction(fnArg) || ts.isBlock(fnArg.body)) return [];
        const paramName = fnArg.parameters[0]?.name.getText(ctx.sourceFile) ?? "x";
        return [{ paramName, body: fnArg.body }];
      });
    });

    const parts: Array<string> = baseLeanType.structDef ? [baseLeanType.structDef] : [];

    if (predicates.length > 0) {
      const paramName = leanIdent(predicates[0]!.paramName);
      const propExprs = yield* Effect.forEach(predicates, (p) => emitPropExpr(p.body, ctx));
      parts.push(
        `/-- Auto-generated Lean boundary precondition from Effect \`${name}\` -/\ndef ${leanIdent(`${name}Valid`)} (${paramName} : ${baseLeanType.leanType}) : Prop :=\n  ${propExprs.join(" ∧ ")}`,
      );
    }

    return Option.some(parts.join("\n\n"));
  }

  return isSchemaExpr(init) ? Option.some("") : Option.none();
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
