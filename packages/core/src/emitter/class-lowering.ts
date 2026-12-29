import { Effect } from "effect";
import ts from "typescript";
import { type UnsupportedSyntaxError } from "../errors.js";
import { emitBlock, emitExpr } from "./expr-lowering.js";
import { emitStructure, formatParams, typeNodeToLean } from "./type-lowering.js";
import {
  type EmitContext,
  type EmitEffect,
  indent,
  leanIdent,
  propertyNameText,
  type StructInfo,
  unsupported,
  type VariantField,
} from "./types.js";

function formatClassTypeParams(typeParams?: ts.NodeArray<ts.TypeParameterDeclaration>): string {
  if (!typeParams || typeParams.length === 0) return "";
  return `{${typeParams.map((tp) => tp.name.text).join(" ")}}`;
}

function classTypeApp(name: string, typeParams?: ts.NodeArray<ts.TypeParameterDeclaration>): string {
  if (!typeParams || typeParams.length === 0) return name;
  return `(${name} ${typeParams.map((tp) => tp.name.text).join(" ")})`;
}

function methodMutatesThis(body: ts.Block): boolean {
  let mutated = false;
  const visit = (node: ts.Node): void => {
    if (mutated || ts.isFunctionLike(node)) return;
    if (
      ts.isBinaryExpression(node) &&
      (node.operatorToken.kind === ts.SyntaxKind.EqualsToken ||
        node.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken ||
        node.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken ||
        node.operatorToken.kind === ts.SyntaxKind.AsteriskEqualsToken) &&
      ts.isPropertyAccessExpression(node.left) &&
      node.left.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      mutated = true;
      return;
    }
    if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken ||
        node.operator === ts.SyntaxKind.MinusMinusToken) &&
      ts.isPropertyAccessExpression(node.operand) &&
      node.operand.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      mutated = true;
      return;
    }
    if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      (node.expression.name.text === "push" || node.expression.name.text === "set") &&
      ts.isPropertyAccessExpression(node.expression.expression) &&
      node.expression.expression.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      mutated = true;
      return;
    }
    ts.forEachChild(node, visit);
  };
  visit(body);
  return mutated;
}

function emitMutatingMethodStmts(
  stmts: ReadonlyArray<ts.Statement>,
  ctx: EmitContext,
  isVoid: boolean,
): EmitEffect<ReadonlyArray<string>> {
  return Effect.forEach(stmts, (stmt) =>
    Effect.gen(function* () {
      if (ts.isVariableStatement(stmt)) {
        const decl = stmt.declarationList.declarations[0];
        if (!decl || !ts.isIdentifier(decl.name) || !decl.initializer) {
          return yield* unsupported(ctx.sourceFile, stmt, "variable declaration in class method");
        }
        const isMut = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0;
        const rhs = yield* emitExpr(decl.initializer, ctx);
        return isMut
          ? `let mut ${leanIdent(decl.name.text)} := ${rhs}`
          : `let ${leanIdent(decl.name.text)} := ${rhs}`;
      }
      if (ts.isExpressionStatement(stmt)) {
        const e = stmt.expression;
        // `this.field = rhs` / `+=` / `-=` / `*=`
        if (
          ts.isBinaryExpression(e) &&
          ts.isPropertyAccessExpression(e.left) &&
          e.left.expression.kind === ts.SyntaxKind.ThisKeyword
        ) {
          const field = leanIdent(e.left.name.text);
          const rhs = yield* emitExpr(e.right, ctx);
          if (e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
            return `__self := { __self with ${field} := ${rhs} }`;
          }
          if (e.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken) {
            return `__self := { __self with ${field} := (__self.${field} + ${rhs}) }`;
          }
          if (e.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken) {
            return `__self := { __self with ${field} := (__self.${field} - ${rhs}) }`;
          }
          if (e.operatorToken.kind === ts.SyntaxKind.AsteriskEqualsToken) {
            return `__self := { __self with ${field} := (__self.${field} * ${rhs}) }`;
          }
        }
        // `this.field++` / `this.field--`
        if (
          (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
          ts.isPropertyAccessExpression(e.operand) &&
          e.operand.expression.kind === ts.SyntaxKind.ThisKeyword &&
          (e.operator === ts.SyntaxKind.PlusPlusToken ||
            e.operator === ts.SyntaxKind.MinusMinusToken)
        ) {
          const field = leanIdent(e.operand.name.text);
          const op = e.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-";
          return `__self := { __self with ${field} := (__self.${field} ${op} 1) }`;
        }
        // `this.field.push(x)`
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          e.expression.name.text === "push" &&
          ts.isPropertyAccessExpression(e.expression.expression) &&
          e.expression.expression.expression.kind === ts.SyntaxKind.ThisKeyword
        ) {
          const field = leanIdent(e.expression.expression.name.text);
          const pushed = yield* Effect.forEach(e.arguments, (a) => emitExpr(a, ctx));
          return `__self := { __self with ${field} := (__self.${field} ++ [${pushed.join(", ")}]) }`;
        }
      }
      if (ts.isIfStatement(stmt)) {
        const cond = yield* emitExpr(stmt.expression, ctx);
        const thenStmts = ts.isBlock(stmt.thenStatement)
          ? stmt.thenStatement.statements
          : [stmt.thenStatement];
        const thenLines = yield* emitMutatingMethodStmts(thenStmts, ctx, isVoid);
        if (stmt.elseStatement) {
          const elseStmts = ts.isBlock(stmt.elseStatement)
            ? stmt.elseStatement.statements
            : [stmt.elseStatement];
          const elseLines = yield* emitMutatingMethodStmts(elseStmts, ctx, isVoid);
          return `if ${cond} then\n${indent(thenLines.join("\n"), 2)}\nelse\n${indent(elseLines.join("\n"), 2)}`;
        }
        return `if ${cond} then\n${indent(thenLines.join("\n"), 2)}`;
      }
      if (ts.isReturnStatement(stmt)) {
        if (isVoid || !stmt.expression) {
          return "return __self";
        }
        const val = yield* emitExpr(stmt.expression, ctx);
        return `return (${val}, __self)`;
      }
      return yield* unsupported(ctx.sourceFile, stmt, "statement in mutating class method");
    }),
  );
}

export const emitClassDecl = Effect.fnUntraced(function* (
  stmt: ts.ClassDeclaration,
  baseCtx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  if (!stmt.name) {
    return yield* unsupported(baseCtx.sourceFile, stmt, "anonymous class declaration");
  }
  const className = stmt.name.text;
  const typeParams = stmt.typeParameters?.map((tp) => tp.name.text);
  const fields: Array<VariantField> = [];
  const defaultInits = new Map<string, ts.Expression>();
  let hasFunctionField = false;

  const ctor = stmt.members.find(ts.isConstructorDeclaration);

  // 1. Collect fields from property declarations
  for (const member of stmt.members) {
    if (!ts.isPropertyDeclaration(member) || ts.isComputedPropertyName(member.name)) continue;
    const fname = propertyNameText(member.name);
    if (member.type && ts.isFunctionTypeNode(member.type)) hasFunctionField = true;
    const ftype = member.type
      ? yield* typeNodeToLean(member.type, baseCtx.sourceFile)
      : "Int";
    fields.push({ name: fname, leanType: ftype });
    if (member.initializer) defaultInits.set(fname, member.initializer);
  }

  // 2. Collect fields from constructor parameter properties (`public`/`private`/`readonly`)
  if (ctor) {
    for (const param of ctor.parameters) {
      const mods = ts.getModifiers(param);
      const isParamProp = mods?.some(
        (m) =>
          m.kind === ts.SyntaxKind.PublicKeyword ||
          m.kind === ts.SyntaxKind.PrivateKeyword ||
          m.kind === ts.SyntaxKind.ProtectedKeyword ||
          m.kind === ts.SyntaxKind.ReadonlyKeyword,
      );
      if (isParamProp && ts.isIdentifier(param.name)) {
        const fname = param.name.text;
        if (!fields.some((f) => f.name === fname)) {
          const ftype = param.type
            ? yield* typeNodeToLean(param.type, baseCtx.sourceFile)
            : "Int";
          fields.push({ name: fname, leanType: ftype });
          defaultInits.set(fname, param.name);
        }
      }
    }
  }

  const structInfo: StructInfo = {
    typeName: className,
    ...(typeParams && typeParams.length > 0 ? { typeParams } : {}),
    fields,
    hasFunctionField,
  };

  const parts: Array<string> = [emitStructure(structInfo), "", `namespace ${className}`, ""];
  const tparamsBraced = formatClassTypeParams(stmt.typeParameters);
  const selfType = classTypeApp(className, stmt.typeParameters);

  // 3. Emit `make` constructor function
  if (ctor) {
    const ctorParams = yield* formatParams(ctor.parameters, baseCtx.sourceFile);
    const fieldExprs = new Map<string, ts.Expression>(defaultInits);
    if (ctor.body) {
      for (const s of ctor.body.statements) {
        if (
          ts.isExpressionStatement(s) &&
          ts.isBinaryExpression(s.expression) &&
          s.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
          ts.isPropertyAccessExpression(s.expression.left) &&
          s.expression.left.expression.kind === ts.SyntaxKind.ThisKeyword
        ) {
          fieldExprs.set(s.expression.left.name.text, s.expression.right);
        }
      }
    }
    const initPairs = yield* Effect.forEach(fields, (f) =>
      Effect.gen(function* () {
        const expr = fieldExprs.get(f.name);
        if (!expr) {
          return yield* unsupported(baseCtx.sourceFile, ctor, `uninitialized class field "${f.name}"`);
        }
        const valLean = yield* emitExpr(expr, baseCtx);
        return `${leanIdent(f.name)} := ${valLean}`;
      }),
    );
    const sig = ["make", tparamsBraced, ctorParams].filter((s) => s.length > 0).join(" ");
    parts.push(`def ${sig} : ${selfType} :=\n  { ${initPairs.join(", ")} }`, "");
  }

  // 4. Emit methods as pure queries or state transitions
  for (const member of stmt.members) {
    if (!ts.isMethodDeclaration(member) || !member.body || ts.isComputedPropertyName(member.name)) {
      continue;
    }
    const methodName = leanIdent(propertyNameText(member.name));
    const paramsStr = yield* formatParams(member.parameters, baseCtx.sourceFile);
    const retLean = member.type
      ? yield* typeNodeToLean(member.type, baseCtx.sourceFile)
      : "Unit";
    const isVoid = retLean === "Unit";
    const mutates = methodMutatesThis(member.body);

    const nextRewrites = new Map(baseCtx.fieldRewrites);
    nextRewrites.set("this", mutates ? "__self" : "self");
    const methodCtx: EmitContext = {
      ...baseCtx,
      fieldRewrites: nextRewrites,
      effectMode: "pure",
      inGenerator: false,
    };

    if (!mutates) {
      const body = yield* emitBlock(member.body.statements, methodCtx);
      const sig = [methodName, tparamsBraced, `(self : ${selfType})`, paramsStr]
        .filter((s) => s.length > 0)
        .join(" ");
      parts.push(`def ${sig} : ${retLean} :=\n${indent(body, 2)}`, "");
    } else {
      const lines = yield* emitMutatingMethodStmts(member.body.statements, methodCtx, isVoid);
      const lastStmt = member.body.statements[member.body.statements.length - 1];
      const needsFinalReturn = isVoid && (!lastStmt || !ts.isReturnStatement(lastStmt));
      const doBody = [
        `let mut __self := self`,
        ...lines,
        ...(needsFinalReturn ? [`return __self`] : []),
      ].join("\n");
      const outType = isVoid ? selfType : `(${retLean} × ${selfType})`;
      const sig = [methodName, tparamsBraced, `(self : ${selfType})`, paramsStr]
        .filter((s) => s.length > 0)
        .join(" ");
      parts.push(`def ${sig} : ${outType} :=\n  Id.run do\n${indent(doBody, 4)}`, "");
    }
  }

  parts.push(`end ${className}`);
  return parts.join("\n");
});
