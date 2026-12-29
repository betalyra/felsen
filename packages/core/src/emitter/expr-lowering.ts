import { Effect } from "effect";
import ts from "typescript";
import { type UnsupportedSyntaxError } from "../errors.js";
import { checkImperativeAliasing } from "./aliasing.js";
import { formatParams, parseReturnType, resolveTypeLoweringOptions } from "./type-lowering.js";
import {
  type EmitContext,
  type EmitEffect,
  indent,
  isNamespaceCall,
  leanIdent,
  propertyNameText,
  type UnionInfo,
  unsupported,
  wrapArg,
} from "./types.js";

function formatTypeParams(typeParams?: ts.NodeArray<ts.TypeParameterDeclaration>): string {
  if (!typeParams || typeParams.length === 0) return "";
  return `{${typeParams.map((tp) => tp.name.text).join(" ")} : Type}`;
}

function containsSelfCall(node: ts.Node, fnName: string): boolean {
  let found = false;
  const visit = (n: ts.Node): void => {
    if (found) return;
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === fnName) {
      found = true;
      return;
    }
    ts.forEachChild(n, visit);
  };
  visit(node);
  return found;
}

function isParamDecreasedInSelfCalls(
  body: ts.Block,
  fnName: string,
  paramIdx: number,
  paramName: string,
): boolean {
  let decreased = false;
  const visit = (n: ts.Node): void => {
    if (decreased) return;
    if (
      ts.isCallExpression(n) &&
      ts.isIdentifier(n.expression) &&
      n.expression.text === fnName
    ) {
      const arg = n.arguments[paramIdx];
      if (
        arg &&
        ts.isBinaryExpression(arg) &&
        arg.operatorToken.kind === ts.SyntaxKind.MinusToken &&
        ts.isIdentifier(arg.left) &&
        arg.left.text === paramName
      ) {
        decreased = true;
        return;
      }
    }
    ts.forEachChild(n, visit);
  };
  visit(body);
  return decreased;
}

function isTailRecursive(body: ts.Block, fnName: string): boolean {
  let hasSelfCall = false;
  let allInTailPos = true;

  const checkTailExpr = (expr: ts.Expression): void => {
    if (ts.isParenthesizedExpression(expr)) {
      checkTailExpr(expr.expression);
      return;
    }
    if (ts.isConditionalExpression(expr)) {
      if (containsSelfCall(expr.condition, fnName)) allInTailPos = false;
      checkTailExpr(expr.whenTrue);
      checkTailExpr(expr.whenFalse);
      return;
    }
    if (
      ts.isCallExpression(expr) &&
      ts.isIdentifier(expr.expression) &&
      expr.expression.text === fnName
    ) {
      hasSelfCall = true;
      if (expr.arguments.some((a) => containsSelfCall(a, fnName))) {
        allInTailPos = false;
      }
      return;
    }
    if (containsSelfCall(expr, fnName)) {
      allInTailPos = false;
    }
  };

  const checkStmts = (stmts: ReadonlyArray<ts.Statement>): void => {
    for (const s of stmts) {
      if (ts.isReturnStatement(s)) {
        if (s.expression) checkTailExpr(s.expression);
      } else if (ts.isIfStatement(s)) {
        if (containsSelfCall(s.expression, fnName)) allInTailPos = false;
        checkStmts(ts.isBlock(s.thenStatement) ? s.thenStatement.statements : [s.thenStatement]);
        if (s.elseStatement) {
          checkStmts(ts.isBlock(s.elseStatement) ? s.elseStatement.statements : [s.elseStatement]);
        }
      } else if (ts.isBlock(s)) {
        checkStmts(s.statements);
      } else if (containsSelfCall(s, fnName)) {
        allInTailPos = false;
      }
    }
  };

  checkStmts(body.statements);
  return hasSelfCall && allInTailPos;
}

function inferTerminationClause(
  stmt: ts.FunctionDeclaration,
  sourceFile: ts.SourceFile,
  unions: ReadonlyMap<string, UnionInfo>,
  forceTerminationMeasure: boolean,
): string {
  const fnName = stmt.name!.text;
  const body = stmt.body!;
  const isSelfRec = containsSelfCall(body, fnName);
  if (!forceTerminationMeasure && !isSelfRec) return "";

  // Structural recursion on an inductive ADT parameter: let Lean 4 infer it natively.
  for (const p of stmt.parameters) {
    if (p.type && ts.isTypeReferenceNode(p.type)) {
      const tname = p.type.typeName.getText(sourceFile);
      if (unions.has(tname)) return "";
    }
  }

  // If a `bigint` parameter is visibly decreased (`p - k`) or mutually recursive, use `termination_by p.toNat`.
  for (let i = 0; i < stmt.parameters.length; i += 1) {
    const p = stmt.parameters[i]!;
    if (!ts.isIdentifier(p.name) || !p.type) continue;
    const pname = leanIdent(p.name.text);
    if (p.type.kind === ts.SyntaxKind.BigIntKeyword) {
      if (forceTerminationMeasure || isParamDecreasedInSelfCalls(body, fnName, i, p.name.text)) {
        return `\ntermination_by ${pname}.toNat`;
      }
    }
    if (ts.isTypeReferenceNode(p.type)) {
      const tname = p.type.typeName.getText(sourceFile);
      if (tname === "ReadonlyArray" || tname === "Array" || tname === "NonEmptyArray") {
        return `\ntermination_by ${pname}.length`;
      }
    }
  }

  // Tail-recursive function without an obvious decreasing measure -> Lean 4.37 `partial_fixpoint`
  if (isTailRecursive(body, fnName)) {
    return "\npartial_fixpoint";
  }

  // Fallback for general bigint recursion
  for (const p of stmt.parameters) {
    if (ts.isIdentifier(p.name) && p.type?.kind === ts.SyntaxKind.BigIntKeyword) {
      return `\ntermination_by ${leanIdent(p.name.text)}.toNat`;
    }
  }
  return "";
}

export const emitFunctionDecl = Effect.fnUntraced(function* (
  stmt: ts.FunctionDeclaration,
  baseCtx: EmitContext,
  forceTerminationMeasure = false,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const rawName = stmt.name!.text;
  const name = leanIdent(rawName);
  const tparamsStr = formatTypeParams(stmt.typeParameters);
  const typeOpts = resolveTypeLoweringOptions(baseCtx.plugins);
  const paramsStr = yield* formatParams(stmt.parameters, baseCtx.sourceFile, typeOpts);
  const ret = yield* parseReturnType(stmt.type, baseCtx.sourceFile, typeOpts);

  const fnCtx: EmitContext = {
    ...baseCtx,
    effectMode: ret.mode,
    inGenerator: false,
    serviceProjections: ret.serviceProjections,
    ...(ret.valueTypeName !== undefined ? { valueTypeName: ret.valueTypeName } : {}),
    ...(ret.errorTypeName !== undefined ? { errorTypeName: ret.errorTypeName } : {}),
  };

  const body = yield* emitBlock(stmt.body!.statements, fnCtx);
  const wrapped = ret.mode === "effectM" ? `fun env =>\n${indent(body, 2)}` : body;
  const sig = [name, tparamsStr, paramsStr].filter((s) => s.length > 0).join(" ");
  const termSuffix = inferTerminationClause(
    stmt,
    baseCtx.sourceFile,
    baseCtx.unions,
    forceTerminationMeasure,
  );
  return `def ${sig} : ${ret.leanReturnType} :=\n${indent(wrapped, 2)}${termSuffix}`;
});

export const emitArrowOrFnExpr = Effect.fnUntraced(function* (
  rawName: string,
  fn: ts.ArrowFunction | ts.FunctionExpression,
  baseCtx: EmitContext,
  fallbackSignature?: {
    readonly returnType?: ts.TypeNode;
    readonly typeParameters?: ts.NodeArray<ts.TypeParameterDeclaration>;
  },
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const name = leanIdent(rawName);
  const effectiveTparams = fn.typeParameters ?? fallbackSignature?.typeParameters;
  const effectiveRetType = fn.type ?? fallbackSignature?.returnType;
  const tparamsStr = formatTypeParams(effectiveTparams);
  const typeOpts = resolveTypeLoweringOptions(baseCtx.plugins);
  const paramsStr = yield* formatParams(fn.parameters, baseCtx.sourceFile, typeOpts);
  const ret = yield* parseReturnType(effectiveRetType, baseCtx.sourceFile, typeOpts);

  // If return type unified `E | E2` -> `E` or `A | B` -> `A`, keep the second type parameter unified
  const retText = effectiveRetType ? effectiveRetType.getText(baseCtx.sourceFile) : "";
  const hasUnionErrorCollapse =
    retText.includes("E | E2") && effectiveTparams?.some((tp) => tp.name.text === "E2");
  const hasUnionABCollapse =
    retText.includes("A | B") && effectiveTparams?.some((tp) => tp.name.text === "B");

  const collapsedParams = new Set<string>([
    ...(hasUnionErrorCollapse ? ["E2"] : []),
    ...(hasUnionABCollapse ? ["B"] : []),
  ]);
  const finalTparams =
    collapsedParams.size > 0
      ? formatTypeParams(
          ts.factory.createNodeArray(
            effectiveTparams!.filter((tp) => !collapsedParams.has(tp.name.text)),
          ),
        )
      : tparamsStr;
  let finalParams = paramsStr;
  if (hasUnionErrorCollapse) finalParams = finalParams.replace(/\bE2\b/g, "E");
  if (hasUnionABCollapse) finalParams = finalParams.replace(/\bB\b/g, "A");

  const fnCtx: EmitContext = {
    ...baseCtx,
    effectMode: ret.mode,
    inGenerator: false,
    serviceProjections: ret.serviceProjections,
    ...(ret.valueTypeName !== undefined ? { valueTypeName: ret.valueTypeName } : {}),
    ...(ret.errorTypeName !== undefined ? { errorTypeName: ret.errorTypeName } : {}),
  };

  const body = ts.isBlock(fn.body)
    ? yield* emitBlock(fn.body.statements, fnCtx)
    : yield* emitEffectfulExpr(fn.body, fnCtx);

  const wrapped =
    ret.mode === "effectM" && !body.startsWith("fun env =>")
      ? `fun env =>\n${indent(body, 2)}`
      : body;
  const sig = [name, finalTparams, finalParams].filter((s) => s.length > 0).join(" ");
  return `def ${sig} : ${ret.leanReturnType} :=\n${indent(wrapped, 2)}`;
});

export const emitEffectFnDecl = Effect.fnUntraced(function* (
  rawName: string,
  genFn: ts.FunctionExpression,
  baseCtx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const name = leanIdent(rawName);
  const typeOpts = resolveTypeLoweringOptions(baseCtx.plugins);
  const paramsStr = yield* formatParams(genFn.parameters, baseCtx.sourceFile, typeOpts);
  const ret = yield* parseReturnType(genFn.type, baseCtx.sourceFile, typeOpts);

  const fnCtx: EmitContext = {
    ...baseCtx,
    effectMode: ret.mode,
    inGenerator: true,
    serviceProjections: ret.serviceProjections,
    ...(ret.valueTypeName !== undefined ? { valueTypeName: ret.valueTypeName } : {}),
    ...(ret.errorTypeName !== undefined ? { errorTypeName: ret.errorTypeName } : {}),
  };

  const body = yield* emitBlock(genFn.body.statements, fnCtx);
  const wrapped = ret.mode === "effectM" ? `fun env =>\n${indent(body, 2)}` : body;
  const sig = paramsStr.length > 0 ? `${name} ${paramsStr}` : name;
  return `def ${sig} : ${ret.leanReturnType} :=\n${indent(wrapped, 2)}`;
});

function isEffectGenCall(expr: ts.Expression): expr is ts.CallExpression {
  if (!ts.isCallExpression(expr)) return false;
  if (isNamespaceCall(expr, "Effect", "gen")) {
    const arg = expr.arguments[0];
    return Boolean(arg && ts.isFunctionExpression(arg) && arg.asteriskToken);
  }
  return false;
}

export function emitEffectfulExpr(expr: ts.Expression, ctx: EmitContext): EmitEffect<string> {
  if (isEffectGenCall(expr)) {
    const genFn = expr.arguments[0] as ts.FunctionExpression;
    return emitBlock(genFn.body.statements, { ...ctx, inGenerator: true });
  }
  return emitExpr(expr, ctx);
}

export function emitBlock(stmts: ReadonlyArray<ts.Statement>, ctx: EmitContext): EmitEffect<string> {
  if (ctx.effectMode === "pure" && !ctx.inGenerator && hasImperativeConstruct(stmts)) {
    return emitImperativeDoBlock(stmts, ctx);
  }
  return Effect.gen(function* () {
    const [head, ...tail] = stmts;
    if (!head) {
      return ctx.effectMode === "pure" ? "()" : "Except.ok ()";
    }

    if (ts.isReturnStatement(head)) {
      if (!head.expression) {
        return ctx.effectMode === "pure" ? "()" : "Except.ok ()";
      }
      const expr = head.expression;
      if (ts.isYieldExpression(expr) && expr.expression) {
        return yield* emitExpr(expr.expression, ctx);
      }
      if (ctx.inGenerator) {
        return `Except.ok (${yield* emitExpr(expr, ctx, ctx.valueTypeName)})`;
      }
      const emitted = yield* emitEffectfulExpr(expr, ctx);
      if (isOrderComparisonExpr(expr)) {
        return `(decide ${emitted})`;
      }
      return emitted;
    }

    if (ts.isVariableStatement(head)) {
      const decl = head.declarationList.declarations[0];
      if (!decl || !decl.initializer) {
        return yield* unsupported(ctx.sourceFile, head, "variable declaration");
      }
      const rest = yield* emitBlock(tail, ctx);

      // Tuple destructuring: `const [a, b] = pair`
      if (ts.isArrayBindingPattern(decl.name)) {
        const names = decl.name.elements.map((el) =>
          ts.isBindingElement(el) && ts.isIdentifier(el.name) ? leanIdent(el.name.text) : "_",
        );
        const rhs = yield* emitExpr(decl.initializer, ctx);
        return `let (${names.join(", ")}) := ${rhs}\n${rest}`;
      }

      // Object destructuring: `const { x, y } = obj`
      if (ts.isObjectBindingPattern(decl.name)) {
        const rhs = yield* emitExpr(decl.initializer, ctx);
        const bindings = decl.name.elements
          .filter(ts.isBindingElement)
          .map((el) => {
            const prop = el.propertyName
              ? propertyNameText(el.propertyName)
              : ts.isIdentifier(el.name)
                ? el.name.text
                : "_";
            const local = ts.isIdentifier(el.name) ? leanIdent(el.name.text) : "_";
            return `let ${local} := __obj.${leanIdent(prop)}`;
          });
        return `let __obj := ${rhs}\n${bindings.join("\n")}\n${rest}`;
      }

      if (!ts.isIdentifier(decl.name)) {
        return yield* unsupported(ctx.sourceFile, head, "variable declaration");
      }
      const varName = leanIdent(decl.name.text);

      if (ts.isYieldExpression(decl.initializer) && decl.initializer.expression) {
        const yielded = decl.initializer.expression;
        if (ts.isIdentifier(yielded) && ctx.serviceTags.has(yielded.text)) {
          const svcType = ctx.serviceTags.get(yielded.text)!;
          const proj = ctx.serviceProjections.get(svcType) ?? "env";
          return `let ${varName} := ${proj}\n${rest}`;
        }
        const rhs = yield* emitExpr(yielded, ctx);
        return `match ${rhs} with\n| Except.error __err => Except.error __err\n| Except.ok ${varName} =>\n${indent(rest, 2)}`;
      }

      const rhs = yield* emitExpr(decl.initializer, ctx);
      return `let ${varName} := ${rhs}\n${rest}`;
    }

    if (ts.isExpressionStatement(head)) {
      if (ts.isYieldExpression(head.expression) && head.expression.expression) {
        const rhs = yield* emitExpr(head.expression.expression, ctx);
        const rest = yield* emitBlock(tail, ctx);
        return `match ${rhs} with\n| Except.error __err => Except.error __err\n| Except.ok _ =>\n${indent(rest, 2)}`;
      }
      return yield* unsupported(ctx.sourceFile, head, "expression statement");
    }

    if (ts.isIfStatement(head)) {
      const cond = yield* emitExpr(head.expression, ctx);
      const thenBranch = yield* emitStmtOrBlock(head.thenStatement, ctx);
      const elseBranch = head.elseStatement
        ? yield* emitStmtOrBlock(head.elseStatement, ctx)
        : tail.length > 0
          ? yield* emitBlock(tail, ctx)
          : ctx.effectMode === "pure"
            ? "()"
            : "Except.ok ()";
      return `if ${cond} then\n${indent(thenBranch, 2)}\nelse\n${indent(elseBranch, 2)}`;
    }

    if (ts.isBlock(head)) {
      return yield* emitBlock([...head.statements, ...tail], ctx);
    }

    if (ts.isSwitchStatement(head)) {
      return yield* emitSwitch(head, ctx);
    }

    return yield* unsupported(ctx.sourceFile, head, "statement");
  });
}

function emitStmtOrBlock(stmt: ts.Statement, ctx: EmitContext): EmitEffect<string> {
  return ts.isBlock(stmt) ? emitBlock(stmt.statements, ctx) : emitBlock([stmt], ctx);
}

const emitSwitch = Effect.fnUntraced(function* (
  stmt: ts.SwitchStatement,
  ctx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const isTagSwitch =
    ts.isPropertyAccessExpression(stmt.expression) && stmt.expression.name.text === "_tag";

  if (!isTagSwitch) {
    const scrutineeLean = yield* emitExpr(stmt.expression, ctx);
    const clauses = stmt.caseBlock.clauses;
    const arms = yield* Effect.forEach(
      clauses.map((c, idx) => ({ clause: c, idx })),
      ({ clause, idx }) =>
        Effect.gen(function* () {
          let bodyStmts = clause.statements.filter((s) => !ts.isBreakStatement(s));
          if (bodyStmts.length === 0) {
            for (let j = idx + 1; j < clauses.length; j += 1) {
              const nextStmts = clauses[j]!.statements.filter((s) => !ts.isBreakStatement(s));
              if (nextStmts.length > 0) {
                bodyStmts = nextStmts;
                break;
              }
            }
          }
          if (!ts.isCaseClause(clause)) {
            const body = yield* emitBlock(bodyStmts, ctx);
            return `| _ =>\n${indent(body, 2)}`;
          }
          const patExpr = clause.expression;
          let pattern: string;
          if (ts.isStringLiteral(patExpr) || ts.isNoSubstitutionTemplateLiteral(patExpr)) {
            pattern = JSON.stringify(patExpr.text);
          } else if (ts.isBigIntLiteral(patExpr)) {
            pattern = patExpr.text.replace(/n$/, "");
          } else if (ts.isNumericLiteral(patExpr)) {
            pattern = patExpr.text;
          } else if (
            ts.isPrefixUnaryExpression(patExpr) &&
            patExpr.operator === ts.SyntaxKind.MinusToken &&
            (ts.isBigIntLiteral(patExpr.operand) || ts.isNumericLiteral(patExpr.operand))
          ) {
            pattern = `-${patExpr.operand.text.replace(/n$/, "")}`;
          } else {
            return yield* unsupported(
              ctx.sourceFile,
              patExpr,
              "switch case (must be a string, bigint, or numeric literal)",
            );
          }
          const body = yield* emitBlock(bodyStmts, ctx);
          return `| ${pattern} =>\n${indent(body, 2)}`;
        }),
    );
    return `match ${scrutineeLean} with\n${arms.join("\n")}`;
  }

  const scrutineeExpr = stmt.expression.expression;
  const scrutineeText = scrutineeExpr.getText(ctx.sourceFile);
  const scrutineeLean = yield* emitExpr(scrutineeExpr, ctx);
  const unionInfo = findUnionForType(ctx.checker.getTypeAtLocation(scrutineeExpr), ctx);

  const scrutineeSafe = scrutineeText.replace(/[^a-zA-Z0-9_]/g, "_");
  const clauses = stmt.caseBlock.clauses;

  const arms = yield* Effect.forEach(clauses.map((c, idx) => ({ clause: c, idx })), ({ clause, idx }) =>
    Effect.gen(function* () {
      let bodyStmts = clause.statements.filter((s) => !ts.isBreakStatement(s));
      // Support switch case fallthrough (e.g. `case "Infinity": case "NegativeInfinity": return false`)
      if (bodyStmts.length === 0) {
        for (let j = idx + 1; j < clauses.length; j += 1) {
          const nextStmts = clauses[j]!.statements.filter((s) => !ts.isBreakStatement(s));
          if (nextStmts.length > 0) {
            bodyStmts = nextStmts;
            break;
          }
        }
      }
      if (!ts.isCaseClause(clause)) {
        const body = yield* emitBlock(bodyStmts, ctx);
        return `| _ =>\n${indent(body, 2)}`;
      }
      if (!ts.isStringLiteral(clause.expression)) {
        return yield* unsupported(
          ctx.sourceFile,
          clause.expression,
          "switch case (must be a string literal tag)",
        );
      }
      const tag = clause.expression.text;
      const variant = unionInfo?.variants.get(tag);
      const nextRewrites = new Map(ctx.fieldRewrites);

      const bodyRawText = bodyStmts.map((s) => s.getText(ctx.sourceFile)).join("\n");
      const pattern =
        variant && variant.fields.length > 0
          ? `.${tag} ${variant.fields
              .map((f) => {
                const rawRef = `${scrutineeText}.${f.name}`;
                const used = bodyRawText.includes(rawRef);
                const binder = used ? leanIdent(`${scrutineeSafe}_${f.name}`) : "_";
                if (used) nextRewrites.set(rawRef, binder);
                return binder;
              })
              .join(" ")}`
          : `.${tag}`;

      const body = yield* emitBlock(bodyStmts, { ...ctx, fieldRewrites: nextRewrites });
      return `| ${pattern} =>\n${indent(body, 2)}`;
    }),
  );

  return `match ${scrutineeLean} with\n${arms.join("\n")}`;
});

function isOrderComparisonExpr(expr: ts.Expression): boolean {
  if (!ts.isBinaryExpression(expr)) return false;
  switch (expr.operatorToken.kind) {
    case ts.SyntaxKind.LessThanToken:
    case ts.SyntaxKind.LessThanEqualsToken:
    case ts.SyntaxKind.GreaterThanToken:
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return true;
    default:
      return false;
  }
}

function hasImperativeConstruct(stmts: ReadonlyArray<ts.Statement>): boolean {
  let found = false;
  const visit = (node: ts.Node): void => {
    if (found) return;
    if (
      ts.isForOfStatement(node) ||
      ts.isForStatement(node) ||
      ts.isWhileStatement(node) ||
      ts.isBreakStatement(node) ||
      ts.isContinueStatement(node) ||
      (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.Let) !== 0) ||
      (ts.isBinaryExpression(node) &&
        (node.operatorToken.kind === ts.SyntaxKind.EqualsToken ||
          node.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken ||
          node.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken ||
          node.operatorToken.kind === ts.SyntaxKind.AsteriskEqualsToken)) ||
      ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
        (node.operator === ts.SyntaxKind.PlusPlusToken ||
          node.operator === ts.SyntaxKind.MinusMinusToken)) ||
      (ts.isCallExpression(node) &&
        ts.isPropertyAccessExpression(node.expression) &&
        (node.expression.name.text === "push" ||
          node.expression.name.text === "set" ||
          node.expression.name.text === "add" ||
          node.expression.name.text === "delete"))
    ) {
      found = true;
      return;
    }
    if (ts.isFunctionLike(node)) return;
    ts.forEachChild(node, visit);
  };
  stmts.forEach(visit);
  return found;
}

function collectMutatedVars(stmts: ReadonlyArray<ts.Statement>): ReadonlySet<string> {
  const mutated = new Set<string>();
  const visit = (node: ts.Node): void => {
    if (ts.isFunctionLike(node)) return;
    if (
      ts.isCallExpression(node) &&
      ts.isPropertyAccessExpression(node.expression) &&
      (node.expression.name.text === "push" ||
        node.expression.name.text === "set" ||
        node.expression.name.text === "add" ||
        node.expression.name.text === "delete") &&
      ts.isIdentifier(node.expression.expression)
    ) {
      mutated.add(node.expression.expression.text);
    }
    if (
      ts.isBinaryExpression(node) &&
      (node.operatorToken.kind === ts.SyntaxKind.EqualsToken ||
        node.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken ||
        node.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken ||
        node.operatorToken.kind === ts.SyntaxKind.AsteriskEqualsToken) &&
      ts.isIdentifier(node.left)
    ) {
      mutated.add(node.left.text);
    }
    if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken ||
        node.operator === ts.SyntaxKind.MinusMinusToken) &&
      ts.isIdentifier(node.operand)
    ) {
      mutated.add(node.operand.text);
    }
    ts.forEachChild(node, visit);
  };
  stmts.forEach(visit);
  return mutated;
}

function collectMapVars(stmts: ReadonlyArray<ts.Statement>): ReadonlySet<string> {
  const maps = new Set<string>();
  const visit = (node: ts.Node): void => {
    if (ts.isFunctionLike(node)) return;
    if (
      ts.isVariableDeclaration(node) &&
      ts.isIdentifier(node.name) &&
      node.initializer &&
      ts.isNewExpression(node.initializer) &&
      ts.isIdentifier(node.initializer.expression) &&
      node.initializer.expression.text === "Map"
    ) {
      maps.add(node.name.text);
    }
    ts.forEachChild(node, visit);
  };
  stmts.forEach(visit);
  return maps;
}

function emitImperativeDoBlock(
  stmts: ReadonlyArray<ts.Statement>,
  ctx: EmitContext,
): EmitEffect<string> {
  return Effect.gen(function* () {
    const mutatedVars = collectMutatedVars(stmts);
    yield* checkImperativeAliasing(stmts, mutatedVars, ctx.sourceFile);
    const mapVars = collectMapVars(stmts);
    const nextRewrites = new Map(ctx.fieldRewrites);
    mapVars.forEach((m) => nextRewrites.set(`__map__:${m}`, "1"));
    const lines = yield* emitDoStatements(
      stmts,
      { ...ctx, fieldRewrites: nextRewrites },
      mutatedVars,
    );
    return `Id.run do\n${indent(lines.join("\n"), 2)}`;
  });
}

function emitDoStatements(
  stmts: ReadonlyArray<ts.Statement>,
  ctx: EmitContext,
  mutatedVars: ReadonlySet<string> = new Set(),
): EmitEffect<ReadonlyArray<string>> {
  return Effect.forEach(stmts, (stmt) =>
    Effect.gen(function* () {
      if (ts.isVariableStatement(stmt)) {
        const decl = stmt.declarationList.declarations[0];
        if (!decl || !ts.isIdentifier(decl.name) || !decl.initializer) {
          return yield* unsupported(ctx.sourceFile, stmt, "variable declaration in do block");
        }
        const isMut =
          (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0 ||
          mutatedVars.has(decl.name.text);
        const rhs = yield* emitExpr(decl.initializer, ctx);
        return isMut
          ? `let mut ${leanIdent(decl.name.text)} := ${rhs}`
          : `let ${leanIdent(decl.name.text)} := ${rhs}`;
      }
      if (ts.isBreakStatement(stmt)) {
        return "break";
      }
      if (ts.isContinueStatement(stmt)) {
        return "continue";
      }
      if (ts.isExpressionStatement(stmt)) {
        const e = stmt.expression;
        // `out.push(x)` -> `out := out ++ [x]`
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          e.expression.name.text === "push" &&
          ts.isIdentifier(e.expression.expression)
        ) {
          const arrName = leanIdent(e.expression.expression.text);
          const pushed = yield* Effect.forEach(e.arguments, (a) => emitExpr(a, ctx));
          return `${arrName} := ${arrName} ++ [${pushed.join(", ")}]`;
        }
        // `map.set(k, v)` -> `map := map.insert k v`
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          e.expression.name.text === "set" &&
          e.arguments.length === 2 &&
          ts.isIdentifier(e.expression.expression)
        ) {
          const mapName = leanIdent(e.expression.expression.text);
          const kLean = wrapArg(yield* emitExpr(e.arguments[0]!, ctx));
          const vLean = wrapArg(yield* emitExpr(e.arguments[1]!, ctx));
          return `${mapName} := ${mapName}.insert ${kLean} ${vLean}`;
        }
        // `set.add(k)` -> `set := set.insert k`
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          e.expression.name.text === "add" &&
          e.arguments.length === 1 &&
          ts.isIdentifier(e.expression.expression)
        ) {
          const setName = leanIdent(e.expression.expression.text);
          const kLean = wrapArg(yield* emitExpr(e.arguments[0]!, ctx));
          return `${setName} := ${setName}.insert ${kLean}`;
        }
        // `mapOrSet.delete(k)` -> `mapOrSet := mapOrSet.erase k`
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          e.expression.name.text === "delete" &&
          e.arguments.length === 1 &&
          ts.isIdentifier(e.expression.expression)
        ) {
          const targetName = leanIdent(e.expression.expression.text);
          const kLean = wrapArg(yield* emitExpr(e.arguments[0]!, ctx));
          return `${targetName} := ${targetName}.erase ${kLean}`;
        }
        // `i++` / `++i` / `i--` / `--i`
        if (
          (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
          ts.isIdentifier(e.operand) &&
          (e.operator === ts.SyntaxKind.PlusPlusToken ||
            e.operator === ts.SyntaxKind.MinusMinusToken)
        ) {
          const v = leanIdent(e.operand.text);
          const op = e.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-";
          return `${v} := ${v} ${op} 1`;
        }
        // `x = rhs`, `x += rhs`, `x -= rhs`, `x *= rhs`
        if (ts.isBinaryExpression(e) && ts.isIdentifier(e.left)) {
          const v = leanIdent(e.left.text);
          const rhs = yield* emitExpr(e.right, ctx);
          if (e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
            return `${v} := ${rhs}`;
          }
          if (e.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken) {
            return `${v} := ${v} + ${rhs}`;
          }
          if (e.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken) {
            return `${v} := ${v} - ${rhs}`;
          }
          if (e.operatorToken.kind === ts.SyntaxKind.AsteriskEqualsToken) {
            return `${v} := ${v} * ${rhs}`;
          }
        }
      }
      // C-style `for (let i = 0; i < arr.length; i++)` -> `for (__elem, __idx) in arr.zipIdx do`
      if (ts.isForStatement(stmt)) {
        if (
          stmt.initializer &&
          ts.isVariableDeclarationList(stmt.initializer) &&
          stmt.condition &&
          ts.isBinaryExpression(stmt.condition) &&
          stmt.condition.operatorToken.kind === ts.SyntaxKind.LessThanToken &&
          ts.isIdentifier(stmt.condition.left) &&
          ts.isPropertyAccessExpression(stmt.condition.right) &&
          stmt.condition.right.name.text === "length"
        ) {
          const idxRaw = stmt.condition.left.text;
          const idxName = leanIdent(idxRaw);
          const arrExpr = stmt.condition.right.expression;
          const arrRaw = arrExpr.getText(ctx.sourceFile);
          const arrSafe = arrRaw.replace(/[^a-zA-Z0-9_]/g, "_");
          const arrLean = yield* emitExpr(arrExpr, ctx);
          const elemBinder = `__elem_${arrSafe}_${idxName}`;
          const idxBinder = `__idx_${idxName}`;
          const nextRewrites = new Map(ctx.fieldRewrites);
          nextRewrites.set(`${arrRaw}[${idxRaw}]`, elemBinder);
          const bodyStmts = ts.isBlock(stmt.statement) ? stmt.statement.statements : [stmt.statement];
          const bodyLines = yield* emitDoStatements(
            bodyStmts,
            { ...ctx, fieldRewrites: nextRewrites },
            mutatedVars,
          );
          const usesIdx = new RegExp(`\\b${idxName}\\b`).test(bodyLines.join("\n"));
          if (usesIdx) {
            return `for (${elemBinder}, ${idxBinder}) in ${arrLean}.zipIdx do\n${indent(
              [`let ${idxName} : Int := Int.ofNat ${idxBinder}`, ...bodyLines].join("\n"),
              2,
            )}`;
          }
          return `for (${elemBinder}, _) in ${arrLean}.zipIdx do\n${indent(bodyLines.join("\n"), 2)}`;
        }
        return yield* unsupported(ctx.sourceFile, stmt, "for statement in imperative do block");
      }
      // Bounded `while (i < arr.length)` -> `for (__elem, _) in arr.zipIdx do`
      if (ts.isWhileStatement(stmt)) {
        if (
          ts.isBinaryExpression(stmt.expression) &&
          stmt.expression.operatorToken.kind === ts.SyntaxKind.LessThanToken &&
          ts.isIdentifier(stmt.expression.left) &&
          ts.isPropertyAccessExpression(stmt.expression.right) &&
          stmt.expression.right.name.text === "length"
        ) {
          const idxRaw = stmt.expression.left.text;
          const idxName = leanIdent(idxRaw);
          const arrExpr = stmt.expression.right.expression;
          const arrRaw = arrExpr.getText(ctx.sourceFile);
          const arrSafe = arrRaw.replace(/[^a-zA-Z0-9_]/g, "_");
          const arrLean = yield* emitExpr(arrExpr, ctx);
          const elemBinder = `__elem_${arrSafe}_${idxName}`;
          const nextRewrites = new Map(ctx.fieldRewrites);
          nextRewrites.set(`${arrRaw}[${idxRaw}]`, elemBinder);
          const bodyStmts = ts.isBlock(stmt.statement) ? stmt.statement.statements : [stmt.statement];
          const bodyLines = yield* emitDoStatements(
            bodyStmts,
            { ...ctx, fieldRewrites: nextRewrites },
            mutatedVars,
          );
          return `for (${elemBinder}, _) in ${arrLean}.zipIdx do\n${indent(bodyLines.join("\n"), 2)}`;
        }
        return yield* unsupported(ctx.sourceFile, stmt, "while statement in imperative do block");
      }
      if (ts.isForOfStatement(stmt)) {
        const iterLean = yield* emitExpr(stmt.expression, ctx);
        let loopVar = "_";
        if (ts.isVariableDeclarationList(stmt.initializer)) {
          const decl = stmt.initializer.declarations[0];
          if (decl && ts.isIdentifier(decl.name)) {
            loopVar = leanIdent(decl.name.text);
          }
        }
        const bodyStmts = ts.isBlock(stmt.statement) ? stmt.statement.statements : [stmt.statement];
        const bodyLines = yield* emitDoStatements(bodyStmts, ctx, mutatedVars);
        return `for ${loopVar} in ${iterLean} do\n${indent(bodyLines.join("\n"), 2)}`;
      }
      if (ts.isIfStatement(stmt)) {
        const cond = yield* emitExpr(stmt.expression, ctx);
        const thenStmts = ts.isBlock(stmt.thenStatement)
          ? stmt.thenStatement.statements
          : [stmt.thenStatement];
        const thenLines = yield* emitDoStatements(thenStmts, ctx, mutatedVars);
        if (stmt.elseStatement) {
          const elseStmts = ts.isBlock(stmt.elseStatement)
            ? stmt.elseStatement.statements
            : [stmt.elseStatement];
          const elseLines = yield* emitDoStatements(elseStmts, ctx, mutatedVars);
          return `if ${cond} then\n${indent(thenLines.join("\n"), 2)}\nelse\n${indent(elseLines.join("\n"), 2)}`;
        }
        return `if ${cond} then\n${indent(thenLines.join("\n"), 2)}`;
      }
      if (ts.isReturnStatement(stmt)) {
        if (!stmt.expression) return "return ()";
        const val = yield* emitExpr(stmt.expression, ctx);
        return `return ${isOrderComparisonExpr(stmt.expression) ? `(decide ${val})` : val}`;
      }
      return yield* unsupported(ctx.sourceFile, stmt, "statement in imperative do block");
    }),
  );
}

function findUnionForType(tsType: ts.Type, ctx: EmitContext): UnionInfo | undefined {
  const aliasName = tsType.aliasSymbol?.getName();
  if (aliasName && ctx.unions.has(aliasName)) return ctx.unions.get(aliasName);
  const symName = tsType.getSymbol()?.getName();
  if (symName && ctx.unions.has(symName)) return ctx.unions.get(symName);
  if (tsType.isUnion()) {
    const tags = new Set(
      tsType.types.flatMap((part) => {
        const tagProp = part.getProperty("_tag");
        if (!tagProp) return [];
        const tagType = ctx.checker.getTypeOfSymbol(tagProp);
        return tagType.isStringLiteral() ? [tagType.value] : [];
      }),
    );
    return [...ctx.unions.values()].find(
      (info) => info.variants.size === tags.size && [...tags].every((t) => info.variants.has(t)),
    );
  }
  return undefined;
}

function findUnionByTag(tag: string, ctx: EmitContext): UnionInfo | undefined {
  if (ctx.errorTypeName && ctx.unions.has(ctx.errorTypeName)) {
    const u = ctx.unions.get(ctx.errorTypeName)!;
    if (u.variants.has(tag)) return u;
  }
  return [...ctx.unions.values()].find((info) => info.variants.has(tag));
}

export function emitExpr(
  expr: ts.Expression,
  ctx: EmitContext,
  expectedTypeName?: string,
): EmitEffect<string> {
  return Effect.gen(function* () {
    if (ts.isParenthesizedExpression(expr)) {
      return `(${yield* emitExpr(expr.expression, ctx, expectedTypeName)})`;
    }
    if (ts.isAsExpression(expr)) {
      return yield* emitExpr(expr.expression, ctx, expectedTypeName);
    }
    if (ts.isElementAccessExpression(expr)) {
      const rawText = expr.getText(ctx.sourceFile);
      const rewritten = ctx.fieldRewrites.get(rawText);
      if (rewritten) return rewritten;
      const arrLean = yield* emitExpr(expr.expression, ctx);
      const idxLean = yield* emitExpr(expr.argumentExpression, ctx);
      return `(${arrLean}[Int.toNat ${wrapArg(idxLean)}]!)`;
    }
    if (ts.isBigIntLiteral(expr)) {
      const rawNum = expr.text.replace(/n$/, "");
      const bvWidth = inferBitVecLiteralWidth(expr, ctx, expectedTypeName);
      return bvWidth !== undefined ? `(${rawNum}#${bvWidth})` : `(${rawNum} : Int)`;
    }
    if (ts.isNumericLiteral(expr)) {
      const parent = expr.parent;
      const isIntLengthOrSizeCompare =
        parent !== undefined &&
        ts.isBinaryExpression(parent) &&
        ((ts.isPropertyAccessExpression(parent.left) &&
          (parent.left.name.text === "length" || parent.left.name.text === "size")) ||
          (ts.isPropertyAccessExpression(parent.right) &&
            (parent.right.name.text === "length" || parent.right.name.text === "size")));
      const numType = isIntLengthOrSizeCompare
        ? "Int"
        : (resolveTypeLoweringOptions(ctx.plugins)?.numberType ?? "Int");
      return `(${expr.text} : ${numType})`;
    }
    if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) {
      return yield* emitLambda(expr, ctx);
    }
    if (expr.kind === ts.SyntaxKind.TrueKeyword) return "true";
    if (expr.kind === ts.SyntaxKind.FalseKeyword) return "false";
    if (expr.kind === ts.SyntaxKind.ThisKeyword) {
      return ctx.fieldRewrites.get("this") ?? "self";
    }
    if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) {
      return JSON.stringify(expr.text);
    }
    if (ts.isTemplateExpression(expr)) {
      const parts: Array<string> = [];
      if (expr.head.text.length > 0) {
        parts.push(JSON.stringify(expr.head.text));
      }
      for (const span of expr.templateSpans) {
        const spanLean = yield* emitExpr(span.expression, ctx);
        const spanType = ctx.checker.typeToString(ctx.checker.getTypeAtLocation(span.expression));
        const asStr =
          spanType === "string" ||
          ts.isStringLiteral(span.expression) ||
          ts.isNoSubstitutionTemplateLiteral(span.expression)
            ? spanLean
            : `(toString ${wrapArg(spanLean)})`;
        parts.push(asStr);
        if (span.literal.text.length > 0) {
          parts.push(JSON.stringify(span.literal.text));
        }
      }
      if (parts.length === 0) return '""';
      return parts.length === 1 ? parts[0]! : `(${parts.join(" ++ ")})`;
    }
    if (ts.isIdentifier(expr)) {
      if (expr.text === "bigint0") return "(0 : Int)";
      if (expr.text === "undefined") return "Option.none";
      return leanIdent(expr.text);
    }

    if (ts.isPropertyAccessExpression(expr)) {
      const rawText = expr.getText(ctx.sourceFile);
      const rewritten = ctx.fieldRewrites.get(rawText);
      if (rewritten) return rewritten;
      // Internal Effect Option primitive reference `option.none`
      if (rawText === "option.none") return "Option.None";
      const target = yield* emitExpr(expr.expression, ctx);
      const prop = expr.name.text;
      if (expr.questionDotToken) {
        return `(${target}.map (fun __o => __o.${leanIdent(prop)}))`;
      }
      if (prop === "size") {
        const recvType = ctx.checker.typeToString(ctx.checker.getTypeAtLocation(expr.expression));
        if (
          recvType.startsWith("Map<") ||
          recvType.startsWith("ReadonlyMap<") ||
          recvType.startsWith("Set<") ||
          recvType.startsWith("ReadonlySet<")
        ) {
          return `(Int.ofNat ${target}.size)`;
        }
      }
      return prop === "length" ? `(Int.ofNat ${target}.length)` : `${target}.${leanIdent(prop)}`;
    }

    if (
      ts.isCallExpression(expr) &&
      ts.isPropertyAccessExpression(expr.expression) &&
      expr.expression.name.text === "pipe"
    ) {
      if (isNamespaceCall(expr.expression.expression, "Match", "value")) {
        const scrutinee = expr.expression.expression.arguments[0];
        if (!scrutinee) {
          return yield* unsupported(ctx.sourceFile, expr, "Match.value without argument");
        }
        return yield* emitMatchPipe(scrutinee, expr.arguments, ctx);
      }
      return yield* emitPipeChain(expr.expression.expression, expr.arguments, ctx);
    }

    if (isNamespaceCall(expr, "Effect", "succeed")) {
      const arg = expr.arguments[0];
      return arg ? `Except.ok (${yield* emitExpr(arg, ctx, ctx.valueTypeName)})` : "Except.ok ()";
    }
    if (isNamespaceCall(expr, "Effect", "fail")) {
      const arg = expr.arguments[0];
      if (!arg) return yield* unsupported(ctx.sourceFile, expr, "Effect.fail without argument");
      return `Except.error (${yield* emitExpr(arg, ctx, ctx.errorTypeName)})`;
    }
    if (isEffectGenCall(expr)) return yield* emitEffectfulExpr(expr, ctx);

    if (isNamespaceCall(expr, "Effect", "forEach") && expr.arguments.length === 2) {
      const xsLean = yield* emitExpr(expr.arguments[0]!, ctx);
      const fnLean = yield* emitLambda(expr.arguments[1]!, ctx);
      return `(${xsLean}.mapM ${fnLean})`;
    }
    if (isNamespaceCall(expr, "Effect", "all") && expr.arguments.length === 1) {
      const arg = expr.arguments[0]!;
      if (ts.isArrayLiteralExpression(arg)) {
        const elems = yield* Effect.forEach(arg.elements, (e) => emitExpr(e, ctx));
        const binds = elems.map((e, i) => `let __t${i} ← ${e}`);
        const tupleVars = elems.map((_, i) => `__t${i}`).join(", ");
        return `(do ${binds.join("; ")}; pure (${tupleVars}))`;
      }
    }

    if (isNamespaceCall(expr, "Option", "some")) {
      const arg = expr.arguments[0];
      if (!arg) return yield* unsupported(ctx.sourceFile, expr, "Option.some without value");
      return `(Option.some ${wrapArg(yield* emitExpr(arg, ctx))})`;
    }
    if (isNamespaceCall(expr, "Option", "none")) return "Option.none";
    if (isNamespaceCall(expr, "Option", "isSome")) {
      const arg = expr.arguments[0];
      if (!arg) return yield* unsupported(ctx.sourceFile, expr, "Option.isSome without argument");
      return `(${yield* emitExpr(arg, ctx)}.isSome)`;
    }
    if (isNamespaceCall(expr, "Option", "isNone")) {
      const arg = expr.arguments[0];
      if (!arg) return yield* unsupported(ctx.sourceFile, expr, "Option.isNone without argument");
      return `(${yield* emitExpr(arg, ctx)}.isNone)`;
    }
    if (isNamespaceCall(expr, "Option", "getOrElse") && expr.arguments.length === 2) {
      const optLean = yield* emitExpr(expr.arguments[0]!, ctx);
      const fallback = yield* emitThunkOrExpr(expr.arguments[1]!, ctx);
      return `(${optLean}.getD ${wrapArg(fallback)})`;
    }
    if (isNamespaceCall(expr, "Option", "match") && expr.arguments.length === 2) {
      const optLean = yield* emitExpr(expr.arguments[0]!, ctx);
      return yield* emitOptionMatch(optLean, expr.arguments[1]!, ctx);
    }

    if (
      ts.isNewExpression(expr) &&
      ts.isIdentifier(expr.expression) &&
      expr.expression.text === "Map"
    ) {
      return "(∅ : Std.ExtHashMap _ _)";
    }
    if (
      ts.isNewExpression(expr) &&
      ts.isIdentifier(expr.expression) &&
      expr.expression.text === "Set"
    ) {
      if (expr.arguments && expr.arguments.length === 1) {
        const inner = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(Std.ExtHashSet.ofList ${inner})`;
      }
      return "(∅ : Std.ExtHashSet _)";
    }
    if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
      const method = expr.expression.name.text;
      const recv = expr.expression.expression;
      if (method === "has" && expr.arguments.length === 1) {
        const recvLean = yield* emitExpr(recv, ctx);
        const argLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(${recvLean}.contains ${argLean})`;
      }
      if (method === "delete" && expr.arguments.length === 1) {
        const recvType = ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv));
        if (
          recvType.startsWith("Map<") ||
          recvType.startsWith("ReadonlyMap<") ||
          recvType.startsWith("Set<") ||
          recvType.startsWith("ReadonlySet<")
        ) {
          const recvLean = yield* emitExpr(recv, ctx);
          const argLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
          return `(${recvLean}.erase ${argLean})`;
        }
      }
      if (
        (method === "startsWith" || method === "endsWith") &&
        expr.arguments.length === 1 &&
        ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv)) === "string"
      ) {
        const recvLean = yield* emitExpr(recv, ctx);
        const argLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(${recvLean}.${method} ${argLean})`;
      }
      if (
        method === "trim" &&
        expr.arguments.length === 0 &&
        ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv)) === "string"
      ) {
        const recvLean = yield* emitExpr(recv, ctx);
        return `(${recvLean}.trimAscii.toString)`;
      }
      if (
        (method === "toLowerCase" || method === "toUpperCase") &&
        expr.arguments.length === 0 &&
        ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv)) === "string"
      ) {
        const recvLean = yield* emitExpr(recv, ctx);
        const leanMethod = method === "toLowerCase" ? "toLower" : "toUpper";
        return `(${recvLean}.${leanMethod})`;
      }
      if (
        method === "split" &&
        expr.arguments.length === 1 &&
        ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv)) === "string"
      ) {
        const recvLean = yield* emitExpr(recv, ctx);
        const argLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(${recvLean}.splitOn ${argLean})`;
      }
      if (
        (method === "replace" || method === "replaceAll") &&
        expr.arguments.length === 2 &&
        ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv)) === "string"
      ) {
        const recvLean = yield* emitExpr(recv, ctx);
        const fromLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const toLean = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(${recvLean}.replace ${fromLean} ${toLean})`;
      }
      if (method === "get" && expr.arguments.length === 1) {
        const recvType = ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv));
        const isMap =
          recvType.startsWith("Map<") ||
          recvType.startsWith("ReadonlyMap<") ||
          (ts.isIdentifier(recv) && ctx.fieldRewrites.has(`__map__:${recv.text}`));
        if (isMap) {
          const recvLean = yield* emitExpr(recv, ctx);
          const argLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
          return `(${recvLean}.get? ${argLean})`;
        }
      }
      if (method === "slice" && (expr.arguments.length === 1 || expr.arguments.length === 2)) {
        const recvLean = yield* emitExpr(recv, ctx);
        const startLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        if (expr.arguments.length === 1) {
          return `(${recvLean}.drop (Int.toNat ${startLean}))`;
        }
        const endLean = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `((${recvLean}.drop (Int.toNat ${startLean})).take (Int.toNat (${endLean} - ${startLean})))`;
      }
      if (
        (method === "every" || method === "some" || method === "filter" || method === "map") &&
        expr.arguments.length === 1
      ) {
        const leanMethod = method === "every" ? "all" : method === "some" ? "any" : method;
        return `(${yield* emitExpr(recv, ctx)}.${leanMethod} ${yield* emitLambda(expr.arguments[0]!, ctx)})`;
      }
      if (method === "find" && expr.arguments.length === 1) {
        return `(${yield* emitExpr(recv, ctx)}.find? ${yield* emitLambda(expr.arguments[0]!, ctx)})`;
      }
      if (method === "flatMap" && expr.arguments.length === 1) {
        return `(${yield* emitExpr(recv, ctx)}.flatMap ${yield* emitLambda(expr.arguments[0]!, ctx)})`;
      }
      if (method === "includes" && expr.arguments.length === 1) {
        const recvLean = yield* emitExpr(recv, ctx);
        const argLean = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        if (ctx.checker.typeToString(ctx.checker.getTypeAtLocation(recv)) === "string") {
          return `(if ${argLean} == "" then true else decide ((${recvLean}.splitOn ${argLean}).length > 1))`;
        }
        return `(${recvLean}.contains ${argLean})`;
      }
      if (method === "concat" && expr.arguments.length === 1) {
        const argLean = yield* emitExpr(expr.arguments[0]!, ctx);
        return `(${yield* emitExpr(recv, ctx)} ++ ${argLean})`;
      }
      if (method === "reverse" && expr.arguments.length === 0) {
        return `(${yield* emitExpr(recv, ctx)}.reverse)`;
      }
      if (method === "reduce" && expr.arguments.length === 2) {
        const fnLean = yield* emitLambda(expr.arguments[0]!, ctx);
        const initLean = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(${yield* emitExpr(recv, ctx)}.foldl ${fnLean} ${initLean})`;
      }
    }

    if (ts.isObjectLiteralExpression(expr)) {
      return yield* emitObjectLiteral(expr, ctx, expectedTypeName);
    }
    if (ts.isArrayLiteralExpression(expr)) {
      const hasSpread = expr.elements.some((e) => ts.isSpreadElement(e));
      if (!hasSpread) {
        const elems = yield* Effect.forEach(expr.elements, (e) => emitExpr(e, ctx));
        const ctxType = ctx.checker.getContextualType(expr);
        if (ctxType && ctx.checker.isTupleType(ctxType) && elems.length >= 2) {
          return `(${elems.join(", ")})`;
        }
        return `[${elems.join(", ")}]`;
      }
      const parts = yield* Effect.forEach(expr.elements, (e) =>
        ts.isSpreadElement(e)
          ? emitExpr(e.expression, ctx)
          : emitExpr(e, ctx).pipe(Effect.map((v) => `[${v}]`)),
      );
      return `(${parts.join(" ++ ")})`;
    }
    if (ts.isPrefixUnaryExpression(expr)) {
      const inner = yield* emitExpr(expr.operand, ctx);
      if (expr.operator === ts.SyntaxKind.ExclamationToken) {
        const unwrapped = ts.isParenthesizedExpression(expr.operand)
          ? expr.operand.expression
          : expr.operand;
        const boolInner = isOrderComparisonExpr(unwrapped) ? `(decide ${inner})` : inner;
        return `(!${boolInner})`;
      }
      if (expr.operator === ts.SyntaxKind.MinusToken) return `(-${inner})`;
      if (expr.operator === ts.SyntaxKind.TildeToken) return `(~~~${inner})`;
      return yield* unsupported(ctx.sourceFile, expr, "unary operator");
    }
    if (ts.isBinaryExpression(expr)) {
      // Optionality checks: `x === undefined` -> `x.isNone`, `x !== undefined` -> `x.isSome`
      if (
        (expr.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken ||
          expr.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken) &&
        ts.isIdentifier(expr.right) &&
        expr.right.text === "undefined"
      ) {
        const target = yield* emitExpr(expr.left, ctx);
        return expr.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken
          ? `(${target}.isNone)`
          : `(${target}.isSome)`;
      }
      // Tag discriminant check: `x._tag === "Tag"` / `x._tag !== "Tag"`
      if (
        (expr.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken ||
          expr.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken) &&
        ts.isPropertyAccessExpression(expr.left) &&
        expr.left.name.text === "_tag" &&
        ts.isStringLiteral(expr.right)
      ) {
        const scrutLean = yield* emitExpr(expr.left.expression, ctx);
        const tag = expr.right.text;
        const isEq = expr.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken;
        return `(match ${scrutLean} with | .${tag} .. => ${isEq ? "true" : "false"} | _ => ${isEq ? "false" : "true"})`;
      }
      const left = yield* emitExpr(expr.left, ctx);
      const right = yield* emitExpr(expr.right, ctx);
      if (expr.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) {
        return `(${left}.getD ${wrapArg(right)})`;
      }
      if (expr.operatorToken.kind === ts.SyntaxKind.SlashToken) {
        const numType = resolveTypeLoweringOptions(ctx.plugins)?.numberType;
        if (
          numType !== undefined &&
          (ctx.checker.typeToString(ctx.checker.getTypeAtLocation(expr.left)) === "number" ||
            ctx.checker.typeToString(ctx.checker.getTypeAtLocation(expr.right)) === "number")
        ) {
          return `(${left} / ${right})`;
        }
        return `(Int.tdiv ${wrapArg(left)} ${wrapArg(right)})`;
      }
      if (expr.operatorToken.kind === ts.SyntaxKind.PercentToken) {
        return `(Int.tmod ${wrapArg(left)} ${wrapArg(right)})`;
      }
      if (
        expr.operatorToken.kind === ts.SyntaxKind.PlusToken &&
        (ctx.checker.typeToString(ctx.checker.getTypeAtLocation(expr.left)) === "string" ||
          ctx.checker.typeToString(ctx.checker.getTypeAtLocation(expr.right)) === "string")
      ) {
        return `(${left} ++ ${right})`;
      }
      const op = yield* mapBinaryOp(expr.operatorToken, ctx.sourceFile);
      if (op === "&&" || op === "||") {
        const leftBool = isOrderComparisonExpr(expr.left) ? `(decide ${left})` : left;
        const rightBool = isOrderComparisonExpr(expr.right) ? `(decide ${right})` : right;
        return `(${leftBool} ${op} ${rightBool})`;
      }
      return `(${left} ${op} ${right})`;
    }
    if (ts.isConditionalExpression(expr)) {
      // General type-guard narrowing: `is<Variant>(x) ? thenExpr : elseExpr` on any 2-variant ADT (Option, Result, etc.)
      if (
        ts.isCallExpression(expr.condition) &&
        ts.isIdentifier(expr.condition.expression) &&
        expr.condition.expression.text.startsWith("is") &&
        expr.condition.arguments.length === 1 &&
        ts.isIdentifier(expr.condition.arguments[0]!)
      ) {
        const guardTag = expr.condition.expression.text.slice(2);
        const scrutinee = expr.condition.arguments[0]!.text;
        const unionInfo = [...ctx.unions.values()].find(
          (u) => u.variants.size === 2 && u.variants.has(guardTag),
        );

        if (unionInfo) {
          const matchedVariant = unionInfo.variants.get(guardTag)!;
          const otherVariant = [...unionInfo.variants.values()].find((v) => v.tag !== guardTag)!;

          const buildBranch = (
            variant: { readonly tag: string; readonly fields: ReadonlyArray<{ readonly name: string }> },
            branchExpr: ts.Expression,
          ): EmitEffect<string> =>
            Effect.gen(function* () {
              const rewrites = new Map(ctx.fieldRewrites);
              const binders = variant.fields.map((f) => {
                const binder = leanIdent(`${scrutinee}_${f.name}`);
                rewrites.set(`${scrutinee}.${f.name}`, binder);
                return binder;
              });
              const pat =
                binders.length > 0 ? `.${variant.tag} ${binders.join(" ")}` : `.${variant.tag}`;

              // Unwrap TS's zero-cost identity cast `self as unknown as Result<A2, E>` into a well-typed constructor
              const unwrapped = unwrapAsCast(branchExpr);
              if (ts.isIdentifier(unwrapped) && unwrapped.text === scrutinee) {
                const ctor =
                  binders.length > 0
                    ? `${unionInfo.typeName}.${variant.tag} ${binders.join(" ")}`
                    : `${unionInfo.typeName}.${variant.tag}`;
                return `| ${pat} => ${ctor}`;
              }

              const emitted = yield* emitExpr(branchExpr, { ...ctx, fieldRewrites: rewrites }, expectedTypeName);
              return `| ${pat} => ${emitted}`;
            });

          const arm1 = yield* buildBranch(matchedVariant, expr.whenTrue);
          const arm2 = yield* buildBranch(otherVariant, expr.whenFalse);
          return `(match ${leanIdent(scrutinee)} with\n${arm1}\n${arm2})`;
        }
      }

      const cond = yield* emitExpr(expr.condition, ctx);
      const whenTrue = yield* emitExpr(expr.whenTrue, ctx, expectedTypeName);
      const whenFalse = yield* emitExpr(expr.whenFalse, ctx, expectedTypeName);
      return `(if ${cond} then ${whenTrue} else ${whenFalse})`;
    }
    if (ts.isCallExpression(expr)) {
      if (ctx.plugins && ctx.plugins.length > 0) {
        const helpers = {
          emitExpr: (e: ts.Expression, c: EmitContext) => emitExpr(e, c),
          wrapArg,
        };
        for (const plugin of ctx.plugins) {
          if (plugin.lowerCall) {
            const lowered = yield* plugin.lowerCall(expr, ctx, helpers);
            if (lowered !== undefined) return lowered;
          }
        }
      }
      if (
        ts.isIdentifier(expr.expression) &&
        expr.expression.text === "fromIterable" &&
        expr.arguments.length === 1
      ) {
        return yield* emitExpr(expr.arguments[0]!, ctx);
      }
      if (
        ts.isIdentifier(expr.expression) &&
        (expr.expression.text === "isReadonlyArrayEmpty" ||
          expr.expression.text === "isArrayEmpty") &&
        expr.arguments.length === 1
      ) {
        return `(${yield* emitExpr(expr.arguments[0]!, ctx)}.isEmpty)`;
      }
      const callee = yield* emitExpr(expr.expression, ctx);
      const args = yield* Effect.forEach(expr.arguments, (a) =>
        emitExpr(a, ctx).pipe(Effect.map(wrapArg)),
      );
      if (args.length === 0) {
        // Calling a zero-arg thunk like `onNone()` or `that()` passes `()` unless it's `none()`
        return callee === "none" ? "none" : `(${callee} ())`;
      }
      return `(${callee} ${args.join(" ")})`;
    }

    return yield* unsupported(ctx.sourceFile, expr, "expression");
  });
}

const emitMatchPipe = Effect.fnUntraced(function* (
  scrutineeExpr: ts.Expression,
  steps: ts.NodeArray<ts.Expression>,
  ctx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const scrutineeLean = yield* emitExpr(scrutineeExpr, ctx);
  const unionInfo = findUnionForType(ctx.checker.getTypeAtLocation(scrutineeExpr), ctx);
  const arms: Array<string> = [];

  for (const step of steps) {
    if (
      ts.isPropertyAccessExpression(step) &&
      ts.isIdentifier(step.expression) &&
      step.expression.text === "Match" &&
      step.name.text === "exhaustive"
    ) {
      continue;
    }

    if (isNamespaceCall(step, "Match", "tag") && step.arguments.length === 2) {
      const tagArg = step.arguments[0]!;
      const handlerArg = step.arguments[1]!;
      if (!ts.isStringLiteral(tagArg)) {
        return yield* unsupported(ctx.sourceFile, tagArg, "Match.tag tag (must be string literal)");
      }
      if (!ts.isArrowFunction(handlerArg) && !ts.isFunctionExpression(handlerArg)) {
        return yield* unsupported(ctx.sourceFile, handlerArg, "Match.tag handler (must be function)");
      }

      const tag = tagArg.text;
      const resolvedUnion = unionInfo ?? findUnionByTag(tag, ctx);
      const variant = resolvedUnion?.variants.get(tag);
      const paramName = handlerArg.parameters[0]?.name.getText(ctx.sourceFile);
      const nextRewrites = new Map(ctx.fieldRewrites);

      const pattern =
        variant && variant.fields.length > 0
          ? `.${tag} ${variant.fields
              .map((f) => {
                const binder = leanIdent(paramName ? `${paramName}_${f.name}` : `__m_${f.name}`);
                if (paramName) nextRewrites.set(`${paramName}.${f.name}`, binder);
                return binder;
              })
              .join(" ")}`
          : `.${tag}`;

      const branchCtx: EmitContext = { ...ctx, fieldRewrites: nextRewrites, inGenerator: false };
      const body = ts.isBlock(handlerArg.body)
        ? yield* emitBlock(handlerArg.body.statements, branchCtx)
        : yield* emitEffectfulExpr(handlerArg.body, branchCtx);
      arms.push(`| ${pattern} =>\n${indent(body, 2)}`);
      continue;
    }

    if (isNamespaceCall(step, "Match", "orElse") && step.arguments.length === 1) {
      const handlerArg = step.arguments[0]!;
      const { paramName, body } = yield* emitSingleArgFnBody(handlerArg, ctx);
      arms.push(`| ${paramName} =>\n${indent(body, 2)}`);
      continue;
    }

    return yield* unsupported(ctx.sourceFile, step, "Match.pipe step");
  }

  return `(match ${scrutineeLean} with\n${arms.join("\n")})`;
});

const emitPipeChain = Effect.fnUntraced(function* (
  initial: ts.Expression,
  steps: ts.NodeArray<ts.Expression>,
  ctx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const start = yield* emitEffectfulExpr(initial, ctx);

  return yield* Effect.reduce(steps, () => start, (acc, step) =>
    Effect.gen(function* () {
      if (isNamespaceCall(step, "Effect", "map") && step.arguments.length === 1) {
        const { paramName, body } = yield* emitSingleArgFnBody(step.arguments[0]!, ctx, ctx.valueTypeName);
        return `(match ${acc} with\n| Except.error __err => Except.error __err\n| Except.ok ${paramName} => Except.ok (${body}))`;
      }
      if (isNamespaceCall(step, "Effect", "mapError") && step.arguments.length === 1) {
        const { paramName, body } = yield* emitSingleArgFnBody(step.arguments[0]!, ctx, ctx.errorTypeName);
        return `(match ${acc} with\n| Except.ok __ok => Except.ok __ok\n| Except.error ${paramName} => Except.error (${body}))`;
      }
      if (isNamespaceCall(step, "Effect", "flatMap") && step.arguments.length === 1) {
        const { paramName, body } = yield* emitSingleArgFnBody(step.arguments[0]!, ctx, undefined, true);
        return `(match ${acc} with\n| Except.error __err => Except.error __err\n| Except.ok ${paramName} => ${body})`;
      }
      if (isNamespaceCall(step, "Effect", "catchTag") && step.arguments.length === 2) {
        const tagArg = step.arguments[0]!;
        if (!ts.isStringLiteral(tagArg)) {
          return yield* unsupported(ctx.sourceFile, tagArg, "Effect.catchTag tag (must be string literal)");
        }
        return yield* emitCatchTag(acc, tagArg.text, step.arguments[1]!, ctx);
      }
      if (isNamespaceCall(step, "Effect", "ensuring") && step.arguments.length === 1) {
        const finLean = yield* emitEffectfulExpr(step.arguments[0]!, ctx);
        return `(EffectRuntime.ensuring ${wrapArg(acc)} ${wrapArg(finLean)})`;
      }
      if (isNamespaceCall(step, "Effect", "onError") && step.arguments.length === 1) {
        const { paramName, body } = yield* emitSingleArgFnBody(step.arguments[0]!, ctx, undefined, true);
        return `(EffectRuntime.onError ${wrapArg(acc)} (fun ${paramName} => ${body}))`;
      }
      if (isNamespaceCall(step, "Option", "getOrElse") && step.arguments.length === 1) {
        return `(${acc}.getD ${wrapArg(yield* emitThunkOrExpr(step.arguments[0]!, ctx))})`;
      }
      if (isNamespaceCall(step, "Option", "map") && step.arguments.length === 1) {
        return `(${acc}.map ${yield* emitLambda(step.arguments[0]!, ctx)})`;
      }
      if (isNamespaceCall(step, "Option", "match") && step.arguments.length === 1) {
        return yield* emitOptionMatch(acc, step.arguments[0]!, ctx);
      }
      return yield* unsupported(ctx.sourceFile, step, ".pipe(...) step");
    }),
  );
});

const emitCatchTag = Effect.fnUntraced(function* (
  acc: string,
  tag: string,
  handlerArg: ts.Expression,
  ctx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  if (!ts.isArrowFunction(handlerArg) && !ts.isFunctionExpression(handlerArg)) {
    return yield* unsupported(ctx.sourceFile, handlerArg, "Effect.catchTag handler (must be function)");
  }

  const unionInfo = findUnionByTag(tag, ctx);
  const variant = unionInfo?.variants.get(tag);
  const errParam = handlerArg.parameters[0]?.name.getText(ctx.sourceFile);
  const nextRewrites = new Map(ctx.fieldRewrites);

  const pattern =
    variant && variant.fields.length > 0
      ? `.${tag} ${variant.fields
          .map((f) => {
            const binder = leanIdent(errParam ? `${errParam}_${f.name}` : `__err_${f.name}`);
            if (errParam) nextRewrites.set(`${errParam}.${f.name}`, binder);
            return binder;
          })
          .join(" ")}`
      : `.${tag}`;

  const handlerCtx: EmitContext = { ...ctx, fieldRewrites: nextRewrites, inGenerator: false };
  const handlerBody = ts.isBlock(handlerArg.body)
    ? yield* emitBlock(handlerArg.body.statements, handlerCtx)
    : yield* emitEffectfulExpr(handlerArg.body, handlerCtx);

  const needsCatchAll = !unionInfo || unionInfo.variants.size > 1;
  const lines = [
    `(match ${acc} with`,
    `| Except.ok __ok => Except.ok __ok`,
    `| Except.error (${pattern}) =>`,
    indent(handlerBody, 2),
    ...(needsCatchAll ? [`| Except.error __other => Except.error __other`] : []),
  ];
  return `${lines.join("\n")})`;
});

const emitOptionMatch = Effect.fnUntraced(function* (
  optLean: string,
  handlersExpr: ts.Expression,
  ctx: EmitContext,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  if (!ts.isObjectLiteralExpression(handlersExpr)) {
    return yield* unsupported(ctx.sourceFile, handlersExpr, "Option.match handlers (must be object literal)");
  }

  const propEntries = handlersExpr.properties.filter(ts.isPropertyAssignment);
  const onNoneExpr = propEntries.find((p) => propertyNameText(p.name) === "onNone")?.initializer;
  const onSomeExpr = propEntries.find((p) => propertyNameText(p.name) === "onSome")?.initializer;
  if (!onNoneExpr || !onSomeExpr) {
    return yield* unsupported(ctx.sourceFile, handlersExpr, "Option.match requires onNone and onSome");
  }

  const noneBody = yield* emitThunkOrExpr(onNoneExpr, ctx);
  const { paramName, body: someBody } = yield* emitSingleArgFnBody(onSomeExpr, ctx);
  return `(match ${optLean} with\n| Option.none => ${noneBody}\n| Option.some ${paramName} => ${someBody})`;
});

function emitThunkOrExpr(expr: ts.Expression, ctx: EmitContext): EmitEffect<string> {
  if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) {
    return ts.isBlock(expr.body)
      ? emitBlock(expr.body.statements, { ...ctx, inGenerator: false })
      : emitExpr(expr.body, ctx);
  }
  return emitExpr(expr, ctx);
}

const emitSingleArgFnBody = Effect.fnUntraced(function* (
  fn: ts.Expression,
  ctx: EmitContext,
  expectedTypeName?: string,
  effectful = false,
): Effect.fn.Return<{ paramName: string; body: string }, UnsupportedSyntaxError> {
  if (!ts.isArrowFunction(fn) && !ts.isFunctionExpression(fn)) {
    return yield* unsupported(ctx.sourceFile, fn, "callback function");
  }
  const paramName = fn.parameters[0]
    ? leanIdent(fn.parameters[0].name.getText(ctx.sourceFile))
    : "_";

  if (ts.isBlock(fn.body)) {
    return { paramName, body: yield* emitBlock(fn.body.statements, { ...ctx, inGenerator: false }) };
  }
  const body = effectful
    ? yield* emitEffectfulExpr(fn.body, ctx)
    : yield* emitExpr(fn.body, ctx, expectedTypeName);
  return { paramName, body };
});

function emitLambda(fn: ts.Expression, ctx: EmitContext): EmitEffect<string> {
  return Effect.gen(function* () {
    if (!ts.isArrowFunction(fn) && !ts.isFunctionExpression(fn)) {
      return wrapArg(yield* emitExpr(fn, ctx));
    }
    const params = fn.parameters.map((p) => leanIdent(p.name.getText(ctx.sourceFile)));
    const paramsStr = params.length > 0 ? params.join(" ") : "_";
    const body = ts.isBlock(fn.body)
      ? yield* emitBlock(fn.body.statements, { ...ctx, inGenerator: false })
      : yield* emitExpr(fn.body, ctx);
    return `(fun ${paramsStr} => ${body})`;
  });
}

const emitObjectLiteral = Effect.fnUntraced(function* (
  expr: ts.ObjectLiteralExpression,
  ctx: EmitContext,
  expectedTypeName?: string,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const props = new Map<string, ts.Expression>();
  let tagValue: string | undefined;
  let spreadBase: ts.Expression | undefined;

  for (const prop of expr.properties) {
    if (ts.isSpreadAssignment(prop)) {
      if (spreadBase !== undefined) {
        return yield* unsupported(ctx.sourceFile, prop, "multiple object spreads");
      }
      spreadBase = prop.expression;
    } else if (ts.isPropertyAssignment(prop)) {
      const key = propertyNameText(prop.name);
      if (key === "_tag" && ts.isStringLiteral(prop.initializer)) {
        tagValue = prop.initializer.text;
      } else {
        props.set(key, prop.initializer);
      }
    } else if (ts.isShorthandPropertyAssignment(prop)) {
      props.set(prop.name.text, prop.name);
    } else {
      return yield* unsupported(ctx.sourceFile, prop, "object literal property");
    }
  }

  if (spreadBase !== undefined) {
    const baseLean = yield* emitExpr(spreadBase, ctx);
    const entries = yield* Effect.forEach([...props.entries()], ([k, v]) =>
      emitExpr(v, ctx).pipe(Effect.map((val) => `${leanIdent(k)} := ${val}`)),
    );
    return entries.length > 0 ? `{ ${baseLean} with ${entries.join(", ")} }` : baseLean;
  }

  if (tagValue !== undefined) {
    const unionInfo =
      expectedTypeName && ctx.unions.has(expectedTypeName)
        ? ctx.unions.get(expectedTypeName)
        : [...ctx.unions.values()].find((info) => info.variants.has(tagValue!));

    if (!unionInfo) {
      return yield* unsupported(ctx.sourceFile, expr, `unresolvable discriminated union tag "${tagValue}"`);
    }
    const variant = unionInfo.variants.get(tagValue);
    if (!variant) {
      return yield* unsupported(ctx.sourceFile, expr, `unknown variant "${tagValue}" on ${unionInfo.typeName}`);
    }
    if (variant.fields.length === 0) return `${unionInfo.typeName}.${tagValue}`;

    const args = yield* Effect.forEach(variant.fields, (f) =>
      Effect.gen(function* () {
        const fieldExpr = props.get(f.name);
        if (!fieldExpr) {
          return yield* unsupported(ctx.sourceFile, expr, `missing field "${f.name}" on ${unionInfo.typeName}.${tagValue}`);
        }
        return wrapArg(yield* emitExpr(fieldExpr, ctx));
      }),
    );
    return `${unionInfo.typeName}.${tagValue} ${args.join(" ")}`;
  }

  const entries = yield* Effect.forEach([...props.entries()], ([k, v]) =>
    emitExpr(v, ctx).pipe(Effect.map((val) => `${leanIdent(k)} := ${val}`)),
  );
  return expectedTypeName && ctx.structs.has(expectedTypeName)
    ? `{ ${entries.join(", ")} : ${expectedTypeName} }`
    : `{ ${entries.join(", ")} }`;
});

function bitVecWidthForTypeName(name: string | undefined): number | undefined {
  if (name === "Float64" || name === "BitVec64" || name === "UInt64") return 64;
  if (name === "BitVec32" || name === "UInt32") return 32;
  if (name === "BitVec8" || name === "UInt8") return 8;
  return undefined;
}

function inferBitVecLiteralWidth(
  expr: ts.BigIntLiteral,
  ctx: EmitContext,
  expectedTypeName?: string,
): number | undefined {
  const fromExpected = bitVecWidthForTypeName(expectedTypeName);
  if (fromExpected !== undefined) return fromExpected;
  if (ts.isVariableDeclaration(expr.parent) && expr.parent.type && ts.isTypeReferenceNode(expr.parent.type)) {
    const w = bitVecWidthForTypeName(expr.parent.type.typeName.getText(ctx.sourceFile));
    if (w !== undefined) return w;
  }
  if (ts.isBinaryExpression(expr.parent)) {
    const sibling = expr.parent.left === expr ? expr.parent.right : expr.parent.left;
    const siblingType = ctx.checker.getTypeAtLocation(sibling);
    const w = bitVecWidthForTypeName(siblingType.aliasSymbol?.getName());
    if (w !== undefined) return w;
  }
  return undefined;
}

function unwrapAsCast(expr: ts.Expression): ts.Expression {
  return ts.isAsExpression(expr) ? unwrapAsCast(expr.expression) : expr;
}

function mapBinaryOp(token: ts.BinaryOperatorToken, sourceFile: ts.SourceFile): EmitEffect<string> {
  switch (token.kind) {
    case ts.SyntaxKind.PlusToken:
      return Effect.succeed("+");
    case ts.SyntaxKind.MinusToken:
      return Effect.succeed("-");
    case ts.SyntaxKind.AsteriskToken:
      return Effect.succeed("*");
    case ts.SyntaxKind.EqualsEqualsEqualsToken:
      return Effect.succeed("==");
    case ts.SyntaxKind.ExclamationEqualsEqualsToken:
      return Effect.succeed("!=");
    case ts.SyntaxKind.LessThanToken:
      return Effect.succeed("<");
    case ts.SyntaxKind.LessThanEqualsToken:
      return Effect.succeed("<=");
    case ts.SyntaxKind.GreaterThanToken:
      return Effect.succeed(">");
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return Effect.succeed(">=");
    case ts.SyntaxKind.AmpersandAmpersandToken:
      return Effect.succeed("&&");
    case ts.SyntaxKind.BarBarToken:
      return Effect.succeed("||");
    case ts.SyntaxKind.AmpersandToken:
      return Effect.succeed("&&&");
    case ts.SyntaxKind.BarToken:
      return Effect.succeed("|||");
    case ts.SyntaxKind.CaretToken:
      return Effect.succeed("^^^");
    case ts.SyntaxKind.LessThanLessThanToken:
      return Effect.succeed("<<<");
    case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken:
      return Effect.succeed(">>>");
    default:
      return Effect.fail(unsupported(sourceFile, token, `binary operator ${ts.SyntaxKind[token.kind]}`));
  }
}
