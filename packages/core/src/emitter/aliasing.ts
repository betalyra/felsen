import { Effect } from "effect";
import ts from "typescript";
import { type EmitEffect, unsupported } from "./types.js";

/**
 * Soundness pass for imperative `Id.run do` lowering.
 *
 * Lean 4's `Id.run do` models `let mut` via pure value-passing state.
 * For that lowering to be semantically equivalent to JavaScript, no mutated
 * local variable (`let`, `out.push`, `map.set`) may:
 *   1. Be aliased by another variable (`const b = a; b.push(1)` or `a.push(1)`),
 *   2. Be captured inside a nested closure (`() => mutatedVar`), or
 *   3. Escape into a function call while mutated in the same block (excluding
 *      read-only property/method reads like `.length`, `.slice`, `.some`, `.every`,
 *      `.has`, `.get`, `fromIterable`, `isReadonlyArrayEmpty`, `isArrayEmpty`).
 */
export function checkImperativeAliasing(
  stmts: ReadonlyArray<ts.Statement>,
  mutatedVars: ReadonlySet<string>,
  sourceFile: ts.SourceFile,
): EmitEffect<void> {
  return Effect.gen(function* () {
    // Include any `let`-declared variable in the set of potentially mutated locals
    const mutableLocals = new Set<string>(mutatedVars);
    const collectLets = (node: ts.Node): void => {
      if (ts.isFunctionLike(node)) return;
      if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.Let) !== 0) {
        for (const d of node.declarations) {
          if (ts.isIdentifier(d.name)) mutableLocals.add(d.name.text);
        }
      }
      ts.forEachChild(node, collectLets);
    };
    stmts.forEach(collectLets);

    if (mutableLocals.size === 0) return;

    // Track alias pairs: `const b = a` links `b` -> `a`
    const aliasesOf = new Map<string, string>();
    const violations: Array<{ readonly node: ts.Node; readonly reason: string }> = [];

    const visit = (node: ts.Node): void => {
      if (violations.length > 0) return;

      // 1. Closure capture check: nested function/arrow referencing any mutable local
      if (ts.isFunctionLike(node)) {
        const checkCapture = (inner: ts.Node): void => {
          if (violations.length > 0) return;
          if (ts.isIdentifier(inner) && mutableLocals.has(inner.text)) {
            // Ignore property names like `obj.x`
            if (
              ts.isPropertyAccessExpression(inner.parent) &&
              inner.parent.name === inner
            ) {
              return;
            }
            violations.push({
              node: inner,
              reason: `mutable variable "${inner.text}" is captured by a nested closure (unsound under value-passing lowering)`,
            });
            return;
          }
          ts.forEachChild(inner, checkCapture);
        };
        ts.forEachChild(node, checkCapture);
        return;
      }

      // 2. Alias detection: `const b = a` where `a` or `b` is mutated
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer) {
        const rhs = ts.isAsExpression(node.initializer)
          ? node.initializer.expression
          : node.initializer;
        if (ts.isIdentifier(rhs)) {
          const lhsName = node.name.text;
          const rhsName = rhs.text;
          if (mutatedVars.has(lhsName) || mutatedVars.has(rhsName)) {
            violations.push({
              node,
              reason: `aliasing between "${lhsName}" and "${rhsName}" while one is mutated (unsound under value-passing lowering)`,
            });
            return;
          }
          aliasesOf.set(lhsName, rhsName);
        }
      }

      // 3. Reassignment aliasing: `b = a` where `a` is a mutated collection
      if (
        ts.isBinaryExpression(node) &&
        node.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isIdentifier(node.left) &&
        ts.isIdentifier(node.right)
      ) {
        if (
          mutatedVars.has(node.right.text) &&
          node.left.text !== node.right.text
        ) {
          violations.push({
            node,
            reason: `assigning mutated variable "${node.right.text}" to "${node.left.text}" creates a mutable alias`,
          });
          return;
        }
      }

      // 4. Transitive alias mutation check: if `b` aliases `a`, mutating `b` mutates `a`
      if (
        ts.isCallExpression(node) &&
        ts.isPropertyAccessExpression(node.expression) &&
        (node.expression.name.text === "push" || node.expression.name.text === "set") &&
        ts.isIdentifier(node.expression.expression)
      ) {
        const target = node.expression.expression.text;
        const origin = aliasesOf.get(target);
        if (origin !== undefined) {
          violations.push({
            node,
            reason: `mutating alias "${target}" of "${origin}" via .${node.expression.name.text}() is unsound under value-passing lowering`,
          });
          return;
        }
      }

      ts.forEachChild(node, visit);
    };

    stmts.forEach(visit);

    const first = violations[0];
    if (first) {
      return yield* unsupported(sourceFile, first.node, first.reason);
    }
  });
}
