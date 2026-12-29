/**
 * Recursive ADT (expression AST) + structural recursion + tuple return in pure vanilla TypeScript.
 */
export type Expr =
  | { readonly _tag: "Lit"; readonly value: bigint }
  | { readonly _tag: "Neg"; readonly inner: Expr }
  | { readonly _tag: "Add"; readonly left: Expr; readonly right: Expr };

export function evalExpr(expr: Expr): bigint {
  switch (expr._tag) {
    case "Lit":
      return expr.value;
    case "Neg":
      return -evalExpr(expr.inner);
    case "Add":
      return evalExpr(expr.left) + evalExpr(expr.right);
  }
}

export function exprSize(expr: Expr): bigint {
  switch (expr._tag) {
    case "Lit":
      return 1n;
    case "Neg":
      return 1n + exprSize(expr.inner);
    case "Add":
      return 1n + exprSize(expr.left) + exprSize(expr.right);
  }
}

/** Algebraic AST simplifier: eliminates double negation and zero-additions. */
export function simplifyExpr(expr: Expr): Expr {
  switch (expr._tag) {
    case "Lit":
      return expr;
    case "Neg": {
      const s = simplifyExpr(expr.inner);
      switch (s._tag) {
        case "Neg":
          return s.inner;
        case "Lit":
          return { _tag: "Lit", value: -s.value };
        case "Add":
          return { _tag: "Neg", inner: s };
      }
    }
    case "Add": {
      const l = simplifyExpr(expr.left);
      const r = simplifyExpr(expr.right);
      switch (l._tag) {
        case "Lit":
          if (l.value === 0n) {
            return r;
          }
          return { _tag: "Add", left: l, right: r };
        case "Neg":
          return { _tag: "Add", left: l, right: r };
        case "Add":
          return { _tag: "Add", left: l, right: r };
      }
    }
  }
}

export function evalWithSize(expr: Expr): readonly [bigint, bigint] {
  return [evalExpr(expr), exprSize(expr)];
}
