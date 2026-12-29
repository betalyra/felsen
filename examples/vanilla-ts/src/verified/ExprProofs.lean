import TsLean.Prelude

/- BEGIN GENERATED: expr.ts -/
namespace Generated.Expr

open TsLean

inductive Expr where
  | Lit (value : Int)
  | Neg (inner : Expr)
  | Add (left : Expr) (right : Expr)
  deriving Repr, DecidableEq

def evalExpr (expr : Expr) : Int :=
  match expr with
  | .Lit expr_value =>
    expr_value
  | .Neg expr_inner =>
    (-(evalExpr expr_inner))
  | .Add expr_left expr_right =>
    ((evalExpr expr_left) + (evalExpr expr_right))

def exprSize (expr : Expr) : Int :=
  match expr with
  | .Lit _ =>
    (1 : Int)
  | .Neg expr_inner =>
    ((1 : Int) + (exprSize expr_inner))
  | .Add expr_left expr_right =>
    (((1 : Int) + (exprSize expr_left)) + (exprSize expr_right))

def simplifyExpr (expr : Expr) : Expr :=
  match expr with
  | .Lit _ =>
    expr
  | .Neg expr_inner =>
    let s := (simplifyExpr expr_inner)
    match s with
    | .Neg s_inner =>
      s_inner
    | .Lit s_value =>
      Expr.Lit (-s_value)
    | .Add _ _ =>
      Expr.Neg s
  | .Add expr_left expr_right =>
    let l := (simplifyExpr expr_left)
    let r := (simplifyExpr expr_right)
    match l with
    | .Lit l_value =>
      if (l_value == (0 : Int)) then
        r
      else
        Expr.Add l r
    | .Neg _ =>
      Expr.Add l r
    | .Add _ _ =>
      Expr.Add l r

def evalWithSize (expr : Expr) : (Int × Int) :=
  ((evalExpr expr), (exprSize expr))

end Generated.Expr
/- END GENERATED: expr.ts -/

namespace ExprProofs

open Generated.Expr

theorem exprSize_pos (e : Expr) : exprSize e ≥ 1 := by
  induction e with
  | Lit v => unfold exprSize; omega
  | Neg inner ih => unfold exprSize; omega
  | Add l r ihl ihr => unfold exprSize; omega

/-- Compiler Optimization Soundness: `simplifyExpr` preserves the exact evaluation semantics
    of EVERY arbitrarily nested `Expr` AST. -/
theorem simplifyExpr_sound (e : Expr) : evalExpr (simplifyExpr e) = evalExpr e := by
  induction e with
  | Lit v => rfl
  | Neg inner ih =>
    unfold simplifyExpr
    dsimp only
    cases h : simplifyExpr inner with
    | Lit v =>
      rw [h] at ih
      simp only [evalExpr] at ih ⊢
      omega
    | Neg sub =>
      rw [h] at ih
      simp only [evalExpr] at ih ⊢
      omega
    | Add l r =>
      rw [h] at ih
      simp only [evalExpr] at ih ⊢
      omega
  | Add l r ihl ihr =>
    unfold simplifyExpr
    dsimp only
    cases hl : simplifyExpr l with
    | Lit lv =>
      by_cases hz : lv = 0
      · subst hz
        rw [hl] at ihl
        simp only [beq_self_eq_true, ↓reduceIte, evalExpr] at ihl ⊢
        omega
      · rw [hl] at ihl
        have hne : (lv == (0 : Int)) = false := beq_false_of_ne hz
        simp only [hne, Bool.false_eq_true, ↓reduceIte, evalExpr] at ihl ⊢
        omega
    | Neg _ =>
      rw [hl] at ihl
      simp only [evalExpr] at ihl ⊢
      omega
    | Add _ _ =>
      rw [hl] at ihl
      simp only [evalExpr] at ihl ⊢
      omega

theorem evalWithSize_fst (e : Expr) : (evalWithSize e).1 = evalExpr e := rfl

theorem evalWithSize_snd_pos (e : Expr) : (evalWithSize e).2 ≥ 1 := exprSize_pos e

end ExprProofs
