import EffectOption.Generated.Predicate

namespace EffectOption.PredicateLaws

abbrev P := @EffectOption.Generated.Predicate.Predicate
abbrev pNot := @EffectOption.Generated.Predicate.not
abbrev pAnd := @EffectOption.Generated.Predicate.and
abbrev pOr := @EffectOption.Generated.Predicate.or
abbrev pXor := @EffectOption.Generated.Predicate.xor
abbrev pMapInput := @EffectOption.Generated.Predicate.mapInput

/-- Double negation: `not (not p) a = p a`. -/
theorem not_not {A : Type} (p : P A) (a : A) :
    pNot (pNot p) a = p a := by
  simp [pNot, EffectOption.Generated.Predicate.not]

/-- De Morgan's Law 1: `¬(p ∧ q) = (¬p) ∨ (¬q)`. -/
theorem demorgan_and {A : Type} (p q : P A) (a : A) :
    pNot (pAnd p q) a = pOr (pNot p) (pNot q) a := by
  simp [pNot, pAnd, pOr, EffectOption.Generated.Predicate.not,
        EffectOption.Generated.Predicate.and, EffectOption.Generated.Predicate.or]

/-- De Morgan's Law 2: `¬(p ∨ q) = (¬p) ∧ (¬q)`. -/
theorem demorgan_or {A : Type} (p q : P A) (a : A) :
    pNot (pOr p q) a = pAnd (pNot p) (pNot q) a := by
  simp [pNot, pAnd, pOr, EffectOption.Generated.Predicate.not,
        EffectOption.Generated.Predicate.and, EffectOption.Generated.Predicate.or]

/-- Commutativity of `and` and `or`. -/
theorem and_comm {A : Type} (p q : P A) (a : A) :
    pAnd p q a = pAnd q p a := by
  simp [pAnd, EffectOption.Generated.Predicate.and, Bool.and_comm]

theorem or_comm {A : Type} (p q : P A) (a : A) :
    pOr p q a = pOr q p a := by
  simp [pOr, EffectOption.Generated.Predicate.or, Bool.or_comm]

/-- Associativity of `and` and `or`. -/
theorem and_assoc {A : Type} (p q r : P A) (a : A) :
    pAnd (pAnd p q) r a = pAnd p (pAnd q r) a := by
  simp [pAnd, EffectOption.Generated.Predicate.and, Bool.and_assoc]

theorem or_assoc {A : Type} (p q r : P A) (a : A) :
    pOr (pOr p q) r a = pOr p (pOr q r) a := by
  simp [pOr, EffectOption.Generated.Predicate.or, Bool.or_assoc]

/-- `xor p p = false`. -/
theorem xor_self_false {A : Type} (p : P A) (a : A) :
    pXor p p a = false := by
  simp [pXor, EffectOption.Generated.Predicate.xor]

/-- Contravariant functor compatibility with negation. -/
theorem mapInput_not {A B : Type} (p : P A) (f : B → A) (b : B) :
    pMapInput (pNot p) f b = pNot (pMapInput p f) b := rfl

end EffectOption.PredicateLaws
