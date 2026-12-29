import FelsenEffect.Generated.Combiner

namespace FelsenEffect.Laws.CombinerLaws

open FelsenEffect.Generated.Combiner (Combiner first last)

abbrev cFlip := @FelsenEffect.Generated.Combiner.flip

/-- Semigroup associativity property for a `Combiner A`. -/
def IsAssociative {A : Type} (c : Combiner A) : Prop :=
  ∀ x y z, c.combine (c.combine x y) z = c.combine x (c.combine y z)

/-- `Combiner.flip` is an involution on `combine`. -/
theorem flip_involution {A : Type} (c : Combiner A) (x y : A) :
    (cFlip (cFlip c)).combine x y = c.combine x y := rfl

/-- `Combiner.flip` preserves Semigroup associativity. -/
theorem flip_preserves_assoc {A : Type} (c : Combiner A) (h : IsAssociative c) :
    IsAssociative (cFlip c) := by
  intro x y z
  simp [cFlip, FelsenEffect.Generated.Combiner.flip, FelsenEffect.Generated.Combiner.make]
  exact (h z y x).symm

/-- `Combiner.first` is associative (left-zero semigroup). -/
theorem first_associative {A : Type} : IsAssociative (first (A := A)) := by
  intro x y z
  rfl

/-- `Combiner.last` is associative (right-zero semigroup). -/
theorem last_associative {A : Type} : IsAssociative (last (A := A)) := by
  intro x y z
  rfl

/-- Flipping `first` equals `last` pointwise. -/
theorem flip_first_eq_last {A : Type} (x y : A) :
    (cFlip (first (A := A))).combine x y = (last (A := A)).combine x y := rfl

end FelsenEffect.Laws.CombinerLaws
