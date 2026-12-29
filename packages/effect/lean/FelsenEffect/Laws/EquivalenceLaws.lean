import FelsenEffect.Generated.Equivalence

namespace FelsenEffect.Laws.EquivalenceLaws

open FelsenEffect
open FelsenEffect.Generated.Equivalence

/-- Formal equivalence relation axioms on `Equivalence A`. -/
structure IsEquivalence {A : Type} (eq : Equivalence A) : Prop where
  refl  : ∀ x, eq x x = true
  symm  : ∀ x y, eq x y = true → eq y x = true
  trans : ∀ x y z, eq x y = true → eq y z = true → eq x z = true

/-- Theorem 1: `Equivalence.combine` preserves all three equivalence relation axioms. -/
theorem combine_isEquivalence {A : Type} (e1 e2 : Equivalence A)
    (h1 : IsEquivalence e1) (h2 : IsEquivalence e2) :
    IsEquivalence (combine e1 e2) where
  refl x := by simp [combine, make, h1.refl, h2.refl]
  symm x y h := by
    simp [combine, make] at h ⊢
    exact ⟨h1.symm x y h.1, h2.symm x y h.2⟩
  trans x y z hxy hyz := by
    simp [combine, make] at hxy hyz ⊢
    exact ⟨h1.trans x y z hxy.1 hyz.1, h2.trans x y z hxy.2 hyz.2⟩

/-- Theorem 2: `Equivalence.mapInput` preserves all three equivalence relation axioms
    for ANY pure projection function `f : B → A`. -/
theorem mapInput_isEquivalence {A B : Type} (e : Equivalence A) (f : B → A)
    (he : IsEquivalence e) :
    IsEquivalence (mapInput e f) where
  refl x := by simp [mapInput, make, he.refl]
  symm x y h := by
    simp [mapInput, make] at h ⊢
    exact he.symm (f x) (f y) h
  trans x y z hxy hyz := by
    simp [mapInput, make] at hxy hyz ⊢
    exact he.trans (f x) (f y) (f z) hxy hyz

end FelsenEffect.Laws.EquivalenceLaws
