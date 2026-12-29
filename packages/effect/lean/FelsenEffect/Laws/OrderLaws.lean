import FelsenEffect.Generated.Order

namespace FelsenEffect.Laws.OrderLaws

open FelsenEffect
open FelsenEffect.Generated.Order (Order combine mapInput)

abbrev orderFlip := @FelsenEffect.Generated.Order.flip

/-- Formal total preorder / order axioms on Effect's `Order A` (`-1`, `0`, `1`). -/
structure IsOrder {A : Type} (o : Order A) : Prop where
  refl : ∀ x, o x x = 0
  antisymm : ∀ x y, o x y = -o y x

/-- Theorem 1: `Order.flip` is an involution (`orderFlip (orderFlip o) x y = o x y`). -/
theorem flip_involution {A : Type} (o : Order A) (x y : A) :
    orderFlip (orderFlip o) x y = o x y := rfl

/-- Theorem 2: `Order.flip` preserves `IsOrder`. -/
theorem flip_isOrder {A : Type} (o : Order A) (ho : IsOrder o) :
    IsOrder (orderFlip o) where
  refl x := by simp [orderFlip, FelsenEffect.Generated.Order.flip, make, ho.refl]
  antisymm x y := by
    simp [orderFlip, FelsenEffect.Generated.Order.flip, make]
    exact ho.antisymm y x

/-- Theorem 3: `Order.mapInput` preserves `IsOrder` for ANY projection `f : B → A`. -/
theorem mapInput_isOrder {A B : Type} (o : Order A) (f : B → A) (ho : IsOrder o) :
    IsOrder (mapInput o f) where
  refl x := by simp [mapInput, make, ho.refl]
  antisymm x y := by
    simp [mapInput, make]
    exact ho.antisymm (f x) (f y)

/-- Theorem 4: `Order.combine` (lexicographic tie-breaking) preserves `IsOrder`. -/
theorem combine_isOrder {A : Type} (o1 o2 : Order A) (h1 : IsOrder o1) (h2 : IsOrder o2) :
    IsOrder (combine o1 o2) where
  refl x := by simp [combine, make, h1.refl, h2.refl]
  antisymm x y := by
    simp only [combine, make]
    have ha1 := h1.antisymm x y
    have ha2 := h2.antisymm x y
    by_cases h0 : o1 x y = 0
    · have h0' : o1 y x = 0 := by omega
      simp [h0, h0', ha2]
    · have h0' : o1 y x ≠ 0 := by omega
      simp [h0', ha1]

end FelsenEffect.Laws.OrderLaws
