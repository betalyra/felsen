import FelsenEffect.Generated.Ordering

namespace FelsenEffect.Laws.OrderingLaws

open FelsenEffect.Generated.Ordering

theorem reverse_lt : reverse (-1) = 1 := rfl

theorem reverse_eq : reverse 0 = 0 := rfl

theorem reverse_gt : reverse 1 = -1 := rfl

theorem reverse_involutive (o : Int) (h : o = -1 ∨ o = 0 ∨ o = 1) :
    reverse (reverse o) = o := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem reverse_preserves_zero (o : Int) : reverse o = 0 ↔ (o ≠ -1 ∧ o ≠ 1) := by
  unfold reverse
  constructor
  · intro h
    by_cases h1 : o = -1
    · subst h1; simp at h
    · by_cases h2 : o = 1
      · subst h2; simp at h
      · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have b1 : (o == (-1 : Int)) = false := beq_false_of_ne h1
    have b2 : (o == (1 : Int)) = false := beq_false_of_ne h2
    simp [b1, b2]

end FelsenEffect.Laws.OrderingLaws
