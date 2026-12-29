import FelsenEffect.Generated.Duration

namespace FelsenEffect.Laws.DurationLaws

open FelsenEffect.Generated.Duration

/-- Exhaustive Trichotomy Law: every `Duration` is strictly negative, zero, or strictly positive. -/
theorem duration_trichotomy (d : Duration) :
    isNegative d = true ∨ isZero d = true ∨ isPositive d = true := by
  rcases d with ⟨v⟩
  cases v with
  | Millis m =>
    unfold isNegative isZero isPositive
    dsimp only
    by_cases hlt : m < 0
    · left; simp [hlt]
    · by_cases heq : m = 0
      · right; left; simp [heq]
      · right; right
        have hgt : m > 0 := by omega
        simp [hgt]
  | Nanos n =>
    unfold isNegative isZero isPositive
    dsimp only
    by_cases hlt : n < 0
    · left; simp [hlt]
    · by_cases heq : n = 0
      · right; left; simp [heq]
      · right; right
        have hgt : n > 0 := by omega
        simp [hgt]
  | Infinity =>
    right; right; rfl
  | NegativeInfinity =>
    left; rfl

/-- Mutual Exclusion 1: a `Duration` is never both negative and positive. -/
theorem duration_not_neg_and_pos (d : Duration) :
    ¬(isNegative d = true ∧ isPositive d = true) := by
  rcases d with ⟨v⟩
  cases v with
  | Millis m => unfold isNegative isPositive; simp; omega
  | Nanos n => unfold isNegative isPositive; simp; omega
  | Infinity => decide
  | NegativeInfinity => decide

/-- Mutual Exclusion 2: a `Duration` is never both zero and positive. -/
theorem duration_not_zero_and_pos (d : Duration) :
    ¬(isZero d = true ∧ isPositive d = true) := by
  rcases d with ⟨v⟩
  cases v with
  | Millis m => unfold isZero isPositive; simp; omega
  | Nanos n => unfold isZero isPositive; simp; omega
  | Infinity => decide
  | NegativeInfinity => decide

/-- Mutual Exclusion 3: a `Duration` is never both zero and negative. -/
theorem duration_not_zero_and_neg (d : Duration) :
    ¬(isZero d = true ∧ isNegative d = true) := by
  rcases d with ⟨v⟩
  cases v with
  | Millis m => unfold isZero isNegative; simp; omega
  | Nanos n => unfold isZero isNegative; simp; omega
  | Infinity => decide
  | NegativeInfinity => decide

theorem infinity_is_positive : isPositive ⟨DurationValue.Infinity⟩ = true := rfl

theorem negativeInfinity_is_negative : isNegative ⟨DurationValue.NegativeInfinity⟩ = true := rfl

end FelsenEffect.Laws.DurationLaws
