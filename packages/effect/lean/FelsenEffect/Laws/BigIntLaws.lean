import FelsenEffect.Generated.BigInt

namespace FelsenEffect.Laws.BigIntLaws

open FelsenEffect.Generated.BigInt

theorem sum_comm (a b : Int) : sum a b = sum b a := by
  simp [sum]; omega

theorem sum_assoc (a b c : Int) : sum (sum a b) c = sum a (sum b c) := by
  simp [sum]; omega

theorem multiply_comm (a b : Int) : multiply a b = multiply b a := by
  simp [multiply, Int.mul_comm]

theorem subtract_self (a : Int) : subtract a a = 0 := by
  simp [subtract]

theorem abs_nonneg (n : Int) : abs n ≥ 0 := by
  unfold abs
  split <;> omega

theorem abs_neg (n : Int) : abs (-n) = abs n := by
  unfold abs
  split <;> split <;> omega

theorem abs_idempotent (n : Int) : abs (abs n) = abs n := by
  unfold abs
  split
  · split <;> omega
  · rfl

end FelsenEffect.Laws.BigIntLaws
