import FelsenEffect.Generated.ByteSize

namespace FelsenEffect.Laws.ByteSizeLaws

open FelsenEffect.Generated.ByteSize

/-- `toBigInt (make n) = n` for every byte count. -/
theorem toBigInt_make (n : Int) : toBigInt (make n) = n := rfl

/-- `make (toBigInt b) = b` (exact roundtrip with `Brand.Branded`). -/
theorem make_toBigInt (b : ByteSize) : make (toBigInt b) = b := rfl

/-- `isZero b = true` if and only if `b = 0`. -/
theorem isZero_iff (b : ByteSize) : isZero b = true ↔ b = 0 := by
  simp [isZero]

/-- `make 0` is zero. -/
theorem isZero_make_zero : isZero (make 0) = true := by
  simp [isZero, make]

/-- Any strictly positive `ByteSize` is not zero. -/
theorem isZero_pos_false (n : Int) (h : n > 0) : isZero (make n) = false := by
  have hne : n ≠ 0 := by omega
  simp [isZero, make, hne]

/-- Subtracting a larger `ByteSize` returns `none` (no underflow). -/
theorem subtract_underflow_none (a b : ByteSize) (h : a < b) :
    subtract a b = Option.none := by
  simp [subtract, h]

/-- Subtracting a `ByteSize` from itself yields `some 0`. -/
theorem subtract_self_zero (a : ByteSize) :
    subtract a a = Option.some (make 0) := by
  simp [subtract, Generated.ByteSize.make]; rfl

/-- Subtracting 0 preserves a non-negative `ByteSize`. -/
theorem subtract_zero_right (a : ByteSize) (h : a ≥ 0) :
    subtract a 0 = Option.some (make a) := by
  have hlt : ¬(a < 0) := Int.not_lt.mpr h
  simp [subtract, hlt, Generated.ByteSize.make]; rfl

/-- When `b ≤ a`, `subtract a b` succeeds with exact difference `a - b ≥ 0`. -/
theorem subtract_ge_some (a b : ByteSize) (h : b ≤ a) :
    subtract a b = Option.some (make (a - b)) := by
  have hlt : ¬(a < b) := Int.not_lt.mpr h
  simp [subtract, hlt, Generated.ByteSize.make]; rfl

end FelsenEffect.Laws.ByteSizeLaws
