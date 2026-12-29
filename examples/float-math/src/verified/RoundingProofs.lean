import TsLean.Prelude
import TsLeanFloat.Prelude

/- BEGIN GENERATED: rounding.ts -/
namespace Generated.Rounding

open TsLean

def tenthPlusFifth : FloatLib.Floats.Binary64 :=
  ((0.1 : FloatLib.Floats.Binary64) + (0.2 : FloatLib.Floats.Binary64))

def beyondMaxSafeInteger : FloatLib.Floats.Binary64 :=
  ((9007199254740992 : FloatLib.Floats.Binary64) + (1 : FloatLib.Floats.Binary64))

def applyDiscount (price : FloatLib.Floats.Binary64) (discountRate : FloatLib.Floats.Binary64) : FloatLib.Floats.Binary64 :=
  (price * (((1 : FloatLib.Floats.Binary64) - discountRate)))

def clampUnit (x : FloatLib.Floats.Binary64) : FloatLib.Floats.Binary64 :=
  (if (x < (0 : FloatLib.Floats.Binary64)) then (0 : FloatLib.Floats.Binary64) else (if (x > (1 : FloatLib.Floats.Binary64)) then (1 : FloatLib.Floats.Binary64) else x))

end Generated.Rounding
/- END GENERATED: rounding.ts -/

namespace RoundingProofs

open Generated.Rounding
open FloatLib.Floats

/-- Classic JavaScript IEEE-754 trap: `0.1 + 0.2 ≠ 0.3` in binary64. -/
theorem tenth_plus_fifth_ne_three_tenths :
    tenthPlusFifth ≠ (0.3 : Binary64) := by
  unfold tenthPlusFifth
  float_decide

/-- Exact rounded binary64 result of `0.1 + 0.2`. -/
theorem tenth_plus_fifth_exact_value :
    tenthPlusFifth = (0.30000000000000004 : Binary64) := by
  unfold tenthPlusFifth
  float_decide

/-- Above `Number.MAX_SAFE_INTEGER` (2^53 - 1), adding 1 rounds back to 2^53. -/
theorem beyond_max_safe_integer_loses_one :
    beyondMaxSafeInteger = (9007199254740992 : Binary64) := by
  unfold beyondMaxSafeInteger
  float_decide

/-- Floating-point addition in JS is not associative: `(0.1 + 0.2) + 0.3 ≠ 0.1 + (0.2 + 0.3)`. -/
theorem addition_not_associative :
    ((0.1 : Binary64) + 0.2) + 0.3 ≠ (0.1 : Binary64) + (0.2 + 0.3) := by
  float_decide

/-- 25% discount on 100 is exact in binary64. -/
theorem apply_discount_quarter :
    applyDiscount 100 0.25 = 75 := by
  unfold applyDiscount
  float_decide

/-- 0% discount preserves 100. -/
theorem apply_discount_zero :
    applyDiscount 100 0 = 100 := by
  unfold applyDiscount
  float_decide

/-- 100% discount yields 0. -/
theorem apply_discount_full :
    applyDiscount 100 1 = 0 := by
  unfold applyDiscount
  float_decide

/-- Clamping below 0 returns 0. -/
theorem clamp_unit_below :
    clampUnit (-0.5) = 0 := by
  unfold clampUnit
  float_decide

/-- Clamping inside [0, 1] preserves the value. -/
theorem clamp_unit_inside :
    clampUnit 0.5 = 0.5 := by
  unfold clampUnit
  float_decide

/-- Clamping above 1 returns 1. -/
theorem clamp_unit_above :
    clampUnit 1.5 = 1 := by
  unfold clampUnit
  float_decide

end RoundingProofs
