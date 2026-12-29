import Std.Tactic.BVDecide
import Felsen.Prelude

/- BEGIN GENERATED: ieee754.ts -/
namespace Generated.Ieee754

open Felsen

abbrev Float64 := Int

def SIGN_MASK : BitVec 64 :=
  (0x8000000000000000#64)

def EXP_MASK : BitVec 64 :=
  (0x7ff0000000000000#64)

def MANT_MASK : BitVec 64 :=
  (0x000fffffffffffff#64)

def ABS_MASK : BitVec 64 :=
  (0x7fffffffffffffff#64)

def ZERO_BITS : BitVec 64 :=
  (0x0000000000000000#64)

def negFloat64 (bits : BitVec 64) : BitVec 64 :=
  (bits ^^^ SIGN_MASK)

def absFloat64 (bits : BitVec 64) : BitVec 64 :=
  (bits &&& ABS_MASK)

def isNegativeFloat64 (bits : BitVec 64) : Bool :=
  (((bits &&& SIGN_MASK)) != ZERO_BITS)

def isNaNFloat64 (bits : BitVec 64) : Bool :=
  ((((bits &&& EXP_MASK)) == EXP_MASK) && (((bits &&& MANT_MASK)) != ZERO_BITS))

def isInfFloat64 (bits : BitVec 64) : Bool :=
  ((((bits &&& EXP_MASK)) == EXP_MASK) && (((bits &&& MANT_MASK)) == ZERO_BITS))

def isFiniteFloat64 (bits : BitVec 64) : Bool :=
  (((bits &&& EXP_MASK)) != EXP_MASK)

def isZeroFloat64 (bits : BitVec 64) : Bool :=
  (((bits &&& ABS_MASK)) == ZERO_BITS)

end Generated.Ieee754
/- END GENERATED: ieee754.ts -/

namespace Ieee754Proofs

open Generated.Ieee754

theorem negFloat64_involution (b : BitVec 64) :
    negFloat64 (negFloat64 b) = b := by
  unfold negFloat64 SIGN_MASK
  bv_decide

theorem absFloat64_idempotent (b : BitVec 64) :
    absFloat64 (absFloat64 b) = absFloat64 b := by
  unfold absFloat64 ABS_MASK
  bv_decide

theorem absFloat64_nonnegative (b : BitVec 64) :
    isNegativeFloat64 (absFloat64 b) = false := by
  unfold isNegativeFloat64 absFloat64 SIGN_MASK ABS_MASK ZERO_BITS
  bv_decide

theorem absFloat64_neg (b : BitVec 64) :
    absFloat64 (negFloat64 b) = absFloat64 b := by
  unfold absFloat64 negFloat64 SIGN_MASK ABS_MASK
  bv_decide

theorem negFloat64_preserves_isNaN (b : BitVec 64) :
    isNaNFloat64 (negFloat64 b) = isNaNFloat64 b := by
  unfold isNaNFloat64 negFloat64 SIGN_MASK EXP_MASK MANT_MASK ZERO_BITS
  bv_decide

theorem absFloat64_preserves_isFinite (b : BitVec 64) :
    isFiniteFloat64 (absFloat64 b) = isFiniteFloat64 b := by
  unfold isFiniteFloat64 absFloat64 ABS_MASK EXP_MASK
  bv_decide

theorem finite_is_never_nan_or_inf (b : BitVec 64) :
    isFiniteFloat64 b = true → isNaNFloat64 b = false ∧ isInfFloat64 b = false := by
  unfold isFiniteFloat64 isNaNFloat64 isInfFloat64 EXP_MASK MANT_MASK ZERO_BITS
  bv_decide

end Ieee754Proofs
