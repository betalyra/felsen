import Std.Tactic.BVDecide

namespace TsLean.Float64

/-- Bit-exact IEEE-754 binary64 (JavaScript `number`) representation over `BitVec 64`:
    bit 63 = sign, bits 62..52 = 11-bit biased exponent, bits 51..0 = 52-bit significand. -/
structure Float64 where
  bits : BitVec 64
  deriving Repr, DecidableEq

def signBitMask : BitVec 64 := 0x8000000000000000#64
def expMask : BitVec 64 := 0x7FF0000000000000#64
def mantMask : BitVec 64 := 0x000FFFFFFFFFFFFF#64
def absMask : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64

def posZero : Float64 := ⟨0x0000000000000000#64⟩
def negZero : Float64 := ⟨0x8000000000000000#64⟩
def posInf : Float64 := ⟨0x7FF0000000000000#64⟩
def negInf : Float64 := ⟨0xFFF0000000000000#64⟩

def isNegative (x : Float64) : Bool := (x.bits &&& signBitMask) != 0#64
def isNaN (x : Float64) : Bool := (x.bits &&& expMask) == expMask && (x.bits &&& mantMask) != 0#64
def isInf (x : Float64) : Bool := (x.bits &&& expMask) == expMask && (x.bits &&& mantMask) == 0#64
def isFinite (x : Float64) : Bool := (x.bits &&& expMask) != expMask
def isZero (x : Float64) : Bool := (x.bits &&& absMask) == 0#64

def neg (x : Float64) : Float64 := ⟨x.bits ^^^ signBitMask⟩
def abs (x : Float64) : Float64 := ⟨x.bits &&& absMask⟩

-- ============================================================================
-- Bit-Exact IEEE-754 Binary64 Laws (verified via Lean 4.37 `bv_decide`)
-- ============================================================================

theorem neg_neg (x : Float64) : neg (neg x) = x := by
  cases x with
  | mk b =>
    simp only [neg, signBitMask, Float64.mk.injEq]
    bv_decide

theorem abs_idempotent (x : Float64) : abs (abs x) = abs x := by
  cases x with
  | mk b =>
    simp only [abs, absMask, Float64.mk.injEq]
    bv_decide

theorem abs_nonneg (x : Float64) : isNegative (abs x) = false := by
  cases x with
  | mk b =>
    simp only [isNegative, abs, signBitMask, absMask]
    bv_decide

theorem abs_neg (x : Float64) : abs (neg x) = abs x := by
  cases x with
  | mk b =>
    simp only [abs, neg, signBitMask, absMask, Float64.mk.injEq]
    bv_decide

theorem neg_preserves_isNaN (x : Float64) : isNaN (neg x) = isNaN x := by
  cases x with
  | mk b =>
    simp only [isNaN, neg, signBitMask, expMask, mantMask]
    bv_decide

theorem abs_preserves_isFinite (x : Float64) : isFinite (abs x) = isFinite x := by
  cases x with
  | mk b =>
    simp only [isFinite, abs, absMask, expMask]
    bv_decide

theorem signed_zeros_distinct_bits_both_zero :
    posZero.bits ≠ negZero.bits ∧ isZero posZero = true ∧ isZero negZero = true := by
  decide

end TsLean.Float64
