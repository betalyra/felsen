import Std.Tactic.BVDecide

namespace TsLean.BitVec

-- ============================================================================
-- 1. Bit-Exact 32-bit / 8-bit Bitvector Laws (verified via Lean 4.37 `bv_decide`)
-- ============================================================================

theorem xor_self_zero (x : BitVec 32) : (x ^^^ x) = 0#32 := by
  bv_decide

theorem xor_involution (x mask : BitVec 32) : ((x ^^^ mask) ^^^ mask) = x := by
  bv_decide

theorem and_mask_idempotent (x mask : BitVec 32) :
    ((x &&& mask) &&& mask) = (x &&& mask) := by
  bv_decide

theorem de_morgan_and (x y : BitVec 32) :
    (~~~(x &&& y)) = ((~~~x) ||| (~~~y)) := by
  bv_decide

theorem de_morgan_or (x y : BitVec 32) :
    (~~~(x ||| y)) = ((~~~x) &&& (~~~y)) := by
  bv_decide

/-- Packing two 8-bit bytes into a 16-bit word and unpacking recovers both bytes exactly. -/
theorem pack_unpack_u8_pair (hi lo : BitVec 8) :
    let packed : BitVec 16 := ((hi.zeroExtend 16) <<< 8) ||| (lo.zeroExtend 16)
    (packed >>> 8).truncate 8 = hi ∧ packed.truncate 8 = lo := by
  bv_decide

-- ============================================================================
-- 2. Partial Fixpoint (`partial_fixpoint`) for Unbounded Search in Lean 4.37
-- ============================================================================

/-- Unbounded linear search returning `Option Nat`: defined via `partial_fixpoint`
    so Lean's kernel retains equational unfolding & induction (unlike opaque `partial def`). -/
def searchFrom (p : Nat → Bool) (i : Nat) : Option Nat :=
  if p i then some i else searchFrom p (i + 1)
partial_fixpoint

theorem searchFrom_eq_some_of_hit (p : Nat → Bool) (i : Nat) (h : p i = true) :
    searchFrom p i = some i := by
  rw [searchFrom]
  simp [h]

theorem searchFrom_step_of_miss (p : Nat → Bool) (i : Nat) (h : p i = false) :
    searchFrom p i = searchFrom p (i + 1) := by
  rw [searchFrom]
  simp [h]

-- ============================================================================
-- 3. SMT-Style `grind` Automation over `Option` (Target of `T | undefined`)
-- ============================================================================

theorem option_getD_map {A B : Type} (opt : Option A) (f : A → B) (d : A) :
    (opt.map f).getD (f d) = f (opt.getD d) := by
  cases opt <;> grind

end TsLean.BitVec
