import Std.Tactic.BVDecide
import Felsen.Prelude

/- BEGIN GENERATED: flags.ts -/
namespace Generated.Flags

open Felsen

abbrev BitVec32 := Int

structure UserFlags where
  role : String
  baseMask : BitVec 32
  overrideMask : Option (BitVec 32)
  deriving Repr, DecidableEq

def grantFlag (perms : BitVec 32) (mask : BitVec 32) : BitVec 32 :=
  (perms ||| mask)

def revokeFlag (perms : BitVec 32) (mask : BitVec 32) : BitVec 32 :=
  (perms &&& (~~~mask))

def toggleFlag (perms : BitVec 32) (mask : BitVec 32) : BitVec 32 :=
  (perms ^^^ mask)

def hasFlag (perms : BitVec 32) (mask : BitVec 32) : Bool :=
  (((perms &&& mask)) == mask)

def effectiveMask (user : UserFlags) : BitVec 32 :=
  (user.overrideMask.getD user.baseMask)

def displayRole (user : Option UserFlags) : String :=
  ((user.map (fun __o => __o.role)).getD "guest")

mutual

def isEven (n : Int) : Bool :=
  if (n <= (0 : Int)) then
    true
  else
    (isOdd (n - (1 : Int)))
termination_by n.toNat

def isOdd (n : Int) : Bool :=
  if (n <= (0 : Int)) then
    false
  else
    (isEven (n - (1 : Int)))
termination_by n.toNat

end

def seekTarget (current : Int) (target : Int) : Int :=
  if (current == target) then
    current
  else
    (seekTarget (current + (1 : Int)) target)
partial_fixpoint

end Generated.Flags
/- END GENERATED: flags.ts -/

namespace FlagsProofs

open Generated.Flags

-- ============================================================================
-- 1. Bit-Exact Permission Flag Proofs via Lean 4.37 `bv_decide`
-- ============================================================================

theorem grantFlag_idempotent (perms mask : BitVec 32) :
    grantFlag (grantFlag perms mask) mask = grantFlag perms mask := by
  unfold grantFlag
  bv_decide

theorem revokeFlag_idempotent (perms mask : BitVec 32) :
    revokeFlag (revokeFlag perms mask) mask = revokeFlag perms mask := by
  unfold revokeFlag
  bv_decide

theorem toggleFlag_involution (perms mask : BitVec 32) :
    toggleFlag (toggleFlag perms mask) mask = perms := by
  unfold toggleFlag
  bv_decide

theorem grantFlag_sets_hasFlag (perms mask : BitVec 32) :
    hasFlag (grantFlag perms mask) mask = true := by
  unfold hasFlag grantFlag
  bv_decide

theorem revokeFlag_clears_nonzero_mask (perms mask : BitVec 32) (h : mask ≠ 0#32) :
    hasFlag (revokeFlag perms mask) mask = false := by
  unfold hasFlag revokeFlag
  bv_decide

-- ============================================================================
-- 2. Optional Fields & `T | undefined` Proofs via Lean 4.37 `grind`
-- ============================================================================

theorem effectiveMask_uses_base_when_none (role : String) (base : BitVec 32) :
    effectiveMask { role := role, baseMask := base, overrideMask := none } = base := by
  unfold effectiveMask
  grind

theorem effectiveMask_uses_override_when_some (role : String) (base ov : BitVec 32) :
    effectiveMask { role := role, baseMask := base, overrideMask := some ov } = ov := by
  unfold effectiveMask
  grind

theorem displayRole_none_is_guest :
    displayRole none = "guest" := by
  unfold displayRole
  grind

theorem displayRole_some_returns_role (u : UserFlags) :
    displayRole (some u) = u.role := by
  unfold displayRole
  grind

-- ============================================================================
-- 3. Mutually Recursive (`mutual ... end`) Parity Proofs
-- ============================================================================

theorem isEven_zero : isEven 0 = true := by
  unfold isEven
  rfl

theorem isOdd_zero : isOdd 0 = false := by
  unfold isOdd
  rfl

theorem isEven_two : isEven 2 = true := by
  simp [isEven, isOdd]

theorem isOdd_three : isOdd 3 = true := by
  simp [isEven, isOdd]

-- ============================================================================
-- 4. Unbounded `partial_fixpoint` Equational Proofs
-- ============================================================================

theorem seekTarget_hit (t : Int) : seekTarget t t = t := by
  rw [seekTarget]
  simp

theorem seekTarget_step (c t : Int) (h : c ≠ t) :
    seekTarget c t = seekTarget (c + 1) t := by
  rw [seekTarget]
  simp [h]

end FlagsProofs
