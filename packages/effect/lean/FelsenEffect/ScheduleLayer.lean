namespace FelsenEffect.Core

-- ============================================================================
-- 1. `VirtualClock`: Monotonic virtual time for deterministic testing
-- ============================================================================

structure VirtualClock where
  now : Nat := 0
  deriving Repr, DecidableEq

namespace VirtualClock

def adjust (c : VirtualClock) (delta : Nat) : VirtualClock :=
  { now := c.now + delta }

theorem adjust_monotone (c : VirtualClock) (delta : Nat) :
    c.now ≤ (adjust c delta).now := by
  simp [adjust]

theorem adjust_add (c : VirtualClock) (d1 d2 : Nat) :
    adjust (adjust c d1) d2 = adjust c (d1 + d2) := by
  simp [adjust, Nat.add_assoc]

end VirtualClock

-- ============================================================================
-- 2. `Schedule`: Compositional retry / repeat policies
-- ============================================================================

inductive Schedule where
  | forever
  | recurs (maxAttempts : Nat)
  | spaced (delay : Nat)
  | intersect (left right : Schedule)
  | union (left right : Schedule)
  deriving Repr, DecidableEq

namespace Schedule

/-- Evaluate a schedule at attempt index `attempt`:
    returns `some delay` to continue after `delay`, or `none` to stop. -/
def nextDelay : Schedule → Nat → Option Nat
  | .forever, _ => some 0
  | .recurs n, k => if k < n then some 0 else none
  | .spaced d, _ => some d
  | .intersect l r, k =>
    match l.nextDelay k, r.nextDelay k with
    | some dl, some dr => some (Nat.max dl dr)
    | _, _ => none
  | .union l r, k =>
    match l.nextDelay k, r.nextDelay k with
    | some dl, some dr => some (Nat.min dl dr)
    | some dl, none => some dl
    | none, some dr => some dr
    | none, none => none

/-- Theorem 1: `Schedule.recurs n` is guaranteed to terminate at or after attempt `n`. -/
theorem recurs_terminates (n k : Nat) (h : n ≤ k) :
    nextDelay (.recurs n) k = none := by
  have hnotlt : ¬(k < n) := by omega
  simp [nextDelay, hnotlt]

/-- Theorem 2: `Schedule.recurs n` always continues for attempts `k < n`. -/
theorem recurs_continues (n k : Nat) (h : k < n) :
    nextDelay (.recurs n) k = some 0 := by
  simp [nextDelay, h]

/-- Theorem 3: Intersecting any schedule with `recurs n` guarantees termination at `k ≥ n`. -/
theorem intersect_recurs_terminates (s : Schedule) (n k : Nat) (h : n ≤ k) :
    nextDelay (.intersect s (.recurs n)) k = none := by
  have hnotlt : ¬(k < n) := by omega
  simp only [nextDelay, hnotlt, ↓reduceIte]
  cases s.nextDelay k <;> rfl

end Schedule

-- ============================================================================
-- 3. `LayerMemo`: Diamond-dependency Layer memoization
-- ============================================================================

structure LayerMemo where
  built : List String := []
  buildCount : String → Nat := fun _ => 0

namespace LayerMemo

def empty : LayerMemo := {}

/-- Build `layerId` if not already memoized; otherwise reuse the cached instance. -/
def buildOnce (m : LayerMemo) (layerId : String) : LayerMemo :=
  if layerId ∈ m.built then
    m
  else
    { built := layerId :: m.built,
      buildCount := fun k => if k == layerId then m.buildCount k + 1 else m.buildCount k }

/-- Invariant: every memoized layer has `buildCount = 1`, and unbuilt layers have `buildCount = 0`. -/
def Valid (m : LayerMemo) : Prop :=
  ∀ k, (k ∈ m.built → m.buildCount k = 1) ∧ (k ∉ m.built → m.buildCount k = 0)

theorem empty_valid : Valid empty := by
  intro k
  simp [empty]

/-- Theorem 4: `buildOnce` preserves `Valid` — no layer is EVER built more than once,
    even across arbitrary diamond dependency graphs. -/
theorem buildOnce_preserves_valid (m : LayerMemo) (layerId : String) (hv : Valid m) :
    Valid (buildOnce m layerId) := by
  unfold buildOnce
  split
  · exact hv
  · rename_i hnotmem
    intro k
    by_cases hkeq : k = layerId
    · subst hkeq
      have h0 : m.buildCount k = 0 := (hv k).2 hnotmem
      simp [h0]
    · have hbeq : (k == layerId) = false := beq_false_of_ne hkeq
      constructor
      · intro hmem
        simp [hkeq] at hmem
        simp [hbeq, (hv k).1 hmem]
      · intro hnot
        have hnotm : k ∉ m.built := fun hm => hnot (by simp [hm])
        simp [hbeq, (hv k).2 hnotm]

/-- Theorem 5: Building any sequence of layer requests (including repeated diamond dependencies)
    never builds any layer more than once (`buildCount k ≤ 1`). -/
theorem buildAll_at_most_once (ids : List String) :
    ∀ k, (ids.foldl buildOnce empty).buildCount k ≤ 1 := by
  have hvalid : Valid (ids.foldl buildOnce empty) := by
    suffices ∀ m, Valid m → Valid (ids.foldl buildOnce m) from this empty empty_valid
    induction ids with
    | nil => intro m hm; exact hm
    | cons id rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      exact ih (buildOnce m id) (buildOnce_preserves_valid m id hm)
  intro k
  by_cases h : k ∈ (ids.foldl buildOnce empty).built
  · rw [(hvalid k).1 h]; exact Nat.le_refl 1
  · rw [(hvalid k).2 h]; omega

end LayerMemo

end FelsenEffect.Core
