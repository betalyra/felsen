import EffectLean.Cause

namespace EffectLean.Core

-- ============================================================================
-- 1. `Ref`: Atomic mutable reference
-- ============================================================================

structure Ref (A : Type) where
  value : A
  deriving Repr, DecidableEq

namespace Ref

def get {A : Type} (r : Ref A) : A := r.value
def set {A : Type} (_r : Ref A) (a : A) : Ref A := ⟨a⟩
def modify {A B : Type} (r : Ref A) (f : A → B × A) : B × Ref A :=
  let (b, a') := f r.value
  (b, ⟨a'⟩)

theorem get_after_set {A : Type} (r : Ref A) (a : A) :
    get (set r a) = a := rfl

theorem modify_updates_and_returns {A B : Type} (r : Ref A) (f : A → B × A) :
    (modify r f).1 = (f r.value).1 ∧ (modify r f).2.value = (f r.value).2 := by
  simp [modify]

end Ref

-- ============================================================================
-- 2. `Deferred`: One-shot asynchronous promise (completable at most once)
-- ============================================================================

inductive DeferredState (E A : Type) where
  | pending
  | completed (exit : CoreExit E A)
  deriving Repr, DecidableEq

namespace Deferred

def make {E A : Type} : DeferredState E A := .pending

/-- Complete a `Deferred`: returns `(true, completed exit)` on first completion,
    and `(false, existing)` on any subsequent attempt (never overwrites). -/
def complete {E A : Type} (d : DeferredState E A) (exit : CoreExit E A) :
    Bool × DeferredState E A :=
  match d with
  | .pending => (true, .completed exit)
  | .completed existing => (false, .completed existing)

def poll {E A : Type} : DeferredState E A → Option (CoreExit E A)
  | .pending => none
  | .completed exit => some exit

theorem complete_once_succeeds {E A : Type} (exit : CoreExit E A) :
    complete (make (E := E) (A := A)) exit = (true, .completed exit) := rfl

theorem complete_second_is_noop {E A : Type} (e1 e2 : CoreExit E A) :
    complete (.completed e1) e2 = (false, .completed e1) := rfl

theorem poll_after_first_complete {E A : Type} (e1 e2 : CoreExit E A) :
    poll (complete (complete (make (E := E) (A := A)) e1).2 e2).2 = some e1 := rfl

end Deferred

-- ============================================================================
-- 3. `BoundedQueue`: Capacity-bounded FIFO queue
-- ============================================================================

structure BoundedQueue (A : Type) where
  capacity : Nat
  items : List A
  deriving Repr, DecidableEq

namespace BoundedQueue

def make {A : Type} (capacity : Nat) : BoundedQueue A :=
  { capacity, items := [] }

def Valid {A : Type} (q : BoundedQueue A) : Prop :=
  q.items.length ≤ q.capacity

def offer {A : Type} (q : BoundedQueue A) (a : A) : Bool × BoundedQueue A :=
  if q.items.length < q.capacity then
    (true, { q with items := q.items ++ [a] })
  else
    (false, q)

def take {A : Type} (q : BoundedQueue A) : Option A × BoundedQueue A :=
  match q.items with
  | [] => (none, q)
  | hd :: tl => (some hd, { q with items := tl })

theorem make_valid {A : Type} (cap : Nat) : Valid (make (A := A) cap) := by
  simp [Valid, make]

theorem offer_preserves_valid {A : Type} (q : BoundedQueue A) (a : A) (hv : Valid q) :
    Valid (offer q a).2 := by
  unfold Valid at hv ⊢
  unfold offer
  split
  · simp; omega
  · exact hv

theorem take_preserves_valid {A : Type} (q : BoundedQueue A) (hv : Valid q) :
    Valid (take q).2 := by
  unfold Valid at hv ⊢
  unfold take
  cases h : q.items with
  | nil => exact hv
  | cons hd tl =>
    rw [h] at hv
    simp at hv ⊢
    omega

theorem fifo_two_elements {A : Type} (cap : Nat) (hcap : cap ≥ 2) (a b : A) :
    let q1 := (offer (make cap) a).2
    let q2 := (offer q1 b).2
    let (r1, q3) := take q2
    let (r2, _) := take q3
    r1 = some a ∧ r2 = some b := by
  have h0 : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  simp [make, offer, take, h0, h1]

end BoundedQueue

-- ============================================================================
-- 4. `Semaphore`: Permit-bounded concurrency limiter
-- ============================================================================

structure Semaphore where
  maxPermits : Nat
  available : Nat
  deriving Repr, DecidableEq

namespace Semaphore

def make (permits : Nat) : Semaphore :=
  { maxPermits := permits, available := permits }

def Valid (s : Semaphore) : Prop :=
  s.available ≤ s.maxPermits

def tryAcquire (s : Semaphore) (n : Nat) : Bool × Semaphore :=
  if n ≤ s.available then
    (true, { s with available := s.available - n })
  else
    (false, s)

def release (s : Semaphore) (n : Nat) : Semaphore :=
  { s with available := Nat.min s.maxPermits (s.available + n) }

theorem make_valid (p : Nat) : Valid (make p) := Nat.le_refl p

theorem tryAcquire_preserves_valid (s : Semaphore) (n : Nat) (hv : Valid s) :
    Valid (tryAcquire s n).2 := by
  unfold Valid at hv ⊢
  unfold tryAcquire
  split
  · dsimp only; omega
  · exact hv

theorem release_preserves_valid (s : Semaphore) (n : Nat) :
    Valid (release s n) := by
  unfold Valid release
  exact Nat.min_le_left _ _

theorem acquire_then_release_restores (s : Semaphore) (n : Nat)
    (hv : Valid s) (hle : n ≤ s.available) :
    release (tryAcquire s n).2 n = s := by
  unfold Valid at hv
  unfold tryAcquire release
  simp only [hle, ↓reduceIte]
  have hsub : s.available - n + n = s.available := Nat.sub_add_cancel hle
  have heq : Nat.min s.maxPermits (s.available - n + n) = s.available := by
    rw [hsub]
    exact Nat.min_eq_right hv
  cases s
  simp only [heq]

end Semaphore

end EffectLean.Core
