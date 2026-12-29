namespace FelsenEffect.Core

/-- A registered cleanup finalizer inside a `Scope`. -/
structure Finalizer where
  id : String
  deriving Repr, DecidableEq

/-- State of an Effect `Scope` tracking open/closed status, pending LIFO finalizers,
    and the ordered log of executed finalizers. -/
structure ScopeState where
  closed : Bool := false
  finalizers : List Finalizer := []
  executed : List String := []
  deriving Repr, DecidableEq

namespace Scope

def make : ScopeState := {}

/-- Effect `Scope.addFinalizer`:
    - If the scope is open, registers `fin` at the head (LIFO order).
    - If the scope is already closed, executes `fin` immediately so it can never leak. -/
def addFinalizer (s : ScopeState) (fin : Finalizer) : ScopeState :=
  if s.closed then
    { s with executed := s.executed ++ [fin.id] }
  else
    { s with finalizers := fin :: s.finalizers }

/-- Effect `Scope.close`:
    - If already closed, no-op (idempotent — never double-releases).
    - If open, runs all registered finalizers in LIFO order and marks the scope closed. -/
def close (s : ScopeState) : ScopeState :=
  if s.closed then
    s
  else
    { closed := true,
      finalizers := [],
      executed := s.executed ++ s.finalizers.map (·.id) }

/-- Invariant: a closed scope never holds unexecuted pending finalizers. -/
def Valid (s : ScopeState) : Prop :=
  s.closed = true → s.finalizers = []

-- ============================================================================
-- Scope Theorems
-- ============================================================================

theorem make_valid : Valid make := by
  simp [Valid, make]

/-- Theorem 1: Closing a scope is strictly idempotent (never double-releases resources). -/
theorem close_idempotent (s : ScopeState) : close (close s) = close s := by
  unfold close
  cases hc : s.closed <;> simp [hc]

/-- Theorem 2: Closing an open scope executes every registered finalizer in exact LIFO order
    and empties the pending finalizer list. -/
theorem close_runs_all_finalizers_lifo (s : ScopeState) (hopen : s.closed = false) :
    (close s).closed = true
    ∧ (close s).finalizers = []
    ∧ (close s).executed = s.executed ++ s.finalizers.map (·.id) := by
  simp [close, hopen]

/-- Theorem 3: Adding a finalizer to an already-closed scope executes it immediately
    and never leaves it pending. -/
theorem addFinalizer_closed_runs_immediately (s : ScopeState) (fin : Finalizer)
    (hclosed : s.closed = true) :
    (addFinalizer s fin).executed = s.executed ++ [fin.id]
    ∧ (addFinalizer s fin).finalizers = s.finalizers := by
  simp [addFinalizer, hclosed]

/-- Theorem 4: Both `addFinalizer` and `close` preserve the `Valid` no-orphan-finalizer invariant. -/
theorem addFinalizer_preserves_valid (s : ScopeState) (fin : Finalizer) (hv : Valid s) :
    Valid (addFinalizer s fin) := by
  unfold Valid at hv ⊢
  unfold addFinalizer
  cases hc : s.closed <;> simp [hc] at hv ⊢
  exact hv

theorem close_preserves_valid (s : ScopeState) (hv : Valid s) :
    Valid (close s) := by
  unfold Valid at hv ⊢
  unfold close
  cases hc : s.closed <;> simp [hc] at hv ⊢
  exact hv

/-- Theorem 5: Every finalizer added before `close` appears in `(close s).executed`. -/
theorem added_finalizer_runs_on_close (s : ScopeState) (fin : Finalizer) (hopen : s.closed = false) :
    fin.id ∈ (close (addFinalizer s fin)).executed := by
  simp [addFinalizer, close, hopen]

end Scope

end FelsenEffect.Core
