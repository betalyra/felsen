import FelsenEffect.Runtime

namespace FelsenEffect.Fiber

/-- Shared mutable store modeling Effect `Ref` cells keyed by name. -/
abbrev Store := String → Int

def updateStore (s : Store) (k : String) (v : Int) : Store :=
  fun k' => if k' == k then v else s k'

/-- Small-step atomic instructions executed by a fiber. -/
inductive FiberOp where
  /-- Atomic read-modify-write transfer (models `Ref.modify` / `STM.commit`). -/
  | atomicTransfer (fromKey toKey : String) (amount : Int)
  /-- Non-atomic split debit (vulnerable to interruption before credit!). -/
  | nonAtomicDebit (key : String) (amount : Int)
  /-- Non-atomic split credit. -/
  | nonAtomicCredit (key : String) (amount : Int)
  /-- Finalizer emitting a resource release event (models `Effect.ensuring`). -/
  | release (lockId : String)
  deriving Repr, DecidableEq

/-- A single Effect fiber with remaining body steps, registered `ensuring` finalizers,
    and an interruption flag. -/
structure FiberState where
  steps : List FiberOp
  finalizers : List FiberOp
  interrupted : Bool := false
  deriving Repr, DecidableEq

/-- Global multi-fiber runtime state. -/
structure MachineState where
  store : Store
  fibers : List FiberState
  trace : List TraceEvent

/-- Nondeterministic scheduler actions: advance fiber `idx` by 1 step, or interrupt it. -/
inductive ScheduleAction where
  | tick (fiberIdx : Nat)
  | interruptFiber (fiberIdx : Nat)
  deriving Repr, DecidableEq

/-- Execute one atomic `FiberOp` against `(store, trace)`. -/
def execOp (op : FiberOp) (store : Store) (trace : List TraceEvent) : Store × List TraceEvent :=
  match op with
  | .atomicTransfer f t amt =>
    if amt ≤ 0 || f == t then
      (store, trace)
    else
      let fromBal := store f
      if fromBal < amt then
        (store, trace)
      else
        let store1 := updateStore store f (fromBal - amt)
        let store2 := updateStore store1 t (store1 t + amt)
        (store2, trace)
  | .nonAtomicDebit k amt =>
    (updateStore store k (store k - amt), trace)
  | .nonAtomicCredit k amt =>
    (updateStore store k (store k + amt), trace)
  | .release lockId =>
    (store, trace ++ [.release lockId])

/-- Advance a single fiber by one small step.
    If interrupted (or body finished), drain `finalizers` so `Effect.ensuring` always runs. -/
def stepSingleFiber (f : FiberState) (store : Store) (trace : List TraceEvent) :
    FiberState × Store × List TraceEvent :=
  if f.interrupted then
    match f.finalizers with
    | [] => ({ f with steps := [] }, store, trace)
    | fin :: rest =>
      let (store', trace') := execOp fin store trace
      ({ f with steps := [], finalizers := rest }, store', trace')
  else
    match f.steps with
    | op :: rest =>
      let (store', trace') := execOp op store trace
      ({ f with steps := rest }, store', trace')
    | [] =>
      match f.finalizers with
      | [] => (f, store, trace)
      | fin :: rest =>
        let (store', trace') := execOp fin store trace
        ({ f with finalizers := rest }, store', trace')

/-- Advance fiber at index `idx` inside `fibers`. -/
def stepFiberAt : Nat → List FiberState → Store → List TraceEvent →
    List FiberState × Store × List TraceEvent
  | _, [], store, trace => ([], store, trace)
  | 0, f :: fs, store, trace =>
    let (f', store', trace') := stepSingleFiber f store trace
    (f' :: fs, store', trace')
  | n + 1, f :: fs, store, trace =>
    let (fs', store', trace') := stepFiberAt n fs store trace
    (f :: fs', store', trace')

/-- Mark fiber at index `idx` as interrupted. -/
def markInterrupted : Nat → List FiberState → List FiberState
  | _, [] => []
  | 0, f :: fs => { f with interrupted := true } :: fs
  | n + 1, f :: fs => f :: markInterrupted n fs

/-- Execute one scheduler action. -/
def stepMachine (st : MachineState) (act : ScheduleAction) : MachineState :=
  match act with
  | .tick idx =>
    let (fibers', store', trace') := stepFiberAt idx st.fibers st.store st.trace
    { store := store', fibers := fibers', trace := trace' }
  | .interruptFiber idx =>
    { st with fibers := markInterrupted idx st.fibers }

/-- Run an arbitrary finite schedule (interleaving + interruptions) to completion. -/
def runSchedule (st : MachineState) (sched : List ScheduleAction) : MachineState :=
  sched.foldl stepMachine st

-- ============================================================================
-- Concurrency & Interruption Safety Proofs
-- ============================================================================

/-- Predicate: an op only performs atomic transfers between `a` and `b`, or releases locks. -/
def SafeOp (a b : String) : FiberOp → Prop
  | .atomicTransfer f t _ => (f = a ∧ t = b) ∨ (f = b ∧ t = a)
  | .release _ => True
  | .nonAtomicDebit _ _ => False
  | .nonAtomicCredit _ _ => False

def SafeFiber (a b : String) (f : FiberState) : Prop :=
  (∀ op ∈ f.steps, SafeOp a b op) ∧ (∀ fin ∈ f.finalizers, SafeOp a b fin)

def SafeMachine (a b : String) (st : MachineState) : Prop :=
  ∀ f ∈ st.fibers, SafeFiber a b f

/-- Single `SafeOp` conserves `store a + store b`. -/
theorem execOp_conserves_sum (a b : String) (hne : a ≠ b) (op : FiberOp)
    (hsafe : SafeOp a b op) (store : Store) (trace : List TraceEvent) :
    let (store', _) := execOp op store trace
    store' a + store' b = store a + store b := by
  have hab : (a == b) = false := beq_false_of_ne hne
  have hba : (b == a) = false := beq_false_of_ne (Ne.symm hne)
  cases op with
  | release lockId =>
    simp [execOp]
  | nonAtomicDebit _ _ =>
    simp [SafeOp] at hsafe
  | nonAtomicCredit _ _ =>
    simp [SafeOp] at hsafe
  | atomicTransfer f t amt =>
    simp only [SafeOp] at hsafe
    simp only [execOp]
    split
    · rfl
    · split
      · rfl
      · rcases hsafe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [updateStore, hab, hba]; omega
        · simp [updateStore, hab, hba]; omega

private theorem stepSingleFiber_preserves (a b : String) (hne : a ≠ b) (f : FiberState)
    (hf : SafeFiber a b f) (store : Store) (trace : List TraceEvent) :
    let (f', store', _) := stepSingleFiber f store trace
    SafeFiber a b f' ∧ store' a + store' b = store a + store b := by
  cases f with
  | mk steps finalizers interrupted =>
    rcases hf with ⟨hsteps, hfins⟩
    cases interrupted with
    | true =>
      cases finalizers with
      | nil =>
        simp [stepSingleFiber, SafeFiber]
      | cons fin rest =>
        simp only [stepSingleFiber, ↓reduceIte]
        have hsafe : SafeOp a b fin := hfins fin (by simp)
        have hsum := execOp_conserves_sum a b hne fin hsafe store trace
        cases hex : execOp fin store trace with
        | mk store' trace' =>
          rw [hex] at hsum
          dsimp only at hsum ⊢
          exact ⟨⟨by simp, fun x hx => hfins x (by simp [hx])⟩, hsum⟩
    | false =>
      cases steps with
      | cons op rest =>
        simp only [stepSingleFiber, Bool.false_eq_true, ↓reduceIte]
        have hsafe : SafeOp a b op := hsteps op (by simp)
        have hsum := execOp_conserves_sum a b hne op hsafe store trace
        cases hex : execOp op store trace with
        | mk store' trace' =>
          rw [hex] at hsum
          dsimp only at hsum ⊢
          exact ⟨⟨fun x hx => hsteps x (by simp [hx]), hfins⟩, hsum⟩
      | nil =>
        cases finalizers with
        | nil =>
          simp [stepSingleFiber, SafeFiber]
        | cons fin rest =>
          simp only [stepSingleFiber, Bool.false_eq_true, ↓reduceIte]
          have hsafe : SafeOp a b fin := hfins fin (by simp)
          have hsum := execOp_conserves_sum a b hne fin hsafe store trace
          cases hex : execOp fin store trace with
          | mk store' trace' =>
            rw [hex] at hsum
            dsimp only at hsum ⊢
            exact ⟨⟨by simp, fun x hx => hfins x (by simp [hx])⟩, hsum⟩

private theorem stepFiberAt_preserves (a b : String) (hne : a ≠ b)
    (idx : Nat) (fibers : List FiberState) (hsafe : ∀ f ∈ fibers, SafeFiber a b f)
    (store : Store) (trace : List TraceEvent) :
    let (fibers', store', _) := stepFiberAt idx fibers store trace
    (∀ f ∈ fibers', SafeFiber a b f) ∧ store' a + store' b = store a + store b := by
  induction idx generalizing fibers store trace with
  | zero =>
    cases fibers with
    | nil => simp [stepFiberAt]
    | cons f fs =>
      simp only [stepFiberAt]
      have h1 := stepSingleFiber_preserves a b hne f (hsafe f (by simp)) store trace
      cases hsf : stepSingleFiber f store trace with
      | mk f' rest =>
        cases rest with
        | mk store' trace' =>
          rw [hsf] at h1
          refine ⟨?_, h1.2⟩
          intro x hx
          simp at hx
          rcases hx with rfl | hmem
          · exact h1.1
          · exact hsafe x (by simp [hmem])
  | succ n ih =>
    cases fibers with
    | nil => simp [stepFiberAt]
    | cons f fs =>
      simp only [stepFiberAt]
      have htail : ∀ x ∈ fs, SafeFiber a b x := fun x hx => hsafe x (by simp [hx])
      have hrec := ih fs htail store trace
      cases hsf : stepFiberAt n fs store trace with
      | mk fs' rest =>
        cases rest with
        | mk store' trace' =>
          rw [hsf] at hrec
          refine ⟨?_, hrec.2⟩
          intro x hx
          simp at hx
          rcases hx with rfl | hmem
          · exact hsafe x (by simp)
          · exact hrec.1 x hmem

private theorem markInterrupted_preserves (a b : String)
    (idx : Nat) (fibers : List FiberState) (hsafe : ∀ f ∈ fibers, SafeFiber a b f) :
    ∀ f ∈ markInterrupted idx fibers, SafeFiber a b f := by
  induction idx generalizing fibers with
  | zero =>
    cases fibers with
    | nil => simp [markInterrupted]
    | cons f fs =>
      intro x hx
      simp [markInterrupted] at hx
      rcases hx with rfl | hmem
      · exact hsafe f (by simp)
      · exact hsafe x (by simp [hmem])
  | succ n ih =>
    cases fibers with
    | nil => simp [markInterrupted]
    | cons f fs =>
      intro x hx
      simp [markInterrupted] at hx
      rcases hx with rfl | hmem
      · exact hsafe x (by simp)
      · exact ih fs (fun y hy => hsafe y (by simp [hy])) x hmem

/--
Theorem 1 (Concurrent Multi-Fiber Balance Conservation):
For ANY number of forked fibers executing atomic transfers between `a` and `b`
and ANY arbitrary scheduler interleaving and interruption sequence `sched`,
the total balance `store a + store b` is strictly conserved.
-/
theorem concurrent_transfers_conserve_balance
    (a b : String) (hne : a ≠ b) (st : MachineState) (sched : List ScheduleAction)
    (hsafe : SafeMachine a b st) :
    (runSchedule st sched).store a + (runSchedule st sched).store b = st.store a + st.store b := by
  induction sched generalizing st with
  | nil => rfl
  | cons act rest ih =>
    simp only [runSchedule, List.foldl_cons]
    cases act with
    | interruptFiber idx =>
      have hnext : SafeMachine a b (stepMachine st (.interruptFiber idx)) :=
        markInterrupted_preserves a b idx st.fibers hsafe
      exact ih (stepMachine st (.interruptFiber idx)) hnext
    | tick idx =>
      have hstep := stepFiberAt_preserves a b hne idx st.fibers hsafe st.store st.trace
      cases hsf : stepFiberAt idx st.fibers st.store st.trace with
      | mk fibers' tail =>
        cases tail with
        | mk store' trace' =>
          rw [hsf] at hstep
          have hnext : SafeMachine a b { store := store', fibers := fibers', trace := trace' } :=
            hstep.1
          have hih := ih { store := store', fibers := fibers', trace := trace' } hnext
          simp only [stepMachine, hsf]
          change (runSchedule { store := store', fibers := fibers', trace := trace' } rest).store a +
            (runSchedule { store := store', fibers := fibers', trace := trace' } rest).store b =
            st.store a + st.store b
          rw [hih]
          exact hstep.2

/--
Theorem 2 (Counterexample — Why Atomic `Ref` / `uninterruptible` Matters):
If a transfer splits into `nonAtomicDebit` + `nonAtomicCredit` and an interruption
arrives between them, money is destroyed (`store "alice" + store "bob" ≠ 1000`).
-/
theorem nonAtomic_transfer_loses_money_on_interrupt :
    let initStore : Store := fun k => if k == "alice" then 1000 else 0
    let st : MachineState := {
      store := initStore,
      fibers := [{
        steps := [.nonAtomicDebit "alice" 300, .nonAtomicCredit "bob" 300],
        finalizers := [.release "lock-1"]
      }],
      trace := []
    }
    let sched : List ScheduleAction := [.tick 0, .interruptFiber 0, .tick 0]
    let final := runSchedule st sched
    final.store "alice" + final.store "bob" = 700
    ∧ TraceEvent.release "lock-1" ∈ final.trace := by
  decide

end FelsenEffect.Fiber
