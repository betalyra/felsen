import FelsenEffect.Cause
import FelsenEffect.Scope
import FelsenEffect.Sync

namespace FelsenEffect.Core

abbrev FiberId := Nat

/-- Interruptibility mask stack: top of stack determines current interruptibility
    (empty stack defaults to interruptible = `true`).
    Supports nested `Effect.uninterruptibleMask` (`false :: mask`) and `restore` (`true :: mask`). -/
def isInterruptible : List Bool → Bool
  | [] => true
  | b :: _ => b

/-- Unified structured-concurrency instructions combining fibers, `Scope`, and `Deferred`. -/
inductive Instr where
  | fork (childBody : List Instr)
  | forkDaemon (childBody : List Instr)
  | join (target : FiberId)
  | interrupt (target : FiberId)
  | enterUninterruptible
  | enterInterruptible
  | exitMask
  | addFinalizer (id : String)
  | completeDeferred (did : Nat) (val : Int)
  | awaitDeferred (did : Nat)
  | failWith (err : String)
  | emit (ev : String)
  | done
  deriving Repr

/-- Lifecycle status of a fiber. -/
inductive FiberStatus where
  | running
  | completed (exit : CoreExit String Unit)
  deriving Repr, DecidableEq

/-- Full fiber control block with parent supervision link, daemon flag, nested
    interruptibility mask stack, attached `ScopeState`, and pending interruption signal. -/
structure FiberCB where
  id : FiberId
  parent : Option FiberId
  daemon : Bool
  mask : List Bool
  pendingInterrupt : Option FiberId
  scope : ScopeState := Scope.make
  program : List Instr
  status : FiberStatus
  deriving Repr

/-- Unified multi-fiber Effect Core machine state (fibers + scopes + `Deferred` table). -/
structure ConcurrencyState where
  nextId : FiberId
  fibers : List FiberCB
  deferreds : Nat → DeferredState String Int := fun _ => .pending
  log : List String := []

/-- Nondeterministic scheduler action: step fiber `fid`. -/
inductive ConcurrencyAction where
  | tick (fid : FiberId)
  deriving Repr, DecidableEq

def findFiber (fibers : List FiberCB) (fid : FiberId) : Option FiberCB :=
  fibers.find? (fun f => f.id == fid)

def mapFiber (fibers : List FiberCB) (fid : FiberId) (g : FiberCB → FiberCB) : List FiberCB :=
  fibers.map (fun f => if f.id == fid then g f else f)

/-- Structured supervision: when `parentId` finishes, signal interruption to every
    still-running, non-daemon child fiber whose `parent = some parentId`.
    Daemon fibers (`daemon = true`) are NEVER signaled by parent exit. -/
def signalChildren (fibers : List FiberCB) (parentId : FiberId) : List FiberCB :=
  fibers.map (fun f =>
    if f.parent == some parentId && !f.daemon && f.status == .running then
      { f with pendingInterrupt := f.pendingInterrupt.orElse (fun _ => some parentId) }
    else
      f)

/-- Complete fiber `fid` with `exit`: ALWAYS closes its attached `Scope` (draining LIFO
    finalizers) and notifies all supervised running children. -/
def completeFiber (st : ConcurrencyState) (fid : FiberId) (exit : CoreExit String Unit) :
    ConcurrencyState :=
  let fibers1 := mapFiber st.fibers fid (fun f =>
    { f with
      program := [],
      scope := Scope.close f.scope,
      status := .completed exit })
  let fibers2 := signalChildren fibers1 fid
  { st with fibers := fibers2 }

/-- Execute one small step of fiber `fid` under unified structured concurrency semantics. -/
def stepConcurrency (st : ConcurrencyState) (act : ConcurrencyAction) : ConcurrencyState :=
  match act with
  | .tick fid =>
    match findFiber st.fibers fid with
    | none => st
    | some f =>
      match f.status with
      | .completed _ => st
      | .running =>
        match f.pendingInterrupt with
        | some byId =>
          if isInterruptible f.mask then
            completeFiber st fid (.Failure (Cause.interrupt byId))
          else
            stepRunningInstr st f
        | none =>
          stepRunningInstr st f
where
  stepRunningInstr (st : ConcurrencyState) (f : FiberCB) : ConcurrencyState :=
    match f.program with
    | [] => completeFiber st f.id (.Success ())
    | .done :: _ => completeFiber st f.id (.Success ())
    | .failWith err :: _ => completeFiber st f.id (.Failure (Cause.fail err))
    | .emit ev :: rest =>
      { st with
        fibers := mapFiber st.fibers f.id (fun x => { x with program := rest }),
        log := st.log ++ [ev] }
    | .enterUninterruptible :: rest =>
      { st with
        fibers := mapFiber st.fibers f.id (fun x => { x with program := rest, mask := false :: x.mask }) }
    | .enterInterruptible :: rest =>
      { st with
        fibers := mapFiber st.fibers f.id (fun x => { x with program := rest, mask := true :: x.mask }) }
    | .exitMask :: rest =>
      { st with
        fibers := mapFiber st.fibers f.id (fun x => { x with program := rest, mask := x.mask.tail }) }
    | .addFinalizer finId :: rest =>
      { st with
        fibers := mapFiber st.fibers f.id (fun x =>
          { x with program := rest, scope := Scope.addFinalizer x.scope ⟨finId⟩ }) }
    | .completeDeferred did val :: rest =>
      let (_, nextDef) := Deferred.complete (st.deferreds did) (.Success val)
      { st with
        fibers := mapFiber st.fibers f.id (fun x => { x with program := rest }),
        deferreds := fun k => if k == did then nextDef else st.deferreds k }
    | .awaitDeferred did :: rest =>
      match Deferred.poll (st.deferreds did) with
      | none => st
      | some (.Success _) =>
        { st with fibers := mapFiber st.fibers f.id (fun x => { x with program := rest }) }
      | some (.Failure cause) =>
        completeFiber st f.id (.Failure cause)
    | .fork childBody :: rest =>
      let childId := st.nextId
      let child : FiberCB := {
        id := childId,
        parent := some f.id,
        daemon := false,
        mask := f.mask,
        pendingInterrupt := none,
        scope := Scope.make,
        program := childBody,
        status := .running
      }
      let fibers1 := mapFiber st.fibers f.id (fun x => { x with program := rest })
      { st with nextId := childId + 1, fibers := fibers1 ++ [child] }
    | .forkDaemon childBody :: rest =>
      let childId := st.nextId
      let child : FiberCB := {
        id := childId,
        parent := none,
        daemon := true,
        mask := f.mask,
        pendingInterrupt := none,
        scope := Scope.make,
        program := childBody,
        status := .running
      }
      let fibers1 := mapFiber st.fibers f.id (fun x => { x with program := rest })
      { st with nextId := childId + 1, fibers := fibers1 ++ [child] }
    | .interrupt targetId :: rest =>
      let fibers1 := mapFiber st.fibers f.id (fun x => { x with program := rest })
      let fibers2 := mapFiber fibers1 targetId (fun t =>
        if t.status == .running then
          { t with pendingInterrupt := t.pendingInterrupt.orElse (fun _ => some f.id) }
        else
          t)
      { st with fibers := fibers2 }
    | .join targetId :: rest =>
      match findFiber st.fibers targetId with
      | some t =>
        match t.status with
        | .running => st
        | .completed (.Success ()) =>
          { st with fibers := mapFiber st.fibers f.id (fun x => { x with program := rest }) }
        | .completed (.Failure c) =>
          completeFiber st f.id (.Failure c)
      | none => st

def runConcurrency (st : ConcurrencyState) (sched : List ConcurrencyAction) : ConcurrencyState :=
  sched.foldl stepConcurrency st

-- ============================================================================
-- Unified Structured Concurrency, Scope & Deferred Theorems
-- ============================================================================

/-- Theorem 1 (`uninterruptibleMask` safety):
    When a running fiber has `mask = false :: rest` (uninterruptible), even with a
    pending interruption signal, executing `.emit ev` proceeds without interrupting. -/
theorem uninterruptible_defers_interruption
    (st : ConcurrencyState) (f : FiberCB) (byId : FiberId) (ev : String)
    (restMask : List Bool) (restProg : List Instr)
    (hfind : findFiber st.fibers f.id = some f)
    (hrun : f.status = .running)
    (hpend : f.pendingInterrupt = some byId)
    (hmask : f.mask = false :: restMask)
    (hprog : f.program = .emit ev :: restProg) :
    (stepConcurrency st (.tick f.id)).log = st.log ++ [ev] := by
  simp [stepConcurrency, stepConcurrency.stepRunningInstr, hfind, hrun, hpend, hmask, hprog, isInterruptible]

/-- Theorem 2 (Interruption closes Scope & drains ALL LIFO finalizers):
    When an interruptible fiber is interrupted, its attached `Scope` is closed,
    has zero pending finalizers, and executes every registered finalizer in LIFO order. -/
theorem interrupt_closes_fiber_scope
    (st : ConcurrencyState) (f : FiberCB) (byId : FiberId)
    (hmem : f ∈ st.fibers)
    (hfind : findFiber st.fibers f.id = some f)
    (hrun : f.status = .running)
    (hpend : f.pendingInterrupt = some byId)
    (hint : isInterruptible f.mask = true)
    (hopen : f.scope.closed = false) :
    ∃ f' ∈ (stepConcurrency st (.tick f.id)).fibers,
      f'.id = f.id
      ∧ f'.status = .completed (.Failure (Cause.interrupt byId))
      ∧ f'.scope.closed = true
      ∧ f'.scope.finalizers = []
      ∧ f'.scope.executed = f.scope.executed ++ f.scope.finalizers.map (·.id) := by
  simp only [stepConcurrency, hfind, hrun, hpend, hint, ↓reduceIte, completeFiber]
  let f1 : FiberCB := {
    f with
    program := [],
    scope := Scope.close f.scope,
    status := .completed (.Failure (Cause.interrupt byId))
  }
  have hf1_mem : f1 ∈ mapFiber st.fibers f.id (fun x =>
      { x with program := [], scope := Scope.close x.scope,
               status := .completed (.Failure (Cause.interrupt byId)) }) := by
    unfold mapFiber
    rw [List.mem_map]
    refine ⟨f, hmem, ?_⟩
    simp [f1]
  refine ⟨f1, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold signalChildren
    rw [List.mem_map]
    refine ⟨f1, hf1_mem, ?_⟩
    simp [f1]
  · simp [f1, Scope.close, hopen]
  · simp [f1, Scope.close, hopen]
  · simp [f1, Scope.close, hopen]

/-- Theorem 3 (`Deferred` blocking & wakeup soundness). -/
theorem awaitDeferred_blocks_when_pending
    (st : ConcurrencyState) (f : FiberCB) (did : Nat) (rest : List Instr)
    (hfind : findFiber st.fibers f.id = some f)
    (hrun : f.status = .running)
    (hpend : f.pendingInterrupt = none)
    (hprog : f.program = .awaitDeferred did :: rest)
    (hdef : st.deferreds did = .pending) :
    stepConcurrency st (.tick f.id) = st := by
  simp [stepConcurrency, stepConcurrency.stepRunningInstr, hfind, hrun, hpend, hprog, hdef, Deferred.poll]

theorem awaitDeferred_unblocks_when_completed
    (st : ConcurrencyState) (f : FiberCB) (did : Nat) (val : Int) (rest : List Instr)
    (hmem : f ∈ st.fibers)
    (hfind : findFiber st.fibers f.id = some f)
    (hrun : f.status = .running)
    (hpend : f.pendingInterrupt = none)
    (hprog : f.program = .awaitDeferred did :: rest)
    (hdef : st.deferreds did = .completed (.Success val)) :
    ∃ f' ∈ (stepConcurrency st (.tick f.id)).fibers, f'.id = f.id ∧ f'.program = rest := by
  simp only [stepConcurrency, stepConcurrency.stepRunningInstr, hfind, hrun, hpend, hprog, hdef, Deferred.poll]
  refine ⟨{ f with program := rest }, ?_, rfl, rfl⟩
  unfold mapFiber
  rw [List.mem_map]
  refine ⟨f, hmem, ?_⟩
  simp

/-- Theorem 4 (Dynamic `fork` supervision). -/
theorem fork_creates_supervised_child
    (st : ConcurrencyState) (f : FiberCB) (childBody restProg : List Instr)
    (hfind : findFiber st.fibers f.id = some f)
    (hrun : f.status = .running)
    (hpend : f.pendingInterrupt = none)
    (hprog : f.program = .fork childBody :: restProg) :
    let st' := stepConcurrency st (.tick f.id)
    st'.nextId = st.nextId + 1
    ∧ ∃ child ∈ st'.fibers, child.id = st.nextId ∧ child.parent = some f.id ∧ child.daemon = false := by
  simp only [stepConcurrency, stepConcurrency.stepRunningInstr, hfind, hrun, hpend, hprog]
  refine ⟨trivial, ?_⟩
  refine ⟨{
    id := st.nextId,
    parent := some f.id,
    daemon := false,
    mask := f.mask,
    pendingInterrupt := none,
    scope := Scope.make,
    program := childBody,
    status := .running
  }, by simp, rfl, rfl, rfl⟩

/-- Theorem 5 (`forkDaemon` escapes parent supervision). -/
theorem daemon_immune_to_parent_supervision
    (fibers : List FiberCB) (parentId : FiberId) (d : FiberCB)
    (hd : d ∈ fibers) (hdaemon : d.daemon = true) :
    d ∈ signalChildren fibers parentId := by
  unfold signalChildren
  rw [List.mem_map]
  refine ⟨d, hd, ?_⟩
  simp [hdaemon]

/-- Theorem 6 (Supervision interrupts running non-daemon children). -/
theorem supervision_signals_running_children
    (fibers : List FiberCB) (parentId : FiberId) (c : FiberCB)
    (hc : c ∈ fibers) (hpar : c.parent = some parentId)
    (hnd : c.daemon = false) (hrun : c.status = .running) :
    ∃ c' ∈ signalChildren fibers parentId, c'.id = c.id ∧ c'.pendingInterrupt.isSome = true := by
  unfold signalChildren
  refine ⟨{ c with pendingInterrupt := c.pendingInterrupt.orElse (fun _ => some parentId) }, ?_, rfl, ?_⟩
  · rw [List.mem_map]
    refine ⟨c, hc, ?_⟩
    simp [hpar, hnd, hrun]
  · cases c.pendingInterrupt <;> simp [Option.orElse]

private theorem stepRunningInstr_nextId_le (st : ConcurrencyState) (f : FiberCB) :
    st.nextId ≤ (stepConcurrency.stepRunningInstr st f).nextId := by
  unfold stepConcurrency.stepRunningInstr
  cases hprog : f.program with
  | nil => simp [completeFiber]
  | cons instr rest =>
    cases instr with
    | fork _ => simp
    | forkDaemon _ => simp
    | interrupt _ => simp
    | enterUninterruptible => simp
    | enterInterruptible => simp
    | exitMask => simp
    | addFinalizer _ => simp
    | completeDeferred _ _ => simp
    | awaitDeferred did =>
      dsimp only
      cases hp : Deferred.poll (st.deferreds did) with
      | none => simp
      | some ex => cases ex <;> simp [completeFiber]
    | failWith _ => simp [completeFiber]
    | emit _ => simp
    | done => simp [completeFiber]
    | join targetId =>
      dsimp only
      cases hfind : findFiber st.fibers targetId with
      | none => simp
      | some t =>
        cases hst : t.status with
        | running => simp [hst]
        | completed ex => cases ex <;> simp [hst, completeFiber]

private theorem stepConcurrency_nextId_le (st : ConcurrencyState) (act : ConcurrencyAction) :
    st.nextId ≤ (stepConcurrency st act).nextId := by
  cases act with
  | tick fid =>
    unfold stepConcurrency
    dsimp only
    cases hfind : findFiber st.fibers fid with
    | none => simp
    | some f =>
      cases hst : f.status with
      | completed _ => simp [hst]
      | running =>
        cases hpend : f.pendingInterrupt with
        | none =>
          simp only [hst, hpend]
          exact stepRunningInstr_nextId_le st f
        | some byId =>
          cases hint : isInterruptible f.mask with
          | true => simp [hst, hpend, hint, completeFiber]
          | false =>
            simp only [hst, hpend, hint, Bool.false_eq_true, ↓reduceIte]
            exact stepRunningInstr_nextId_le st f

/-- Theorem 7 (Global FiberId Monotonicity across ALL schedules). -/
theorem nextId_monotone_across_all_schedules
    (st : ConcurrencyState) (sched : List ConcurrencyAction) :
    st.nextId ≤ (runConcurrency st sched).nextId := by
  induction sched generalizing st with
  | nil => exact Nat.le_refl _
  | cons act rest ih =>
    simp only [runConcurrency, List.foldl_cons]
    exact Nat.le_trans (stepConcurrency_nextId_le st act) (ih (stepConcurrency st act))

end FelsenEffect.Core
