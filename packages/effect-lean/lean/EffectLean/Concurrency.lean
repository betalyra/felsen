import EffectLean.Cause

namespace EffectLean.Core

abbrev FiberId := Nat

/-- Interruptibility mask stack: top of stack determines current interruptibility
    (empty stack defaults to interruptible = `true`).
    Supports nested `Effect.uninterruptibleMask` (`false :: mask`) and `restore` (`true :: mask`). -/
def isInterruptible : List Bool → Bool
  | [] => true
  | b :: _ => b

/-- Structured concurrency instructions for Effect fibers. -/
inductive Instr where
  | fork (childBody : List Instr)
  | forkDaemon (childBody : List Instr)
  | join (target : FiberId)
  | interrupt (target : FiberId)
  | enterUninterruptible
  | enterInterruptible
  | exitMask
  | failWith (err : String)
  | emit (ev : String)
  | done
  deriving Repr

/-- Lifecycle status of a fiber. -/
inductive FiberStatus where
  | running
  | completed (exit : CoreExit String Unit)
  deriving Repr, DecidableEq

/-- Full fiber control block with parent supervision link, daemon flag,
    nested interruptibility mask stack, and pending interruption signal. -/
structure FiberCB where
  id : FiberId
  parent : Option FiberId
  daemon : Bool
  mask : List Bool
  pendingInterrupt : Option FiberId
  program : List Instr
  status : FiberStatus
  deriving Repr

/-- Multi-fiber structured concurrency machine state. -/
structure ConcurrencyState where
  nextId : FiberId
  fibers : List FiberCB
  log : List String
  deriving Repr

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

/-- Complete fiber `fid` with `exit` and notify its supervised children. -/
def completeFiber (st : ConcurrencyState) (fid : FiberId) (exit : CoreExit String Unit) :
    ConcurrencyState :=
  let fibers1 := mapFiber st.fibers fid (fun f => { f with program := [], status := .completed exit })
  let fibers2 := signalChildren fibers1 fid
  { st with fibers := fibers2 }

/-- Execute one small step of fiber `fid` under Effect's structured concurrency semantics. -/
def stepConcurrency (st : ConcurrencyState) (act : ConcurrencyAction) : ConcurrencyState :=
  match act with
  | .tick fid =>
    match findFiber st.fibers fid with
    | none => st
    | some f =>
      match f.status with
      | .completed _ => st
      | .running =>
        -- 1. Check deferred interruption ONLY when currently interruptible!
        match f.pendingInterrupt with
        | some byId =>
          if isInterruptible f.mask then
            completeFiber st fid (.failure (.interrupt byId))
          else
            -- Uninterruptible region: defer interruption and execute next instruction
            stepRunningInstr st f
        | none =>
          stepRunningInstr st f
where
  stepRunningInstr (st : ConcurrencyState) (f : FiberCB) : ConcurrencyState :=
    match f.program with
    | [] => completeFiber st f.id (.succeed ())
    | .done :: _ => completeFiber st f.id (.succeed ())
    | .failWith err :: _ => completeFiber st f.id (.failure (.fail err))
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
    | .fork childBody :: rest =>
      let childId := st.nextId
      let child : FiberCB := {
        id := childId,
        parent := some f.id,
        daemon := false,
        mask := f.mask,
        pendingInterrupt := none,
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
        | .running => st -- still blocked waiting for `targetId`
        | .completed (.succeed ()) =>
          { st with fibers := mapFiber st.fibers f.id (fun x => { x with program := rest }) }
        | .completed (.failure c) =>
          completeFiber st f.id (.failure c)
      | none => st

def runConcurrency (st : ConcurrencyState) (sched : List ConcurrencyAction) : ConcurrencyState :=
  sched.foldl stepConcurrency st

-- ============================================================================
-- Structured Concurrency Theorems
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

/-- Theorem 2 (Interruptible honors pending interruption):
    When a running fiber is interruptible and has `pendingInterrupt = some byId`,
    stepping it completes it with `Cause.interrupt byId`. -/
theorem interruptible_honors_pending_interrupt
    (st : ConcurrencyState) (f : FiberCB) (byId : FiberId)
    (hfind : findFiber st.fibers f.id = some f)
    (hrun : f.status = .running)
    (hpend : f.pendingInterrupt = some byId)
    (hint : isInterruptible f.mask = true) :
    stepConcurrency st (.tick f.id) = completeFiber st f.id (.failure (.interrupt byId)) := by
  simp [stepConcurrency, hfind, hrun, hpend, hint]

/-- Theorem 3 (Dynamic `fork` supervision):
    Forking a child fiber allocates `st.nextId`, increments `nextId` by 1, and attaches
    a supervised (`parent = some f.id`, `daemon = false`) child to the fiber table. -/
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
    program := childBody,
    status := .running
  }, by simp, rfl, rfl, rfl⟩

/-- Theorem 4 (`forkDaemon` escapes parent supervision):
    `signalChildren` NEVER signals a daemon fiber (`daemon = true`) when any parent exits. -/
theorem daemon_immune_to_parent_supervision
    (fibers : List FiberCB) (parentId : FiberId) (d : FiberCB)
    (hd : d ∈ fibers) (hdaemon : d.daemon = true) :
    d ∈ signalChildren fibers parentId := by
  unfold signalChildren
  rw [List.mem_map]
  refine ⟨d, hd, ?_⟩
  simp [hdaemon]

/-- Theorem 5 (Supervision interrupts running non-daemon children):
    Every running non-daemon child of `parentId` has `pendingInterrupt.isSome = true`
    after `signalChildren fibers parentId`. -/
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

/-- Helper: single step never decreases `nextId`. -/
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

/-- Theorem 6 (Global FiberId Monotonicity across ALL schedules):
    Across any finite interleaving `sched`, `nextId` never decreases (IDs are never reused). -/
theorem nextId_monotone_across_all_schedules
    (st : ConcurrencyState) (sched : List ConcurrencyAction) :
    st.nextId ≤ (runConcurrency st sched).nextId := by
  induction sched generalizing st with
  | nil => exact Nat.le_refl _
  | cons act rest ih =>
    simp only [runConcurrency, List.foldl_cons]
    exact Nat.le_trans (stepConcurrency_nextId_le st act) (ih (stepConcurrency st act))

end EffectLean.Core
