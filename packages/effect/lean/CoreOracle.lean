import FelsenEffect.Concurrency
import FelsenEffect.Scope
import FelsenEffect.Sync
import FelsenEffect.ScheduleLayer
import FelsenEffect.Stream
import FelsenEffect.LayerDAG
import FelsenEffect.Cache
import FelsenEffect.FiberRef

open FelsenEffect.Core

def runScopeTrace (ops : List String) : String :=
  let final := ops.foldl (fun s tok =>
    match tok.splitOn ":" with
    | ["add", id] => Scope.addFinalizer s ⟨id⟩
    | ["close"] => Scope.close s
    | _ => s) Scope.make
  let execStr := String.intercalate "," final.executed
  s!"closed:{final.closed}|exec:{execStr}"

def runQueueTrace (cap : Nat) (ops : List String) : String :=
  let (_, outs) := ops.foldl (fun (acc : BoundedQueue Int × List String) tok =>
    let (q, log) := acc
    match tok.splitOn ":" with
    | ["offer", raw] =>
      match raw.toInt? with
      | some v =>
        let (ok, q') := BoundedQueue.offer q v
        (q', log ++ [toString ok])
      | none => (q, log ++ ["err"])
    | ["take"] =>
      let (res, q') := BoundedQueue.take q
      let out := match res with | some v => s!"some:{v}" | none => "none"
      (q', log ++ [out])
    | _ => (q, log)) (BoundedQueue.make cap, [])
  String.intercalate "," outs

def runDeferredTrace (ops : List String) : String :=
  let (_, outs) := ops.foldl (fun (acc : DeferredState String Int × List String) tok =>
    let (d, log) := acc
    match tok.splitOn ":" with
    | ["complete", raw] =>
      match raw.toInt? with
      | some v =>
        let (ok, d') := Deferred.complete d (.Success v)
        (d', log ++ [toString ok])
      | none => (d, log ++ ["err"])
    | ["poll"] =>
      let out := match Deferred.poll d with
        | some (.Success v) => s!"some:{v}"
        | _ => "none"
      (d, log ++ [out])
    | _ => (d, log)) (Deferred.make, [])
  String.intercalate "," outs

def runSemaphoreTrace (maxP : Nat) (ops : List String) : String :=
  let (_, outs) := ops.foldl (fun (acc : Semaphore × List String) tok =>
    let (s, log) := acc
    match tok.splitOn ":" with
    | ["acq", raw] =>
      match raw.toNat? with
      | some n =>
        let (ok, s') := Semaphore.tryAcquire s n
        (s', log ++ [toString ok])
      | none => (s, log ++ ["err"])
    | ["rel", raw] =>
      match raw.toNat? with
      | some n =>
        let s' := Semaphore.release s n
        (s', log ++ [toString s'.available])
      | none => (s, log ++ ["err"])
    | _ => (s, log)) (Semaphore.make maxP, [])
  String.intercalate "," outs

def runScheduleRecurs (n : Nat) : Nat :=
  let rec go (k fuel : Nat) : Nat :=
    match fuel with
    | 0 => k
    | fuel' + 1 =>
      match Schedule.nextDelay (.recurs n) k with
      | some _ => go (k + 1) fuel'
      | none => k
  go 0 (n + 5)

def runConcurrencyScenario (kind : String) (arg : String) : String :=
  match kind with
  | "uninterruptible" =>
    -- Fiber 0 registers finalizer, enters uninterruptible, gets interrupted by Fiber 1,
    -- emits `arg` inside uninterruptible region, exits mask, then honors interruption & runs finalizer.
    let f0 : FiberCB := {
      id := 0, parent := none, daemon := false, mask := [], pendingInterrupt := none,
      scope := Scope.make,
      program := [.addFinalizer "fin", .enterUninterruptible, .emit arg, .exitMask, .emit "after"],
      status := .running
    }
    let f1 : FiberCB := {
      id := 1, parent := none, daemon := false, mask := [], pendingInterrupt := none,
      scope := Scope.make,
      program := [.interrupt 0, .done],
      status := .running
    }
    let init : ConcurrencyState := { nextId := 2, fibers := [f0, f1] }
    let sched : List ConcurrencyAction := [.tick 0, .tick 0, .tick 1, .tick 0, .tick 0, .tick 0]
    let final := runConcurrency init sched
    let finRan := match findFiber final.fibers 0 with
      | some f => f.scope.executed.contains "fin"
      | none => false
    let emitted := String.intercalate "," final.log
    s!"log:{emitted}|fin:{finRan}"
  | "supervision" =>
    let isDaemon := arg == "true"
    let forkInstr := if isDaemon then Instr.forkDaemon [.emit "child"] else Instr.fork [.emit "child"]
    let f0 : FiberCB := {
      id := 0, parent := none, daemon := false, mask := [], pendingInterrupt := none,
      scope := Scope.make,
      program := [forkInstr, .done],
      status := .running
    }
    let init : ConcurrencyState := { nextId := 1, fibers := [f0] }
    let final := runConcurrency init [.tick 0, .tick 0]
    let childSignaled := match findFiber final.fibers 1 with
      | some c => c.pendingInterrupt.isSome
      | none => false
    s!"signaled:{childSignaled}"
  | _ => "unknown_scenario"

def runStreamScenario (vals : List Int) (takeN : Nat) : String :=
  let s := Stream.take takeN (Stream.ensuring "s_fin" (Stream.filter (fun x => x ≥ 0) (Stream.map (fun x => x + 1) (Stream.fromList vals))))
  let (elems, fins) := Stream.runCollect s
  let elemsStr := String.intercalate "," (elems.map toString)
  let finsStr := String.intercalate "," fins
  s!"elems:{elemsStr}|fins:{finsStr}"

def runLayerDagScenario (failD : Bool) : String :=
  let res := LayerDAG.build (LayerDAG.diamondGraph failD) "D"
  let finalScope := if res.failedAt.isSome then res.scope else Scope.close res.scope
  let acqStr := String.intercalate "," res.acquiredLog
  let relStr := String.intercalate "," finalScope.executed
  s!"acq:{acqStr}|rel:{relStr}|failed:{res.failedAt.isSome}"

def runCacheScenario (cap : Nat) (ops : List String) : String :=
  let (finalCache, outs) := ops.foldl (fun (acc : BoundedCache String Int × List String) tok =>
    let (c, log) := acc
    match tok.splitOn ":" with
    | ["get", k] =>
      let (v, c') := Cache.get c k 0 (fun key => Int.ofNat key.length)
      (c', log ++ [s!"{v}"])
    | ["inv", k] =>
      (Cache.invalidate c k, log)
    | _ => (c, log)) (Cache.make cap 1000, [])
  s!"outs:{String.intercalate "," outs}|misses:{finalCache.missCount}"

def runFiberRefScenario (initVal localVal : Int) : String :=
  let env0 := FiberRef.set (FiberRef.empty 0) "req" initVal
  let (parentEnv, childEnv0) := FiberRef.forkEnv env0
  let childEnv1 := FiberRef.set childEnv0 "req" localVal
  let (localSeen, afterLocal) := FiberRef.locally "req" localVal
    (fun e => (Except.ok (FiberRef.get e "req"), e)) parentEnv
  let seenVal := match localSeen with | Except.ok v => v | Except.error (_ : Unit) => -1
  s!"child:{FiberRef.get childEnv1 "req"}|parent:{FiberRef.get parentEnv "req"}|local:{seenVal}|restored:{FiberRef.get afterLocal "req"}"

def runUninterruptibleMaskScenario (outerInterruptible : Bool) : String :=
  let insideMask := InterruptMask.enterUninterruptible outerInterruptible
  let insideRestore := InterruptMask.restore outerInterruptible insideMask
  s!"inside:{insideMask}|restored:{insideRestore}"

def evalCoreLine (line : String) : String :=
  match line.trimAscii.toString.splitOn "|" with
  | ["scope", opsStr] =>
    let ops := if opsStr.isEmpty then [] else opsStr.splitOn ","
    runScopeTrace ops
  | ["queue", capStr, opsStr] =>
    let cap := capStr.toNat?.getD 0
    let ops := if opsStr.isEmpty then [] else opsStr.splitOn ","
    runQueueTrace cap ops
  | ["deferred", opsStr] =>
    let ops := if opsStr.isEmpty then [] else opsStr.splitOn ","
    runDeferredTrace ops
  | ["semaphore", maxStr, opsStr] =>
    let maxP := maxStr.toNat?.getD 0
    let ops := if opsStr.isEmpty then [] else opsStr.splitOn ","
    runSemaphoreTrace maxP ops
  | ["schedule_recurs", nStr] =>
    let n := nStr.toNat?.getD 0
    toString (runScheduleRecurs n)
  | ["concurrency", kind, arg] =>
    runConcurrencyScenario kind arg
  | ["stream", valsStr, takeStr] =>
    let vals := if valsStr.isEmpty then [] else (valsStr.splitOn ",").filterMap String.toInt?
    let takeN := takeStr.toNat?.getD 0
    runStreamScenario vals takeN
  | ["layer_dag", failStr] =>
    runLayerDagScenario (failStr == "true")
  | ["cache", capStr, opsStr] =>
    let cap := capStr.toNat?.getD 0
    let ops := if opsStr.isEmpty then [] else opsStr.splitOn ","
    runCacheScenario cap ops
  | ["fiber_ref", initStr, localStr] =>
    let initVal := initStr.toInt?.getD 0
    let localVal := localStr.toInt?.getD 0
    runFiberRefScenario initVal localVal
  | ["uninterruptible_mask", outerStr] =>
    runUninterruptibleMaskScenario (outerStr == "true")
  | _ => "parse_error"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      IO.println s!"out:{evalCoreLine trimmed}"
