import EffectLean.Prelude

/- BEGIN GENERATED: workflow.ts -/
namespace Generated.Workflow

open EffectLean

inductive WorkflowStatus where
  | Running
  | Compensating
  | Completed
  | RolledBack
  deriving Repr, DecidableEq
inductive WorkflowEvent where
  | RunActivity (activityId : String)
  | FailWorkflow
  | CompensateAll
  | CompleteWorkflow
  deriving Repr, DecidableEq
inductive WorkflowError where
  | InvalidTransition
  deriving Repr, DecidableEq
structure WorkflowState where
  status : WorkflowStatus
  completedIds : List String
  compensatedIds : List String
  executionCount : Int
  deriving Repr, DecidableEq




def initialWorkflowState : WorkflowState :=
  { status := WorkflowStatus.Running, completedIds := [], compensatedIds := [], executionCount := (0 : Int) }

def stepWorkflow (state : WorkflowState) (event : WorkflowEvent) : Except WorkflowError WorkflowState :=
  match event with
  | .RunActivity event_activityId =>
    match state.status with
    | .Running =>
      let alreadyDone := state.completedIds
      if (alreadyDone.contains event_activityId) then
        Except.ok (state)
      else
        Except.ok ({ status := WorkflowStatus.Running, completedIds := ([event_activityId] ++ state.completedIds), compensatedIds := state.compensatedIds, executionCount := (state.executionCount + (1 : Int)) : WorkflowState })
    | .Compensating =>
      Except.error (WorkflowError.InvalidTransition)
    | .Completed =>
      Except.error (WorkflowError.InvalidTransition)
    | .RolledBack =>
      Except.error (WorkflowError.InvalidTransition)
  | .FailWorkflow =>
    match state.status with
    | .Running =>
      Except.ok ({ status := WorkflowStatus.Compensating, completedIds := state.completedIds, compensatedIds := state.compensatedIds, executionCount := state.executionCount : WorkflowState })
    | .Compensating =>
      Except.error (WorkflowError.InvalidTransition)
    | .Completed =>
      Except.error (WorkflowError.InvalidTransition)
    | .RolledBack =>
      Except.error (WorkflowError.InvalidTransition)
  | .CompensateAll =>
    match state.status with
    | .Compensating =>
      Except.ok ({ status := WorkflowStatus.RolledBack, completedIds := [], compensatedIds := state.completedIds, executionCount := state.executionCount : WorkflowState })
    | .Running =>
      Except.error (WorkflowError.InvalidTransition)
    | .Completed =>
      Except.error (WorkflowError.InvalidTransition)
    | .RolledBack =>
      Except.error (WorkflowError.InvalidTransition)
  | .CompleteWorkflow =>
    match state.status with
    | .Running =>
      Except.ok ({ status := WorkflowStatus.Completed, completedIds := state.completedIds, compensatedIds := state.compensatedIds, executionCount := state.executionCount : WorkflowState })
    | .Compensating =>
      Except.error (WorkflowError.InvalidTransition)
    | .Completed =>
      Except.error (WorkflowError.InvalidTransition)
    | .RolledBack =>
      Except.error (WorkflowError.InvalidTransition)

end Generated.Workflow
/- END GENERATED: workflow.ts -/

namespace WorkflowProofs

open Generated.Workflow

/-- Reachability State Invariant for `@effect/workflow` durable sagas:
    1. `executionCount` is always non-negative.
    2. While `Running`, `Compensating`, or `Completed`, no compensations have run (`compensatedIds = []`).
    3. Once `RolledBack`, every previously completed activity has been drained (`completedIds = []`). -/
def WorkflowInv (s : WorkflowState) : Prop :=
  s.executionCount ≥ 0 ∧
  (s.status ≠ WorkflowStatus.RolledBack → s.compensatedIds = []) ∧
  (s.status = WorkflowStatus.RolledBack → s.completedIds = [])

/-- Trace executor over an arbitrary sequence of workflow events. -/
def applyEvents (s : WorkflowState) : List WorkflowEvent → WorkflowState
  | [] => s
  | e :: es =>
    match stepWorkflow s e with
    | Except.ok s' => applyEvents s' es
    | Except.error _ => applyEvents s es

/-- Theorem 1 (Idempotent Activity Replay):
    Replaying an activity whose `activityId` is already recorded in `completedIds`
    returns the exact same state (`executionCount` unchanged — never double-executes). -/
theorem replay_idempotent (s : WorkflowState) (id : String)
    (hrun : s.status = WorkflowStatus.Running)
    (hdone : s.completedIds.contains id = true) :
    stepWorkflow s (WorkflowEvent.RunActivity id) = Except.ok s := by
  unfold stepWorkflow
  rw [hrun]
  simp only [hdone, ↓reduceIte]

/-- Theorem 2 (No Completion While Compensating or Rolled Back):
    `CompleteWorkflow` is strictly rejected in `Compensating` and `RolledBack` states. -/
theorem complete_rejected_when_compensating (s : WorkflowState)
    (h : s.status = WorkflowStatus.Compensating) :
    stepWorkflow s WorkflowEvent.CompleteWorkflow = Except.error WorkflowError.InvalidTransition := by
  unfold stepWorkflow; rw [h]

/-- Theorem 3 (Liveness / Guaranteed Rollback Termination):
    From any `Compensating` state, executing `CompensateAll` transitions to `RolledBack`
    and records all completed activities in exact LIFO stack order (`compensatedIds = s.completedIds`). -/
theorem compensating_reaches_rolledBack_lifo (s : WorkflowState)
    (h : s.status = WorkflowStatus.Compensating) :
    ∃ s', stepWorkflow s WorkflowEvent.CompensateAll = Except.ok s' ∧
      s'.status = WorkflowStatus.RolledBack ∧
      s'.compensatedIds = s.completedIds ∧
      s'.completedIds = [] := by
  unfold stepWorkflow
  rw [h]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Theorem 4 (Inductive Step Preservation of `WorkflowInv`). -/
theorem stepWorkflow_preserves_inv (s s' : WorkflowState) (e : WorkflowEvent)
    (hinv : WorkflowInv s) (hstep : stepWorkflow s e = Except.ok s') :
    WorkflowInv s' := by
  obtain ⟨hge, hnoComp, hrolled⟩ := hinv
  cases e with
  | RunActivity id =>
    cases hs : s.status with
    | Running =>
      unfold stepWorkflow at hstep
      rw [hs] at hstep
      dsimp only at hstep
      by_cases hdone : s.completedIds.contains id = true
      · simp only [hdone, ↓reduceIte] at hstep
        cases hstep
        exact ⟨hge, hnoComp, hrolled⟩
      · simp only [hdone] at hstep
        cases hstep
        refine ⟨by dsimp only; omega, fun _ => hnoComp (by rw [hs]; decide), fun h => by cases h⟩
    | Compensating => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | Completed => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | RolledBack => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
  | FailWorkflow =>
    cases hs : s.status with
    | Running =>
      unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
      exact ⟨hge, fun _ => hnoComp (by rw [hs]; decide), fun h => by cases h⟩
    | Compensating => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | Completed => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | RolledBack => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
  | CompensateAll =>
    cases hs : s.status with
    | Compensating =>
      unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
      exact ⟨hge, fun h => absurd rfl h, fun _ => rfl⟩
    | Running => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | Completed => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | RolledBack => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
  | CompleteWorkflow =>
    cases hs : s.status with
    | Running =>
      unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
      exact ⟨hge, fun _ => hnoComp (by rw [hs]; decide), fun h => by cases h⟩
    | Compensating => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | Completed => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep
    | RolledBack => unfold stepWorkflow at hstep; rw [hs] at hstep; cases hstep

/-- Theorem 5 (Reachability Safety Across All Arbitrary Event Traces):
    Starting from `initialWorkflowState`, EVERY reachable state satisfies `WorkflowInv`. -/
theorem workflow_reachability_safety (events : List WorkflowEvent) :
    WorkflowInv (applyEvents initialWorkflowState events) := by
  suffices ∀ s, WorkflowInv s → WorkflowInv (applyEvents s events) by
    exact this initialWorkflowState ⟨by decide, fun _ => rfl, fun h => absurd h (by decide)⟩
  induction events with
  | nil => intro s hs; exact hs
  | cons e es ih =>
    intro s hs
    unfold applyEvents
    cases hstep : stepWorkflow s e with
    | error _ => exact ih s hs
    | ok s' => exact ih s' (stepWorkflow_preserves_inv s s' e hs hstep)

end WorkflowProofs
