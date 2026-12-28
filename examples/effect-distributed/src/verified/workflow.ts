import { Effect } from "effect";

export type WorkflowStatus =
  | { readonly _tag: "Running" }
  | { readonly _tag: "Compensating" }
  | { readonly _tag: "Completed" }
  | { readonly _tag: "RolledBack" };

export type WorkflowEvent =
  | { readonly _tag: "RunActivity"; readonly activityId: string }
  | { readonly _tag: "FailWorkflow" }
  | { readonly _tag: "CompensateAll" }
  | { readonly _tag: "CompleteWorkflow" };

export type WorkflowError =
  | { readonly _tag: "InvalidTransition" };

export interface WorkflowState {
  readonly status: WorkflowStatus;
  readonly completedIds: ReadonlyArray<string>;
  readonly compensatedIds: ReadonlyArray<string>;
  readonly executionCount: bigint;
}

export function initialWorkflowState(): WorkflowState {
  return {
    status: { _tag: "Running" },
    completedIds: [],
    compensatedIds: [],
    executionCount: 0n,
  };
}

export function stepWorkflow(
  state: WorkflowState,
  event: WorkflowEvent,
): Effect.Effect<WorkflowState, WorkflowError> {
  switch (event._tag) {
    case "RunActivity":
      switch (state.status._tag) {
        case "Running": {
          const alreadyDone = new Set(state.completedIds);
          if (alreadyDone.has(event.activityId)) {
            return Effect.succeed(state);
          }
          return Effect.succeed({
            status: { _tag: "Running" },
            completedIds: [event.activityId, ...state.completedIds],
            compensatedIds: state.compensatedIds,
            executionCount: state.executionCount + 1n,
          });
        }
        case "Compensating":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "Completed":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "RolledBack":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
      }
    case "FailWorkflow":
      switch (state.status._tag) {
        case "Running":
          return Effect.succeed({
            status: { _tag: "Compensating" },
            completedIds: state.completedIds,
            compensatedIds: state.compensatedIds,
            executionCount: state.executionCount,
          });
        case "Compensating":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "Completed":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "RolledBack":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
      }
    case "CompensateAll":
      switch (state.status._tag) {
        case "Compensating":
          return Effect.succeed({
            status: { _tag: "RolledBack" },
            completedIds: [],
            compensatedIds: state.completedIds,
            executionCount: state.executionCount,
          });
        case "Running":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "Completed":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "RolledBack":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
      }
    case "CompleteWorkflow":
      switch (state.status._tag) {
        case "Running":
          return Effect.succeed({
            status: { _tag: "Completed" },
            completedIds: state.completedIds,
            compensatedIds: state.compensatedIds,
            executionCount: state.executionCount,
          });
        case "Compensating":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "Completed":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
        case "RolledBack":
          return Effect.fail<WorkflowError>({ _tag: "InvalidTransition" });
      }
  }
}
