/**
 * Dogfooding `@felsen/*` on `@effect-uai/core`'s `HistoryCheck` module
 * (`/Users/janschulte/code/effect-uai/packages/core/src/tool/HistoryCheck.ts`).
 *
 * LLM providers reject requests when a `ToolCall` (`function_call`) has no
 * matching `ToolCallOutput` (`function_call_output`) by `call_id`.
 */

export type HistoryItem =
  | { readonly _tag: "Message"; readonly text: string }
  | { readonly _tag: "ToolCall"; readonly call_id: string; readonly name: string }
  | { readonly _tag: "ToolCallOutput"; readonly call_id: string; readonly output: string };

export function isToolCall(item: HistoryItem): boolean {
  switch (item._tag) {
    case "ToolCall":
      return true;
    case "Message":
      return false;
    case "ToolCallOutput":
      return false;
  }
}

export function isToolCallOutput(item: HistoryItem): boolean {
  switch (item._tag) {
    case "ToolCallOutput":
      return true;
    case "Message":
      return false;
    case "ToolCall":
      return false;
  }
}

export function itemCallId(item: HistoryItem): string {
  switch (item._tag) {
    case "ToolCall":
      return item.call_id;
    case "ToolCallOutput":
      return item.call_id;
    case "Message":
      return "";
  }
}

/** Every `ToolCall` in `history` without a matching `ToolCallOutput` (by `call_id`). */
export function findUnansweredCalls(
  history: ReadonlyArray<HistoryItem>,
): ReadonlyArray<HistoryItem> {
  const answered = new Set(history.filter(isToolCallOutput).map(itemCallId));
  return history.filter(isToolCall).filter((c) => !answered.has(itemCallId(c)));
}

export function isReconciled(history: ReadonlyArray<HistoryItem>): boolean {
  return findUnansweredCalls(history).length === 0;
}

/** Build a synthetic `Cancelled` output for every unanswered `ToolCall`. */
export function cancelAllPending(
  history: ReadonlyArray<HistoryItem>,
  reason: string,
): ReadonlyArray<HistoryItem> {
  return findUnansweredCalls(history).map((call) => ({
    _tag: "ToolCallOutput",
    call_id: itemCallId(call),
    output: reason,
  }));
}

/** Append cancellation outputs for all unanswered calls before the next model request. */
export function reconcileHistory(
  history: ReadonlyArray<HistoryItem>,
  reason: string,
): ReadonlyArray<HistoryItem> {
  return [...history, ...cancelAllPending(history, reason)];
}
