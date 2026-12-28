import { Arbitrary, Effect, Schema } from "effect";
import { describe, expect, it } from "vitest";
import {
  cancelAllPending,
  findUnansweredCalls,
  type HistoryItem,
  isReconciled,
  reconcileHistory,
} from "../src/verified/history-check.js";

describe("@effect-uai/core HistoryCheck verified invariants", () => {
  it("reconciles any arbitrary history with orphaned or duplicate tool calls", () => {
    const idSchema = Schema.Literals(["c1", "c2", "c3", "c4"]);
    const itemSchema = Schema.Union([
      Schema.TaggedStruct("Message", { text: Schema.Literals(["hi", "ok"]) }),
      Schema.TaggedStruct("ToolCall", { call_id: idSchema, name: Schema.Literals(["search", "pay"]) }),
      Schema.TaggedStruct("ToolCallOutput", { call_id: idSchema, output: Schema.Literals(["done", "err"]) }),
    ]);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(Schema.Array(itemSchema));
    const histories = Effect.runSync(
      // @effect-diagnostics-next-line unstableApiUsage:off
      Arbitrary.sampleEffect(arb, { count: 100, seed: 42 }),
    );

    for (const history of histories) {
      const reconciled = reconcileHistory(history, "Cancelled before running");
      expect(isReconciled(reconciled)).toBe(true);
      expect(findUnansweredCalls(reconciled)).toEqual([]);
      expect(cancelAllPending(reconciled, "Cancelled")).toEqual([]);
    }
  });

  it("leaves already-reconciled histories untouched", () => {
    const clean: ReadonlyArray<HistoryItem> = [
      { _tag: "Message", text: "hi" },
      { _tag: "ToolCall", call_id: "c1", name: "search" },
      { _tag: "ToolCallOutput", call_id: "c1", output: "ok" },
    ];
    expect(isReconciled(clean)).toBe(true);
    expect(reconcileHistory(clean, "cancelled")).toEqual(clean);
  });
});
