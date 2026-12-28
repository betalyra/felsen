import { findCounterexample } from "@tslean/core";
import { Effect, Schema } from "effect";
import { describe, expect, it } from "vitest";
import {
  assignShardFast,
  assignShardSpec,
  shardForEntity,
} from "../src/verified/cluster.js";
import { initialWorkflowState, stepWorkflow } from "../src/verified/workflow.js";

describe("@effect/workflow & @effect/cluster verified modules + counterexample shrinking", () => {
  it("enforces idempotent replay and LIFO rollback in workflow", () => {
    const s0 = initialWorkflowState();
    const s1 = Effect.runSync(stepWorkflow(s0, { _tag: "RunActivity", activityId: "charge" }));
    const s1Replay = Effect.runSync(stepWorkflow(s1, { _tag: "RunActivity", activityId: "charge" }));
    expect(s1Replay).toEqual(s1);
    expect(s1Replay.executionCount).toBe(1n);

    const s2 = Effect.runSync(stepWorkflow(s1, { _tag: "RunActivity", activityId: "reserve" }));
    const s3 = Effect.runSync(stepWorkflow(s2, { _tag: "FailWorkflow" }));
    const s4 = Effect.runSync(stepWorkflow(s3, { _tag: "CompensateAll" }));
    expect(s4.status._tag).toBe("RolledBack");
    expect(s4.compensatedIds).toEqual(["reserve", "charge"]);
  });

  it("assigns shards in bounds and agrees between fast and spec implementations", () => {
    expect(shardForEntity(-7n, 4n)).toBe(1n);
    expect(shardForEntity(10n, 4n)).toBe(2n);
    const base = [{ shardId: 1n, runnerId: "r1" }];
    expect(assignShardFast(base, 1n, "r2")).toEqual(assignShardSpec(base, 1n, "r2"));
  });

  it("findCounterexample finds and shrinks a concrete TS counterexample for a buggy shard function", () => {
    const buggyShard = (hash: bigint, total: bigint): bigint => hash % total;
    const inputSchema = Schema.Struct({
      hash: Schema.Literals([-50, -7, -1, 0, 1, 7, 50]),
      total: Schema.Literals([2, 4, 8]),
    });

    const validRes = findCounterexample(
      inputSchema,
      ({ hash, total }) => {
        const s = shardForEntity(BigInt(hash), BigInt(total));
        return s >= 0n && s < BigInt(total);
      },
      { count: 100, seed: 42 },
    );
    expect(validRes.found).toBe(false);

    const buggyRes = findCounterexample(
      inputSchema,
      ({ hash, total }) => {
        const s = buggyShard(BigInt(hash), BigInt(total));
        return s >= 0n && s < BigInt(total);
      },
      { count: 100, seed: 42 },
    );
    expect(buggyRes.found).toBe(true);
    if (buggyRes.found) {
      expect(buggyRes.minimal.hash).toBeLessThan(0);
      expect(buggyShard(BigInt(buggyRes.minimal.hash), BigInt(buggyRes.minimal.total))).toBeLessThan(0n);
    }
  });
});
