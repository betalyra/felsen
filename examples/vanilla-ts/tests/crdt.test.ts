import { describe, expect, it } from "vitest";
import { mergeLWW, writeLWW } from "../src/verified/crdt.js";

describe("vanilla-ts LWW-Register CRDT (Strong Eventual Consistency)", () => {
  it("merges commutatively, associatively, and idempotently with deterministic tie-breaking", () => {
    const a = { value: 10n, timestamp: 5n, replicaId: 1n };
    const b = { value: 20n, timestamp: 5n, replicaId: 2n };
    const c = { value: 30n, timestamp: 6n, replicaId: 0n };

    expect(mergeLWW(a, a)).toEqual(a);
    expect(mergeLWW(a, b)).toEqual(mergeLWW(b, a));
    expect(mergeLWW(mergeLWW(a, b), c)).toEqual(mergeLWW(a, mergeLWW(b, c)));
    expect(writeLWW(a, 99n, 7n)).toEqual({ value: 99n, timestamp: 7n, replicaId: 1n });
    expect(writeLWW(a, 99n, 3n)).toEqual(a);
  });
});
