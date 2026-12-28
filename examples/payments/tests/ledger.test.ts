import { Effect, Layer } from "effect";
import { describe, expect, it } from "vitest";
import {
  handleTransfer,
  makeInMemoryAccountRepoLayer,
  makeInMemoryAuditLogLayer,
} from "../src/runtime/payment-service.js";
import { transfer } from "../src/verified/ledger.js";

describe("verified ledger module (multi-service R1 | R2 + catchTag)", () => {
  it("transfers funds, records audit, and conserves total balance", () => {
    const repo = makeInMemoryAccountRepoLayer(
      new Map([
        ["alice", 1000n],
        ["bob", 250n],
      ]),
    );
    const audit = makeInMemoryAuditLogLayer({ available: true });
    const env = Layer.mergeAll(repo.layer, audit.layer);

    const receipt = Effect.runSync(
      transfer("alice", "bob", 400n).pipe(Effect.provide(env)),
    );

    expect(receipt).toEqual({
      fromAccount: "alice",
      toAccount: "bob",
      amount: 400n,
      fromBalanceAfter: 600n,
      toBalanceAfter: 650n,
      audited: true,
    });
    expect(receipt.fromBalanceAfter + receipt.toBalanceAfter).toBe(1250n);
    expect(repo.snapshot().get("alice")).toBe(600n);
    expect(repo.snapshot().get("bob")).toBe(650n);
    expect(audit.entries()).toEqual([{ fromAccount: "alice", toAccount: "bob", amount: 400n }]);
  });

  it("recovers via Effect.catchTag when AuditLog is unavailable", () => {
    const repo = makeInMemoryAccountRepoLayer(
      new Map([
        ["alice", 500n],
        ["bob", 100n],
      ]),
    );
    const audit = makeInMemoryAuditLogLayer({ available: false });
    const env = Layer.mergeAll(repo.layer, audit.layer);

    const receipt = Effect.runSync(
      transfer("alice", "bob", 200n).pipe(Effect.provide(env)),
    );

    expect(receipt).toEqual({
      fromAccount: "alice",
      toAccount: "bob",
      amount: 200n,
      fromBalanceAfter: 300n,
      toBalanceAfter: 300n,
      audited: false,
    });
  });

  it("rejects non-positive transfer amounts", () => {
    const env = Layer.mergeAll(
      makeInMemoryAccountRepoLayer(new Map()).layer,
      makeInMemoryAuditLogLayer().layer,
    );
    const err = Effect.runSync(
      Effect.flip(transfer("alice", "bob", 0n).pipe(Effect.provide(env))),
    );
    expect(err).toEqual({ _tag: "NonPositiveAmount" });
  });

  it("rejects same-account transfers", () => {
    const env = Layer.mergeAll(
      makeInMemoryAccountRepoLayer(new Map([["alice", 100n]])).layer,
      makeInMemoryAuditLogLayer().layer,
    );
    const err = Effect.runSync(
      Effect.flip(transfer("alice", "alice", 50n).pipe(Effect.provide(env))),
    );
    expect(err).toEqual({ _tag: "SameAccountTransfer" });
  });

  it("rejects transfers when balance is insufficient", () => {
    const repo = makeInMemoryAccountRepoLayer(
      new Map([
        ["alice", 100n],
        ["bob", 50n],
      ]),
    );
    const env = Layer.mergeAll(repo.layer, makeInMemoryAuditLogLayer().layer);
    const err = Effect.runSync(
      Effect.flip(transfer("alice", "bob", 150n).pipe(Effect.provide(env))),
    );
    expect(err).toEqual({
      _tag: "InsufficientFunds",
      available: 100n,
      requested: 150n,
    });
    expect(repo.snapshot().get("alice")).toBe(100n);
    expect(repo.snapshot().get("bob")).toBe(50n);
  });

  it("validates untrusted transfer payloads via shared PositiveAmountSchema", () => {
    const env = Layer.mergeAll(
      makeInMemoryAccountRepoLayer(
        new Map([
          ["alice", 500n],
          ["bob", 0n],
        ]),
      ).layer,
      makeInMemoryAuditLogLayer().layer,
    );

    const ok = Effect.runSync(
      handleTransfer({ fromAccount: "alice", toAccount: "bob", amount: 125n }).pipe(
        Effect.provide(env),
      ),
    );
    expect(ok.fromBalanceAfter).toBe(375n);
    expect(ok.toBalanceAfter).toBe(125n);
    expect(ok.audited).toBe(true);

    const bad = Effect.runSync(
      Effect.flip(
        handleTransfer({ fromAccount: "alice", toAccount: "bob", amount: 0n }).pipe(
          Effect.provide(env),
        ),
      ),
    );
    expect(bad._tag).toBe("InvalidInputError");
  });
});
