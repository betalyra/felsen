import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { Arbitrary, Effect, Schema } from "effect";
import { describe, expect, it } from "vitest";
import {
  type PaymentError,
  type PaymentEvent,
  type PaymentStatus,
  stepPayment,
} from "../src/verified/payment.js";

const SmallInt = Schema.Int.pipe(
  Schema.check(Schema.makeFilter((n) => n >= -500 && n <= 500)),
);

const PaymentStatusArbSchema = Schema.Union([
  Schema.TaggedStruct("Pending", {}),
  Schema.TaggedStruct("Authorized", { amount: SmallInt }),
  Schema.TaggedStruct("Captured", { amount: SmallInt, refunded: SmallInt }),
  Schema.TaggedStruct("Voided", {}),
]);

const PaymentEventArbSchema = Schema.Union([
  Schema.TaggedStruct("Authorize", { amount: SmallInt }),
  Schema.TaggedStruct("Capture", {}),
  Schema.TaggedStruct("Refund", { amount: SmallInt }),
  Schema.TaggedStruct("Void", {}),
]);

const TestPairSchema = Schema.Struct({
  status: PaymentStatusArbSchema,
  event: PaymentEventArbSchema,
});

function toDomainStatus(s: typeof PaymentStatusArbSchema.Type): PaymentStatus {
  switch (s._tag) {
    case "Pending":
      return { _tag: "Pending" };
    case "Authorized":
      return { _tag: "Authorized", amount: BigInt(s.amount) };
    case "Captured":
      return { _tag: "Captured", amount: BigInt(s.amount), refunded: BigInt(s.refunded) };
    case "Voided":
      return { _tag: "Voided" };
  }
}

function toDomainEvent(e: typeof PaymentEventArbSchema.Type): PaymentEvent {
  switch (e._tag) {
    case "Authorize":
      return { _tag: "Authorize", amount: BigInt(e.amount) };
    case "Capture":
      return { _tag: "Capture" };
    case "Refund":
      return { _tag: "Refund", amount: BigInt(e.amount) };
    case "Void":
      return { _tag: "Void" };
  }
}

function formatTsStatus(s: PaymentStatus): string {
  switch (s._tag) {
    case "Pending":
      return "Pending";
    case "Authorized":
      return `Authorized:${s.amount}`;
    case "Captured":
      return `Captured:${s.amount}:${s.refunded}`;
    case "Voided":
      return "Voided";
  }
}

function formatTsEvent(e: PaymentEvent): string {
  switch (e._tag) {
    case "Authorize":
      return `Authorize:${e.amount}`;
    case "Capture":
      return "Capture";
    case "Refund":
      return `Refund:${e.amount}`;
    case "Void":
      return "Void";
  }
}

function encodeOracleLine(s: PaymentStatus, e: PaymentEvent): string {
  return `${formatTsStatus(s)} ${formatTsEvent(e)}`;
}

describe("Cedar-style differential conformance: Effect Arbitrary vs Lean 4 oracle", () => {
  it("matches native Lean 4 `payment-oracle` across 1,000 Effect Arbitrary inputs", () => {
    const oracleBin = path.resolve(process.cwd(), ".lake/build/bin/payment-oracle");
    if (!fs.existsSync(oracleBin)) {
      throw new Error(`Missing Lean oracle binary at ${oracleBin}. Run \`lake build payment-oracle\`.`);
    }

    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(TestPairSchema);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const samples = Effect.runSync(Arbitrary.sampleEffect(arb, { count: 1000, seed: 42 }));
    expect(samples.length).toBe(1000);

    const pairs = samples.map((sample) => ({
      status: toDomainStatus(sample.status),
      event: toDomainEvent(sample.event),
    }));

    const stdinPayload = pairs.map((p) => encodeOracleLine(p.status, p.event)).join("\n") + "\n";
    const res = spawnSync(oracleBin, [], {
      input: stdinPayload,
      encoding: "utf8",
    });

    expect(res.status).toBe(0);
    const leanLines = res.stdout.trim().split("\n");
    expect(leanLines.length).toBe(pairs.length);

    pairs.forEach((p, idx) => {
      const tsFormatted = Effect.runSync(
        stepPayment(p.status, p.event).pipe(
          Effect.match({
            onSuccess: (next: PaymentStatus) => `ok:${formatTsStatus(next)}`,
            onFailure: (err: PaymentError) => `err:${err._tag}`,
          }),
        ),
      );
      expect(leanLines[idx]).toBe(tsFormatted);
    });
  });
});
