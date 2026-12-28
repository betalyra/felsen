import { Effect, Option } from "effect";
import { describe, expect, it } from "vitest";
import { handlePaymentEvent } from "../src/runtime/payment-service.js";
import {
  type PaymentStatus,
  refundableOption,
  remainingRefundable,
  stepPayment,
  totalRefundable,
} from "../src/verified/payment.js";

describe("verified payment module", () => {
  it("transitions Pending -> Authorized -> Captured -> partial Refund", () => {
    const s0: PaymentStatus = { _tag: "Pending" };
    const s1 = Effect.runSync(stepPayment(s0, { _tag: "Authorize", amount: 500n }));
    expect(s1).toEqual({ _tag: "Authorized", amount: 500n });

    const s2 = Effect.runSync(stepPayment(s1, { _tag: "Capture" }));
    expect(s2).toEqual({ _tag: "Captured", amount: 500n, refunded: 0n });
    expect(remainingRefundable(s2)).toBe(500n);
    expect(Option.getOrElse(refundableOption(s2), () => 0n)).toBe(500n);

    const s3 = Effect.runSync(stepPayment(s2, { _tag: "Refund", amount: 200n }));
    expect(s3).toEqual({ _tag: "Captured", amount: 500n, refunded: 200n });
    expect(remainingRefundable(s3)).toBe(300n);
  });

  it("computes totalRefundable across arrays and returns Option.none when nothing refundable", () => {
    const statuses: ReadonlyArray<PaymentStatus> = [
      { _tag: "Pending" },
      { _tag: "Captured", amount: 500n, refunded: 100n },
      { _tag: "Captured", amount: 250n, refunded: 250n },
      { _tag: "Voided" },
    ];
    expect(totalRefundable(statuses)).toBe(400n);
    expect(Option.isNone(refundableOption({ _tag: "Captured", amount: 250n, refunded: 250n }))).toBe(true);
  });

  it("rejects refund exceeding captured amount", () => {
    const captured: PaymentStatus = { _tag: "Captured", amount: 100n, refunded: 60n };
    const err = Effect.runSync(Effect.flip(stepPayment(captured, { _tag: "Refund", amount: 50n })));
    expect(err).toEqual({ _tag: "RefundExceedsCaptured" });
  });

  it("treats Voided as terminal", () => {
    const voided: PaymentStatus = { _tag: "Voided" };
    const err = Effect.runSync(Effect.flip(stepPayment(voided, { _tag: "Capture" })));
    expect(err).toEqual({ _tag: "InvalidTransition" });
  });

  it("enforces PositiveAmountSchema at the runtime boundary", () => {
    const ok = Effect.runSync(
      handlePaymentEvent({ _tag: "Pending" }, { _tag: "Authorize", amount: 250n }),
    );
    expect(ok).toEqual({ _tag: "Authorized", amount: 250n });

    const nonPositive = Effect.runSync(
      Effect.flip(handlePaymentEvent({ _tag: "Pending" }, { _tag: "Authorize", amount: 0n })),
    );
    expect(nonPositive._tag).toBe("InvalidInputError");
  });
});
