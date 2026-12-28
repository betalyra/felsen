import { Effect, Option, Schema } from "effect";

export const PositiveAmountSchema = Schema.BigInt.pipe(
  Schema.check(Schema.makeFilter((n) => n > 0n)),
);

export type PaymentStatus =
  | { readonly _tag: "Pending" }
  | { readonly _tag: "Authorized"; readonly amount: bigint }
  | { readonly _tag: "Captured"; readonly amount: bigint; readonly refunded: bigint }
  | { readonly _tag: "Voided" };

export type PaymentEvent =
  | { readonly _tag: "Authorize"; readonly amount: bigint }
  | { readonly _tag: "Capture" }
  | { readonly _tag: "Refund"; readonly amount: bigint }
  | { readonly _tag: "Void" };

export type PaymentError =
  | { readonly _tag: "InvalidTransition" }
  | { readonly _tag: "NonPositiveAmount" }
  | { readonly _tag: "RefundExceedsCaptured" };

export const stepPayment = Effect.fnUntraced(function* (
  status: PaymentStatus,
  event: PaymentEvent,
): Effect.fn.Return<PaymentStatus, PaymentError> {
  switch (status._tag) {
    case "Pending":
      switch (event._tag) {
        case "Authorize":
          if (event.amount <= 0n) {
            return yield* Effect.fail<PaymentError>({ _tag: "NonPositiveAmount" });
          }
          return { _tag: "Authorized", amount: event.amount };
        default:
          return yield* Effect.fail<PaymentError>({ _tag: "InvalidTransition" });
      }

    case "Authorized":
      switch (event._tag) {
        case "Capture":
          return { _tag: "Captured", amount: status.amount, refunded: 0n };
        case "Void":
          return { _tag: "Voided" };
        default:
          return yield* Effect.fail<PaymentError>({ _tag: "InvalidTransition" });
      }

    case "Captured":
      switch (event._tag) {
        case "Refund":
          if (event.amount <= 0n) {
            return yield* Effect.fail<PaymentError>({ _tag: "NonPositiveAmount" });
          }
          if (status.refunded + event.amount > status.amount) {
            return yield* Effect.fail<PaymentError>({ _tag: "RefundExceedsCaptured" });
          }
          return {
            _tag: "Captured",
            amount: status.amount,
            refunded: status.refunded + event.amount,
          };
        default:
          return yield* Effect.fail<PaymentError>({ _tag: "InvalidTransition" });
      }

    case "Voided":
      return yield* Effect.fail<PaymentError>({ _tag: "InvalidTransition" });
  }
});

export function remainingRefundable(status: PaymentStatus): bigint {
  switch (status._tag) {
    case "Captured":
      return status.amount - status.refunded;
    default:
      return 0n;
  }
}

export function refundableOption(status: PaymentStatus): Option.Option<bigint> {
  const rem = remainingRefundable(status);
  if (rem > 0n) {
    return Option.some(rem);
  }
  return Option.none();
}

export function totalRefundable(statuses: ReadonlyArray<PaymentStatus>): bigint {
  return statuses.reduce((acc, s) => acc + remainingRefundable(s), 0n);
}
