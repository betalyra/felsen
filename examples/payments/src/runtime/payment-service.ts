import { Effect, Layer, Schema } from "effect";
import {
  AccountRepo,
  type AccountRepoService,
  AuditLog,
  type AuditLogService,
  type LedgerError,
  transfer,
  type TransferReceipt,
} from "../verified/ledger.js";
import {
  type PaymentError,
  type PaymentEvent,
  type PaymentStatus,
  PositiveAmountSchema,
  stepPayment,
} from "../verified/payment.js";

/**
 * Runtime boundary schemas reuse `PositiveAmountSchema` directly from `src/verified/payment.ts`
 * so runtime validation and Lean boundary preconditions share a single source of truth.
 */
export const PaymentEventInput = Schema.Union([
  Schema.TaggedStruct("Authorize", { amount: PositiveAmountSchema }),
  Schema.TaggedStruct("Capture", {}),
  Schema.TaggedStruct("Refund", { amount: PositiveAmountSchema }),
  Schema.TaggedStruct("Void", {}),
]);

export const TransferInput = Schema.Struct({
  fromAccount: Schema.NonEmptyString,
  toAccount: Schema.NonEmptyString,
  amount: PositiveAmountSchema,
});

export class InvalidInputError extends Schema.TaggedError<
  InvalidInputError,
  { readonly brand: unique symbol }
>()("InvalidInputError", {
  message: Schema.String,
}) {}

const decodePaymentEvent = Schema.decodeUnknownEffect(PaymentEventInput);
const decodeTransferInput = Schema.decodeUnknownEffect(TransferInput);

export const handlePaymentEvent = Effect.fn("PaymentRuntime.handlePaymentEvent")(
  function* (
    currentStatus: PaymentStatus,
    rawEvent: unknown,
  ): Effect.fn.Return<PaymentStatus, InvalidInputError | PaymentError> {
    const event: PaymentEvent = yield* decodePaymentEvent(rawEvent).pipe(
      Effect.mapError((err) => new InvalidInputError({ message: err.message })),
    );
    return yield* stepPayment(currentStatus, event);
  },
);

export const handleTransfer = Effect.fn("LedgerRuntime.handleTransfer")(
  function* (
    rawInput: unknown,
  ): Effect.fn.Return<
    TransferReceipt,
    InvalidInputError | LedgerError,
    AccountRepoService | AuditLogService
  > {
    const input = yield* decodeTransferInput(rawInput).pipe(
      Effect.mapError((err) => new InvalidInputError({ message: err.message })),
    );
    return yield* transfer(input.fromAccount, input.toAccount, input.amount);
  },
);

export function makeInMemoryAccountRepoLayer(
  initialBalances: ReadonlyMap<string, bigint>,
): {
  readonly layer: Layer.Layer<AccountRepoService>;
  readonly snapshot: () => ReadonlyMap<string, bigint>;
} {
  const balances = new Map<string, bigint>(initialBalances);

  const impl: AccountRepoService = {
    getBalance: (accountId) =>
      Effect.suspend(() => {
        const value = balances.get(accountId);
        if (value === undefined) {
          return Effect.fail({ _tag: "AccountNotFound", accountId } as const);
        }
        return Effect.succeed(value);
      }),
    setBalance: (accountId, balance) =>
      Effect.sync(() => {
        balances.set(accountId, balance);
      }),
  };

  return {
    layer: Layer.succeed(AccountRepo, impl),
    snapshot: () => new Map(balances),
  };
}

export function makeInMemoryAuditLogLayer(opts?: { readonly available?: boolean }): {
  readonly layer: Layer.Layer<AuditLogService>;
  readonly entries: () => ReadonlyArray<{ fromAccount: string; toAccount: string; amount: bigint }>;
} {
  const available = opts?.available ?? true;
  const log: Array<{ fromAccount: string; toAccount: string; amount: bigint }> = [];

  const impl: AuditLogService = {
    record: (fromAccount, toAccount, amount) =>
      Effect.suspend(() => {
        if (!available) {
          return Effect.fail({ _tag: "AuditUnavailable" } as const);
        }
        log.push({ fromAccount, toAccount, amount });
        return Effect.succeed(true);
      }),
  };

  return {
    layer: Layer.succeed(AuditLog, impl),
    entries: () => [...log],
  };
}
