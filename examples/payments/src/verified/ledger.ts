import { Context, Effect } from "effect";

export type LedgerError =
  | { readonly _tag: "NonPositiveAmount" }
  | { readonly _tag: "SameAccountTransfer" }
  | {
      readonly _tag: "InsufficientFunds";
      readonly available: bigint;
      readonly requested: bigint;
    }
  | { readonly _tag: "AccountNotFound"; readonly accountId: string };

export type AuditError = { readonly _tag: "AuditUnavailable" };

export type TransferReceipt = {
  readonly fromAccount: string;
  readonly toAccount: string;
  readonly amount: bigint;
  readonly fromBalanceAfter: bigint;
  readonly toBalanceAfter: bigint;
  readonly audited: boolean;
};

export interface AccountRepoService {
  readonly getBalance: (
    accountId: string,
  ) => Effect.Effect<bigint, LedgerError>;
  readonly setBalance: (
    accountId: string,
    balance: bigint,
  ) => Effect.Effect<void, LedgerError>;
}

export interface AuditLogService {
  readonly record: (
    fromAccount: string,
    toAccount: string,
    amount: bigint,
  ) => Effect.Effect<boolean, AuditError>;
}

export const AccountRepo = Context.Service<AccountRepoService>(
  "examples/payments/AccountRepo",
);

export const AuditLog = Context.Service<AuditLogService>(
  "examples/payments/AuditLog",
);

export const transfer = Effect.fnUntraced(function* (
  fromAccount: string,
  toAccount: string,
  amount: bigint,
): Effect.fn.Return<
  TransferReceipt,
  LedgerError,
  AccountRepoService | AuditLogService
> {
  if (amount <= 0n) {
    return yield* Effect.fail<LedgerError>({ _tag: "NonPositiveAmount" });
  }
  if (fromAccount === toAccount) {
    return yield* Effect.fail<LedgerError>({ _tag: "SameAccountTransfer" });
  }

  const repo = yield* AccountRepo;
  const audit = yield* AuditLog;
  const fromBalance = yield* repo.getBalance(fromAccount);
  const toBalance = yield* repo.getBalance(toAccount);

  if (fromBalance < amount) {
    return yield* Effect.fail<LedgerError>({
      _tag: "InsufficientFunds",
      available: fromBalance,
      requested: amount,
    });
  }

  const nextFromBalance = fromBalance - amount;
  const nextToBalance = toBalance + amount;

  yield* repo.setBalance(fromAccount, nextFromBalance);
  yield* repo.setBalance(toAccount, nextToBalance);

  const audited = yield* audit
    .record(fromAccount, toAccount, amount)
    .pipe(Effect.catchTag("AuditUnavailable", () => Effect.succeed(false)));

  return {
    fromAccount,
    toAccount,
    amount,
    fromBalanceAfter: nextFromBalance,
    toBalanceAfter: nextToBalance,
    audited,
  };
});
