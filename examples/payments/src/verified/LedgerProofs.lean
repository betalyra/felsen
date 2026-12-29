import FelsenEffect.Prelude

/- BEGIN GENERATED: ledger.ts -/
namespace Generated.Ledger

open FelsenEffect

inductive LedgerError where
  | NonPositiveAmount
  | SameAccountTransfer
  | InsufficientFunds (available : Int) (requested : Int)
  | AccountNotFound (accountId : String)
  deriving Repr, DecidableEq

inductive AuditError where
  | AuditUnavailable
  deriving Repr, DecidableEq

structure TransferReceipt where
  fromAccount : String
  toAccount : String
  amount : Int
  fromBalanceAfter : Int
  toBalanceAfter : Int
  audited : Bool
  deriving Repr, DecidableEq

structure AccountRepoService where
  getBalance : String → Except LedgerError Int
  setBalance : String → Int → Except LedgerError Unit

structure AuditLogService where
  record : String → String → Int → Except AuditError Bool

def transfer (fromAccount : String) (toAccount : String) (amount : Int) : EffectM (AccountRepoService × AuditLogService) LedgerError TransferReceipt :=
  fun env =>
    if (amount <= (0 : Int)) then
      Except.error (LedgerError.NonPositiveAmount)
    else
      if (fromAccount == toAccount) then
        Except.error (LedgerError.SameAccountTransfer)
      else
        let repo := env.1
        let audit := env.2
        match (repo.getBalance fromAccount) with
        | Except.error __err => Except.error __err
        | Except.ok fromBalance =>
          match (repo.getBalance toAccount) with
          | Except.error __err => Except.error __err
          | Except.ok toBalance =>
            if (fromBalance < amount) then
              Except.error (LedgerError.InsufficientFunds fromBalance amount)
            else
              let nextFromBalance := (fromBalance - amount)
              let nextToBalance := (toBalance + amount)
              match (repo.setBalance fromAccount nextFromBalance) with
              | Except.error __err => Except.error __err
              | Except.ok _ =>
                match (repo.setBalance toAccount nextToBalance) with
                | Except.error __err => Except.error __err
                | Except.ok _ =>
                  match (match (audit.record fromAccount toAccount amount) with
                  | Except.ok __ok => Except.ok __ok
                  | Except.error (.AuditUnavailable) =>
                    Except.ok (false)) with
                  | Except.error __err => Except.error __err
                  | Except.ok audited =>
                    Except.ok ({ fromAccount := fromAccount, toAccount := toAccount, amount := amount, fromBalanceAfter := nextFromBalance, toBalanceAfter := nextToBalance, audited := audited : TransferReceipt })

end Generated.Ledger
/- END GENERATED: ledger.ts -/

namespace LedgerProofs

open Generated.Ledger

/-- Theorem 1: Any non-positive transfer amount is rejected before touching either service. -/
theorem transfer_rejects_nonpositive
    (repo : AccountRepoService) (audit : AuditLogService) (f t : String) (amt : Int)
    (h : amt ≤ 0) :
    transfer f t amt (repo, audit) = Except.error .NonPositiveAmount := by
  unfold transfer
  simp [h]

/-- Theorem 2: Transferring from an account to itself is always rejected for positive amounts. -/
theorem transfer_rejects_same_account
    (repo : AccountRepoService) (audit : AuditLogService) (acc : String) (amt : Int)
    (hpos : amt > 0) :
    transfer acc acc amt (repo, audit) = Except.error .SameAccountTransfer := by
  unfold transfer
  have hnotle : ¬(amt ≤ 0) := by omega
  simp [hnotle]

/-- Theorem 3 (Multi-service `R1 | R2`): Any successful transfer conserves total balance
    across the two accounts and never leaves the source account with a negative balance,
    regardless of `AuditLogService` behavior. -/
theorem transfer_conserves_total_balance
    (repo : AccountRepoService) (audit : AuditLogService) (f t : String) (amt fromBal toBal : Int)
    (receipt : TransferReceipt)
    (hfrom : repo.getBalance f = Except.ok fromBal)
    (hto : repo.getBalance t = Except.ok toBal)
    (hok : transfer f t amt (repo, audit) = Except.ok receipt) :
    receipt.fromBalanceAfter + receipt.toBalanceAfter = fromBal + toBal
    ∧ receipt.fromBalanceAfter ≥ 0 := by
  unfold transfer at hok
  dsimp only at hok
  split at hok
  · contradiction
  · split at hok
    · contradiction
    · rw [hfrom] at hok
      dsimp only at hok
      rw [hto] at hok
      dsimp only at hok
      split at hok
      · contradiction
      · cases hset1 : repo.setBalance f (fromBal - amt) with
        | error e => rw [hset1] at hok; contradiction
        | ok u1 =>
          rw [hset1] at hok
          dsimp only at hok
          cases hset2 : repo.setBalance t (toBal + amt) with
          | error e => rw [hset2] at hok; contradiction
          | ok u2 =>
            rw [hset2] at hok
            dsimp only at hok
            cases haudit : audit.record f t amt with
            | error ae =>
              cases ae
              rw [haudit] at hok
              dsimp only at hok
              injection hok with hrec
              rw [← hrec]
              dsimp only
              omega
            | ok b =>
              rw [haudit] at hok
              dsimp only at hok
              injection hok with hrec
              rw [← hrec]
              dsimp only
              omega

/-- Theorem 4 (`Effect.catchTag` recovery): Even when `AuditLogService` fails with
    `AuditUnavailable`, `transfer` recovers cleanly via `catchTag`, succeeds,
    and accurately marks `receipt.audited = false`. -/
theorem transfer_recovers_from_audit_unavailable
    (repo : AccountRepoService) (audit : AuditLogService) (f t : String) (amt fromBal toBal : Int)
    (hpos : amt > 0)
    (hne : f ≠ t)
    (hfrom : repo.getBalance f = Except.ok fromBal)
    (hto : repo.getBalance t = Except.ok toBal)
    (hge : fromBal ≥ amt)
    (hset1 : repo.setBalance f (fromBal - amt) = Except.ok ())
    (hset2 : repo.setBalance t (toBal + amt) = Except.ok ())
    (haudit : audit.record f t amt = Except.error .AuditUnavailable) :
    transfer f t amt (repo, audit) = Except.ok {
      fromAccount := f,
      toAccount := t,
      amount := amt,
      fromBalanceAfter := fromBal - amt,
      toBalanceAfter := toBal + amt,
      audited := false
    } := by
  unfold transfer
  have hnotle : ¬(amt ≤ 0) := by omega
  have heq : (f == t) = false := beq_false_of_ne hne
  have hnotlt : ¬(fromBal < amt) := by omega
  simp [hnotle, heq, hfrom, hto, hnotlt, hset1, hset2, haudit]

/-- Theorem 5: Insufficient funds fails with the exact `InsufficientFunds` error carrying
    both available and requested amounts. -/
theorem transfer_insufficient_funds
    (repo : AccountRepoService) (audit : AuditLogService) (f t : String) (amt fromBal toBal : Int)
    (hpos : amt > 0)
    (hne : f ≠ t)
    (hfrom : repo.getBalance f = Except.ok fromBal)
    (hto : repo.getBalance t = Except.ok toBal)
    (hlt : fromBal < amt) :
    transfer f t amt (repo, audit) = Except.error (.InsufficientFunds fromBal amt) := by
  unfold transfer
  have hnotle : ¬(amt ≤ 0) := by omega
  have heq : (f == t) = false := beq_false_of_ne hne
  simp [hnotle, heq, hfrom, hto, hlt]

end LedgerProofs
