import Felsen.Prelude

/- BEGIN GENERATED: wallet.ts -/
namespace Generated.Wallet

open Felsen

structure Wallet where
  balance : Int
  frozen : Bool
  deriving Repr, DecidableEq

def deposit (wallet : Wallet) (amount : Int) : Wallet :=
  if (wallet.frozen || (decide (amount <= (0 : Int)))) then
    wallet
  else
    { balance := (wallet.balance + amount), frozen := wallet.frozen }

def withdraw (wallet : Wallet) (amount : Int) : Wallet :=
  if ((wallet.frozen || (decide (amount <= (0 : Int)))) || (decide (amount > wallet.balance))) then
    wallet
  else
    { balance := (wallet.balance - amount), frozen := wallet.frozen }

end Generated.Wallet
/- END GENERATED: wallet.ts -/

namespace WalletProofs

open Generated.Wallet

/-- A frozen wallet can never change on deposit or withdraw. -/
theorem frozen_wallet_never_changes (w : Wallet) (amount : Int) (h : w.frozen = true) :
    deposit w amount = w ∧ withdraw w amount = w := by
  simp [deposit, withdraw, h]

/-- Withdrawals can never overdraw a non-negative wallet below 0. -/
theorem withdraw_never_overdraws (w : Wallet) (amount : Int) (h : w.balance ≥ 0) :
    (withdraw w amount).balance ≥ 0 := by
  unfold withdraw
  split <;> simp_all <;> omega

/-- Deposits never decrease the wallet balance. -/
theorem deposit_never_decreases (w : Wallet) (amount : Int) :
    (deposit w amount).balance ≥ w.balance := by
  unfold deposit
  split <;> simp_all <;> omega

/-- Depositing then withdrawing the same positive amount restores the exact balance. -/
theorem deposit_then_withdraw_roundtrip (w : Wallet) (amount : Int)
    (hopen : w.frozen = false) (hpos : amount > 0) (hbal : w.balance ≥ 0) :
    (withdraw (deposit w amount) amount).balance = w.balance := by
  unfold deposit withdraw
  have h1 : ¬(amount ≤ 0) := by omega
  have h2 : ¬(amount > w.balance + amount) := by omega
  simp [hopen, h1, h2]

end WalletProofs
