namespace FelsenEffect.Core

/-- Shared transactional memory store mapping `TRef` IDs to `Int` values. -/
abbrev STMStore := Nat → Int

def updateSTMStore (s : STMStore) (refId : Nat) (val : Int) : STMStore :=
  fun k => if k == refId then val else s k

/-- Outcome of running an `STM` transaction against a tentative store snapshot. -/
inductive STMResult (E A : Type) where
  | commit (value : A) (nextStore : STMStore)
  | retry
  | fail (error : E)

/-- Effect `STM<A, E>` transaction: pure function from initial `STMStore` to `STMResult E A`. -/
abbrev STM (E A : Type) := STMStore → STMResult E A

namespace STM

def succeed {E A : Type} (a : A) : STM E A :=
  fun s => .commit a s

def fail {E A : Type} (e : E) : STM E A :=
  fun _ => .fail e

def retry {E A : Type} : STM E A :=
  fun _ => .retry

def readTRef {E : Type} (refId : Nat) : STM E Int :=
  fun s => .commit (s refId) s

def writeTRef {E : Type} (refId : Nat) (val : Int) : STM E Unit :=
  fun s => .commit () (updateSTMStore s refId val)

def flatMap {E A B : Type} (tx : STM E A) (f : A → STM E B) : STM E B :=
  fun s =>
    match tx s with
    | .commit a s' => f a s'
    | .retry => .retry
    | .fail e => .fail e

/-- `STM.orElse`: if `tx1` retries, discards all tentative writes from `tx1` and runs `tx2`
    against the clean original store `s`. -/
def orElse {E A : Type} (tx1 tx2 : STM E A) : STM E A :=
  fun s =>
    match tx1 s with
    | .retry => tx2 s
    | other => other

/-- Atomic `STM.commit` into global memory:
    on `.commit`, installs `nextStore`; on `.retry` or `.fail`, leaves `s` completely untouched! -/
def commitGlobal {E A : Type} (tx : STM E A) (s : STMStore) : Option (Except E A) × STMStore :=
  match tx s with
  | .commit a s' => (some (.ok a), s')
  | .fail e => (some (.error e), s)
  | .retry => (none, s)

-- ============================================================================
-- ACID Atomicity & Isolation Theorems
-- ============================================================================

/-- Theorem 1 (Failure Atomicity): A failed `STM` transaction leaves the global store
    100% untouched (zero partial writes). -/
theorem fail_leaves_store_untouched {E A : Type} (tx : STM E A) (s : STMStore) (e : E)
    (hfail : tx s = .fail e) :
    (commitGlobal tx s).2 = s := by
  simp [commitGlobal, hfail]

/-- Theorem 2 (Retry Atomicity): A retried `STM` transaction leaves the global store
    100% untouched (zero partial writes). -/
theorem retry_leaves_store_untouched {E A : Type} (tx : STM E A) (s : STMStore)
    (hretry : tx s = .retry) :
    (commitGlobal tx s).2 = s := by
  simp [commitGlobal, hretry]

/-- Theorem 3 (`orElse` Clean Rollback): If `tx1` retries after tentative writes,
    `orElse tx1 tx2` runs `tx2` on the original clean store `s`. -/
theorem orElse_rolls_back_on_retry {E A : Type} (tx1 tx2 : STM E A) (s : STMStore)
    (hretry : tx1 s = .retry) :
    orElse tx1 tx2 s = tx2 s := by
  simp [orElse, hretry]

/-- Two-TRef transactional transfer that tentatively debits `fromRef`, then either
    fails (if insufficient funds) or credits `toRef`. -/
def stmTransfer (fromRef toRef : Nat) (amt : Int) : STM String Unit :=
  flatMap (readTRef fromRef) fun fromBal =>
  flatMap (writeTRef fromRef (fromBal - amt)) fun _ =>
  if fromBal < amt then
    fail "InsufficientFunds"
  else
    flatMap (readTRef toRef) fun toBal =>
    writeTRef toRef (toBal + amt)

/-- Theorem 4 (All-or-Nothing Transactional Transfer):
    Even though `stmTransfer` writes `fromRef` *before* checking `fromBal < amt`,
    if `fromBal < amt` the transaction fails and `commitGlobal` leaves `fromRef` and `toRef`
    100% untouched; otherwise it commits atomically and conserves `store fromRef + store toRef`. -/
theorem stmTransfer_all_or_nothing (fromRef toRef : Nat) (hne : fromRef ≠ toRef)
    (amt : Int) (s : STMStore) :
    let (_, s') := commitGlobal (stmTransfer fromRef toRef amt) s
    s' fromRef + s' toRef = s fromRef + s toRef
    ∧ (s fromRef < amt → s' = s) := by
  have hft : (fromRef == toRef) = false := beq_false_of_ne hne
  have htf : (toRef == fromRef) = false := beq_false_of_ne (Ne.symm hne)
  unfold commitGlobal stmTransfer flatMap readTRef writeTRef
  dsimp only
  by_cases hlt : s fromRef < amt
  · simp [hlt, fail]
  · simp [hlt, updateSTMStore, hft, htf]
    omega

end STM

end FelsenEffect.Core
