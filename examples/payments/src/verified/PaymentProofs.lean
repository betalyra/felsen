import FelsenEffect.Prelude

/- BEGIN GENERATED: payment.ts -/
namespace Generated.Payment

open FelsenEffect

/-- Auto-generated Lean boundary precondition from Effect `PositiveAmountSchema` -/
def PositiveAmountSchemaValid (n : Int) : Prop :=
  (n > (0 : Int))

inductive PaymentStatus where
  | Pending
  | Authorized (amount : Int)
  | Captured (amount : Int) (refunded : Int)
  | Voided
  deriving Repr, DecidableEq

inductive PaymentEvent where
  | Authorize (amount : Int)
  | Capture
  | Refund (amount : Int)
  | Void
  deriving Repr, DecidableEq

inductive PaymentError where
  | InvalidTransition
  | NonPositiveAmount
  | RefundExceedsCaptured
  deriving Repr, DecidableEq

def stepPayment (status : PaymentStatus) (event : PaymentEvent) : Except PaymentError PaymentStatus :=
  match status with
  | .Pending =>
    match event with
    | .Authorize event_amount =>
      if (event_amount <= (0 : Int)) then
        Except.error (PaymentError.NonPositiveAmount)
      else
        Except.ok (PaymentStatus.Authorized event_amount)
    | _ =>
      Except.error (PaymentError.InvalidTransition)
  | .Authorized status_amount =>
    match event with
    | .Capture =>
      Except.ok (PaymentStatus.Captured status_amount (0 : Int))
    | .Void =>
      Except.ok (PaymentStatus.Voided)
    | _ =>
      Except.error (PaymentError.InvalidTransition)
  | .Captured status_amount status_refunded =>
    match event with
    | .Refund event_amount =>
      if (event_amount <= (0 : Int)) then
        Except.error (PaymentError.NonPositiveAmount)
      else
        if ((status_refunded + event_amount) > status_amount) then
          Except.error (PaymentError.RefundExceedsCaptured)
        else
          Except.ok (PaymentStatus.Captured status_amount (status_refunded + event_amount))
    | _ =>
      Except.error (PaymentError.InvalidTransition)
  | .Voided =>
    Except.error (PaymentError.InvalidTransition)

def remainingRefundable (status : PaymentStatus) : Int :=
  match status with
  | .Captured status_amount status_refunded =>
    (status_amount - status_refunded)
  | _ =>
    (0 : Int)

def refundableOption (status : PaymentStatus) : Option Int :=
  let rem := (remainingRefundable status)
  if (rem > (0 : Int)) then
    (Option.some rem)
  else
    Option.none

def totalRefundable (statuses : List PaymentStatus) : Int :=
  (statuses.foldl (fun acc s => (acc + (remainingRefundable s))) (0 : Int))

def stepPaymentSafe (status : PaymentStatus) (event : PaymentEvent) : PaymentStatus :=
  (match status with
  | .Pending =>
    (match event with
    | .Authorize e_amount =>
      (if (e_amount > (0 : Int)) then PaymentStatus.Authorized e_amount else status)
    | _ =>
      status)
  | .Authorized s_amount =>
    (match event with
    | .Capture =>
      (PaymentStatus.Captured s_amount (0 : Int))
    | .Void =>
      (PaymentStatus.Voided)
    | _ =>
      status)
  | .Captured s_amount s_refunded =>
    (match event with
    | .Refund e_amount =>
      (if ((decide (e_amount > (0 : Int))) && (decide ((s_refunded + e_amount) <= s_amount))) then PaymentStatus.Captured s_amount (s_refunded + e_amount) else status)
    | _ =>
      status)
  | .Voided =>
    status)

def applyEvents (initial : PaymentStatus) (events : List PaymentEvent) : PaymentStatus :=
  (events.foldl (fun acc ev => (stepPaymentSafe acc ev)) initial)

end Generated.Payment
/- END GENERATED: payment.ts -/

namespace PaymentProofs

open Generated.Payment

/-- Domain invariant: positive amounts and refunded never exceeds captured (and is non-negative). -/
def Valid : PaymentStatus → Prop
  | .Pending               => True
  | .Authorized amt        => amt > 0
  | .Captured amt refunded => amt > 0 ∧ refunded ≥ 0 ∧ refunded ≤ amt
  | .Voided                => True

/-- Theorem 1: `stepPayment` preserves the `Valid` invariant for all events. -/
theorem stepPayment_preserves_valid (s s' : PaymentStatus) (e : PaymentEvent)
    (hv : Valid s) (hs : stepPayment s e = Except.ok s') : Valid s' := by
  cases s with
  | Pending =>
    cases e with
    | Authorize amt =>
      simp [stepPayment] at hs
      split at hs
      · contradiction
      · cases hs; simp [Valid]; omega
    | Capture => simp [stepPayment] at hs
    | Refund _ => simp [stepPayment] at hs
    | Void => simp [stepPayment] at hs
  | Authorized amt =>
    cases e with
    | Capture =>
      simp [stepPayment] at hs
      cases hs
      simp [Valid] at hv ⊢
      omega
    | Void =>
      simp [stepPayment] at hs
      cases hs
      simp [Valid]
    | Authorize _ => simp [stepPayment] at hs
    | Refund _ => simp [stepPayment] at hs
  | Captured amt refunded =>
    cases e with
    | Refund r =>
      simp [stepPayment] at hs
      split at hs
      · contradiction
      · split at hs
        · contradiction
        · cases hs
          simp [Valid] at hv ⊢
          omega
    | Authorize _ => simp [stepPayment] at hs
    | Capture => simp [stepPayment] at hs
    | Void => simp [stepPayment] at hs
  | Voided =>
    simp [stepPayment] at hs

/-- Theorem 2: A refund can only succeed when the payment is in `Captured` state. -/
theorem refund_requires_captured (s s' : PaymentStatus) (r : Int)
    (hs : stepPayment s (.Refund r) = Except.ok s') :
    ∃ amt refunded, s = .Captured amt refunded := by
  cases s with
  | Captured amt refunded => exact ⟨amt, refunded, rfl⟩
  | Pending => simp [stepPayment] at hs
  | Authorized _ => simp [stepPayment] at hs
  | Voided => simp [stepPayment] at hs

/-- Theorem 3: `Voided` is a terminal state — no event can transition out of it. -/
theorem voided_is_terminal (e : PaymentEvent) :
    stepPayment .Voided e = Except.error .InvalidTransition := by
  rfl

/-- Theorem 4: For any valid payment status, `remainingRefundable` is never negative. -/
theorem remainingRefundable_nonneg (s : PaymentStatus) (hv : Valid s) :
    remainingRefundable s ≥ 0 := by
  cases s <;> simp [remainingRefundable, Valid] at hv ⊢
  omega

/-- Theorem 5: A successful refund reduces `remainingRefundable` by exactly the refunded amount. -/
theorem refund_decreases_remainingRefundable (amt refunded r : Int) (s' : PaymentStatus)
    (hs : stepPayment (.Captured amt refunded) (.Refund r) = Except.ok s') :
    remainingRefundable s' = remainingRefundable (.Captured amt refunded) - r := by
  simp [stepPayment] at hs
  split at hs
  · contradiction
  · split at hs
    · contradiction
    · cases hs
      simp [remainingRefundable]
      omega

/-- Theorem 6 (Effect.Schema boundary bridge): Any amount accepted by the runtime
    `PositiveAmountSchema` is guaranteed to authorize a `Pending` payment without error. -/
theorem authorize_succeeds_for_schema_valid_amount (amt : Int)
    (h : PositiveAmountSchemaValid amt) :
    stepPayment .Pending (.Authorize amt) = Except.ok (.Authorized amt) := by
  unfold PositiveAmountSchemaValid at h
  simp [stepPayment]
  omega

/-- Theorem 7 (`Option`): Whenever `refundableOption` returns `some r`, `r` is strictly positive. -/
theorem refundableOption_some_pos (s : PaymentStatus) (r : Int)
    (h : refundableOption s = Option.some r) : r > 0 := by
  unfold refundableOption at h
  dsimp only at h
  split at h
  · injection h with hr
    omega
  · contradiction

/-- Helper lemma for `foldl` monotonicity over non-negative addends. -/
private theorem foldl_remainingRefundable_ge (statuses : List PaymentStatus) (acc : Int)
    (hvalid : ∀ s ∈ statuses, Valid s) :
    statuses.foldl (fun a s => a + remainingRefundable s) acc ≥ acc := by
  induction statuses generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hhd : Valid hd := hvalid hd (by simp)
    have hrem : remainingRefundable hd ≥ 0 := remainingRefundable_nonneg hd hhd
    have htl : ∀ s ∈ tl, Valid s := fun s hs => hvalid s (by simp [hs])
    have hrec := ih (acc + remainingRefundable hd) htl
    omega

/-- Theorem 8 (`ReadonlyArray` structural induction): Across ANY list of valid payments
    (of arbitrary length), `totalRefundable` is never negative. -/
theorem totalRefundable_nonneg (statuses : List PaymentStatus)
    (hvalid : ∀ s ∈ statuses, Valid s) :
    totalRefundable statuses ≥ 0 := by
  unfold totalRefundable
  exact foldl_remainingRefundable_ge statuses 0 hvalid

/-- Theorem 9 (`Match` total transition): `stepPaymentSafe` preserves `Valid` for all events. -/
theorem stepPaymentSafe_preserves_valid (s : PaymentStatus) (e : PaymentEvent)
    (hv : Valid s) : Valid (stepPaymentSafe s e) := by
  cases s with
  | Pending =>
    cases e with
    | Authorize amt =>
      simp only [stepPaymentSafe]
      split
      · simp [Valid]; omega
      · exact hv
    | Capture => exact hv
    | Refund _ => exact hv
    | Void => exact hv
  | Authorized amt =>
    cases e with
    | Capture =>
      simp only [stepPaymentSafe, Valid] at hv ⊢
      omega
    | Void => simp [stepPaymentSafe, Valid]
    | Authorize _ => exact hv
    | Refund _ => exact hv
  | Captured amt refunded =>
    cases e with
    | Refund r =>
      simp only [stepPaymentSafe]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp [Valid] at hv ⊢
        omega
      · exact hv
    | Authorize _ => exact hv
    | Capture => exact hv
    | Void => exact hv
  | Voided => exact hv

/-- Theorem 10 (Multi-step Reachability Safety by Structural Induction):
    For ANY event history of arbitrary length, `applyEvents` preserves `Valid`. -/
theorem applyEvents_preserves_valid (s : PaymentStatus) (events : List PaymentEvent)
    (hv : Valid s) : Valid (applyEvents s events) := by
  unfold applyEvents
  induction events generalizing s with
  | nil => exact hv
  | cons ev rest ih =>
    simp only [List.foldl_cons]
    exact ih (stepPaymentSafe s ev) (stepPaymentSafe_preserves_valid s ev hv)

/-- Theorem 11 (Global Reachability from `Pending`):
    Starting from `Pending`, NO event sequence of 1 or 10,000,000 events can EVER
    reach an over-refunded or invalid payment state. -/
theorem pending_reachable_always_valid (events : List PaymentEvent) :
    Valid (applyEvents .Pending events) :=
  applyEvents_preserves_valid .Pending events trivial

/-- Theorem 12 (`Voided` is permanently absorbing across all event histories). -/
theorem voided_stays_voided_forever (events : List PaymentEvent) :
    applyEvents .Voided events = .Voided := by
  unfold applyEvents
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.foldl_cons, stepPaymentSafe]
    exact ih

end PaymentProofs
