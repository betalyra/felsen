-- AUTO-GENERATED ORACLE FROM payment.ts BY effect-lean oracle — DO NOT EDIT
import PaymentProofs

open Generated.Payment

def parsePaymentStatus (tok : String) : Option PaymentStatus :=
  match tok.splitOn ":" with
  | ["Pending"] => some .Pending
  | ["Authorized", raw0] =>
    (match raw0.toInt? with
    | some v0 => some (.Authorized v0)
    | none => none)
  | ["Captured", raw0, raw1] =>
    (match raw0.toInt? with
    | some v0 => (match raw1.toInt? with
    | some v1 => some (.Captured v0 v1)
    | none => none)
    | none => none)
  | ["Voided"] => some .Voided
  | _ => none

def parsePaymentEvent (tok : String) : Option PaymentEvent :=
  match tok.splitOn ":" with
  | ["Authorize", raw0] =>
    (match raw0.toInt? with
    | some v0 => some (.Authorize v0)
    | none => none)
  | ["Capture"] => some .Capture
  | ["Refund", raw0] =>
    (match raw0.toInt? with
    | some v0 => some (.Refund v0)
    | none => none)
  | ["Void"] => some .Void
  | _ => none

def parsePaymentError (tok : String) : Option PaymentError :=
  match tok.splitOn ":" with
  | ["InvalidTransition"] => some .InvalidTransition
  | ["NonPositiveAmount"] => some .NonPositiveAmount
  | ["RefundExceedsCaptured"] => some .RefundExceedsCaptured
  | _ => none

def formatPaymentStatus : PaymentStatus → String
  | .Pending => "Pending"
  | .Authorized v0 => s!"Authorized:{v0}"
  | .Captured v0 v1 => s!"Captured:{v0}:{v1}"
  | .Voided => "Voided"

def formatPaymentEvent : PaymentEvent → String
  | .Authorize v0 => s!"Authorize:{v0}"
  | .Capture => "Capture"
  | .Refund v0 => s!"Refund:{v0}"
  | .Void => "Void"

def formatPaymentError : PaymentError → String
  | .InvalidTransition => "InvalidTransition"
  | .NonPositiveAmount => "NonPositiveAmount"
  | .RefundExceedsCaptured => "RefundExceedsCaptured"

def evalLine (line : String) : String :=
  match line.trimAscii.toString.splitOn " " with
  | [tok0, tok1] =>
    (match parsePaymentStatus tok0 with
    | some arg0 => (match parsePaymentEvent tok1 with
    | some arg1 => (match stepPayment arg0 arg1 with
      | .ok v => s!"ok:{formatPaymentStatus v}"
      | .error e => s!"err:{formatPaymentError e}")
    | none => "parse_error")
    | none => "parse_error")
  | _ => "parse_error"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      IO.println (evalLine trimmed)
