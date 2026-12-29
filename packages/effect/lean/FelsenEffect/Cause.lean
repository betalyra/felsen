import FelsenEffect.Generated.Cause

namespace FelsenEffect.Core

/-- Real Effect v4 `Reason<E>` extracted directly from `effect@4.2.2/src/Cause.ts`. -/
abbrev Reason := FelsenEffect.Generated.Cause.Reason

/-- Real Effect v4 `Cause<E>` extracted directly from `effect@4.2.2/src/Cause.ts`. -/
abbrev Cause := FelsenEffect.Generated.Cause.Cause

namespace Cause

open FelsenEffect.Generated.Cause

def empty {E : Type} : Cause E := { reasons := [] }

def fail {E : Type} (error : E) : Cause E := { reasons := [.Fail error] }

def die {E : Type} (defect : String) : Cause E := { reasons := [.Die defect] }

def interrupt {E : Type} (fiberId : Nat) : Cause E :=
  { reasons := [.Interrupt (some (Int.ofNat fiberId))] }

def combine {E : Type} (left right : Cause E) : Cause E :=
  { reasons := left.reasons ++ right.reasons }

def isEmpty {E : Type} (c : Cause E) : Bool :=
  c.reasons.isEmpty

def failures {E : Type} (c : Cause E) : List E :=
  c.reasons.filterMap fun
    | .Fail e => some e
    | _ => none

def defects {E : Type} (c : Cause E) : List String :=
  c.reasons.filterMap fun
    | .Die msg => some msg
    | _ => none

def interruptors {E : Type} (c : Cause E) : List (Option Int) :=
  c.reasons.filterMap fun
    | .Interrupt fid => some fid
    | _ => none

def mapReason {E E' : Type} (f : E → E') : Reason E → Reason E'
  | .Fail e => .Fail (f e)
  | .Die msg => .Die msg
  | .Interrupt fid => .Interrupt fid

def map {E E' : Type} (f : E → E') (c : Cause E) : Cause E' :=
  { reasons := c.reasons.map (mapReason f) }

def stripReason {E : Type} : Reason E → Option (Reason Empty)
  | .Fail _ => none
  | .Die msg => some (.Die msg)
  | .Interrupt fid => some (.Interrupt fid)

def stripFailures {E : Type} (c : Cause E) : Cause Empty :=
  { reasons := c.reasons.filterMap stripReason }

-- ============================================================================
-- Algebraic & Predicate Laws on the Real Extracted `effect@4.2.2` `Cause`
-- ============================================================================

theorem map_id {E : Type} (c : Cause E) : c.map id = c := by
  cases c with
  | mk rs =>
    simp only [map, FelsenEffect.Generated.Cause.Cause.mk.injEq]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r <;> simp [mapReason, ih]

theorem map_comp {E E' E'' : Type} (f : E → E') (g : E' → E'') (c : Cause E) :
    (c.map f).map g = c.map (g ∘ f) := by
  cases c with
  | mk rs =>
    simp only [map, FelsenEffect.Generated.Cause.Cause.mk.injEq, List.map_map]
    congr 1
    funext r
    cases r <;> rfl

theorem failures_map {E E' : Type} (f : E → E') (c : Cause E) :
    (c.map f).failures = c.failures.map f := by
  cases c with
  | mk rs =>
    simp only [map, failures]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r <;> simp [mapReason, ih]

theorem stripFailures_preserves_defects {E : Type} (c : Cause E) :
    c.stripFailures.defects = c.defects := by
  cases c with
  | mk rs =>
    simp only [stripFailures, defects]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r <;> simp [List.filterMap_cons, stripReason, ih]

theorem stripFailures_preserves_interruptors {E : Type} (c : Cause E) :
    c.stripFailures.interruptors = c.interruptors := by
  cases c with
  | mk rs =>
    simp only [stripFailures, interruptors]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r <;> simp [List.filterMap_cons, stripReason, ih]

theorem hasFails_iff_failures_nonempty {E : Type} (c : Cause E) :
    hasFails c = !c.failures.isEmpty := by
  cases c with
  | mk rs =>
    simp only [hasFails, failures]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | Fail _ => simp [isFailReason]
      | Die _ => simpa [isFailReason] using ih
      | Interrupt _ => simpa [isFailReason] using ih

theorem hasDies_iff_defects_nonempty {E : Type} (c : Cause E) :
    hasDies c = !c.defects.isEmpty := by
  cases c with
  | mk rs =>
    simp only [hasDies, defects]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | Fail _ => simpa [isDieReason] using ih
      | Die _ => simp [isDieReason]
      | Interrupt _ => simpa [isDieReason] using ih

theorem hasInterrupts_iff_interruptors_nonempty {E : Type} (c : Cause E) :
    hasInterrupts c = !c.interruptors.isEmpty := by
  cases c with
  | mk rs =>
    simp only [hasInterrupts, interruptors]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | Fail _ => simpa [isInterruptReason] using ih
      | Die _ => simpa [isInterruptReason] using ih
      | Interrupt _ => simp [isInterruptReason]

theorem hasInterruptsOnly_no_failures_or_defects {E : Type} (c : Cause E)
    (h : hasInterruptsOnly c = true) :
    c.failures = [] ∧ c.defects = [] := by
  cases c with
  | mk rs =>
    simp only [hasInterruptsOnly, Bool.and_eq_true] at h
    have hall := h.2
    clear h
    simp only [failures, defects]
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      cases r with
      | Fail _ => simp [isInterruptReason] at hall
      | Die _ => simp [isInterruptReason] at hall
      | Interrupt _ =>
        simpa using ih hall.2

theorem hasFails_map_invariant {E E' : Type} (f : E → E') (c : Cause E) :
    hasFails (c.map f) = hasFails c := by
  rw [hasFails_iff_failures_nonempty, hasFails_iff_failures_nonempty, failures_map]
  cases c.failures <;> rfl

theorem combine_empty_left {E : Type} (c : Cause E) :
    combine empty c = c := by
  cases c; rfl

theorem combine_empty_right {E : Type} (c : Cause E) :
    combine c empty = c := by
  cases c; simp [combine, empty]

theorem combine_assoc {E : Type} (a b c : Cause E) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a; cases b; cases c; simp [combine, List.append_assoc]

end Cause

end FelsenEffect.Core
