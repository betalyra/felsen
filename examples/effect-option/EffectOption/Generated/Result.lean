-- AUTO-GENERATED FROM Result.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Result

open EffectLean

inductive Result (A E : Type) where
  | Success (success : A)
  | Failure (failure : E)
  deriving Repr, DecidableEq

def succeed {A E : Type} (right : A) : Result A E :=
  Result.Success right

def fail {A E : Type} (left : E) : Result A E :=
  Result.Failure left

def isFailure {A E : Type} (self : Result A E) : Bool :=
  match self with
  | .Failure _ => true
  | .Success _ => false

def isSuccess {A E : Type} (self : Result A E) : Bool :=
  match self with
  | .Success _ => true
  | .Failure _ => false

def mapBoth {E A E2 A2 : Type} (self : Result A E) (onFailure : E → E2) (onSuccess : A → A2) : Result A2 E2 :=
  (match self with
  | .Failure self_failure => (fail (onFailure self_failure))
  | .Success self_success => (succeed (onSuccess self_success)))

def mapError {A E E2 : Type} (self : Result A E) (f : E → E2) : Result A E2 :=
  (match self with
  | .Failure self_failure => (fail (f self_failure))
  | .Success self_success => Result.Success self_success)

def map {A E A2 : Type} (self : Result A E) (f : A → A2) : Result A2 E :=
  (match self with
  | .Success self_success => (succeed (f self_success))
  | .Failure self_failure => Result.Failure self_failure)

def flatMap {A E A2 : Type} (self : Result A E) (f : A → Result A2 E) : Result A2 E :=
  (match self with
  | .Failure self_failure => (fail self_failure)
  | .Success self_success => (f self_success))

def flip {A E : Type} (self : Result A E) : Result E A :=
  (match self with
  | .Failure self_failure => (succeed self_failure)
  | .Success self_success => (fail self_success))

end EffectOption.Generated.Result
