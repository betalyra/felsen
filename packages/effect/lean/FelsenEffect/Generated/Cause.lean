-- AUTO-GENERATED FROM Cause.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Cause

open FelsenEffect

inductive Reason (E : Type) where
  | Fail (error : E)
  | Die (defect : String)
  | Interrupt (fiberId : Option Int)
  deriving Repr, DecidableEq
structure Cause (E : Type) where
  reasons : List (Reason E)
  deriving Repr, DecidableEq


def isFailReason {E : Type} (self : Reason E) : Bool :=
  (match self with | .Fail .. => true | _ => false)

def isDieReason {E : Type} (self : Reason E) : Bool :=
  (match self with | .Die .. => true | _ => false)

def isInterruptReason {E : Type} (self : Reason E) : Bool :=
  (match self with | .Interrupt .. => true | _ => false)

def hasInterruptsOnly {E : Type} (self : Cause E) : Bool :=
  ((decide ((Int.ofNat self.reasons.length) > (0 : Int))) && (self.reasons.all isInterruptReason))

def hasFails {E : Type} (self : Cause E) : Bool :=
  (self.reasons.any isFailReason)

def hasDies {E : Type} (self : Cause E) : Bool :=
  (self.reasons.any isDieReason)

def hasInterrupts {E : Type} (self : Cause E) : Bool :=
  (self.reasons.any isInterruptReason)

end FelsenEffect.Generated.Cause
