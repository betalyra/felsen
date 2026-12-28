-- AUTO-GENERATED FROM Reducer.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Reducer

open EffectLean

structure Reducer (A : Type) where
  combine : A → A → A
  initialValue : A
  combineAll : List A → A

def make {A : Type} (combine : A → A → A) (initialValue : A) (combineAll : Option (List A → A) := none) : Reducer A :=
  { combine := combine, initialValue := initialValue, combineAll := (combineAll.getD ((fun collection => Id.run do
    let mut out := initialValue
    for value in collection do
      out := (combine out value)
    return out))) }

def flip {A : Type} (reducer : Reducer A) : Reducer A :=
  (make (fun self that => (reducer.combine that self)) reducer.initialValue)

end EffectOption.Generated.Reducer
