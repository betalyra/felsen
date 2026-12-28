-- AUTO-GENERATED FROM Array.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Array

open EffectLean

def prepend {A : Type} (self : List A) (head : A) : List A :=
  ([head] ++ self)

def append {A : Type} (self : List A) (last : A) : List A :=
  (self ++ [last])

def of {A : Type} (a : A) : List A :=
  [a]

end EffectOption.Generated.Array
