-- AUTO-GENERATED FROM String.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.String

open EffectLean

def concat (self : String) (that : String) : String :=
  (self ++ that)

def isEmpty (self : String) : Bool :=
  ((Int.ofNat self.length) == (0 : Int))

end EffectOption.Generated.String
