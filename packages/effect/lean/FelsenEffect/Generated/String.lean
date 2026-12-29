-- AUTO-GENERATED FROM String.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.String

open FelsenEffect

def concat (self : String) (that : String) : String :=
  (self ++ that)

def isEmpty (self : String) : Bool :=
  ((Int.ofNat self.length) == (0 : Int))

end FelsenEffect.Generated.String
