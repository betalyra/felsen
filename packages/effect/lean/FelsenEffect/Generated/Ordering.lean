-- AUTO-GENERATED FROM Ordering.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Ordering

open FelsenEffect

def reverse (o : Int) : Int :=
  ((if (o == (-(1 : Int))) then (1 : Int) else (if (o == (1 : Int)) then (-(1 : Int)) else (0 : Int))))

end FelsenEffect.Generated.Ordering
