-- AUTO-GENERATED FROM Ordering.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Ordering

open EffectLean

def reverse (o : Int) : Int :=
  ((if (o == (-(1 : Int))) then (1 : Int) else (if (o == (1 : Int)) then (-(1 : Int)) else (0 : Int))))

end EffectOption.Generated.Ordering
