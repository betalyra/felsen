-- AUTO-GENERATED FROM Filter.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude
import EffectLean.Generated.Result

namespace EffectLean.Generated.Filter

open EffectLean
open EffectLean.Generated

abbrev Filter (Input Pass Fail : Type) := Input → EffectLean.Generated.Result.Result Pass Fail

def make {Input Pass Fail : Type} (f : Input → EffectLean.Generated.Result.Result Pass Fail) : Filter Input Pass Fail :=
  f

def map {Input Pass Fail Pass2 : Type} (self : Filter Input Pass Fail) (f : Pass → Pass2) : Filter Input Pass2 Fail :=
  (fun input => (Result.map (self input) f))

def mapFail {Input Pass Fail Fail2 : Type} (self : Filter Input Pass Fail) (f : Fail → Fail2) : Filter Input Pass Fail2 :=
  (fun input => (Result.mapError (self input) f))

def toPredicate {A Pass Fail : Type} (self : Filter A Pass Fail) : (A → Bool) :=
  (fun input => (!(Result.isFailure (self input))))

end EffectLean.Generated.Filter
