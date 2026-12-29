-- AUTO-GENERATED FROM Filter.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude
import FelsenEffect.Generated.Result

namespace FelsenEffect.Generated.Filter

open FelsenEffect
open FelsenEffect.Generated

abbrev Filter (Input Pass Fail : Type) := Input → FelsenEffect.Generated.Result.Result Pass Fail

def make {Input Pass Fail : Type} (f : Input → FelsenEffect.Generated.Result.Result Pass Fail) : Filter Input Pass Fail :=
  f

def map {Input Pass Fail Pass2 : Type} (self : Filter Input Pass Fail) (f : Pass → Pass2) : Filter Input Pass2 Fail :=
  (fun input => (Result.map (self input) f))

def mapFail {Input Pass Fail Fail2 : Type} (self : Filter Input Pass Fail) (f : Fail → Fail2) : Filter Input Pass Fail2 :=
  (fun input => (Result.mapError (self input) f))

def toPredicate {A Pass Fail : Type} (self : Filter A Pass Fail) : (A → Bool) :=
  (fun input => (!(Result.isFailure (self input))))

end FelsenEffect.Generated.Filter
