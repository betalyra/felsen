import Felsen.Prelude

namespace FelsenEffect

/-- Abstract semantic model for `Effect.Effect<A, E, R>`:
    a pure function from service environment `R` to `Except E A`. -/
abbrev EffectM (R E A : Type) := R → Except E A

namespace EffectM

def succeed {R E A : Type} (a : A) : EffectM R E A :=
  fun _ => Except.ok a

def fail {R E A : Type} (e : E) : EffectM R E A :=
  fun _ => Except.error e

def ask {R E : Type} : EffectM R E R :=
  fun r => Except.ok r

def liftExcept {R E A : Type} (m : Except E A) : EffectM R E A :=
  fun _ => m

end EffectM

/-- Identity combinator matching Effect's `Equivalence.make` / `Order.make` wrapper on reflexive relations. -/
def make {A : Type} (x : A) : A := x

end FelsenEffect
