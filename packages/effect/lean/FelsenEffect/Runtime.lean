namespace FelsenEffect

/-- Effect's 4-way exit outcome, faithfully distinguishing typed failures (`fail`),
    untyped defects (`die`), and fiber interruption (`interrupt`). -/
inductive Exit (E A : Type) where
  | succeed (value : A)
  | fail (error : E)
  | die (defect : String)
  | interrupt
  deriving Repr, DecidableEq

/-- Observable side-effect trace events emitted by Effect services & scopes. -/
inductive TraceEvent where
  | acquire (resourceId : String)
  | release (resourceId : String)
  | write (key : String) (value : Int)
  | rollback (key : String) (value : Int)
  | audit (message : String)
  deriving Repr, DecidableEq

/--
Stage 1: Axiomatic contract for an Effect runtime.

Domain proofs quantified over `[EffectRuntime M]` assume only these algebraic
runtime laws — zero raw `axiom`s. Any deeper runtime model added later
(e.g. a small-step nondeterministic fiber scheduler) can provide an instance of
`EffectRuntime`, and every proof built on top of this class keeps working untouched.
-/
class EffectRuntime (M : Type → Type → Type) where
  succeed   : {E A : Type} → A → M E A
  fail      : {E A : Type} → E → M E A
  die       : {E A : Type} → String → M E A
  interrupt : {E A : Type} → M E A
  flatMap   : {E A B : Type} → M E A → (A → M E B) → M E B
  catchAll  : {E E' A : Type} → M E A → (E → M E' A) → M E' A
  ensuring  : {E A : Type} → M E A → M Empty Unit → M E A
  onError   : {E A : Type} → M E A → (E → M Empty Unit) → M E A
  emitEvent : {E : Type} → TraceEvent → M E Unit
  run       : {E A : Type} → M E A → Exit E A × List TraceEvent

  -- Algebraic runtime laws
  run_succeed : ∀ {E A : Type} (a : A),
    run (E := E) (succeed a) = (Exit.succeed a, [])

  run_fail : ∀ {E A : Type} (e : E),
    run (E := E) (A := A) (fail e) = (Exit.fail e, [])

  run_die : ∀ {E A : Type} (msg : String),
    run (E := E) (A := A) (die msg) = (Exit.die msg, [])

  run_interrupt : ∀ {E A : Type},
    run (E := E) (A := A) interrupt = (Exit.interrupt, [])

  run_emitEvent : ∀ {E : Type} (ev : TraceEvent),
    run (E := E) (emitEvent ev) = (Exit.succeed (), [ev])

  run_flatMap_succeed : ∀ {E A B : Type} (ma : M E A) (f : A → M E B)
      (a : A) (t1 t2 : List TraceEvent) (res : Exit E B),
    run ma = (Exit.succeed a, t1) →
    run (f a) = (res, t2) →
    run (flatMap ma f) = (res, t1 ++ t2)

  run_flatMap_fail : ∀ {E A B : Type} (ma : M E A) (f : A → M E B)
      (e : E) (t1 : List TraceEvent),
    run ma = (Exit.fail e, t1) →
    run (flatMap ma f) = (Exit.fail e, t1)

  run_flatMap_die : ∀ {E A B : Type} (ma : M E A) (f : A → M E B)
      (msg : String) (t1 : List TraceEvent),
    run ma = (Exit.die msg, t1) →
    run (flatMap ma f) = (Exit.die msg, t1)

  run_flatMap_interrupt : ∀ {E A B : Type} (ma : M E A) (f : A → M E B)
      (t1 : List TraceEvent),
    run ma = (Exit.interrupt, t1) →
    run (flatMap ma f) = (Exit.interrupt, t1)

  /-- `Effect.ensuring`: finalizer trace ALWAYS runs on every exit outcome
      (`succeed`, `fail`, `die`, or `interrupt`), preserving the original exit. -/
  run_ensuring : ∀ {E A : Type} (ma : M E A) (fin : M Empty Unit)
      (res : Exit E A) (t1 t2 : List TraceEvent) (fres : Exit Empty Unit),
    run ma = (res, t1) →
    run fin = (fres, t2) →
    run (ensuring ma fin) = (res, t1 ++ t2)

  /-- `Effect.onError`: compensation runs on typed `fail`, and is skipped on `succeed`. -/
  run_onError_fail : ∀ {E A : Type} (ma : M E A) (comp : E → M Empty Unit)
      (e : E) (t1 t2 : List TraceEvent) (cres : Exit Empty Unit),
    run ma = (Exit.fail e, t1) →
    run (comp e) = (cres, t2) →
    run (onError ma comp) = (Exit.fail e, t1 ++ t2)

  run_onError_succeed : ∀ {E A : Type} (ma : M E A) (comp : E → M Empty Unit)
      (a : A) (t1 : List TraceEvent),
    run ma = (Exit.succeed a, t1) →
    run (onError ma comp) = (Exit.succeed a, t1)

namespace EffectRuntime

/-- Reusable `acquireRelease` combinator defined generically over any `EffectRuntime`. -/
def acquireRelease {M : Type → Type → Type} [EffectRuntime M] {E A : Type}
    (resourceId : String) (use : M E A) : M E A :=
  EffectRuntime.flatMap
    (EffectRuntime.emitEvent (E := E) (.acquire resourceId))
    (fun _ =>
      EffectRuntime.ensuring use (EffectRuntime.emitEvent (E := Empty) (.release resourceId)))

/--
Generic Theorem 1 (Resource-Leak Freedom):
For ANY `EffectRuntime` (trace model today, fiber scheduler tomorrow) and ANY body `use`
(whether it succeeds, fails with `E`, dies with a defect, or is interrupted),
`acquireRelease resourceId use` is mathematically guaranteed to emit `.release resourceId`
in its final trace.
-/
theorem acquireRelease_always_releases
    {M : Type → Type → Type} [EffectRuntime M] {E A : Type}
    (resourceId : String) (use : M E A) :
    TraceEvent.release resourceId ∈ (EffectRuntime.run (acquireRelease resourceId use)).2 := by
  unfold acquireRelease
  cases huse : EffectRuntime.run use with
  | mk res tUse =>
    have hacq : EffectRuntime.run (EffectRuntime.emitEvent (M := M) (E := E) (.acquire resourceId))
        = (Exit.succeed (), [.acquire resourceId]) :=
      EffectRuntime.run_emitEvent (.acquire resourceId)
    have hrel : EffectRuntime.run (EffectRuntime.emitEvent (M := M) (E := Empty) (.release resourceId))
        = (Exit.succeed (), [.release resourceId]) :=
      EffectRuntime.run_emitEvent (.release resourceId)
    have hens := EffectRuntime.run_ensuring use
      (EffectRuntime.emitEvent (E := Empty) (.release resourceId))
      res tUse [.release resourceId] (Exit.succeed ()) huse hrel
    have hfm := EffectRuntime.run_flatMap_succeed
      (EffectRuntime.emitEvent (E := E) (.acquire resourceId))
      (fun _ => EffectRuntime.ensuring use (EffectRuntime.emitEvent (E := Empty) (.release resourceId)))
      () [.acquire resourceId] (tUse ++ [.release resourceId]) res hacq hens
    rw [hfm]
    simp

/--
Generic Theorem 2 (Transactional Rollback Safety):
If a computation writes `(key, newVal)`, runs `step2`, and registers an `onError`
rollback to `(key, oldVal)`, then whenever `step2` fails with any typed error `e`,
the final trace is guaranteed to contain `.rollback key oldVal`.
-/
def writeWithRollback {M : Type → Type → Type} [EffectRuntime M] {E A : Type}
    (key : String) (oldVal newVal : Int) (step2 : M E A) : M E A :=
  EffectRuntime.flatMap
    (EffectRuntime.emitEvent (E := E) (.write key newVal))
    (fun _ =>
      EffectRuntime.onError step2 (fun _ =>
        EffectRuntime.emitEvent (E := Empty) (.rollback key oldVal)))

theorem writeWithRollback_compensates_on_fail
    {M : Type → Type → Type} [EffectRuntime M] {E A : Type}
    (key : String) (oldVal newVal : Int) (step2 : M E A)
    (e : E) (t2 : List TraceEvent)
    (hfail : EffectRuntime.run step2 = (Exit.fail e, t2)) :
    TraceEvent.rollback key oldVal ∈
      (EffectRuntime.run (writeWithRollback key oldVal newVal step2)).2 := by
  unfold writeWithRollback
  have hw : EffectRuntime.run (EffectRuntime.emitEvent (M := M) (E := E) (.write key newVal))
      = (Exit.succeed (), [.write key newVal]) :=
    EffectRuntime.run_emitEvent (.write key newVal)
  have hrb : EffectRuntime.run (EffectRuntime.emitEvent (M := M) (E := Empty) (.rollback key oldVal))
      = (Exit.succeed (), [.rollback key oldVal]) :=
    EffectRuntime.run_emitEvent (.rollback key oldVal)
  have hon := EffectRuntime.run_onError_fail step2
    (fun _ => EffectRuntime.emitEvent (E := Empty) (.rollback key oldVal))
    e t2 [.rollback key oldVal] (Exit.succeed ()) hfail hrb
  have hfm := EffectRuntime.run_flatMap_succeed
    (EffectRuntime.emitEvent (E := E) (.write key newVal))
    (fun _ => EffectRuntime.onError step2 (fun _ => EffectRuntime.emitEvent (E := Empty) (.rollback key oldVal)))
    () [.write key newVal] (t2 ++ [.rollback key oldVal]) (Exit.fail e) hw hon
  rw [hfm]
  simp

end EffectRuntime

/--
Stage 2: Concrete `TraceEffect` runtime model.
Inhabiting `EffectRuntime TraceEffect` mathematically proves that all laws in
`EffectRuntime` are self-consistent (cannot derive `False`).
-/
abbrev TraceEffect (E A : Type) := Exit E A × List TraceEvent

instance : EffectRuntime TraceEffect where
  succeed a := (Exit.succeed a, [])
  fail e := (Exit.fail e, [])
  die msg := (Exit.die msg, [])
  interrupt := (Exit.interrupt, [])
  emitEvent ev := (Exit.succeed (), [ev])
  run ma := ma

  flatMap ma f :=
    match ma with
    | (Exit.succeed a, t1) =>
      let (res, t2) := f a
      (res, t1 ++ t2)
    | (Exit.fail e, t1) => (Exit.fail e, t1)
    | (Exit.die msg, t1) => (Exit.die msg, t1)
    | (Exit.interrupt, t1) => (Exit.interrupt, t1)

  catchAll ma h :=
    match ma with
    | (Exit.succeed a, t1) => (Exit.succeed a, t1)
    | (Exit.fail e, t1) =>
      let (res, t2) := h e
      (res, t1 ++ t2)
    | (Exit.die msg, t1) => (Exit.die msg, t1)
    | (Exit.interrupt, t1) => (Exit.interrupt, t1)

  ensuring ma fin :=
    let (res, t1) := ma
    let (_, t2) := fin
    (res, t1 ++ t2)

  onError ma comp :=
    match ma with
    | (Exit.fail e, t1) =>
      let (_, t2) := comp e
      (Exit.fail e, t1 ++ t2)
    | other => other

  run_succeed _ := rfl
  run_fail _ := rfl
  run_die _ := rfl
  run_interrupt := rfl
  run_emitEvent _ := rfl

  run_flatMap_succeed ma f a t1 t2 res h1 h2 := by
    rw [h1]
    simp [h2]

  run_flatMap_fail ma f e t1 h1 := by
    rw [h1]

  run_flatMap_die ma f msg t1 h1 := by
    rw [h1]

  run_flatMap_interrupt ma f t1 h1 := by
    rw [h1]

  run_ensuring ma fin res t1 t2 fres h1 h2 := by
    rw [h1, h2]

  run_onError_fail ma comp e t1 t2 cres h1 h2 := by
    rw [h1]
    simp [h2]

  run_onError_succeed ma comp a t1 h1 := by
    rw [h1]

end FelsenEffect
