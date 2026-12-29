import FelsenEffect.Runtime

namespace RuntimeProofs

open FelsenEffect

/--
A locked two-phase debit/credit transfer modeled generically over ANY `[EffectRuntime M]`.
These theorems hold for `TraceEffect` today AND automatically for any future
small-step fiber scheduler implementing `EffectRuntime`.
-/
def lockedTransfer {M : Type → Type → Type} [EffectRuntime M] {E : Type}
    (lockId fromAccount : String) (fromBal amt : Int) (creditStep : M E Unit) : M E Unit :=
  EffectRuntime.acquireRelease lockId
    (EffectRuntime.writeWithRollback fromAccount fromBal (fromBal - amt) creditStep)

/-- Theorem 1 (Resource-Leak Freedom):
    The account lock is ALWAYS released — whether `creditStep` succeeds, fails with `E`,
    dies with a defect, or is interrupted. -/
theorem lockedTransfer_always_releases_lock
    {M : Type → Type → Type} [EffectRuntime M] {E : Type}
    (lockId fromAccount : String) (fromBal amt : Int) (creditStep : M E Unit) :
    TraceEvent.release lockId ∈
      (EffectRuntime.run (lockedTransfer lockId fromAccount fromBal amt creditStep)).2 := by
  unfold lockedTransfer
  exact EffectRuntime.acquireRelease_always_releases lockId _

/-- Theorem 2 (Transactional Rollback + Lock Release on Credit Failure):
    If `creditStep` fails with any typed error `e`, the debit on `fromAccount` is
    rolled back to `fromBal` AND `lockId` is still released. -/
theorem lockedTransfer_rolls_back_and_releases_on_fail
    {M : Type → Type → Type} [EffectRuntime M] {E : Type}
    (lockId fromAccount : String) (fromBal amt : Int) (creditStep : M E Unit)
    (e : E) (tCredit : List TraceEvent)
    (hfail : EffectRuntime.run creditStep = (Exit.fail e, tCredit)) :
    TraceEvent.rollback fromAccount fromBal ∈
      (EffectRuntime.run (lockedTransfer lockId fromAccount fromBal amt creditStep)).2
    ∧ TraceEvent.release lockId ∈
      (EffectRuntime.run (lockedTransfer lockId fromAccount fromBal amt creditStep)).2 := by
  constructor
  · unfold lockedTransfer EffectRuntime.acquireRelease
    have hrb := EffectRuntime.writeWithRollback_compensates_on_fail
      fromAccount fromBal (fromBal - amt) creditStep e tCredit hfail
    cases hbody : EffectRuntime.run
        (EffectRuntime.writeWithRollback fromAccount fromBal (fromBal - amt) creditStep) with
    | mk res tBody =>
      rw [hbody] at hrb
      dsimp only at hrb
      have hacq : EffectRuntime.run (EffectRuntime.emitEvent (M := M) (E := E) (.acquire lockId))
          = (Exit.succeed (), [.acquire lockId]) :=
        EffectRuntime.run_emitEvent (.acquire lockId)
      have hrel : EffectRuntime.run (EffectRuntime.emitEvent (M := M) (E := Empty) (.release lockId))
          = (Exit.succeed (), [.release lockId]) :=
        EffectRuntime.run_emitEvent (.release lockId)
      have hens := EffectRuntime.run_ensuring
        (EffectRuntime.writeWithRollback fromAccount fromBal (fromBal - amt) creditStep)
        (EffectRuntime.emitEvent (E := Empty) (.release lockId))
        res tBody [.release lockId] (Exit.succeed ()) hbody hrel
      have hfm := EffectRuntime.run_flatMap_succeed
        (EffectRuntime.emitEvent (E := E) (.acquire lockId))
        (fun _ => EffectRuntime.ensuring
          (EffectRuntime.writeWithRollback fromAccount fromBal (fromBal - amt) creditStep)
          (EffectRuntime.emitEvent (E := Empty) (.release lockId)))
        () [.acquire lockId] (tBody ++ [.release lockId]) res hacq hens
      rw [hfm]
      simp [hrb]
  · exact lockedTransfer_always_releases_lock lockId fromAccount fromBal amt creditStep

/-- Concrete instantiation on Stage 2 (`TraceEffect`): verifies that our abstract
    theorems specialize directly to the concrete trace model with zero extra proof work. -/
theorem lockedTransfer_trace_releases_on_interrupt
    (lockId fromAccount : String) (fromBal amt : Int) :
    TraceEvent.release lockId ∈
      (EffectRuntime.run (M := TraceEffect)
        (lockedTransfer (E := String) lockId fromAccount fromBal amt EffectRuntime.interrupt)).2 :=
  lockedTransfer_always_releases_lock lockId fromAccount fromBal amt EffectRuntime.interrupt

end RuntimeProofs
