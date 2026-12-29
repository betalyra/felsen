import Felsen.Prelude

/- BEGIN GENERATED: imperative.ts -/
namespace Generated.Imperative

open Felsen

def sumPositives (xs : List Int) : Int :=
  Id.run do
    let mut total := (0 : Int)
    for x in xs do
      if (x > (0 : Int)) then
        total := total + x
    return total

def countAbove (xs : List Int) (threshold : Int) : Int :=
  Id.run do
    let mut count := (0 : Int)
    for x in xs do
      if (x > threshold) then
        count := count + (1 : Int)
    return count

def filterPositive (xs : List Int) : List Int :=
  Id.run do
    let mut out := []
    for x in xs do
      if (x > (0 : Int)) then
        out := out ++ [x]
    return out

end Generated.Imperative
/- END GENERATED: imperative.ts -/

namespace ImperativeProofs

open Generated.Imperative

private theorem sumPositives_loop_nonneg (xs : List Int) :
    ∀ acc : Int, acc ≥ 0 →
      (forIn (m := Id) xs acc fun x s =>
        if x > 0 then pure (ForInStep.yield (s + x)) else pure (ForInStep.yield s)).run ≥ 0 := by
  induction xs with
  | nil =>
    intro acc hacc
    simpa [Id.run, pure] using hacc
  | cons x xs ih =>
    intro acc hacc
    by_cases hx : x > 0
    · simpa [List.forIn_cons, hx, Id.run, pure, Bind.bind] using ih (acc + x) (by omega)
    · simpa [List.forIn_cons, hx, Id.run, pure, Bind.bind] using ih acc hacc

/-- Empty list has positive sum 0. -/
theorem sumPositives_nil : sumPositives [] = 0 := rfl

/-- The imperative `sumPositives` loop ALWAYS returns a non-negative integer for any input list. -/
theorem sumPositives_nonneg (xs : List Int) : sumPositives xs ≥ 0 := by
  unfold sumPositives
  simpa [Id.run, pure, Bind.bind] using sumPositives_loop_nonneg xs 0 (by omega)

private theorem countAbove_loop_bounds (xs : List Int) (t : Int) :
    ∀ acc : Int, acc ≥ 0 →
      let res := (forIn (m := Id) xs acc fun x s =>
        if x > t then pure (ForInStep.yield (s + 1)) else pure (ForInStep.yield s)).run
      res ≥ acc ∧ res ≤ acc + (xs.length : Int) := by
  induction xs with
  | nil =>
    intro acc _
    simp [Id.run, pure]
  | cons x xs ih =>
    intro acc hacc
    dsimp only
    by_cases hx : x > t
    · have hstep := ih (acc + 1) (by omega)
      dsimp only at hstep
      simp only [List.forIn_cons, hx, ↓reduceIte, List.length_cons, Id.run, pure, Bind.bind]
      simp only [Id.run, pure] at hstep
      omega
    · have hstep := ih acc hacc
      dsimp only at hstep
      simp only [List.forIn_cons, hx, ↓reduceIte, List.length_cons, Id.run, pure, Bind.bind]
      simp only [Id.run, pure] at hstep
      omega

/-- Empty list has count 0. -/
theorem countAbove_nil (t : Int) : countAbove [] t = 0 := rfl

/-- `countAbove` is always bounded in `[0, xs.length]`. -/
theorem countAbove_bounds (xs : List Int) (t : Int) :
    countAbove xs t ≥ 0 ∧ countAbove xs t ≤ (xs.length : Int) := by
  unfold countAbove
  have h := countAbove_loop_bounds xs t 0 (by omega)
  simpa [Id.run, pure, Bind.bind] using h

private theorem filterPositive_loop_spec (xs : List Int) :
    ∀ acc : List Int, (∀ y ∈ acc, y > 0) →
      let res := (forIn (m := Id) xs acc fun x s =>
        if x > 0 then pure (ForInStep.yield (s ++ [x])) else pure (ForInStep.yield s)).run
      (∀ y ∈ res, y > 0) ∧ res.length ≤ acc.length + xs.length := by
  induction xs with
  | nil =>
    intro acc hacc
    simpa [Id.run, pure] using hacc
  | cons x xs ih =>
    intro acc hacc
    dsimp only
    by_cases hx : x > 0
    · have hnext : ∀ y ∈ acc ++ [x], y > 0 := by
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hacc y hy
        · exact hx
      have hstep := ih (acc ++ [x]) hnext
      dsimp only at hstep
      simp only [List.forIn_cons, hx, ↓reduceIte, List.length_cons, Id.run, pure, Bind.bind]
      simp only [Id.run, pure, List.length_append, List.length_singleton] at hstep
      exact ⟨hstep.1, by omega⟩
    · have hstep := ih acc hacc
      dsimp only at hstep
      simp only [List.forIn_cons, hx, ↓reduceIte, List.length_cons, Id.run, pure, Bind.bind]
      simp only [Id.run, pure] at hstep
      exact ⟨hstep.1, by omega⟩

/-- Empty list filters to empty list. -/
theorem filterPositive_nil : filterPositive [] = [] := rfl

/-- Every element produced by the imperative `filterPositive` loop is strictly positive,
    and the output never exceeds the input length. -/
theorem filterPositive_sound (xs : List Int) :
    (∀ y ∈ filterPositive xs, y > 0) ∧ (filterPositive xs).length ≤ xs.length := by
  unfold filterPositive
  have h := filterPositive_loop_spec xs [] (by simp)
  simpa [Id.run, pure, Bind.bind] using h

end ImperativeProofs
