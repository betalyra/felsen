import FelsenEffect.Generated.Array

namespace FelsenEffect.Laws.ArrayLaws

open FelsenEffect.Generated.Array

theorem of_length {A : Type} (a : A) : (of a).length = 1 := rfl

theorem prepend_length {A : Type} (xs : List A) (x : A) :
    (prepend xs x).length = xs.length + 1 := by
  simp [prepend]

theorem append_length {A : Type} (xs : List A) (x : A) :
    (append xs x).length = xs.length + 1 := by
  simp [append]

theorem prepend_empty_eq_of {A : Type} (x : A) :
    prepend ([] : List A) x = of x := by
  rfl

theorem append_empty_eq_of {A : Type} (x : A) :
    append ([] : List A) x = of x := by
  rfl

theorem prepend_head {A : Type} (xs : List A) (x : A) :
    (prepend xs x).head? = some x := by
  rfl

theorem append_getLast {A : Type} (xs : List A) (x : A) :
    (append xs x).getLast? = some x := by
  simp [append]

theorem isArrayEmpty_eq_isEmpty {A : Type} (xs : List A) :
    isArrayEmpty xs = xs.isEmpty := by
  cases xs <;> rfl

-- ============================================================================
-- Imperative-to-functional equivalence proofs for real `effect@4.2.2/src/Array.ts`
-- ============================================================================

private theorem forIn_filter_zipIdx {A : Type} (p : A → Bool) (xs : List A) (k : Nat) (acc : List A) :
    Id.run (forIn (m := Id) (xs.zipIdx k) acc fun x r =>
      if p x.1 = true then pure (ForInStep.yield (r ++ [x.1])) else pure (ForInStep.yield r)) =
    acc ++ xs.filter p := by
  induction xs generalizing k acc with
  | nil => simp [List.zipIdx, Id.run, pure]
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.forIn_cons, List.filter_cons]
    cases hp : p x with
    | true =>
      simpa [Id.run, pure, Bind.bind, List.append_assoc] using ih (k + 1) (acc ++ [x])
    | false =>
      simpa [Id.run, pure, Bind.bind] using ih (k + 1) acc

/-- Proves that the real imperative `for (let i = 0; i < as.length; i++) { if (p) out.push(as[i]) }`
    loop extracted from `effect@4.2.2/src/Array.ts` equals pure `List.filter`. -/
theorem filter_eq_list_filter {A : Type} (xs : List A) (p : A → Bool) :
    filter xs (fun a _ => p a) = xs.filter p := by
  simpa [filter, Id.run] using forIn_filter_zipIdx p xs 0 []

private theorem forIn_append_zipIdx {B : Type} (ys : List B) (k : Nat) (acc : List B) :
    Id.run (forIn (m := Id) (ys.zipIdx k) acc fun x r => pure (ForInStep.yield (r ++ [x.1]))) =
    acc ++ ys := by
  induction ys generalizing k acc with
  | nil => simp [List.zipIdx, Id.run, pure]
  | cons y ys ih =>
    simp only [List.zipIdx_cons, List.forIn_cons]
    simpa [Id.run, pure, Bind.bind, List.append_assoc] using ih (k + 1) (acc ++ [y])

private theorem forIn_flatMap_zipIdx {A B : Type} (f : A → List B) (xs : List A) (k : Nat) (acc : List B) :
    Id.run (forIn (m := Id) (xs.zipIdx k) acc fun x r => do
      let r' ← forIn (m := Id) ((f x.1).zipIdx 0) r fun y s => pure (ForInStep.yield (s ++ [y.1]))
      pure (ForInStep.yield r')) =
    acc ++ xs.flatMap f := by
  induction xs generalizing k acc with
  | nil => simp [List.zipIdx, Id.run, pure]
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.forIn_cons, List.flatMap_cons]
    have hinner := forIn_append_zipIdx (f x) 0 acc
    have hnext := ih (k + 1) (acc ++ f x)
    simp only [Id.run, pure, Bind.bind] at hinner hnext ⊢
    rw [hinner]
    simpa [List.append_assoc] using hnext

/-- Proves that the real nested imperative `for (let i ...) { for (let j ...) { out.push(inner[j]) } }`
    loop extracted from `effect@4.2.2/src/Array.ts` equals pure `List.flatMap`. -/
theorem flatMap_eq_list_flatMap {A B : Type} (xs : List A) (f : A → List B) :
    flatMap xs (fun a _ => f a) = xs.flatMap f := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := forIn_flatMap_zipIdx f (x :: xs) 0 []
    simpa [flatMap, Id.run] using h

private theorem forIn_takeWhile {A : Type} (p : A → Bool) (xs : List A) (i : Int) (acc : List A) :
    (Id.run (forIn (m := Id) xs (i, acc) fun a st =>
      if (!p a) = true then pure (ForInStep.done st) else pure (ForInStep.yield (st.1 + 1, st.2 ++ [a])))).2 =
    acc ++ xs.takeWhile p := by
  induction xs generalizing i acc with
  | nil => simp [Id.run, pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, List.takeWhile_cons]
    cases hp : p x with
    | true =>
      simpa [Id.run, pure, Bind.bind, List.append_assoc] using ih (i + 1) (acc ++ [x])
    | false =>
      simp [Id.run, pure, Bind.bind]

/-- Proves that the real imperative `for (const a of self) { if (!p) break; out.push(a); i++ }`
    loop extracted from `effect@4.2.2/src/Array.ts` equals pure `List.takeWhile`. -/
theorem takeWhile_eq_list_takeWhile {A : Type} (xs : List A) (p : A → Bool) :
    takeWhile xs (fun a _ => p a) = xs.takeWhile p := by
  simpa [takeWhile, Id.run, Functor.map] using forIn_takeWhile p xs 0 []

private theorem forIn_dropWhile_zipIdx {A : Type} (p : A → Bool) (xs : List A) (k : Nat) (n : Nat) :
    (Id.run (forIn (m := Id) (xs.zipIdx k) (n : Int) fun x st =>
      if (!p x.1) = true then pure (ForInStep.done st) else pure (ForInStep.yield (st + 1)))).toNat =
    n + (xs.takeWhile p).length := by
  induction xs generalizing k n with
  | nil => simp [List.zipIdx, Id.run, pure]
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.forIn_cons, List.takeWhile_cons]
    cases hp : p x with
    | true =>
      have hstep : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
      have h := ih (k + 1) (n + 1)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run, pure, Bind.bind] at h ⊢
      rw [hstep, h]
      simp only [List.length_cons]
      omega
    | false =>
      simp [Id.run, pure, Bind.bind]

/-- Proves that the real imperative `while (i < input.length) { if (!p) break; i++ }; return input.slice(i)`
    loop extracted from `effect@4.2.2/src/Array.ts` equals pure `List.dropWhile`. -/
theorem dropWhile_eq_list_dropWhile {A : Type} (xs : List A) (p : A → Bool) :
    dropWhile xs (fun a _ => p a) = xs.dropWhile p := by
  have hlen : (Id.run (forIn (m := Id) (xs.zipIdx 0) (0 : Int) fun x st =>
      if (!p x.1) = true then pure (ForInStep.done st) else pure (ForInStep.yield (st + 1)))).toNat =
      (xs.takeWhile p).length := by
    simpa using forIn_dropWhile_zipIdx p xs 0 0
  have hdrop : xs.drop (xs.takeWhile p).length = xs.dropWhile p := by
    have h := congrArg (List.drop (xs.takeWhile p).length) (List.takeWhile_append_dropWhile (p := p) (l := xs))
    rw [List.drop_left] at h
    exact h.symm
  unfold dropWhile
  simp only [Id.run, pure, Bind.bind, Bool.not_eq_true'] at hlen ⊢
  simpa [hlen] using hdrop

/-- Partition law for the extracted imperative `takeWhile` and `dropWhile`:
    concatenating them always reconstructs the original list. -/
theorem takeWhile_append_dropWhile {A : Type} (xs : List A) (p : A → Bool) :
    takeWhile xs (fun a _ => p a) ++ dropWhile xs (fun a _ => p a) = xs := by
  rw [takeWhile_eq_list_takeWhile, dropWhile_eq_list_dropWhile]
  exact List.takeWhile_append_dropWhile

theorem findFirstIndex_nil {A : Type} (p : A → Int → Bool) :
    findFirstIndex ([] : List A) p = none :=
  rfl

end FelsenEffect.Laws.ArrayLaws
