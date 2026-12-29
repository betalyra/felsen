namespace Felsen.Array

/-- JS `Array.prototype.at(index)`: supports negative indexing from the end of the array. -/
def at_ {A : Type} (xs : List A) (index : Int) : Option A :=
  let n : Int := (xs.length : Int)
  let resolved : Int := if index < 0 then n + index else index
  if resolved < 0 ∨ resolved ≥ n then none
  else xs[resolved.toNat]?

/-- JS `Array.prototype.slice(start, end)`: clamps negative and out-of-bounds indices. -/
def slice {A : Type} (xs : List A) (startIdx endIdx : Int) : List A :=
  let n : Int := Int.ofNat xs.length
  let clampIdx (i : Int) : Nat :=
    let r := if i < 0 then n + i else i
    if r ≤ 0 then 0
    else if r ≥ n then xs.length
    else r.toNat
  let s := clampIdx startIdx
  let e := clampIdx endIdx
  (xs.drop s).take (e - s)

theorem at_zero_eq_head {A : Type} (xs : List A) :
    at_ xs 0 = xs.head? := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    unfold at_
    simp

theorem at_neg_one_eq_getLast {A : Type} (xs : List A) :
    at_ xs (-1) = xs.getLast? := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    unfold at_
    have h1 : ¬(((x :: rest).length : Int) + -1 < 0) := by simp; omega
    have h2 : ¬(((x :: rest).length : Int) + -1 ≥ ((x :: rest).length : Int)) := by simp; omega
    simp only [Int.reduceLT, ↓reduceIte, h1, h2, or_self]
    have hidx : (((x :: rest).length : Int) + -1).toNat = rest.length := by simp; omega
    rw [hidx, List.getLast?_eq_getElem?]
    simp

theorem slice_length_le {A : Type} (xs : List A) (s e : Int) :
    (slice xs s e).length ≤ xs.length := by
  unfold slice
  simp only [List.length_take, List.length_drop]
  omega

/-- Reusable `@[simp]`-friendly lemma: `List.filter` never increases length. -/
theorem filter_length_le {A : Type} (p : A → Bool) (xs : List A) :
    (xs.filter p).length ≤ xs.length :=
  List.length_filter_le p xs

/-- Reusable lemma: `List.map` preserves length. -/
theorem map_length_eq {A B : Type} (f : A → B) (xs : List A) :
    (xs.map f).length = xs.length :=
  List.length_map f

/-- Reusable lemma: summing non-negative integers via `reduce` (`List.foldl`) is non-negative. -/
theorem foldl_add_nonneg {A : Type} (f : A → Int) (hf : ∀ x, 0 ≤ f x) (xs : List A)
    (init : Int) (hinit : 0 ≤ init) :
    0 ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (init + f x) (by have := hf x; omega)

end Felsen.Array
