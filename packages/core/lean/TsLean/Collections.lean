import Std.Data.ExtHashMap
import Std.Data.ExtHashSet
import Std.Tactic.Do

namespace TsLean.Collections

open Std Do

-- ============================================================================
-- 1. `Std.ExtHashMap` Extensionality & `grind` Laws (target of JS `Map`)
-- ============================================================================

theorem map_insert_comm_of_ne {K V : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]
    (m : Std.ExtHashMap K V) (k1 k2 : K) (v1 v2 : V) (hne : k1 ≠ k2) :
    (m.insert k1 v1).insert k2 v2 = (m.insert k2 v2).insert k1 v1 := by
  ext k
  grind

theorem map_get_insert_self {K V : Type} [BEq K] [Hashable K] [EquivBEq K] [LawfulHashable K]
    (m : Std.ExtHashMap K V) (k : K) (v : V) :
    (m.insert k v).get? k = some v := by
  grind

theorem map_erase_insert_self {K V : Type} [BEq K] [Hashable K] [EquivBEq K] [LawfulHashable K]
    (m : Std.ExtHashMap K V) (k : K) (v : V) :
    ((m.insert k v).erase k).get? k = none := by
  grind

-- ============================================================================
-- 2. `Std.ExtHashSet` Extensionality & `grind` Laws (target of JS `Set`)
-- ============================================================================

theorem set_ofList_comm {A : Type} [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (a b : A) :
    Std.ExtHashSet.ofList [a, b] = Std.ExtHashSet.ofList [b, a] := by
  ext x
  simp only [Std.ExtHashSet.mem_ofList]
  grind

theorem set_ofList_dedup {A : Type} [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]
    (a : A) :
    Std.ExtHashSet.ofList [a, a] = Std.ExtHashSet.ofList [a] := by
  ext x
  simp only [Std.ExtHashSet.mem_ofList]
  grind

-- ============================================================================
-- 3. `Std.Do` + `mvcgen` Hoare-Logic Verification of Imperative `Id.run do`
-- ============================================================================

def sumListImp (xs : List Int) : Int :=
  Id.run do
    let mut acc : Int := 0
    for x in xs do
      acc := acc + x
    return acc

set_option linter.deprecated.syntax false in
theorem sumListImp_eq_foldl (xs : List Int) :
    sumListImp xs = xs.foldl (· + ·) 0 := by
  generalize h : sumListImp xs = r
  apply Id.of_wp_run_eq h
  mvcgen
  case inv1 =>
    exact ⇓⟨c, acc⟩ => ⌜acc = c.prefix.foldl (· + ·) 0⌝
  all_goals grind

end TsLean.Collections
