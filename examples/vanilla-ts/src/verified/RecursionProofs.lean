import Felsen.Prelude

/- BEGIN GENERATED: recursion.ts -/
namespace Generated.Recursion

open Felsen

def triangularSum (n : Int) : Int :=
  (if (n <= (0 : Int)) then (0 : Int) else (n + (triangularSum (n - (1 : Int)))))
termination_by n.toNat

def powerOfTwo (n : Int) : Int :=
  (if (n <= (0 : Int)) then (1 : Int) else ((2 : Int) * (powerOfTwo (n - (1 : Int)))))
termination_by n.toNat

end Generated.Recursion
/- END GENERATED: recursion.ts -/

namespace RecursionProofs

open Generated.Recursion

theorem triangularSum_nonneg (n : Int) : triangularSum n ≥ 0 := by
  by_cases h : n ≤ 0
  · rw [triangularSum]; simp [h]
  · have ⟨k, hk⟩ : ∃ k : Nat, n = (k : Int) := ⟨n.toNat, by omega⟩
    subst hk
    induction k with
    | zero =>
      rw [triangularSum]; simp
    | succ m ih =>
      rw [triangularSum]
      have hnot : ¬(((m + 1 : Nat) : Int) ≤ 0) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      rw [hsub]
      by_cases hm : m = 0
      · subst hm; rw [triangularSum]; simp
      · have ih' := ih (by omega)
        omega

theorem triangularSum_closed_form (n : Nat) :
    2 * triangularSum (n : Int) = (n : Int) * ((n : Int) + 1) := by
  induction n with
  | zero =>
    rw [triangularSum]; simp
  | succ m ih =>
    rw [triangularSum]
    have hnot : ¬(((m + 1 : Nat) : Int) ≤ 0) := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
    rw [hsub]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]
    have hmul : 2 * ((m : Int) + 1 + triangularSum (m : Int)) =
        2 * ((m : Int) + 1) + 2 * triangularSum (m : Int) := by
      omega
    rw [hmul, ih]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
    have h2 : (m : Int) * 2 = 2 * (m : Int) := Int.mul_comm _ _
    have h1 : (m : Int) * ((m : Int) + 1 + 1) = (m : Int) * (m : Int) + 2 * (m : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
    omega

theorem powerOfTwo_pos (n : Int) : powerOfTwo n ≥ 1 := by
  by_cases h : n ≤ 0
  · rw [powerOfTwo]; simp [h]
  · have ⟨k, hk⟩ : ∃ k : Nat, n = (k : Int) := ⟨n.toNat, by omega⟩
    subst hk
    induction k with
    | zero =>
      rw [powerOfTwo]; simp
    | succ m ih =>
      rw [powerOfTwo]
      have hnot : ¬(((m + 1 : Nat) : Int) ≤ 0) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      rw [hsub]
      by_cases hm : m = 0
      · subst hm; rw [powerOfTwo]; simp
      · have ih' := ih (by omega)
        omega

theorem powerOfTwo_step (n : Nat) :
    powerOfTwo ((n + 1 : Nat) : Int) = 2 * powerOfTwo (n : Int) := by
  rw [powerOfTwo]
  have hnot : ¬(((n + 1 : Nat) : Int) ≤ 0) := by omega
  simp only [hnot, ↓reduceIte]
  have hsub : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
  rw [hsub]

end RecursionProofs
