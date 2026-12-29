import Felsen.Prelude

/- BEGIN GENERATED: crdt.ts -/
namespace Generated.Crdt

open Felsen

structure LWWRegister where
  value : Int
  timestamp : Int
  replicaId : Int
  deriving Repr, DecidableEq

def mergeLWW (a : LWWRegister) (b : LWWRegister) : LWWRegister :=
  if (a.timestamp > b.timestamp) then
    a
  else
    if (b.timestamp > a.timestamp) then
      b
    else
      if (a.replicaId > b.replicaId) then
        a
      else
        if (b.replicaId > a.replicaId) then
          b
        else
          (if (a.value >= b.value) then a else b)

def writeLWW (reg : LWWRegister) (newValue : Int) (newTimestamp : Int) : LWWRegister :=
  (if (newTimestamp > reg.timestamp) then { reg with value := newValue, timestamp := newTimestamp } else reg)

end Generated.Crdt
/- END GENERATED: crdt.ts -/

namespace CrdtProofs

open Generated.Crdt

/-- SEC Law 1 (Idempotence): merging a replica with itself is a no-op. -/
theorem mergeLWW_idempotent (a : LWWRegister) : mergeLWW a a = a := by
  unfold mergeLWW
  simp

/-- SEC Law 2 (Commutativity): replica merge order never affects converged state. -/
theorem mergeLWW_commutative (a b : LWWRegister) : mergeLWW a b = mergeLWW b a := by
  rcases a with ⟨va, ta, ra⟩
  rcases b with ⟨vb, tb, rb⟩
  unfold mergeLWW
  dsimp only
  by_cases h1 : ta > tb
  · have h1' : ¬(tb > ta) := by omega
    simp [h1, h1']
  · by_cases h2 : tb > ta
    · simp [h1, h2]
    · have hteq : ta = tb := by omega
      subst hteq
      simp only [h1, ↓reduceIte]
      by_cases h3 : ra > rb
      · have h3' : ¬(rb > ra) := by omega
        simp [h3, h3']
      · by_cases h4 : rb > ra
        · simp [h3, h4]
        · have hreq : ra = rb := by omega
          subst hreq
          simp only [h3, ↓reduceIte]
          by_cases h5 : va ≥ vb
          · by_cases h6 : vb ≥ va
            · have hveq : va = vb := by omega
              subst hveq; simp
            · simp [h5, h6]
          · have h6 : vb ≥ va := by omega
            simp [h5, h6]

/-- Helper: total lexicographic preorder behind `mergeLWW`. -/
private def lwwLe (a b : LWWRegister) : Prop :=
  a.timestamp < b.timestamp ∨
  (a.timestamp = b.timestamp ∧ a.replicaId < b.replicaId) ∨
  (a.timestamp = b.timestamp ∧ a.replicaId = b.replicaId ∧ a.value ≤ b.value)

private theorem mergeLWW_eq_left_or_right (a b : LWWRegister) :
    (mergeLWW a b = a ∧ lwwLe b a) ∨ (mergeLWW a b = b ∧ lwwLe a b) := by
  rcases a with ⟨va, ta, ra⟩
  rcases b with ⟨vb, tb, rb⟩
  unfold mergeLWW lwwLe
  dsimp only
  by_cases h1 : ta > tb
  · left; simp [h1]
  · by_cases h2 : tb > ta
    · right; simp [h1, h2]
    · have hteq : ta = tb := by omega
      subst hteq
      simp only [h1, ↓reduceIte]
      by_cases h3 : ra > rb
      · left; simp [h3]
      · by_cases h4 : rb > ra
        · right; simp [h3, h4]
        · have hreq : ra = rb := by omega
          subst hreq
          simp only [h3, ↓reduceIte]
          by_cases h5 : va ≥ vb
          · left; simp [h5]
          · right; simp [h5]; omega

private theorem mergeLWW_of_le {a b : LWWRegister} (h : lwwLe a b) : mergeLWW a b = b := by
  rcases a with ⟨va, ta, ra⟩
  rcases b with ⟨vb, tb, rb⟩
  unfold lwwLe at h
  unfold mergeLWW
  dsimp only at h ⊢
  rcases h with hlt | ⟨ht, hr⟩ | ⟨ht, hr, hv⟩
  · have h1 : ¬(ta > tb) := by omega
    have h2 : tb > ta := by omega
    simp [h1, h2]
  · subst ht
    have h1 : ¬(ta > ta) := by omega
    have h3 : ¬(ra > rb) := by omega
    have h4 : rb > ra := by omega
    simp [h1, h3, h4]
  · subst ht; subst hr
    have h1 : ¬(ta > ta) := by omega
    have h3 : ¬(ra > ra) := by omega
    by_cases hveq : va = vb
    · subst hveq; simp [h1, h3]
    · have h5 : ¬(va ≥ vb) := by omega
      simp [h1, h3, h5]

private theorem lwwLe_trans {a b c : LWWRegister} (hab : lwwLe a b) (hbc : lwwLe b c) : lwwLe a c := by
  rcases a with ⟨va, ta, ra⟩
  rcases b with ⟨vb, tb, rb⟩
  rcases c with ⟨vc, tc, rc⟩
  unfold lwwLe at *
  dsimp only at *
  rcases hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hbc with g1 | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
  · left; omega
  · left; omega
  · left; omega
  · left; omega
  · right; left; omega
  · right; left; omega
  · left; omega
  · right; left; omega
  · right; right; omega

/-- SEC Law 3 (Associativity): grouping of merges across any network topology never changes the result. -/
theorem mergeLWW_associative (a b c : LWWRegister) :
    mergeLWW (mergeLWW a b) c = mergeLWW a (mergeLWW b c) := by
  rcases mergeLWW_eq_left_or_right a b with ⟨hab, hba⟩ | ⟨hab, hba⟩ <;>
    rcases mergeLWW_eq_left_or_right b c with ⟨hbc, hcb⟩ | ⟨hbc, hcb⟩
  · rw [hab, hbc, hab]
    rw [mergeLWW_commutative a c, mergeLWW_of_le (lwwLe_trans hcb hba)]
  · rw [hab, hbc]
  · rw [hab, hbc, hab]
  · rw [hab, hbc]
    rw [mergeLWW_of_le (lwwLe_trans hba hcb)]

/-- Monotonicity Law: `mergeLWW` never decreases either replica's timestamp. -/
theorem mergeLWW_timestamp_monotonic (a b : LWWRegister) :
    (mergeLWW a b).timestamp ≥ a.timestamp ∧ (mergeLWW a b).timestamp ≥ b.timestamp := by
  rcases a with ⟨va, ta, ra⟩
  rcases b with ⟨vb, tb, rb⟩
  unfold mergeLWW
  dsimp only
  by_cases h1 : ta > tb
  · simp [h1]; omega
  · by_cases h2 : tb > ta
    · simp [h1, h2]; omega
    · by_cases h3 : ra > rb
      · simp [h1, h2, h3]; omega
      · by_cases h4 : rb > ra
        · simp [h1, h2, h3, h4]; omega
        · by_cases h5 : va ≥ vb
          · simp [h1, h2, h3, h4, h5]; omega
          · simp [h1, h2, h3, h4, h5]; omega

theorem writeLWW_timestamp_monotonic (reg : LWWRegister) (v t : Int) :
    (writeLWW reg v t).timestamp ≥ reg.timestamp := by
  unfold writeLWW
  split <;> simp <;> omega

end CrdtProofs
