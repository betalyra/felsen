namespace EffectLean.Core

/-- Faithful inductive model of Effect's `Cause<E>` tree. -/
inductive Cause (E : Type) where
  | empty
  | fail (error : E)
  | die (defect : String)
  | interrupt (fiberId : Nat)
  | sequential (left right : Cause E)
  | parallel (left right : Cause E)
  deriving Repr, DecidableEq

/-- Full Effect `Exit<A, E>` carrying a full `Cause E` on failure. -/
inductive CoreExit (E A : Type) where
  | succeed (value : A)
  | failure (cause : Cause E)
  deriving Repr, DecidableEq

namespace Cause

def isEmpty {E : Type} : Cause E → Bool
  | .empty => true
  | .fail _ => false
  | .die _ => false
  | .interrupt _ => false
  | .sequential l r => l.isEmpty && r.isEmpty
  | .parallel l r => l.isEmpty && r.isEmpty

def failures {E : Type} : Cause E → List E
  | .empty => []
  | .fail e => [e]
  | .die _ => []
  | .interrupt _ => []
  | .sequential l r => l.failures ++ r.failures
  | .parallel l r => l.failures ++ r.failures

def defects {E : Type} : Cause E → List String
  | .empty => []
  | .fail _ => []
  | .die msg => [msg]
  | .interrupt _ => []
  | .sequential l r => l.defects ++ r.defects
  | .parallel l r => l.defects ++ r.defects

def interruptors {E : Type} : Cause E → List Nat
  | .empty => []
  | .fail _ => []
  | .die _ => []
  | .interrupt id => [id]
  | .sequential l r => l.interruptors ++ r.interruptors
  | .parallel l r => l.interruptors ++ r.interruptors

def isInterruptedOnly {E : Type} : Cause E → Bool
  | .empty => true
  | .fail _ => false
  | .die _ => false
  | .interrupt _ => true
  | .sequential l r => l.isInterruptedOnly && r.isInterruptedOnly
  | .parallel l r => l.isInterruptedOnly && r.isInterruptedOnly

def map {E E' : Type} (f : E → E') : Cause E → Cause E'
  | .empty => .empty
  | .fail e => .fail (f e)
  | .die msg => .die msg
  | .interrupt id => .interrupt id
  | .sequential l r => .sequential (l.map f) (r.map f)
  | .parallel l r => .parallel (l.map f) (r.map f)

def stripFailures {E : Type} : Cause E → Cause Empty
  | .empty => .empty
  | .fail _ => .empty
  | .die msg => .die msg
  | .interrupt id => .interrupt id
  | .sequential l r => .sequential l.stripFailures r.stripFailures
  | .parallel l r => .parallel l.stripFailures r.stripFailures

/-- Simplifies `empty` identity units in `sequential` and `parallel` nodes. -/
def simplify {E : Type} : Cause E → Cause E
  | .sequential l r =>
    match l.simplify, r.simplify with
    | .empty, r' => r'
    | l', .empty => l'
    | l', r' => .sequential l' r'
  | .parallel l r =>
    match l.simplify, r.simplify with
    | .empty, r' => r'
    | l', .empty => l'
    | l', r' => .parallel l' r'
  | other => other

-- ============================================================================
-- Algebraic Laws for `Cause`
-- ============================================================================

theorem map_id {E : Type} (c : Cause E) : c.map id = c := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr => simp [map, ihl, ihr]
  | parallel l r ihl ihr => simp [map, ihl, ihr]

theorem map_comp {E E' E'' : Type} (f : E → E') (g : E' → E'') (c : Cause E) :
    (c.map f).map g = c.map (g ∘ f) := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr => simp [map, ihl, ihr]
  | parallel l r ihl ihr => simp [map, ihl, ihr]

theorem failures_map {E E' : Type} (f : E → E') (c : Cause E) :
    (c.map f).failures = c.failures.map f := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr => simp [map, failures, ihl, ihr]
  | parallel l r ihl ihr => simp [map, failures, ihl, ihr]

theorem stripFailures_preserves_defects {E : Type} (c : Cause E) :
    c.stripFailures.defects = c.defects := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr => simp [stripFailures, defects, ihl, ihr]
  | parallel l r ihl ihr => simp [stripFailures, defects, ihl, ihr]

theorem stripFailures_preserves_interruptors {E : Type} (c : Cause E) :
    c.stripFailures.interruptors = c.interruptors := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr => simp [stripFailures, interruptors, ihl, ihr]
  | parallel l r ihl ihr => simp [stripFailures, interruptors, ihl, ihr]

theorem isInterruptedOnly_no_failures_or_defects {E : Type} (c : Cause E)
    (h : c.isInterruptedOnly = true) :
    c.failures = [] ∧ c.defects = [] := by
  induction c with
  | empty => simp [failures, defects]
  | fail _ => simp [isInterruptedOnly] at h
  | die _ => simp [isInterruptedOnly] at h
  | interrupt _ => simp [failures, defects]
  | sequential l r ihl ihr =>
    simp [isInterruptedOnly] at h
    rcases ihl h.1 with ⟨hfl, hdl⟩
    rcases ihr h.2 with ⟨hfr, hdr⟩
    simp [failures, defects, hfl, hfr, hdl, hdr]
  | parallel l r ihl ihr =>
    simp [isInterruptedOnly] at h
    rcases ihl h.1 with ⟨hfl, hdl⟩
    rcases ihr h.2 with ⟨hfr, hdr⟩
    simp [failures, defects, hfl, hfr, hdl, hdr]

theorem simplify_preserves_failures {E : Type} (c : Cause E) :
    c.simplify.failures = c.failures := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr =>
    simp only [simplify, failures]
    cases hl : l.simplify <;> cases hr : r.simplify <;> simp [failures, ← ihl, ← ihr, hl, hr]
  | parallel l r ihl ihr =>
    simp only [simplify, failures]
    cases hl : l.simplify <;> cases hr : r.simplify <;> simp [failures, ← ihl, ← ihr, hl, hr]

theorem simplify_preserves_defects {E : Type} (c : Cause E) :
    c.simplify.defects = c.defects := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr =>
    simp only [simplify, defects]
    cases hl : l.simplify <;> cases hr : r.simplify <;> simp [defects, ← ihl, ← ihr, hl, hr]
  | parallel l r ihl ihr =>
    simp only [simplify, defects]
    cases hl : l.simplify <;> cases hr : r.simplify <;> simp [defects, ← ihl, ← ihr, hl, hr]

theorem simplify_preserves_interruptors {E : Type} (c : Cause E) :
    c.simplify.interruptors = c.interruptors := by
  induction c with
  | empty => rfl
  | fail _ => rfl
  | die _ => rfl
  | interrupt _ => rfl
  | sequential l r ihl ihr =>
    simp only [simplify, interruptors]
    cases hl : l.simplify <;> cases hr : r.simplify <;> simp [interruptors, ← ihl, ← ihr, hl, hr]
  | parallel l r ihl ihr =>
    simp only [simplify, interruptors]
    cases hl : l.simplify <;> cases hr : r.simplify <;> simp [interruptors, ← ihl, ← ihr, hl, hr]

end Cause

end EffectLean.Core
