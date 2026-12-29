import FelsenEffect.Prelude

/- BEGIN GENERATED: history-check.ts -/
namespace Generated.HistoryCheck

open FelsenEffect

inductive HistoryItem where
  | Message (text : String)
  | ToolCall (call_id : String) (name : String)
  | ToolCallOutput (call_id : String) (output : String)
  deriving Repr, DecidableEq

def isToolCall (item : HistoryItem) : Bool :=
  match item with
  | .ToolCall _ _ =>
    true
  | .Message _ =>
    false
  | .ToolCallOutput _ _ =>
    false

def isToolCallOutput (item : HistoryItem) : Bool :=
  match item with
  | .ToolCallOutput _ _ =>
    true
  | .Message _ =>
    false
  | .ToolCall _ _ =>
    false

def itemCallId (item : HistoryItem) : String :=
  match item with
  | .ToolCall item_call_id _ =>
    item_call_id
  | .ToolCallOutput item_call_id _ =>
    item_call_id
  | .Message _ =>
    ""

def findUnansweredCalls (history : List HistoryItem) : List HistoryItem :=
  let answered := (Std.ExtHashSet.ofList ((history.filter isToolCallOutput).map itemCallId))
  ((history.filter isToolCall).filter (fun c => (!(answered.contains (itemCallId c)))))

def isReconciled (history : List HistoryItem) : Bool :=
  ((Int.ofNat (findUnansweredCalls history).length) == (0 : Int))

def cancelAllPending (history : List HistoryItem) (reason : String) : List HistoryItem :=
  ((findUnansweredCalls history).map (fun call => (HistoryItem.ToolCallOutput (itemCallId call) reason)))

def reconcileHistory (history : List HistoryItem) (reason : String) : List HistoryItem :=
  (history ++ (cancelAllPending history reason))

end Generated.HistoryCheck
/- END GENERATED: history-check.ts -/

namespace HistoryCheckProofs

open Generated.HistoryCheck

/-- Equivalence Law: `isReconciled` holds iff `findUnansweredCalls` is empty. -/
theorem isReconciled_iff_empty (history : List HistoryItem) :
    isReconciled history = true ↔ findUnansweredCalls history = [] := by
  unfold isReconciled
  constructor
  · intro h
    have h0 : (findUnansweredCalls history).length = 0 := by
      have : Int.ofNat (findUnansweredCalls history).length = (0 : Int) := by simpa using h
      exact Int.ofNat.inj this
    exact List.eq_nil_of_length_eq_zero h0
  · intro h
    simp [h]

/-- Soundness Law: every call returned by `findUnansweredCalls` appears in `history`,
    is a `ToolCall`, and has NO matching `ToolCallOutput` with the same `call_id` in `history`. -/
theorem unanswered_has_no_matching_output (history : List HistoryItem) (c : HistoryItem)
    (hc : c ∈ findUnansweredCalls history) :
    c ∈ history ∧ isToolCall c = true ∧
    ∀ o ∈ history, isToolCallOutput o = true → itemCallId o ≠ itemCallId c := by
  unfold findUnansweredCalls at hc
  rw [List.mem_filter, List.mem_filter] at hc
  obtain ⟨⟨hmem, htc⟩, hno⟩ := hc
  refine ⟨hmem, htc, ?_⟩
  intro o ho hto heq
  have hmemMap : itemCallId c ∈ (history.filter isToolCallOutput).map itemCallId :=
    List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, hto⟩, heq⟩
  have hcont : ((history.filter isToolCallOutput).map itemCallId).contains (itemCallId c) = true :=
    List.contains_iff_exists_mem_beq.mpr ⟨itemCallId c, hmemMap, beq_self_eq_true _⟩
  rw [Std.ExtHashSet.contains_ofList, hcont] at hno
  exact Bool.false_ne_true hno

/-- Idempotence Law: if `history` is already reconciled, `cancelAllPending` emits nothing
    and `reconcileHistory` leaves `history` completely unchanged. -/
theorem cancelAllPending_idempotent (history : List HistoryItem) (reason : String)
    (hrec : isReconciled history = true) :
    cancelAllPending history reason = [] ∧ reconcileHistory history reason = history := by
  have hempty : findUnansweredCalls history = [] := (isReconciled_iff_empty history).mp hrec
  constructor
  · unfold cancelAllPending; simp [hempty]
  · unfold reconcileHistory cancelAllPending; simp [hempty]

/-- Completeness / Provider-Safety Law (the core guarantee of `@effect-uai/core`'s `HistoryCheck`):
    For ANY arbitrary `history` (including aborted, interrupted, or duplicated tool calls),
    appending `cancelAllPending` via `reconcileHistory` ALWAYS produces a reconciled history
    with zero orphaned `ToolCall`s. -/
theorem reconcileHistory_always_reconciles (history : List HistoryItem) (reason : String) :
    isReconciled (reconcileHistory history reason) = true := by
  rw [isReconciled_iff_empty]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have ⟨hmem, htc, hno⟩ := unanswered_has_no_matching_output _ c hc
  unfold reconcileHistory at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hInHist | hInCancel
  · -- `c` came from original `history` and is a `ToolCall`.
    -- Either `c` already had an output in `history` (contradicting `hno`),
    -- or `c ∈ findUnansweredCalls history`, so `cancelAllPending` emitted a matching output (contradicting `hno`).
    by_cases hAnswered : (history.filter isToolCallOutput |>.map itemCallId).contains (itemCallId c)
    · rw [List.contains_iff_exists_mem_beq] at hAnswered
      obtain ⟨id', hid', hbeq⟩ := hAnswered
      have heqId : itemCallId c = id' := eq_of_beq hbeq
      rw [List.mem_map] at hid'
      obtain ⟨o, ho, hoid⟩ := hid'
      rw [List.mem_filter] at ho
      have hoInRec : o ∈ reconcileHistory history reason := by
        unfold reconcileHistory; exact List.mem_append_left _ ho.1
      exact hno o hoInRec ho.2 (by rw [hoid, heqId])
    · have hFalse : ((history.filter isToolCallOutput).map itemCallId).contains (itemCallId c) = false :=
        Bool.eq_false_iff.mpr hAnswered
      have hcUnans : c ∈ findUnansweredCalls history := by
        unfold findUnansweredCalls
        rw [List.mem_filter, List.mem_filter]
        exact ⟨⟨hInHist, htc⟩, by rw [Std.ExtHashSet.contains_ofList, hFalse]; rfl⟩
      let cancelOut : HistoryItem := HistoryItem.ToolCallOutput (itemCallId c) reason
      have hOutInCancel : cancelOut ∈ cancelAllPending history reason := by
        unfold cancelAllPending
        exact List.mem_map.mpr ⟨c, hcUnans, rfl⟩
      have hOutInRec : cancelOut ∈ reconcileHistory history reason := by
        unfold reconcileHistory; exact List.mem_append_right _ hOutInCancel
      exact hno cancelOut hOutInRec rfl rfl
  · -- Every item in `cancelAllPending` is a `ToolCallOutput`, contradicting `isToolCall c = true`.
    unfold cancelAllPending at hInCancel
    rw [List.mem_map] at hInCancel
    obtain ⟨u, _, rfl⟩ := hInCancel
    simp [isToolCall] at htc

end HistoryCheckProofs
