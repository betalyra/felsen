namespace FelsenEffect.Core

/-- Entry in a bounded TTL `Cache`: key, cached value, and logical timestamp of insertion. -/
structure CacheEntry (K V : Type) where
  key : K
  value : V
  insertedAt : Nat
  deriving Repr, DecidableEq

/-- Bounded-capacity TTL `Cache` state with miss counter for hit/miss observability. -/
structure BoundedCache (K V : Type) where
  capacity : Nat
  ttl : Nat
  entries : List (CacheEntry K V) := []
  missCount : Nat := 0
  deriving Repr, DecidableEq

namespace Cache

def make {K V : Type} (capacity ttl : Nat) : BoundedCache K V :=
  { capacity, ttl, entries := [], missCount := 0 }

def isAlive {K V : Type} (ttl now : Nat) (e : CacheEntry K V) : Bool :=
  now - e.insertedAt < ttl

def lookup {K V : Type} [BEq K] (c : BoundedCache K V) (k : K) (now : Nat) : Option V :=
  match c.entries.find? (fun e => e.key == k && isAlive c.ttl now e) with
  | some e => some e.value
  | none => none

/-- `Cache.get`: returns cached value on live hit without calling `compute`;
    on miss, invokes `compute k`, evicts oldest entry if at capacity, and inserts `(k, v, now)`. -/
def get {K V : Type} [BEq K] (c : BoundedCache K V) (k : K) (now : Nat) (compute : K → V) :
    V × BoundedCache K V :=
  match lookup c k now with
  | some v => (v, c)
  | none =>
    let v := compute k
    let withoutOld := c.entries.filter (fun e => !(e.key == k))
    let trimmed :=
      if c.capacity == 0 then []
      else if withoutOld.length >= c.capacity then
        withoutOld.drop (withoutOld.length + 1 - c.capacity)
      else withoutOld
    let nextEntries :=
      if c.capacity == 0 then []
      else trimmed ++ [{ key := k, value := v, insertedAt := now }]
    (v, { c with entries := nextEntries, missCount := c.missCount + 1 })

/-- `Cache.invalidate`: removes a key from the cache. -/
def invalidate {K V : Type} [BEq K] (c : BoundedCache K V) (k : K) : BoundedCache K V :=
  { c with entries := c.entries.filter (fun e => !(e.key == k)) }

/-- Theorem 1 (Capacity Invariant on `invalidate`):
    Invalidating a key never increases cache size above `capacity`. -/
theorem cache_invalidate_size_le {K V : Type} [BEq K] (c : BoundedCache K V) (k : K)
    (hcap : c.entries.length ≤ c.capacity) :
    (invalidate c k).entries.length ≤ c.capacity := by
  unfold invalidate
  exact Nat.le_trans (List.length_filter_le _ _) hcap

/-- Theorem 2 (Capacity Invariant on `get`):
    `Cache.get` always preserves `entries.length ≤ capacity`. -/
theorem cache_get_size_le {K V : Type} [BEq K] (c : BoundedCache K V) (k : K) (now : Nat)
    (compute : K → V) (hcap : c.entries.length ≤ c.capacity) :
    (get c k now compute).2.entries.length ≤ c.capacity := by
  unfold get
  cases h : lookup c k now with
  | some v => exact hcap
  | none =>
    dsimp only
    by_cases h0 : c.capacity = 0
    · simp [h0]
    · have h0b : (c.capacity == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      split
      · simp only [List.length_drop]; omega
      · omega

/-- Theorem 3 (Cache Hit Does Not Recompute):
    If `k` is already live in the cache, `get` returns the cached value and keeps `missCount` unchanged. -/
theorem cache_hit_no_recompute {K V : Type} [BEq K] (c : BoundedCache K V) (k : K) (now : Nat)
    (compute : K → V) (v : V) (hhit : lookup c k now = some v) :
    get c k now compute = (v, c) := by
  unfold get
  simp [hhit]

end Cache

/- Deduplicating `RequestResolver` batching model:
   unique keys are fetched at most once and results are fanned out to all callers in order. -/
namespace Batching

def dedupKeys {K : Type} [DecidableEq K] : List K → List K
  | [] => []
  | k :: ks =>
    let rest := dedupKeys ks
    if k ∈ rest then rest else k :: rest

def runBatch {K V : Type} [DecidableEq K] (reqs : List K) (resolve : K → V) :
    List V × List K :=
  let uniqueKeys := dedupKeys reqs
  let table := uniqueKeys.map (fun k => (k, resolve k))
  let results := reqs.map (fun k =>
    match table.find? (fun p => p.1 == k) with
    | some p => p.2
    | none => resolve k)
  (results, uniqueKeys)

/-- Theorem 4 (No Duplicate Backend Fetches):
    `dedupKeys` never contains duplicate request keys. -/
theorem batch_dedup_nodup {K : Type} [DecidableEq K] (reqs : List K) :
    (dedupKeys reqs).Nodup := by
  induction reqs with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    unfold dedupKeys
    dsimp only
    split
    · exact ih
    · rename_i hnot
      exact List.nodup_cons.mpr ⟨hnot, ih⟩

/-- Theorem 5 (Batch Deduplication Reduces or Preserves Fetch Count):
    The number of backend fetches is always `≤ reqs.length`. -/
theorem batch_fetches_le_reqs {K : Type} [DecidableEq K] (reqs : List K) :
    (dedupKeys reqs).length ≤ reqs.length := by
  induction reqs with
  | nil => simp [dedupKeys]
  | cons k ks ih =>
    unfold dedupKeys
    dsimp only
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ih

/-- Theorem 6 (Fan-Out Output Length):
    Every caller in the batch receives a response (output length equals input length). -/
theorem batch_fanout_length {K V : Type} [DecidableEq K] (reqs : List K) (resolve : K → V) :
    (runBatch reqs resolve).1.length = reqs.length := by
  simp [runBatch]

end Batching

end FelsenEffect.Core
