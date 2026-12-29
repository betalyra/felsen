import FelsenEffect.Prelude

/- BEGIN GENERATED: cluster.ts -/
namespace Generated.Cluster

open FelsenEffect

structure ShardAssignment where
  shardId : Int
  runnerId : String
  deriving Repr, DecidableEq

def shardForEntity (entityHash : Int) (totalShards : Int) : Int :=
  let rem := (Int.tmod entityHash totalShards)
  (if (rem < (0 : Int)) then (rem + totalShards) else rem)

def assignShardSpec (assignments : List ShardAssignment) (shardId : Int) (runnerId : String) : List ShardAssignment :=
  ([{ shardId := shardId, runnerId := runnerId }] ++ (assignments.filter (fun a => (a.shardId != shardId))))

def ownerOfShard (assignments : List ShardAssignment) (shardId : Int) : String :=
  (assignments.foldl (fun acc entry => ((if (entry.shardId == shardId) then entry.runnerId else acc))) "")

def assignShardFast (assignments : List ShardAssignment) (shardId : Int) (runnerId : String) : List ShardAssignment :=
  let withoutShard := (assignments.filter (fun a => (a.shardId != shardId)))
  ([{ shardId := shardId, runnerId := runnerId }] ++ withoutShard)

end Generated.Cluster
/- END GENERATED: cluster.ts -/

namespace ClusterProofs

open Generated.Cluster

/-- Theorem 1 (Valid Shard Bounds for All Signed Hashes):
    For any `totalShards > 0` and ANY signed `entityHash` (positive, zero, or negative),
    `shardForEntity` always produces a valid shard index in `[0, totalShards)`. -/
theorem shardForEntity_in_bounds (entityHash totalShards : Int) (ht : totalShards > 0) :
    0 ≤ shardForEntity entityHash totalShards ∧ shardForEntity entityHash totalShards < totalShards := by
  unfold shardForEntity
  dsimp only
  have hlt : Int.tmod entityHash totalShards < totalShards := Int.tmod_lt_of_pos entityHash ht
  have hgt : -totalShards < Int.tmod entityHash totalShards := by
    have h1 := Int.tmod_lt_of_pos (-entityHash) ht
    rw [Int.neg_tmod] at h1
    omega
  by_cases hneg : Int.tmod entityHash totalShards < 0
  · simp only [hneg, ↓reduceIte]; omega
  · simp only [hneg, ↓reduceIte]; omega

/-- Theorem 2 (Relational Refinement: `assignShardFast` = `assignShardSpec`):
    The optimized implementation is extensionally identical to the clean reference specification. -/
theorem assignShard_refinement (assignments : List ShardAssignment) (shardId : Int) (runnerId : String) :
    assignShardFast assignments shardId runnerId = assignShardSpec assignments shardId runnerId := by
  rfl

/-- Theorem 3 (No Split-Brain / Single Owner Guarantee):
    After `assignShardSpec assignments shardId runnerId`, there is AT MOST ONE entry for `shardId`
    in the assignment table (in fact, exactly one — owned by `runnerId`). -/
theorem assignShard_unique_entry (assignments : List ShardAssignment) (shardId : Int) (runnerId : String) :
    ((assignShardSpec assignments shardId runnerId).filter (fun a => a.shardId == shardId)).length = 1 := by
  unfold assignShardSpec
  simp only [List.singleton_append, List.filter_cons, beq_self_eq_true, ↓reduceIte,
    List.length_cons, List.filter_filter]
  have hemp : assignments.filter (fun a => (a.shardId == shardId) && (a.shardId != shardId)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a _
    simp [bne]
  rw [hemp]
  rfl

/-- Theorem 4 (No Split-Brain Across All Shards):
    If `assignments` has no duplicate `shardId`s, `assignShardSpec` preserves uniqueness
    across the entire cluster table. -/
theorem assignShard_preserves_nodup (assignments : List ShardAssignment) (shardId : Int) (runnerId : String)
    (hnodup : (assignments.map (fun a => a.shardId)).Nodup) :
    ((assignShardSpec assignments shardId runnerId).map (fun a => a.shardId)).Nodup := by
  unfold assignShardSpec
  simp only [List.singleton_append, List.map_cons]
  apply List.nodup_cons.mpr
  constructor
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨a, ha, heq⟩ := hmem
    rw [List.mem_filter] at ha
    have hneq := ha.2
    rw [heq] at hneq
    simp [bne] at hneq
  · have hsub : ((assignments.filter (fun a => a.shardId != shardId)).map (fun a => a.shardId)).Sublist
        (assignments.map (fun a => a.shardId)) :=
      List.Sublist.map _ (List.filter_sublist)
    exact hnodup.sublist hsub

end ClusterProofs
