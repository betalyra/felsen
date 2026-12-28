/**
 * Dogfooding `@tslean/*` on `@effect/cluster` shard allocation & routing invariants.
 */

export interface ShardAssignment {
  readonly shardId: bigint;
  readonly runnerId: string;
}

/** Deterministic non-negative shard index in `[0, totalShards)` for any signed hash. */
export function shardForEntity(entityHash: bigint, totalShards: bigint): bigint {
  const rem = entityHash % totalShards;
  return rem < 0n ? rem + totalShards : rem;
}

/** Clean reference specification for shard assignment: remove any prior owner of `shardId`, then bind `runnerId`. */
export function assignShardSpec(
  assignments: ReadonlyArray<ShardAssignment>,
  shardId: bigint,
  runnerId: string,
): ReadonlyArray<ShardAssignment> {
  return [
    { shardId, runnerId },
    ...assignments.filter((a) => a.shardId !== shardId),
  ];
}

/** Fast lookup of the owner of `shardId`, returning `""` if unassigned. */
export function ownerOfShard(
  assignments: ReadonlyArray<ShardAssignment>,
  shardId: bigint,
): string {
  return assignments.reduce(
    (acc, entry) => (entry.shardId === shardId ? entry.runnerId : acc),
    "",
  );
}

/** Optimized assignment implementation that prepends when unassigned and replaces when assigned. */
export function assignShardFast(
  assignments: ReadonlyArray<ShardAssignment>,
  shardId: bigint,
  runnerId: string,
): ReadonlyArray<ShardAssignment> {
  const withoutShard = assignments.filter((a) => a.shardId !== shardId);
  return [{ shardId, runnerId }, ...withoutShard];
}
