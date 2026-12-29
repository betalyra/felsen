/**
 * Pure vanilla TypeScript Last-Write-Wins (LWW) Register CRDT (zero Effect dependency).
 *
 * Deterministic tie-breaking by `(timestamp, replicaId, value)` makes `mergeLWW`
 * a join-semilattice (idempotent, commutative, associative) -> Strong Eventual Consistency.
 */
export interface LWWRegister {
  readonly value: bigint;
  readonly timestamp: bigint;
  readonly replicaId: bigint;
}

export function mergeLWW(a: LWWRegister, b: LWWRegister): LWWRegister {
  if (a.timestamp > b.timestamp) {
    return a;
  }
  if (b.timestamp > a.timestamp) {
    return b;
  }
  if (a.replicaId > b.replicaId) {
    return a;
  }
  if (b.replicaId > a.replicaId) {
    return b;
  }
  return a.value >= b.value ? a : b;
}

export function writeLWW(reg: LWWRegister, newValue: bigint, newTimestamp: bigint): LWWRegister {
  return newTimestamp > reg.timestamp
    ? { ...reg, value: newValue, timestamp: newTimestamp }
    : reg;
}
