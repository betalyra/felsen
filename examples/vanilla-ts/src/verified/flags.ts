export type BitVec32 = bigint;

export interface UserFlags {
  readonly role: string;
  readonly baseMask: BitVec32;
  readonly overrideMask?: BitVec32;
}

export function grantFlag(perms: BitVec32, mask: BitVec32): BitVec32 {
  return perms | mask;
}

export function revokeFlag(perms: BitVec32, mask: BitVec32): BitVec32 {
  return perms & ~mask;
}

export function toggleFlag(perms: BitVec32, mask: BitVec32): BitVec32 {
  return perms ^ mask;
}

export function hasFlag(perms: BitVec32, mask: BitVec32): boolean {
  return (perms & mask) === mask;
}

export function effectiveMask(user: UserFlags): BitVec32 {
  return user.overrideMask ?? user.baseMask;
}

export function displayRole(user: UserFlags | undefined): string {
  return user?.role ?? "guest";
}

export function isEven(n: bigint): boolean {
  if (n <= 0n) {
    return true;
  }
  return isOdd(n - 1n);
}

export function isOdd(n: bigint): boolean {
  if (n <= 0n) {
    return false;
  }
  return isEven(n - 1n);
}

/** @partial_fixpoint */
export function seekTarget(current: bigint, target: bigint): bigint {
  if (current === target) {
    return current;
  }
  return seekTarget(current + 1n, target);
}
