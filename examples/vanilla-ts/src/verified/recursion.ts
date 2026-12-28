/** @termination_by n.toNat */
export function triangularSum(n: bigint): bigint {
  return n <= 0n ? 0n : n + triangularSum(n - 1n);
}

export function powerOfTwo(n: bigint): bigint {
  return n <= 0n ? 1n : 2n * powerOfTwo(n - 1n);
}
