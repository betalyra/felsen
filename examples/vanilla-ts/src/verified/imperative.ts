export function sumPositives(xs: ReadonlyArray<bigint>): bigint {
  let total = 0n;
  for (const x of xs) {
    if (x > 0n) {
      total += x;
    }
  }
  return total;
}

export function countAbove(xs: ReadonlyArray<bigint>, threshold: bigint): bigint {
  let count = 0n;
  for (const x of xs) {
    if (x > threshold) {
      count += 1n;
    }
  }
  return count;
}

export function filterPositive(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  const out: Array<bigint> = [];
  for (const x of xs) {
    if (x > 0n) {
      out.push(x);
    }
  }
  return out;
}
