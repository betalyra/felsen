export type Float64 = bigint;

export const SIGN_MASK: Float64 = 0x8000000000000000n;
export const EXP_MASK: Float64 = 0x7ff0000000000000n;
export const MANT_MASK: Float64 = 0x000fffffffffffffn;
export const ABS_MASK: Float64 = 0x7fffffffffffffffn;
export const ZERO_BITS: Float64 = 0x0000000000000000n;

export function negFloat64(bits: Float64): Float64 {
  return bits ^ SIGN_MASK;
}

export function absFloat64(bits: Float64): Float64 {
  return bits & ABS_MASK;
}

export function isNegativeFloat64(bits: Float64): boolean {
  return (bits & SIGN_MASK) !== ZERO_BITS;
}

export function isNaNFloat64(bits: Float64): boolean {
  return (bits & EXP_MASK) === EXP_MASK && (bits & MANT_MASK) !== ZERO_BITS;
}

export function isInfFloat64(bits: Float64): boolean {
  return (bits & EXP_MASK) === EXP_MASK && (bits & MANT_MASK) === ZERO_BITS;
}

export function isFiniteFloat64(bits: Float64): boolean {
  return (bits & EXP_MASK) !== EXP_MASK;
}

export function isZeroFloat64(bits: Float64): boolean {
  return (bits & ABS_MASK) === ZERO_BITS;
}
