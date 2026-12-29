export function tenthPlusFifth(): number {
  return 0.1 + 0.2;
}

export function beyondMaxSafeInteger(): number {
  return 9007199254740992 + 1;
}

export function applyDiscount(price: number, discountRate: number): number {
  return price * (1 - discountRate);
}

export function clampUnit(x: number): number {
  return x < 0 ? 0 : x > 1 ? 1 : x;
}
