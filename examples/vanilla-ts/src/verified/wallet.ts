export interface Wallet {
  readonly balance: bigint;
  readonly frozen: boolean;
}

export function deposit(wallet: Wallet, amount: bigint): Wallet {
  if (wallet.frozen || amount <= 0n) {
    return wallet;
  }
  return { balance: wallet.balance + amount, frozen: wallet.frozen };
}

export function withdraw(wallet: Wallet, amount: bigint): Wallet {
  if (wallet.frozen || amount <= 0n || amount > wallet.balance) {
    return wallet;
  }
  return { balance: wallet.balance - amount, frozen: wallet.frozen };
}
