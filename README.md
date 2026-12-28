# effect-verified

Monorepo implementing **Approach 1: Effect-TS "Verifiable Core" + Folder Linting → Collocated Lean 4 Proofs** using Effect v4 and Lean 4.

## Workspace Layout

```text
├── packages/
│   └── effect-lean/          # Generic, reusable verifier package (CLI + linter + ts2lean + Lean prelude)
│       ├── src/              # subset-linter.ts, ts2lean.ts, cli.ts (`effect-lean` bin)
│       ├── lean/             # Reusable Lean 4 library (`EffectLean.Prelude`)
│       └── tests/
└── examples/
    └── payments/             # Independent example app consuming `effect-lean`
        ├── lakefile.toml     # Wires `EffectLean`, `.effect-lean/Generated`, and collocated `src/verified/*Proofs.lean`
        ├── .effect-lean/     # Auto-generated Lean modules (gitignored)
        └── src/
            ├── verified/     # Collocated TypeScript + Lean 4 proofs!
            │   ├── payment.ts
            │   ├── PaymentProofs.lean
            │   ├── ledger.ts
            │   └── LedgerProofs.lean
            └── runtime/      # Unconstrained Effect-TS (Effect Schema boundaries + live Layers)
```

## How Collocation Works with Lean 4 (Lake)

- TypeScript ignores `.lean` files and Lake ignores `.ts` files, so `payment.ts` and `PaymentProofs.lean` live side-by-side in `src/verified/`.
- Auto-generated Lean translations are written to `.effect-lean/Generated/*.lean` (gitignored, never hand-edited).
- `examples/payments/lakefile.toml` declares:
  - `[[require]]` pointing to `packages/effect-lean/lean` (`EffectLean.Prelude`)
  - `[[lean_lib]] name = "Generated"` with `srcDir = ".effect-lean"`
  - `[[lean_lib]] name = "Proofs"` with `srcDir = "src/verified"` and `roots = ["PaymentProofs", "LedgerProofs"]`

## Commands

```bash
pnpm verify                          # Build effect-lean, test it, and verify examples/payments end-to-end
pnpm --filter effect-lean test       # Test the generic verifier package
pnpm --filter @examples/payments verify
```
