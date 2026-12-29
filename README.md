# Felsen

[![CI](https://github.com/betalyra/felsen/actions/workflows/ci.yml/badge.svg)](https://github.com/betalyra/felsen/actions/workflows/ci.yml)
[![npm](https://img.shields.io/npm/v/@felsen/cli/alpha)](https://www.npmjs.com/package/@felsen/cli)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](./LICENSE)

> **Pre-alpha / Highly Experimental:** Felsen is an early research prototype. APIs, lowering semantics, and Lean encodings will change without notice. **Do not use in production.**

Formal verification for plain, annotation-free TypeScript and [Effect-TS](https://effect.website) via [Lean 4](https://lean-lang.org) (`v4.37.0`). Write normal TypeScript in `src/verified/`, keep Lean 4 proofs side-by-side in `*Proofs.lean`, and let Felsen transpile, tamper-check, and verify theorems directly in the Lean kernel (0 `sorry`, 0 `admit`, 0 custom axioms).

```ts
// src/verified/example.ts — plain TypeScript, zero annotations
export function clamp(value: bigint, low: bigint, high: bigint): bigint {
  if (value < low) return low;
  if (value > high) return high;
  return value;
}
```

```lean
-- src/verified/ExampleProofs.lean — kernel-checked Lean 4 proof
theorem clamp_in_bounds (v lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clamp v lo hi ∧ clamp v lo hi ≤ hi := by
  unfold clamp; split <;> try split <;> omega
```

**Vanilla TypeScript** (`wallet.ts` ↔ `WalletProofs.lean`)

https://github.com/user-attachments/assets/0334f286-9a82-4bf8-9fd4-39432073ab5f

**Effect-TS** (`ledger.ts` ↔ `LedgerProofs.lean`)

https://github.com/user-attachments/assets/6b09dcd2-108b-4a05-8b61-4c5b6a7fa3c5

---

## Quick Start

**Prerequisites:** Node.js ≥ 22, `pnpm`, and Lean 4 via [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.37.0`).

```bash
# 1. Install
pnpm add -D @felsen/cli@alpha @felsen/core@alpha
# Optional, for Effect-TS projects:
pnpm add -D @felsen/effect@alpha

# 2. Initialize felsen.config.json, lean-toolchain, lakefile.toml, and src/verified/
pnpm felsen init --dialect vanilla                     # 0 external Lean deps
pnpm felsen init --dialect vanilla --feature float     # + IEEE-754 Binary64 (FloatLib)
pnpm felsen init --dialect vanilla --feature imperative # + bounded loops & local let
pnpm felsen init --dialect effect                      # Effect-TS dialect
```

### Daily Workflow

```bash
# 1. Write plain TypeScript in src/verified/pricing.ts
# 2. Scaffold collocated src/verified/PricingProofs.lean
pnpm felsen scaffold --file src/verified/pricing.ts

# 3. Transpile TS -> Lean & verify proofs
pnpm felsen emit
lake build
pnpm felsen check-proofs --verify-axioms true --check-tamper true

# Or run live incremental verification on save:
pnpm felsen watch
```

### Using Felsen with an AI Coding Agent

Drop this snippet into your `AGENTS.md` / rules file so your coding agent can write and verify proofs automatically:

```markdown
## Formal Verification (Felsen)
- Put verifiable business logic in `src/verified/*.ts` using plain TypeScript (no JSDoc proof annotations).
- Collocate proofs in `src/verified/<Name>Proofs.lean` between `/- BEGIN GENERATED: <file>.ts -/` and `/- END GENERATED: <file>.ts -/`. Never hand-edit generated blocks.
- After editing TS or `.lean` files, run:
  `pnpm felsen lint && pnpm felsen emit && lake build && pnpm felsen check-proofs --verify-axioms true --check-tamper true`
- Proofs must compile with 0 warnings, 0 `sorry`, 0 `admit`, and 0 custom axioms.
```

---

## Packages

| Package | Purpose | Lean Library |
|---|---|---|
| `@felsen/core` | Transpiler, subset linter, aliasing/SCC/termination passes, counterexample shrinker | `Felsen` (0 deps) · `FelsenFloat` (opt-in `FloatLib`) |
| `@felsen/effect` | Effect-TS dialect plugins, 19 source-extracted `effect@4.2.2` modules, concurrency/STM/Stream models | `FelsenEffect` |
| `@felsen/cli` | `felsen` CLI (`init`, `lint`, `emit`, `scaffold`, `watch`, `oracle`, `check-proofs`) | — |
| `@felsen/vite` | Vite plugin for live Lean proof checking and HMR error overlays | — |

---

## Vanilla TypeScript Support

| Area | Status | Supported Today | Missing / Forbidden |
|---|---|---|---|
| **Integers & Bitvectors** | ✅ Supported | `bigint` (`Int`), `BitVec 8/32/64`, bitwise ops (`& \| ^ << >>> ~`) + `bv_decide` | — |
| **IEEE-754 `number`** | 🟡 Opt-in | `--feature float`: 53-bit `Binary64` via `FloatLib` (`+ - * /`, `Math.abs/sqrt/min/max`, `Number.isNaN/isFinite`, `float_decide`, symbolic `roundoff` bounds) | Forbidden by default; `Math.floor/ceil/round/pow/log/exp` not yet lowered |
| **Types & Unions** | ✅ Supported | `readonly` structs/interfaces, `_tag` unions, tuples, `T \| undefined`, `?.`, `??`, `Brand.Branded`, flat ES6 `class` → `structure` | `any`, `unknown`, `null`, `as` / `!` casts, OOP inheritance/prototypes |
| **Arrays, Maps, Sets** | ✅ Supported | `map`, `filter`, `reduce`, `find`, `flatMap`, `every`, `some`, `includes`, `concat`, `reverse`, `slice`, `Map`/`Set`/`Record` (`Std.ExtHashMap`/`ExtHashSet` + `grind`, `.has/.get/.size/.delete`) | `Array.sort`/`groupBy`, `Map.keys/values/entries`, `Object.keys/entries` |
| **Strings** | 🟡 Partial | `startsWith`, `endsWith`, `trim`, `toLowerCase`, `toUpperCase`, `split`, `includes`, `replace`/`replaceAll`, `+`, template literals | `slice`/`substring`, `indexOf`, `RegExp` |
| **Control Flow & Recursion** | ✅ Supported | `if`/`else`, ternary, `switch` (ADTs, strings, ints), annotation-free recursion (`termination_by` + `partial_fixpoint`), mutual recursion (`mutual ... end`), Tarjan SCC | `throw`/`try`/`catch`, `async`/`await` |
| **Imperative Loops & `let`** | 🟡 Opt-in | `--feature imperative`: bounded `for`/`for...of`/`while` + local `let` lowered to `Id.run do` with aliasing soundness checks | Blocked by default; `var`, `delete`, `do...while`, `for...in`, mutable collection aliasing, closures capturing mutated locals |
| **Other Builtins** | ❌ Not yet | — | `Uint8Array`/`DataView`, `Date`, polymorphic `BEq`/`Ord` typeclasses |

---

## Effect-TS Support (`effect@4.2.2`)

| Area | How It's Verified | Supported Today | Missing / Why Modeled |
|---|---|---|---|
| **Pure Stdlib Modules (19)** | ✅ **Source-extracted** from `effect/src/*.ts` | `Array`, `BigInt`, `Boolean`, `ByteSize`, `Cause`, `Combiner`, `Duration`, `Equivalence`, `Exit`, `Filter`, `Function`, `Number`, `Option`, `Order`, `Ordering`, `Predicate`, `Reducer`, `Result`, `String` (with `dual()` overload inference & 18 law proof suites) | `Chunk`, `HashMap`, `HashSet`, `Struct`, `Tuple`, `BigDecimal`, pure `Schedule` decision logic |
| **Effect & Typed Errors** | ✅ **Supported** | `Effect.gen` / `Effect.fn`, `succeed`/`fail`/`map`/`flatMap`/`catchTag`, `Match`, `Data.TaggedError`, `Context.Service`, source-extracted `Cause` + `Exit` | `zip`, `race`, `retry`, `timeout` lowering |
| **Effect `Schema`** | 🟡 **Partial** | `Schema.transform`/`transformOrFail`/`decodeTo` codecs, `Schema.check` (`makeFilter`, `isGreaterThan`/`LessThan`, `isNonEmpty`, `isMinLength`/`MaxLength`) → Lean `Prop` preconditions | Full dependent subtype generation (`{ x : Int // ... }`) & nested schema ASTs |
| **Concurrency, STM, Stream, Layer** | 🔷 **Hand-modeled in Lean** | `Scope`, `Fiber`, `Ref`, `Deferred`, `Queue`, `Semaphore`, `STM`, `Stream`, `Schedule`, `Layer` DAG, `Cache`, `FiberRef` — validated via differential conformance tests against real `effect@4.2.2` | Modeled because Effect's runtime fiber scheduler, mutable refs, and async queues cannot be transpiled directly from JS source; `PubSub` / `SynchronizedRef` missing |
| **Runtime I/O & FFI** | ❌ **Not supported** | — | Arbitrary I/O, wall-clock timers, DOM/Node APIs, full fiber scheduling fidelity |

---

## Examples & Contributing

- `examples/vanilla-ts` — Pure TS (`bigint`, `BitVec` + `bv_decide`, `ExtHashMap`, CRDT, mutual recursion, `--feature imperative` loops)
- `examples/float-math` — `--feature float` (`0.1 + 0.2 ≠ 0.3`, `2^53 + 1 = 2^53`, symbolic `roundoff` bounds, agent guard, 2,320-case V8 ↔ `FloatLib` conformance test)
- `examples/payments` — Effect-TS payment & ledger invariants with Vite plugin and native Lean oracle
- `examples/effect-uai` — Verified message-history invariants for an Effect AI agent
- `examples/effect-distributed` — Verified Effect Workflow / Cluster state invariants

```bash
pnpm install
pnpm verify                          # Build all packages, lint, run tests, verify all Lean proofs
node scripts/verify-lean.mjs --float # Also verify opt-in FloatLib proofs
```

## License

[MIT](./LICENSE)
