# Felsen

> **Pre-alpha / Highly Experimental:** Felsen is an early research prototype. APIs, lowering semantics, and Lean encodings will change without notice. **Do not use in production.**

Formal verification for plain, annotation-free TypeScript and [Effect-TS](https://effect.website) via [Lean 4](https://lean-lang.org) (`v4.37.0`). TypeScript modules live alongside collocated `*Proofs.lean` files; Felsen transpiles the TS code into Lean 4 and verifies proofs directly in the Lean kernel (0 `sorry`, 0 `admit`, 0 custom axioms, tamper-checked).

## Packages

| Package | Description | Lean Library |
|---|---|---|
| `@felsen/core` | Transpiler, subset linter, aliasing/SCC/termination passes, counterexample shrinker | `Felsen` (0 external deps) · `FelsenFloat` (opt-in `--feature float` via `FloatLib`) |
| `@felsen/effect` | Effect-TS dialect plugins, source-extracted `effect@4.2.2` modules, concurrency/STM/Stream models | `FelsenEffect` |
| `@felsen/cli` | `felsen` CLI (`init`, `lint`, `emit`, `scaffold`, `watch`, `oracle`, `check-proofs`) | — |
| `@felsen/vite` | Vite plugin for live Lean proof checking and HMR error overlays | — |

## TypeScript Support & Limits

| Category | Supported | Limits / Forbidden |
|---|---|---|
| **Numbers** | `bigint` (`Int`), `BitVec 8/32/64` + bitwise ops (`bv_decide`), opt-in `number` via `--feature float` (IEEE-754 `Binary64` via `FloatLib` + `float_decide`/`roundoff`) | `number` is forbidden by default unless `--feature float` is enabled |
| **Types & Data** | Primitives, `readonly` interfaces/structs, discriminated unions (`_tag`), tuples, `T \| undefined` / `?.` / `??`, `Brand.Branded`, ES6 `class` → `structure` | `any`, `unknown`, `null`, type assertions (`as`, `!`), OOP inheritance/prototypes |
| **Collections & Strings** | `ReadonlyArray` (`map`, `filter`, `reduce`, `find`, `flatMap`, `every`, `some`, `includes`, `concat`, `reverse`, `slice`), `Map`/`Set` (`Std.ExtHashMap`/`ExtHashSet`), `String` (`startsWith`, `endsWith`, `trim`, `toLowerCase`, `toUpperCase`, `split`, `includes`, template literals) | Mutable collection aliasing (`const b = a; b.push(1)`) and closures capturing mutated locals are rejected |
| **Control Flow** | `if`/`else`, ternary, `switch` (ADTs, strings, ints), recursion (auto-inferred termination or `partial_fixpoint`), mutual recursion (`mutual ... end`), bounded `for`/`while` lowering (`Id.run do`) | `throw`/`try`/`catch`, `async`/`await`, `for`/`while` and `let` mutation are blocked by default in the strict subset linter |
| **Proofs** | Collocated `*Proofs.lean` files with `BEGIN/END GENERATED` tamper protection; no JSDoc annotations in TS | Proofs are written in Lean 4; JS runtime semantics outside the subset are not modeled |

## Effect-TS Support (`effect@4.2.2`)

| Area | Status | Details |
|---|---|---|
| **Pure modules (source-extracted)** | Extracted from `effect/src/` | 19 modules with law proofs: `Array`, `BigInt`, `Boolean`, `ByteSize`, `Cause`, `Combiner`, `Duration`, `Equivalence`, `Exit`, `Filter`, `Function`, `Number`, `Option`, `Order`, `Ordering`, `Predicate`, `Reducer`, `Result`, `String` |
| **Errors & Services** | Supported | `Effect.gen` / `Effect.fn`, `Effect.succeed`/`fail`/`map`/`flatMap`/`catchTag`, `Match`, `Data.TaggedError`, `Context.Service`, `Schema` boundary contracts |
| **Concurrency & Resources** | Modeled in `FelsenEffect` | Abstract models + differential conformance tests against real `effect@4.2.2` for `Scope`, `Fiber`, `Ref`, `Deferred`, `Queue`, `Semaphore`, `STM`, `Stream`, `Schedule`, `Layer` DAG, `Cache`, `FiberRef` |
| **Not Supported** | Out of scope | Arbitrary I/O, timers/wall-clock semantics, FFI/DOM/Node APIs, full Fiber runtime scheduling fidelity |

## Examples

- `examples/vanilla-ts` — Pure TypeScript (`bigint`, `BitVec` + `bv_decide`, `ExtHashMap`, CRDT, mutual recursion, IEEE-754 bit-level predicates)
- `examples/float-math` — Opt-in `--feature float` (`felsen.config.json`, `0.1 + 0.2 ≠ 0.3`, `2^53 + 1 = 2^53`, symbolic `roundoff` error bounds, agent tool-approval guard, 2,320-case V8 ↔ `FloatLib` conformance test)
- `examples/payments` — Effect-TS payment & ledger invariants with Vite integration and native Lean differential oracle
- `examples/effect-uai` — Verified message-history invariants for an Effect AI agent
- `examples/effect-distributed` — Verified Effect Workflow / Cluster state invariants

## Quick Start

Requires Node.js, `pnpm`, and Lean 4 via `elan` (`leanprover/lean4:v4.37.0`).

```bash
pnpm install
pnpm verify                          # Build all @felsen/* packages, lint, run tests, verify all Lean proofs
node scripts/verify-lean.mjs --float # Also verify opt-in FloatLib proofs (requires FloatLib cache)
```

Initialize a new project with `felsen.config.json`, `lean-toolchain`, and `lakefile.toml`:

```bash
felsen init --dialect vanilla                    # Lightweight (0 external Lean deps)
felsen init --dialect vanilla --feature float    # With IEEE-754 Binary64 (FloatLib)
felsen init --dialect effect                     # With Effect-TS support
```
