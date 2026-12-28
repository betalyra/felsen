# Verifying TypeScript with Lean 4: Landscape, Architectures, and Agent-First Approaches

> Research summary & architectural design notes on combining **TypeScript** with **Lean 4** for formal verification—especially in an AI-agent-driven development workflow.

---

## 1. Current Landscape & Maturity

The ecosystem for verifying TypeScript with **Lean 4** is **early-stage (research / tech-preview)**, though accelerating quickly as Lean 4 becomes the dominant proof assistant for software verification and AI-assisted proving.

There is currently **no production-hardened, drop-in Lean verifier for arbitrary TypeScript**. Existing efforts fall into five architectural groups, each with clearer, more mature precedents in other languages using Lean 4.

### Group A: TypeScript → Lean Translation (Shallow Embedding of a Subset)
* **How it works:** Parse a restricted (usually pure/functional or lightly imperative) subset of TypeScript—often with contract comments—and transpile it into Lean 4 definitions plus proof obligations.
* **TypeScript + Lean projects:**
  * **LemmaScript** (`midspiral/LemmaScript`): *Tech preview, actively developed* (Midspiral / Nada Amin et al.). Annotates `.ts` files with `//@ requires` / `//@ ensures` comments; `lsc gen --backend=lean` generates `.types.lean`, `.def.lean`, `.spec.lean`, `.proof.lean` (targeting Velvet/Mathlib), and `lsc guard` emits runtime-guarded `.guarded.ts` wrappers.
  * **Thales**: *Early/experimental*. Type-checks a pure, restricted TS subset (no mutation, classes, `async`, or `any`) and emits Lean 4 sidecar modules.
* **Mature Lean 4 benchmarks in other languages:**
  * **Aeneas** (`AeneasVerif/aeneas`) & **hax** (`cryspen/hax`) for **Rust** — proven on real-world cryptography and zkVM code (e.g., Plonky3 / Verified-zkEVM).
  * **TorchLean** (`lean-dojo/TorchLean`) for **Python (PyTorch/JAX)** computation graphs.
* **Pros:** Keeps TypeScript as the source of truth; works with existing JS/TS bundlers and IDEs; lets you verify only critical modules.
* **Cons:** Only supports a small subset of TS; the translator is part of your Trusted Computing Base (TCB). Unlike Rust, TS has no borrow checker, so translating mutable TS into pure Lean is much harder than in Aeneas.

### Group B: Lean → TypeScript Extraction / Compilation ("Correct-by-Construction")
* **How it works:** Write and prove core logic in Lean 4, then emit TypeScript/JavaScript code (or compile Lean to WebAssembly and call it from TS).
* **TypeScript + Lean projects:**
  * **leanfran** (`conao3/lean-leanfran`) / **lungo**: *Early community tools* that transpile a subset of Lean 4 definitions and boundary types into target languages including TypeScript, using differential testing against Lean's native backend.
  * **Lean 4 → WebAssembly (Wasm)**: Community Emscripten/Wasm builds run Lean 4 in browsers/Node via JS glue, though Lean 4 has no official first-class JS/TS codegen backend.
* **Mature Lean 4 benchmarks in other languages:**
  * **Lean 4 → C / native** (built into Lean 4 itself; production-grade).
  * **Sparkle HDL** (`lean-dojo/Sparkle`): Write hardware in a Lean 4 DSL, prove properties, emit synthesizable Verilog.
  * *(Outside Lean: Dafny → JS/TS, Coq/Rocq → OCaml → JS via `js_of_ocaml`, F\* → C via KaRaMeL.)*
* **Pros:** Full Lean 4 proving power with zero JS-semantics impedance mismatch; ideal for pure algorithmic cores.
* **Cons:** Core logic must be written in Lean rather than TS; generated code or Wasm can add bundle/FFI overhead; an unverified Lean→TS emitter remains in the TCB.

### Group C: Deep Embedding & Mechanized Operational Semantics
* **How it works:** Formalize the syntax, type system, and execution semantics of a subset of TypeScript/JavaScript *inside* Lean 4, then prove soundness or program properties against that calculus.
* **TypeScript + Lean projects:**
  * **TScert** (`cristianoc/TScert`, arXiv:2612.39996): *Research prototype*, evaluated on ~56 kLOC of TypeScript. Formalizes an operational calculus for strict TypeScript in Lean 4 to verify type-safety guarantees beyond `tsc` (catching `any`, type assertions, covariant mutable arrays) with explicit trust boundaries.
* **Mature Lean 4 benchmarks in other languages:**
  * **LNSym** (AWS): Symbolic simulator and formal semantics for **Armv8** machine code in Lean 4.
  * **lean-mlir** (`opencompl/lean-mlir`): Formalizing **LLVM/MLIR** SSA dialects and peephole rewrites in Lean 4.
  * *(Outside Lean: **JSCert** in Coq for ES5 JavaScript; **CompCert** in Coq for C.)*
* **Pros:** Highest mathematical rigor; minimizes the TCB by explicitly formalizing execution semantics.
* **Cons:** Very high proof effort; typically suited to metatheory or small critical kernels rather than day-to-day application code.

### Group D: Intermediate Verification Language (IVL) & Multi-Language Lowering
* **How it works:** Lower mainstream languages (JS/TS, Python, Java, C) into a shared Intermediate Verification Language formalized in Lean 4, discharging obligations via SMT solvers (Z3/cvc5) with interactive Lean proofs as fallback.
* **TypeScript + Lean projects:**
  * **Strata** (`strata-org/Strata`, AWS): *Actively developed industrial/research platform* in Lean 4 using MLIR-style dialects (`Core`, `Laurel`, `C_Simp`, `Python`, `SMT-Lib`) with pipelines targeting `JavaScript / Python / Java → Laurel → Strata Core`. Still maturing for JS/TS.
  * **Loom / Velvet** (`verse-lab/velvet`, NUS): Auto-active Dafny-style imperative verifier embedded in Lean 4 (used as a target by LemmaScript).
* **Mature Lean 4 benchmarks:** Strata (`Core`, `C_Simp`, `Python`) and Velvet.
* **Pros:** High proof automation via SMT; handles imperative control flow better than naive functional translation.
* **Cons:** Complex multi-layer toolchain; JS/TS frontends are still early; debugging failed SMT obligations across lowering passes can be difficult.

### Group E: Parallel Executable Spec + Differential Random Testing (VGD)
* **How it works:** Keep production TypeScript untouched. Write an executable reference model in Lean 4, prove mathematical theorems about the model, and run massive randomized/property-based tests (`fast-check` vs. compiled Lean binary) comparing TS and Lean outputs continuously.
* **TypeScript + Lean projects:** No dedicated TS framework yet, but immediately adoptable today with `fast-check` + a Lean CLI oracle.
* **Mature Lean 4 benchmarks in other languages:**
  * **AWS Cedar** (`cedar-policy/cedar-spec`): Gold standard of industrial Lean 4 verification—production engine in **Rust**, formal model and security proofs in **Lean 4**, bridged by nightly differential random testing.
* **Pros:** Works today on 100% unconstrained production TypeScript; no fragile transpiler; high ROI on design bugs.
* **Cons:** Provides high statistical confidence rather than a 100% mathematical proof of TS↔Lean equivalence.

---

## 2. Approaches Barely Tried (or Untried) for TypeScript + Lean 4

1. **Separation Logic / Symbolic Execution for the JS Heap in Lean 4** *(precedent: Gillian-JS in OCaml, Iris in Coq)* — Required to verify arbitrary mutable object graphs, aliasing, and prototypes without banning mutation.
2. **Refinement-Type Checker (`tsc` Extension) Backed by Lean 4** *(precedent: Refined TypeScript `rsc` with Z3, Flux for Rust)* — Attaching refinement predicates to TS types and discharging obligations via Lean (`grind` / `lean-smt`).
3. **Verified TS/JS → WebAssembly Compiler in Lean 4** — Leveraging `Wasm-DSL/spectec`'s emerging Lean 4 backend to compile a TS/JS subset to Wasm with proved semantics preservation.
4. **Verified Async / State-Machine & Distributed Protocol Models for TS** — Modeling `async/await`, event-loop interleavings, or client–server protocols in Lean 4 (similar to TLA+ or Veil) and extracting/testing TS implementations.

---

## 3. Hard Limits: What Can Realistically Be Done?

| Area | Why it's hard in TypeScript | What's realistic |
| :--- | :--- | :--- |
| **Type soundness & I/O boundaries** | `tsc` is intentionally unsound (`any`, type assertions, bivariant methods, unchecked array indexing), and types are erased at runtime. | Verify internal invariants *assuming* validated inputs; enforce runtime boundaries via `Effect.Schema` / `Zod`. |
| **Numbers & strings** | JS `number` is IEEE 754 `float64` (precision loss above $2^{53}-1$, `NaN`, `-0`, `Infinity`). Lean proofs usually assume `Nat`/`Int` or `BitVec`. | Use `BigInt` for verified arithmetic, explicitly bound safe integer ranges, or accept heavy float modeling. |
| **Mutation & aliasing** | JS objects/arrays are freely aliased and mutated; getters/setters and `Proxy` can run arbitrary code on property access. | Restrict verified code to **pure/immutable** data structures (or local non-aliased mutation). |
| **Async, DOM, Node & `npm`** | Promises, microtask queues, timers, DOM APIs, and third-party packages cannot be practically formalized end-to-end. | Treat I/O, DOM, and libraries as **opaque FFI boundaries** with assumed specifications; verify only the pure functional core. |
| **Proof maintenance cost** | Proofs break when code changes; interactive proving takes effort (though AI agents dramatically lower this cost). | Target high-value, stable core logic (state transitions, auth, billing, parsers, crypto) rather than UI/CRUD glue. |

---

## 4. Agent-First Design: Ordinary TS, No Comment Annotations, Lean on the Side

### Core Principle: Deterministic Bridge + Uncheatable Kernel
> **The bridge between TypeScript and Lean must be 100% deterministic (code, not an LLM).**

Never let an AI agent manually translate TS to Lean—it can reward-hack by translating buggy TS into clean Lean. Instead:
* **Deterministic & small (Trusted):** Linter + AST translator (or Lean→TS emitter / differential fuzzer) + Lean 4 kernel.
* **AI Agent (Untrusted, iterates in a loop):** Writes TS code and Lean proofs, fixing failures until `lint && tsc && lake build` passes.

### Why Effect-TS + Folder-Scoped Linting Is a Strong Fit
Effect-TS (`Effect<A, E, R>`) naturally solves the hardest verification problems in idiomatic TypeScript:
* **Typed errors (`E`)** → Lean `Except E A` (eliminates untyped `throw`).
* **Explicit dependencies (`R`)** → Lean `ReaderT` / abstract service typeclasses (eliminates hidden global side effects).
* **Runtime boundary schemas (`Effect.Schema`)** → Proof-carrying runtime boundary validation.
* **Structured combinators (`Effect.gen`, `Match`, immutable data)** → Lean monadic `do`-notation.

*Key rule:* Do **not** formalize Effect-TS's internal fiber runtime in Lean—treat Effect combinators as a typed monadic DSL whose abstract semantics map to Lean, while trusting the Effect runtime.

---

## 5. Four Concrete Agent-Friendly Approaches & MVP Blueprints

### Approach 1: Effect-TS "Verifiable Core" + Folder Linting → Sidecar Lean
* **Architecture:** Ordinary Effect-TS code lives in `src/verified/*.ts`. A folder-scoped lint rule restricts that folder to a clean Effect-TS subset (immutable data, `Effect.gen`/`pipe`, `Match`, `Effect.Schema`, `BigInt`/branded `SafeInt`, no `any`/`as`/`throw`). A deterministic CLI (`ts2lean`) lowers the TS AST to `.lean/generated/*.lean`; separate `proofs/*.lean` files prove theorems over it.
* **MVP (1–2 weeks):**
  1. ESLint/`ts-morph` rule for `src/verified/**` banning `any`, `as`, mutation, `throw`, `class`, and non-allowlisted imports.
  2. ~500-line TS Compiler API emitter for structs, discriminated unions, pure functions, `Effect.succeed`/`fail`/`gen`/`yield*`, `ReadonlyArray`, and `BigInt`.
  3. Map Effect `R` services to Lean `structure`s of abstract functions with assumed axioms.
  4. Prove 2–3 domain properties in `proofs/*.lean` and gate CI on `lint && ts2lean && lake build`.

### Approach 2: Pure State Machines / Reducers ("Functional Core") → Lean Invariant Proofs
* **Architecture:** Isolate state transitions into `src/machines/*.ts` as pure reducers `(state: S, event: E) => [S, Command[]]`. Everything else in the app is 100% unconstrained TS. A tiny TS→Lean compiler translates reducers into Lean `inductive` types + `def step`; `proofs/*.lean` proves global reachability invariants.
* **MVP (3–5 days):**
  1. Folder rule for `src/machines/*.ts` allowing only pure discriminated unions and `step(state, event)`.
  2. ~300-line TS Compiler API → Lean 4 emitter.
  3. Define `Reachable : State → Prop` in `proofs/Machine.lean` and prove 3 business invariants by induction.
  4. Wrap `step` with `Effect.Schema` / `Zod` validation at runtime boundaries.

### Approach 3: Lean-as-the-Spec + Tiered Verification (Fuzzing → Equivalence Proofs)
* **Architecture:** `specs/*.lean` is the executable mathematical spec + proofs of high-level laws. Agents write completely ordinary, unconstrained TS in `src/*.ts`.
  * **Tier 1 (Immediate):** `fast-check` fuzzes TS against the compiled Lean spec binary on every commit.
  * **Tier 2 (Opt-in):** Lift critical pure TS functions to Lean and require the agent to prove `∀ x, GeneratedTS.f x = Spec.f x`.
* **MVP (2–3 days):**
  1. Executable spec + theorems in `specs/domain.lean` with a JSON stdin/stdout `main`.
  2. `vitest` + `fast-check` harness asserting `deepEqual(tsResult, leanResult)` across thousands of inputs.
  3. Add Tier 2 AST-lifting selectively for the highest-risk functions.

### Approach 4: Agent-Authored Lean Kernel → Generated TypeScript Package (No Wasm)
* **Architecture:** Write and prove the critical kernel directly in Lean 4 (`packages/kernel-lean/`). A small Lean 4 metaprogram inspects `@[export_ts]` declarations (via Lean's LCNF intermediate representation, where proofs are already erased) and emits clean, zero-dependency TypeScript (`@app/kernel`).
* **MVP (1 week):**
  1. Lean 4 package with 1 core module + theorems.
  2. Lean 4 metaprogram emitting TS discriminated unions, interfaces, and functions from LCNF.
  3. Differential test comparing generated `.ts` against Lean's native evaluation on 10,000 random inputs.

### Comparison Matrix

| Approach | Effort to MVP | TS Freedom | Mathematical Guarantee | Best fit if... |
| :--- | :--- | :--- | :--- | :--- |
| **1. Effect-TS + Lint → Lean** | Medium (1–2 wks) | High (idiomatic Effect-TS) | High (for `verified/`) | You use Effect-TS and want TS as the source of truth |
| **2. Pure State Machines → Lean** | Low (3–5 days) | Full TS everywhere else | Very High (tiny TCB) | Your biggest risk is workflow / state-transition / financial invariants |
| **3. Lean Spec + Fuzzing (VGD)** | Very Low (2–3 days) | 100% unconstrained TS | Medium→High (upgradable) | You have an existing TS codebase and want strong AI guardrails immediately |
| **4. Lean Kernel → TS** | Medium (1 wk) | Full TS outside the kernel | Highest (proves on real Lean) | You're building a greenfield core engine and let agents write Lean |

---

## 6. Concrete Example: Approach 4 (Lean 4 Kernel → Generated TypeScript)

### 6.1 The Verified Core (`kernel/Payment.lean`)

```lean
namespace PaymentKernel

@[export_ts]
inductive Status where
  | pending
  | authorized (amount : Nat)
  | captured (amount : Nat) (refunded : Nat)
  | voided
  deriving Repr, DecidableEq

@[export_ts]
inductive Event where
  | authorize (amount : Nat)
  | capture
  | refund (amount : Nat)
  | void
  deriving Repr, DecidableEq

@[export_ts]
inductive PaymentError where
  | invalidTransition
  | zeroAmount
  | refundExceedsCaptured
  deriving Repr, DecidableEq

@[export_ts]
def step (s : Status) (e : Event) : Except PaymentError Status :=
  match s, e with
  | .pending, .authorize amt =>
      if amt = 0 then .error .zeroAmount
      else .ok (.authorized amt)
  | .authorized amt, .capture =>
      .ok (.captured amt 0)
  | .authorized _, .void =>
      .ok .voided
  | .captured amt refunded, .refund r =>
      if r = 0 then .error .zeroAmount
      else if refunded + r > amt then .error .refundExceedsCaptured
      else .ok (.captured amt (refunded + r))
  | _, _ => .error .invalidTransition

/-! ### Proofs (100% erased when emitting TypeScript) -/

/-- State invariant: refunded never exceeds captured, amounts are > 0. -/
def Valid : Status → Prop
  | .pending               => True
  | .authorized amt        => amt > 0
  | .captured amt refunded => amt > 0 ∧ refunded ≤ amt
  | .voided                => True

/-- Theorem 1: `step` can NEVER produce an invalid payment state. -/
theorem step_preserves_valid (s s' : Status) (e : Event)
    (hv : Valid s) (hs : step s e = .ok s') : Valid s' := by
  cases s <;> cases e <;> simp [step, Valid] at hv hs ⊢
  all_goals split_ifs at hs <;> cases hs <;> omega

/-- Theorem 2: Refunds are impossible unless the payment is already captured. -/
theorem refund_requires_captured (s s' : Status) (r : Nat)
    (hs : step s (.refund r) = .ok s') :
    ∃ amt refunded, s = .captured amt refunded := by
  cases s <;> simp [step] at hs
  exact ⟨_, _, rfl⟩

end PaymentKernel
```

### 6.2 The Generated TypeScript (`packages/kernel/src/payment.ts`)

Generated by `lake exe export-ts > packages/kernel/src/payment.ts`:
* `Nat` → `bigint` (eliminates JS `number` float64 precision bugs).
* `inductive` → strict discriminated unions.
* `Except E A` → `Result<A, E>` (or `Effect.Either`).
* `Prop`, `Valid`, and all `theorem`s are completely erased.

```ts
// AUTO-GENERATED FROM kernel/Payment.lean — DO NOT EDIT

export type Result<T, E> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly error: E };

export type Status =
  | { readonly tag: "pending" }
  | { readonly tag: "authorized"; readonly amount: bigint }
  | { readonly tag: "captured"; readonly amount: bigint; readonly refunded: bigint }
  | { readonly tag: "voided" };

export type Event =
  | { readonly tag: "authorize"; readonly amount: bigint }
  | { readonly tag: "capture" }
  | { readonly tag: "refund"; readonly amount: bigint }
  | { readonly tag: "void" };

export type PaymentError =
  | { readonly tag: "invalidTransition" }
  | { readonly tag: "zeroAmount" }
  | { readonly tag: "refundExceedsCaptured" };

export function step(s: Status, e: Event): Result<Status, PaymentError> {
  if (s.tag === "pending" && e.tag === "authorize") {
    if (e.amount === 0n) {
      return { ok: false, error: { tag: "zeroAmount" } };
    }
    return { ok: true, value: { tag: "authorized", amount: e.amount } };
  }
  if (s.tag === "authorized" && e.tag === "capture") {
    return { ok: true, value: { tag: "captured", amount: s.amount, refunded: 0n } };
  }
  if (s.tag === "authorized" && e.tag === "void") {
    return { ok: true, value: { tag: "voided" } };
  }
  if (s.tag === "captured" && e.tag === "refund") {
    if (e.amount === 0n) {
      return { ok: false, error: { tag: "zeroAmount" } };
    }
    if (s.refunded + e.amount > s.amount) {
      return { ok: false, error: { tag: "refundExceedsCaptured" } };
    }
    return {
      ok: true,
      value: { tag: "captured", amount: s.amount, refunded: s.refunded + e.amount },
    };
  }
  return { ok: false, error: { tag: "invalidTransition" } };
}
```

### 6.3 How the Lean → TS Emitter Works
1. **Tagging:** Define `@[export_ts]` via `registerTagAttribute`.
2. **Type emission:** Inspect `InductiveVal` entries in Lean's `Environment` (`Nat`/`Int` → `bigint`, `Bool` → `boolean`, `String` → `string`, `List α` → `readonly A[]`, `Option α` → `A | undefined`).
3. **Function emission:** Read compiled **LCNF** (`Lean.Compiler.LCNF.getDecl?`)—at this stage Lean has already erased all `Prop`s/proofs and lowered pattern matches into simple `cases`/`let`/`return`/call trees (~300–600 lines of Lean to emit clean TS).
4. **Hard guardrails:** Fail the build if any `@[export_ts]` declaration uses `IO`, `Float`, `partial`, or `sorry`.

### 6.4 Consuming It in Ordinary TypeScript + Testing the Emitter

```ts
import { z } from "zod"; // or Effect.Schema
import { step, type Status } from "@app/kernel/payment";

// Boundary guard: ensures JS runtime data satisfies Lean's `Nat` (>= 0n)
const NonNegBigInt = z.coerce.bigint().refine((n) => n >= 0n);

const RefundRequestSchema = z.object({
  amount: NonNegBigInt,
});

export async function handleRefundEndpoint(paymentId: string, body: unknown) {
  const { amount } = RefundRequestSchema.parse(body);
  const currentStatus: Status = await db.loadPaymentStatus(paymentId);

  const next = step(currentStatus, { tag: "refund", amount });
  if (!next.ok) {
    return { status: 400, error: next.error.tag };
  }

  await db.savePaymentStatus(paymentId, next.value);
  return { status: 200, data: next.value };
}
```

**Closing the TCB gap:** Add a CI differential test where a tiny `lake exe oracle` binary evaluates `step(s, e)` natively in Lean and `fast-check` asserts `tsStep(s, e) === leanOracleStep(s, e)` across 10,000 random inputs.
