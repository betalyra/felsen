import fs from "node:fs";
import path from "node:path";
import type { DialectId } from "./dialect.js";
import { type FeatureId, formatLakeRequiresToml, isFeatureId } from "./features.js";

export const DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0";
export const FELSEN_CONFIG_FILENAME = "felsen.config.json";

export interface FelsenConfig {
  readonly dialect?: DialectId | "effect-core";
  readonly features?: ReadonlyArray<FeatureId>;
  readonly verifiedDir?: string;
  readonly outDir?: string;
  readonly lakeDir?: string;
  readonly modulePrefix?: string;
  readonly tsconfig?: string;
}

/**
 * Loads `felsen.config.json` from `cwd` if present. CLI flags override any values specified here.
 */
export function loadFelsenConfig(cwd: string): FelsenConfig | undefined {
  const configPath = path.join(cwd, FELSEN_CONFIG_FILENAME);
  if (!fs.existsSync(configPath)) return undefined;
  try {
    const raw = JSON.parse(fs.readFileSync(configPath, "utf8")) as Record<string, unknown>;
    const dialect =
      raw.dialect === "vanilla" || raw.dialect === "effect" || raw.dialect === "effect-core"
        ? raw.dialect
        : undefined;
    const features = Array.isArray(raw.features)
      ? raw.features.filter((f): f is FeatureId => typeof f === "string" && isFeatureId(f))
      : undefined;
    return {
      ...(dialect !== undefined ? { dialect } : {}),
      ...(features !== undefined && features.length > 0 ? { features } : {}),
      ...(typeof raw.verifiedDir === "string" ? { verifiedDir: raw.verifiedDir } : {}),
      ...(typeof raw.outDir === "string" ? { outDir: raw.outDir } : {}),
      ...(typeof raw.lakeDir === "string" ? { lakeDir: raw.lakeDir } : {}),
      ...(typeof raw.modulePrefix === "string" ? { modulePrefix: raw.modulePrefix } : {}),
      ...(typeof raw.tsconfig === "string" ? { tsconfig: raw.tsconfig } : {}),
    };
  } catch {
    return undefined;
  }
}

export function renderInitLakefileToml(opts: {
  readonly projectName: string;
  readonly dialect: DialectId;
  readonly features: ReadonlyArray<FeatureId>;
  readonly verifiedDir?: string;
  readonly roots?: ReadonlyArray<string>;
}): string {
  const srcDir = opts.verifiedDir ?? "src/verified";
  const hasFloat = opts.features.includes("float");
  const roots = opts.roots ?? ["ExampleProofs"];
  const lines: Array<string> = [
    `name = ${JSON.stringify(opts.projectName)}`,
    `version = "0.1.0"`,
    `defaultTargets = ["Proofs"]`,
    ``,
  ];

  if (opts.dialect === "effect") {
    // Declare `Felsen` explicitly at the root so Lake resolves it from `node_modules/@felsen/core/lean`
    // rather than `FelsenEffect`'s monorepo-relative `../../core/lean`.
    lines.push(
      `[[require]]`,
      `name = "Felsen"`,
      `path = "node_modules/@felsen/core/lean"`,
      ``,
      `[[require]]`,
      `name = "FelsenEffect"`,
      `path = "node_modules/@felsen/effect/lean"`,
      ``,
    );
  } else if (hasFloat) {
    lines.push(
      `[[require]]`,
      `name = "FelsenFloat"`,
      `path = "node_modules/@felsen/core/lean-float"`,
      ``,
    );
  } else {
    lines.push(
      `[[require]]`,
      `name = "Felsen"`,
      `path = "node_modules/@felsen/core/lean"`,
      ``,
    );
  }

  if (opts.dialect === "effect" && opts.features.length > 0) {
    const reqs = formatLakeRequiresToml(opts.features);
    if (reqs.length > 0) lines.push(reqs, ``);
  }

  const rootsStr = roots.map((r) => JSON.stringify(r)).join(", ");
  lines.push(
    `[[lean_lib]]`,
    `name = "Proofs"`,
    `srcDir = ${JSON.stringify(srcDir)}`,
    `roots = [${rootsStr}]`,
    ``,
  );

  return lines.join("\n");
}

/**
 * Registers a `<Name>Proofs` root in `lakefile.toml`'s `roots = [...]` array if not already present.
 */
export function registerProofRootInLakefile(lakefilePath: string, rootName: string): boolean {
  if (!fs.existsSync(lakefilePath)) return false;
  const content = fs.readFileSync(lakefilePath, "utf8");
  const rootsRe = /roots\s*=\s*\[([^\]]*)\]/;
  const match = rootsRe.exec(content);
  if (!match) return false;

  const existing = match[1]!
    .split(",")
    .map((s) => s.trim().replace(/^"|"$/g, ""))
    .filter(Boolean);
  if (existing.includes(rootName)) return false;

  const updatedRoots = [...existing, rootName].map((r) => JSON.stringify(r)).join(", ");
  const updated = content.replace(rootsRe, `roots = [${updatedRoots}]`);
  fs.writeFileSync(lakefilePath, updated, "utf8");
  return true;
}

export function renderStarterExampleFiles(opts: {
  readonly dialect: DialectId;
  readonly modulePrefix?: string;
}): { readonly tsContent: string; readonly leanContent: string } {
  const prefix = opts.modulePrefix ?? "Generated";
  if (opts.dialect === "effect") {
    return {
      tsContent: [
        `import { Effect } from "effect";`,
        ``,
        `export type WithdrawalError = { readonly _tag: "InsufficientFunds"; readonly shortfall: bigint };`,
        ``,
        `export function withdraw(balance: bigint, amount: bigint): Effect.Effect<bigint, WithdrawalError> {`,
        `  if (amount > balance) {`,
        `    return Effect.fail({ _tag: "InsufficientFunds", shortfall: amount - balance });`,
        `  }`,
        `  return Effect.succeed(balance - amount);`,
        `}`,
        ``,
      ].join("\n"),
      leanContent: [
        `import FelsenEffect.Prelude`,
        ``,
        `/- BEGIN GENERATED: example.ts -/`,
        `namespace ${prefix}.Example`,
        ``,
        `open FelsenEffect`,
        ``,
        `inductive WithdrawalError where`,
        `  | InsufficientFunds (shortfall : Int)`,
        `  deriving Repr, DecidableEq`,
        ``,
        `def withdraw (balance : Int) (amount : Int) : Except WithdrawalError Int :=`,
        `  if (amount > balance) then`,
        `    Except.error (WithdrawalError.InsufficientFunds (amount - balance))`,
        `  else`,
        `    Except.ok (balance - amount)`,
        ``,
        `end ${prefix}.Example`,
        `/- END GENERATED: example.ts -/`,
        ``,
        `namespace ExampleProofs`,
        ``,
        `open ${prefix}.Example`,
        ``,
        `/-- Successful withdrawal never produces a negative balance. -/`,
        `theorem withdraw_nonneg (balance amount remaining : Int)`,
        `    (h : withdraw balance amount = Except.ok remaining) : remaining ≥ 0 := by`,
        `  unfold withdraw at h`,
        `  split at h`,
        `  · cases h`,
        `  · cases h; omega`,
        ``,
        `end ExampleProofs`,
        ``,
      ].join("\n"),
    };
  }

  return {
    tsContent: [
      `export function clamp(value: bigint, low: bigint, high: bigint): bigint {`,
      `  if (value < low) return low;`,
      `  if (value > high) return high;`,
      `  return value;`,
      `}`,
      ``,
    ].join("\n"),
    leanContent: [
      `import Felsen.Prelude`,
      ``,
      `/- BEGIN GENERATED: example.ts -/`,
      `namespace ${prefix}.Example`,
      ``,
      `open Felsen`,
      ``,
      `def clamp (value : Int) (low : Int) (high : Int) : Int :=`,
      `  if (value < low) then`,
      `    low`,
      `  else`,
      `    if (value > high) then`,
      `      high`,
      `    else`,
      `      value`,
      ``,
      `end ${prefix}.Example`,
      `/- END GENERATED: example.ts -/`,
      ``,
      `namespace ExampleProofs`,
      ``,
      `open ${prefix}.Example`,
      ``,
      `/-- \`clamp\` always stays within \`[low, high]\` whenever \`low ≤ high\`. -/`,
      `theorem clamp_in_bounds (v lo hi : Int) (h : lo ≤ hi) :`,
      `    lo ≤ clamp v lo hi ∧ clamp v lo hi ≤ hi := by`,
      `  unfold clamp`,
      `  split <;> try split <;> omega`,
      ``,
      `end ExampleProofs`,
      ``,
    ].join("\n"),
  };
}
