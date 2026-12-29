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
}): string {
  const srcDir = opts.verifiedDir ?? "src/verified";
  const hasFloat = opts.features.includes("float");
  const lines: Array<string> = [
    `name = ${JSON.stringify(opts.projectName)}`,
    `version = "0.1.0"`,
    `defaultTargets = ["Proofs"]`,
    ``,
  ];

  if (opts.dialect === "effect") {
    lines.push(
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
    lines.push(formatLakeRequiresToml(opts.features), ``);
  }

  lines.push(
    `[[lean_lib]]`,
    `name = "Proofs"`,
    `srcDir = ${JSON.stringify(srcDir)}`,
    `roots = []`,
    ``,
  );

  return lines.join("\n");
}
