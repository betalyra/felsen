import type { LoweringPlugin } from "./emitter/types.js";
import type { LintPlugin } from "./subset-linter.js";

export type FeatureId = "float";

export interface LakeRequireSpec {
  readonly name: string;
  readonly git: string;
  readonly rev: string;
}

export interface FeatureSpec {
  readonly id: FeatureId;
  readonly description: string;
  readonly lakeRequire: LakeRequireSpec;
  readonly lintPlugin: LintPlugin;
  readonly loweringPlugin: LoweringPlugin;
}

export const floatFeature: FeatureSpec = {
  id: "float",
  description: "Opt-in IEEE-754 binary64 arithmetic verification backed by lean-dojo/FloatLib.",
  lakeRequire: {
    name: "floatlib",
    git: "https://github.com/lean-dojo/FloatLib.git",
    rev: "main",
  },
  lintPlugin: {
    name: "feature-float-lint",
    allowNumber: true,
  },
  loweringPlugin: {
    name: "feature-float-lowering",
    extraImports: ["TsLeanFloat.Prelude"],
    numberType: "FloatLib.Floats.Binary64",
  },
};

const FEATURE_REGISTRY: Readonly<Record<FeatureId, FeatureSpec>> = {
  float: floatFeature,
};

export function isFeatureId(value: string): value is FeatureId {
  return Object.prototype.hasOwnProperty.call(FEATURE_REGISTRY, value);
}

export function getFeatureSpec(id: FeatureId): FeatureSpec {
  return FEATURE_REGISTRY[id];
}

export function resolveFeaturePlugins(features?: ReadonlyArray<FeatureId>): {
  readonly lintPlugins: ReadonlyArray<LintPlugin>;
  readonly loweringPlugins: ReadonlyArray<LoweringPlugin>;
  readonly lakeRequires: ReadonlyArray<LakeRequireSpec>;
} {
  if (!features || features.length === 0) {
    return { lintPlugins: [], loweringPlugins: [], lakeRequires: [] };
  }
  const unique = Array.from(new Set(features));
  const specs = unique.map((id) => FEATURE_REGISTRY[id]);
  return {
    lintPlugins: specs.map((s) => s.lintPlugin),
    loweringPlugins: specs.map((s) => s.loweringPlugin),
    lakeRequires: specs.map((s) => s.lakeRequire),
  };
}

export function formatLakeRequiresToml(features: ReadonlyArray<FeatureId>): string {
  const { lakeRequires } = resolveFeaturePlugins(features);
  return lakeRequires
    .map(
      (req) =>
        `[[require]]\nname = "${req.name}"\ngit = "${req.git}"\nrev = "${req.rev}"`,
    )
    .join("\n\n");
}
