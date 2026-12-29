import { Effect } from "effect";
import ts from "typescript";
import type { LoweringPlugin } from "./emitter/types.js";
import type { LintPlugin } from "./subset-linter.js";

export type FeatureId = "float" | "imperative";

export interface LakeRequireSpec {
  readonly name: string;
  readonly git: string;
  readonly rev: string;
}

export interface FeatureSpec {
  readonly id: FeatureId;
  readonly description: string;
  readonly lakeRequire?: LakeRequireSpec;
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
    extraImports: ["FelsenFloat.Prelude"],
    numberType: "FloatLib.Floats.Binary64",
    lowerCall: (expr, ctx, helpers) =>
      Effect.gen(function* () {
        if (!ts.isPropertyAccessExpression(expr.expression)) return undefined;
        if (!ts.isIdentifier(expr.expression.expression)) return undefined;
        const receiver = expr.expression.expression.text;
        const method = expr.expression.name.text;

        if (receiver === "Math") {
          if (method === "abs" && expr.arguments.length === 1) {
            const x = yield* helpers.emitExpr(expr.arguments[0]!, ctx);
            return `(FelsenFloat.abs ${helpers.wrapArg(x)})`;
          }
          if (method === "sqrt" && expr.arguments.length === 1) {
            const x = yield* helpers.emitExpr(expr.arguments[0]!, ctx);
            return `(FelsenFloat.sqrt ${helpers.wrapArg(x)})`;
          }
          if (method === "min" && expr.arguments.length === 2) {
            const a = yield* helpers.emitExpr(expr.arguments[0]!, ctx);
            const b = yield* helpers.emitExpr(expr.arguments[1]!, ctx);
            return `(FelsenFloat.min ${helpers.wrapArg(a)} ${helpers.wrapArg(b)})`;
          }
          if (method === "max" && expr.arguments.length === 2) {
            const a = yield* helpers.emitExpr(expr.arguments[0]!, ctx);
            const b = yield* helpers.emitExpr(expr.arguments[1]!, ctx);
            return `(FelsenFloat.max ${helpers.wrapArg(a)} ${helpers.wrapArg(b)})`;
          }
        }

        if (receiver === "Number") {
          if (method === "isNaN" && expr.arguments.length === 1) {
            const x = yield* helpers.emitExpr(expr.arguments[0]!, ctx);
            return `(FelsenFloat.isNaN ${helpers.wrapArg(x)})`;
          }
          if (method === "isFinite" && expr.arguments.length === 1) {
            const x = yield* helpers.emitExpr(expr.arguments[0]!, ctx);
            return `(FelsenFloat.isFinite ${helpers.wrapArg(x)})`;
          }
        }

        return undefined;
      }),
  },
};

export const imperativeFeature: FeatureSpec = {
  id: "imperative",
  description:
    "Opt-in safe imperative subset: allows bounded for/for...of/while loops and local `let` mutations lowered to Lean `Id.run do` and checked by aliasing soundness.",
  lintPlugin: {
    name: "feature-imperative-lint",
    allowImperative: true,
  },
  loweringPlugin: {
    name: "feature-imperative-lowering",
  },
};

const FEATURE_REGISTRY: Readonly<Record<FeatureId, FeatureSpec>> = {
  float: floatFeature,
  imperative: imperativeFeature,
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
    lakeRequires: specs
      .map((s) => s.lakeRequire)
      .filter((r): r is LakeRequireSpec => r !== undefined),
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
