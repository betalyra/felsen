import type { EmitOptions } from "./emitter/types.js";

export type DialectId = "vanilla" | "effect";

export interface LoweringDialect {
  readonly id: DialectId;
  readonly preludeModule: string;
  readonly preludeNamespace: string;
  readonly defaultOutDir: string;
}

export const vanillaDialect: LoweringDialect = {
  id: "vanilla",
  preludeModule: "TsLean.Prelude",
  preludeNamespace: "TsLean",
  defaultOutDir: ".tslean/Generated",
};

export const effectDialectPreset: LoweringDialect = {
  id: "effect",
  preludeModule: "EffectLean.Prelude",
  preludeNamespace: "EffectLean",
  defaultOutDir: ".effect-lean/Generated",
};

export function getDialectPreset(dialect: DialectId): LoweringDialect {
  return dialect === "vanilla" ? vanillaDialect : effectDialectPreset;
}

export function resolveDialectEmitOptions(
  dialect: DialectId,
  options: EmitOptions = {},
): EmitOptions {
  const preset = getDialectPreset(dialect);
  return {
    ...options,
    preludeModule: options.preludeModule ?? preset.preludeModule,
    preludeNamespace: options.preludeNamespace ?? preset.preludeNamespace,
  };
}
