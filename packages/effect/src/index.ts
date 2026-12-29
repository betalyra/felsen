import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  effectDialectPreset,
  type EmitOptions,
  type LoweringDialect,
  resolveDialectEmitOptions,
} from "@felsen/core";
import { effectCoreLoweringPlugin, effectTaggedClassLoweringPlugin } from "./plugins.js";

export {
  effectCoreLintPlugin,
  effectCoreLoweringPlugin,
  effectLintPlugin,
  effectTaggedClassLoweringPlugin,
} from "./plugins.js";

export const effectDialect: LoweringDialect = effectDialectPreset;

/** Absolute path to the bundled `FelsenEffect` Lean 4 Lake library directory. */
export const effectLeanLibraryDir: string = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../lean",
);

/** Resolve `EmitOptions` pre-configured for the Effect-TS dialect (`FelsenEffect.Prelude`). */
export function withEffectDialect(options: EmitOptions = {}): EmitOptions {
  const base = resolveDialectEmitOptions("effect", options);
  return {
    ...base,
    plugins: [...(options.plugins ?? []), effectTaggedClassLoweringPlugin],
  };
}

/** Resolve `EmitOptions` pre-configured with Effect Core concurrency/Scope/STM/Stream lowering. */
export function withEffectCoreDialect(options: EmitOptions = {}): EmitOptions {
  const base = resolveDialectEmitOptions("effect", options);
  return {
    ...base,
    plugins: [
      ...(options.plugins ?? []),
      effectTaggedClassLoweringPlugin,
      effectCoreLoweringPlugin,
    ],
  };
}

export * from "@felsen/core";
