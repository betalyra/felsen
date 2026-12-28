export {
  emitOracleForSourceFileEffect,
  type OracleOptions,
} from "./emitter/oracle-emitter.js";
export {
  type EmitContext,
  type EmitEffect,
  type EmitOptions,
  type EmitResult,
  isNamespaceCall,
  type LoweringPlugin,
  type LoweringPluginHelpers,
  toPascalCase,
} from "./emitter/types.js";
export {
  emitLeanForProgram,
  emitLeanForProgramEffect,
  emitLeanModule,
  emitLeanModuleEffect,
  emitLeanNamespaceBlockEffect,
  emitSingleSourceFileEffect,
  writeFileIfChangedEffect,
} from "./emitter/file-emitter.js";
