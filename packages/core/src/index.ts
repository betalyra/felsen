export {
  type CounterexampleOptions,
  type CounterexampleResult,
  findCounterexample,
} from "./counterexample.js";
export {
  type DialectId,
  effectDialectPreset,
  getDialectPreset,
  type LoweringDialect,
  resolveDialectEmitOptions,
  vanillaDialect,
} from "./dialect.js";
export {
  CliUsageError,
  FileSystemError,
  LakeBuildError,
  type LintDiagnostic,
  SubsetViolationError,
  TsConfigNotFoundError,
  TsConfigParseError,
  UnsupportedSyntaxError,
} from "./errors.js";
export {
  LakeLspClient,
  type LspCheckResult,
  type LspDiagnostic,
} from "./lsp-client.js";
export {
  checkProofsIntegrityEffect,
  parseAxiomCheckOutput,
  type ProofCheckSummary,
  type ProofViolation,
  scanLeanFileForForbiddenTokens,
} from "./proof-checker.js";
export {
  loadTsProgramEffect,
  parseTsConfigEffect,
} from "./program.js";
export {
  getEffectFnGenerator,
  isEffectFnCall,
  type LintOptions,
  type LintPlugin,
  lintSourceFile,
  lintSourceFileEffect,
  lintVerifiedProgram,
  lintVerifiedProgramEffect,
} from "./subset-linter.js";
export {
  type EmitContext,
  type EmitEffect,
  type EmitOptions,
  type EmitResult,
  emitLeanForProgram,
  emitLeanForProgramEffect,
  emitLeanModule,
  emitLeanModuleEffect,
  emitLeanNamespaceBlockEffect,
  emitOracleForSourceFileEffect,
  emitSingleSourceFileEffect,
  isNamespaceCall,
  type LoweringPlugin,
  type LoweringPluginHelpers,
  type OracleOptions,
  toPascalCase,
  writeFileIfChangedEffect,
} from "./ts2lean.js";
export { startWatchMode, type WatchOptions } from "./watch.js";
