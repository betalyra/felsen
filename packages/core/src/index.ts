export { typeNodeToLean } from "./emitter/type-lowering.js";
export { leanIdent, propertyNameText } from "./emitter/types.js";
export {
  DEFAULT_LEAN_TOOLCHAIN,
  type FelsenConfig,
  FELSEN_CONFIG_FILENAME,
  loadFelsenConfig,
  registerProofRootInLakefile,
  renderInitLakefileToml,
  renderStarterExampleFiles,
} from "./config.js";
export {
  type CounterexampleOptions,
  type CounterexampleResult,
  findCounterexample,
  formatCounterexampleDiagnostic,
  type LeanFailureDiagnostic,
  parseLeanProofFailure,
} from "./counterexample.js";
export {
  type DifferentialMismatch,
  type DifferentialVerifyOptions,
  type DifferentialVerifyResult,
  verifyDifferential,
} from "./differential.js";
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
  type FeatureId,
  type FeatureSpec,
  floatFeature,
  formatLakeRequiresToml,
  getFeatureSpec,
  isFeatureId,
  type LakeRequireSpec,
  resolveFeaturePlugins,
} from "./features.js";
export {
  LakeLspClient,
  type LspCheckResult,
  type LspDiagnostic,
} from "./lsp-client.js";
export {
  checkGeneratedBlockTamper,
  checkProofsIntegrityEffect,
  computeTheoremCoverage,
  parseAxiomCheckOutput,
  type ProofCheckSummary,
  type ProofViolation,
  scanLeanFileForForbiddenTokens,
  type TheoremCoverageReport,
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
