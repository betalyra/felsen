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
import {
  checkProofsIntegrityEffect,
  parseAxiomCheckOutput,
  type ProofCheckSummary,
  type ProofViolation,
  scanLeanFileForForbiddenTokens,
} from "./proof-checker.js";
export {
  checkProofsIntegrityEffect,
  parseAxiomCheckOutput,
  type ProofCheckSummary,
  type ProofViolation,
  scanLeanFileForForbiddenTokens,
};
export { loadTsProgramEffect, parseTsConfigEffect } from "./program.js";
export { startWatchMode, type WatchOptions } from "./watch.js";
export {
  getEffectFnGenerator,
  isEffectFnCall,
  lintSourceFile,
  lintSourceFileEffect,
  lintVerifiedProgram,
  lintVerifiedProgramEffect,
} from "./subset-linter.js";
export {
  type EmitOptions,
  type EmitResult,
  emitLeanForProgram,
  emitLeanForProgramEffect,
  emitLeanModule,
  emitLeanModuleEffect,
  emitLeanNamespaceBlockEffect,
  emitSingleSourceFileEffect,
} from "./ts2lean.js";
