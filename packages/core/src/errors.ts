import { Schema } from "effect";

export interface LintDiagnostic {
  readonly file: string;
  readonly line: number;
  readonly column: number;
  readonly rule: string;
  readonly message: string;
}

export class CliUsageError extends Schema.TaggedError<
  CliUsageError,
  { readonly brand: unique symbol }
>()("CliUsageError", {
  message: Schema.String,
}) {}

export class TsConfigNotFoundError extends Schema.TaggedError<
  TsConfigNotFoundError,
  { readonly brand: unique symbol }
>()("TsConfigNotFoundError", {
  cwd: Schema.String,
  tsconfigName: Schema.String,
}) {}

export class TsConfigParseError extends Schema.TaggedError<
  TsConfigParseError,
  { readonly brand: unique symbol }
>()("TsConfigParseError", {
  configPath: Schema.String,
  message: Schema.String,
}) {}

export class SubsetViolationError extends Schema.TaggedError<
  SubsetViolationError,
  { readonly brand: unique symbol }
>()("SubsetViolationError", {
  diagnostics: Schema.Array(
    Schema.Struct({
      file: Schema.String,
      line: Schema.Int,
      column: Schema.Int,
      rule: Schema.String,
      message: Schema.String,
    }),
  ),
}) {}

export class UnsupportedSyntaxError extends Schema.TaggedError<
  UnsupportedSyntaxError,
  { readonly brand: unique symbol }
>()("UnsupportedSyntaxError", {
  file: Schema.String,
  line: Schema.Int,
  column: Schema.Int,
  construct: Schema.String,
  snippet: Schema.String,
}) {}

export class FileSystemError extends Schema.TaggedError<
  FileSystemError,
  { readonly brand: unique symbol }
>()("FileSystemError", {
  path: Schema.String,
  operation: Schema.Literals(["read", "write", "mkdir"]),
  message: Schema.String,
}) {}

export class LakeBuildError extends Schema.TaggedError<
  LakeBuildError,
  { readonly brand: unique symbol }
>()("LakeBuildError", {
  cwd: Schema.String,
  targets: Schema.Array(Schema.String),
  output: Schema.String,
}) {}
