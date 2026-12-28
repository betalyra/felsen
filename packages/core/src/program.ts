import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import { TsConfigNotFoundError, TsConfigParseError } from "./errors.js";

export const parseTsConfigEffect = Effect.fn("effect-lean.parseTsConfig")(function* (
  cwd: string,
  tsconfigName: string,
): Effect.fn.Return<ts.ParsedCommandLine, TsConfigNotFoundError | TsConfigParseError> {
  const configPath = ts.findConfigFile(cwd, ts.sys.fileExists, tsconfigName);
  if (!configPath) {
    return yield* new TsConfigNotFoundError({ cwd, tsconfigName });
  }

  const configFile = ts.readConfigFile(configPath, ts.sys.readFile);
  if (configFile.error) {
    return yield* new TsConfigParseError({
      configPath,
      message: ts.flattenDiagnosticMessageText(configFile.error.messageText, "\n"),
    });
  }

  return ts.parseJsonConfigFileContent(
    configFile.config,
    ts.sys,
    path.dirname(configPath),
  );
});

export const loadTsProgramEffect = Effect.fn("effect-lean.loadTsProgram")(function* (
  cwd: string,
  tsconfigName: string,
): Effect.fn.Return<ts.Program, TsConfigNotFoundError | TsConfigParseError> {
  const parsed = yield* parseTsConfigEffect(cwd, tsconfigName);
  return ts.createProgram(parsed.fileNames, parsed.options);
});
