import fs from "node:fs";
import path from "node:path";
import { Effect, Option } from "effect";
import ts from "typescript";
import { FileSystemError, type UnsupportedSyntaxError } from "../errors.js";
import { getEffectFnGenerator, isEffectFnCall } from "../subset-linter.js";
import {
  emitArrowOrFnExpr,
  emitEffectFnDecl,
  emitExpr,
  emitFunctionDecl,
} from "./expr-lowering.js";
import { tryEmitSchemaContract } from "./schema-lowering.js";
import {
  collectInterface,
  collectTypeAlias,
  emitInductive,
  emitStructure,
  extractContextServiceType,
  typeNodeToLean,
} from "./type-lowering.js";
import {
  type EmitContext,
  type EmitOptions,
  type EmitResult,
  indent,
  leanIdent,
  type StructInfo,
  toPascalCase,
  type UnionInfo,
} from "./types.js";

const readFileIfExistsEffect = (
  filePath: string,
): Effect.Effect<Option.Option<string>, FileSystemError> =>
  Effect.try({
    try: () =>
      fs.existsSync(filePath) ? Option.some(fs.readFileSync(filePath, "utf8")) : Option.none(),
    catch: (err) =>
      new FileSystemError({
        path: filePath,
        operation: "read",
        message: err instanceof Error ? err.message : String(err),
      }),
  });

export const writeFileIfChangedEffect = Effect.fn("ts2lean.writeFileIfChanged")(function* (
  filePath: string,
  content: string,
): Effect.fn.Return<boolean, FileSystemError> {
  const existing = yield* readFileIfExistsEffect(filePath);
  if (Option.isSome(existing) && existing.value === content) {
    return false;
  }
  yield* Effect.try({
    try: () => {
      fs.mkdirSync(path.dirname(filePath), { recursive: true });
      fs.writeFileSync(filePath, content, "utf8");
    },
    catch: (err) =>
      new FileSystemError({
        path: filePath,
        operation: "write",
        message: err instanceof Error ? err.message : String(err),
      }),
  });
  return true;
});

export const emitSingleSourceFileEffect = Effect.fn("ts2lean.emitSingleSourceFile")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  leanOutDir: string,
  options: EmitOptions = {},
): Effect.fn.Return<EmitResult, UnsupportedSyntaxError | FileSystemError> {
  const resolvedPath = path.resolve(sourceFile.fileName);
  const baseName = path.basename(resolvedPath);
  const stem = path.basename(resolvedPath, ".ts");
  const modulePart = toPascalCase(stem);
  const modulePrefix = options.modulePrefix ?? "Generated";
  const moduleName = `${modulePrefix}.${modulePart}`;

  const siblingProofFile = path.join(path.dirname(resolvedPath), `${modulePart}Proofs.lean`);
  const beginMarker = `/- BEGIN GENERATED: ${baseName} -/`;
  const endMarker = `/- END GENERATED: ${baseName} -/`;

  const existingProof = yield* readFileIfExistsEffect(siblingProofFile);
  if (Option.isSome(existingProof)) {
    const proofText = existingProof.value;
    const beginIdx = proofText.indexOf(beginMarker);
    const endIdx = proofText.indexOf(endMarker);

    if (beginIdx !== -1 && endIdx !== -1 && endIdx > beginIdx) {
      const blockBody = yield* emitLeanNamespaceBlockEffect(sourceFile, checker, moduleName, options);
      const updatedProof =
        proofText.slice(0, beginIdx + beginMarker.length) +
        "\n" +
        blockBody.trimEnd() +
        "\n" +
        proofText.slice(endIdx);

      const changed = yield* writeFileIfChangedEffect(siblingProofFile, updatedProof);
      return {
        sourceFile: resolvedPath,
        leanFile: siblingProofFile,
        moduleName,
        content: updatedProof,
        changed,
      };
    }
  }

  const leanFile = path.join(leanOutDir, `${modulePart}.lean`);
  const content = yield* emitLeanModuleEffect(sourceFile, checker, moduleName, options);
  const changed = yield* writeFileIfChangedEffect(leanFile, content);

  return {
    sourceFile: resolvedPath,
    leanFile,
    moduleName,
    content,
    changed,
  };
});

export const emitLeanForProgramEffect = Effect.fn("ts2lean.emitProgram")(function* (
  program: ts.Program,
  verifiedDir: string,
  leanOutDir: string,
  options: EmitOptions = {},
): Effect.fn.Return<ReadonlyArray<EmitResult>, UnsupportedSyntaxError | FileSystemError> {
  const checker = program.getTypeChecker();
  const normalizedVerifiedDir = path.resolve(verifiedDir);
  const modulePrefix = options.modulePrefix ?? "Generated";

  const targetFiles = program.getSourceFiles().filter((sf) => {
    if (sf.isDeclarationFile) return false;
    return path.resolve(sf.fileName).startsWith(normalizedVerifiedDir + path.sep);
  });

  const results = yield* Effect.forEach(targetFiles, (sf) =>
    emitSingleSourceFileEffect(sf, checker, leanOutDir, options),
  );

  const standaloneResults = results.filter((r) =>
    path.resolve(r.leanFile).startsWith(path.resolve(leanOutDir) + path.sep),
  );
  if (standaloneResults.length > 0) {
    const rootSegment = modulePrefix.split(".").at(-1) ?? "Generated";
    const barrelPath = path.join(path.dirname(path.resolve(leanOutDir)), `${rootSegment}.lean`);
    const barrelContent =
      [
        `-- AUTO-GENERATED BY effect-lean — DO NOT EDIT`,
        ...standaloneResults.map((r) => `import ${r.moduleName}`).sort(),
      ].join("\n") + "\n";
    yield* writeFileIfChangedEffect(barrelPath, barrelContent);
  }

  return results;
});

function collectRelativeImports(
  sourceFile: ts.SourceFile,
  modulePrefix: string,
): ReadonlyArray<{ readonly leanImport: string; readonly leanNamespace: string }> {
  const dir = path.dirname(path.resolve(sourceFile.fileName));
  return sourceFile.statements.flatMap((stmt) => {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) return [];
    const spec = stmt.moduleSpecifier.text;
    if (!spec.startsWith("./") && !spec.startsWith("../")) return [];

    const stem = path.basename(spec).replace(/\.(?:[mc]?[jt]s)$/, "");
    const modPart = toPascalCase(stem);
    const leanNamespace = `${modulePrefix}.${modPart}`;
    const siblingProofPath = path.join(dir, `${modPart}Proofs.lean`);
    const leanImport = fs.existsSync(siblingProofPath) ? `${modPart}Proofs` : leanNamespace;
    return [{ leanImport, leanNamespace }];
  });
}

export const emitLeanModuleEffect = Effect.fn("ts2lean.emitModule")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const preludeModule = options.preludeModule ?? "EffectLean.Prelude";
  const modulePrefix = options.modulePrefix ?? "Generated";
  const relImports = options.symbols ? [] : collectRelativeImports(sourceFile, modulePrefix);
  const pluginImports = Array.from(
    new Set(options.plugins?.flatMap((p) => p.extraImports ?? []) ?? []),
  );
  const body = yield* emitLeanNamespaceBlockEffect(sourceFile, checker, moduleName, options);
  return [
    `-- AUTO-GENERATED FROM ${path.basename(sourceFile.fileName)} BY effect-lean — DO NOT EDIT`,
    `import ${preludeModule}`,
    ...pluginImports.map((m) => `import ${m}`),
    ...relImports.map((r) => `import ${r.leanImport}`),
    ``,
    body.trimEnd(),
    ``,
  ].join("\n");
});

export const emitLeanNamespaceBlockEffect = Effect.fn("ts2lean.emitNamespaceBlock")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const preludeNamespace = options.preludeNamespace ?? "EffectLean";

  const unions = new Map<string, UnionInfo>();
  const structs = new Map<string, StructInfo>();
  const serviceTags = new Map<string, string>();
  const interfacesByName = new Map<string, ts.InterfaceDeclaration>();

  sourceFile.statements.forEach((stmt) => {
    if (ts.isInterfaceDeclaration(stmt)) {
      interfacesByName.set(stmt.name.text, stmt);
    }
  });

  yield* Effect.forEach(sourceFile.statements, (stmt) =>
    Effect.gen(function* () {
      if (ts.isTypeAliasDeclaration(stmt)) {
        if (options.symbols && !options.symbols.has(stmt.name.text)) return;
        yield* collectTypeAlias(stmt, sourceFile, unions, structs, interfacesByName);
      } else if (ts.isInterfaceDeclaration(stmt)) {
        if (options.symbols && !options.symbols.has(stmt.name.text)) return;
        yield* collectInterface(stmt, sourceFile, structs, checker);
      } else if (ts.isVariableStatement(stmt)) {
        stmt.declarationList.declarations.forEach((decl) => {
          if (ts.isIdentifier(decl.name) && decl.initializer) {
            const svcType = extractContextServiceType(decl.initializer);
            if (svcType) serviceTags.set(decl.name.text, svcType);
          }
        });
      }
    }),
  );

  const baseCtx: EmitContext = {
    sourceFile,
    checker,
    unions,
    structs,
    serviceTags,
    serviceProjections: new Map(),
    fieldRewrites: new Map(),
    inGenerator: false,
    effectMode: "pure",
    ...(options.plugins ? { plugins: options.plugins } : {}),
  };

  const rawDeclBlocks = yield* Effect.forEach(sourceFile.statements, (stmt) =>
    emitTopLevelStatement(stmt, baseCtx, options.symbols),
  );
  // Ensure any `inductive`/`structure` referenced by an earlier `structure` is emitted first
  const flatBlocks = rawDeclBlocks.flat();
  const typeDecls = flatBlocks.filter(
    (b) => b.startsWith("inductive ") || b.startsWith("structure "),
  );
  const otherDecls = flatBlocks.filter(
    (b) => !b.startsWith("inductive ") && !b.startsWith("structure "),
  );
  const orderedTypeDecls = [...typeDecls].sort((a, b) => {
    const nameA = /^(?:inductive|structure)\s+(\w+)/.exec(a)?.[1];
    const nameB = /^(?:inductive|structure)\s+(\w+)/.exec(b)?.[1];
    if (nameA && new RegExp(`\\b${nameA}\\b`).test(b)) return -1;
    if (nameB && new RegExp(`\\b${nameB}\\b`).test(a)) return 1;
    return 0;
  });

  const modulePrefix = options.modulePrefix ?? "Generated";
  const relImports = options.symbols ? [] : collectRelativeImports(sourceFile, modulePrefix);

  return [
    `namespace ${moduleName}`,
    ``,
    `open ${preludeNamespace}`,
    ...relImports.map((r) => `open ${r.leanNamespace}`),
    ``,
    ...orderedTypeDecls,
    ...otherDecls,
    `end ${moduleName}`,
    ``,
  ].join("\n");
});

function unwrapDualImpl(expr: ts.Expression): ts.ArrowFunction | ts.FunctionExpression | undefined {
  if (
    ts.isCallExpression(expr) &&
    ts.isIdentifier(expr.expression) &&
    expr.expression.text === "dual" &&
    expr.arguments.length >= 2
  ) {
    const impl = expr.arguments[1];
    if (impl && (ts.isArrowFunction(impl) || ts.isFunctionExpression(impl))) {
      return impl;
    }
  }
  return undefined;
}

function tryEmitInternalEffectPrimitive(name: string, init: ts.Expression, sourceFile: ts.SourceFile): string | undefined {
  const raw = init.getText(sourceFile);
  if (raw === "option.some") {
    return `def ${leanIdent(name)} {A : Type} (value : A) : Option A :=\n  Option.Some value`;
  }
  if (raw === "option.isNone") {
    return `def ${leanIdent(name)} {A : Type} (self : Option A) : Bool :=\n  match self with\n  | .None => true\n  | .Some _ => false`;
  }
  if (raw === "option.isSome") {
    return `def ${leanIdent(name)} {A : Type} (self : Option A) : Bool :=\n  match self with\n  | .None => false\n  | .Some _ => true`;
  }
  if (raw === "result.succeed") {
    return `def ${leanIdent(name)} {A E : Type} (right : A) : Result A E :=\n  Result.Success right`;
  }
  if (raw === "result.fail") {
    return `def ${leanIdent(name)} {A E : Type} (left : E) : Result A E :=\n  Result.Failure left`;
  }
  if (raw === "result.isFailure") {
    return `def ${leanIdent(name)} {A E : Type} (self : Result A E) : Bool :=\n  match self with\n  | .Failure _ => true\n  | .Success _ => false`;
  }
  if (raw === "result.isSuccess") {
    return `def ${leanIdent(name)} {A E : Type} (self : Result A E) : Bool :=\n  match self with\n  | .Success _ => true\n  | .Failure _ => false`;
  }
  if (raw === "core.exitSucceed") {
    return `def ${leanIdent(name)} {A E : Type} (a : A) : Exit A E :=\n  Exit.Success a`;
  }
  if (raw === "core.exitFail") {
    return `def ${leanIdent(name)} {A E : Type} (e : E) : Exit A E :=\n  Exit.Failure (EffectLean.Core.Cause.fail e)`;
  }
  if (raw === "effect.exitIsSuccess") {
    return `def ${leanIdent(name)} {A E : Type} (self : Exit A E) : Bool :=\n  match self with\n  | .Success _ => true\n  | .Failure _ => false`;
  }
  if (raw === "effect.exitIsFailure") {
    return `def ${leanIdent(name)} {A E : Type} (self : Exit A E) : Bool :=\n  match self with\n  | .Failure _ => true\n  | .Success _ => false`;
  }
  if (raw === "effect.exitMap") {
    return `def ${leanIdent(name)} {A E B : Type} (self : Exit A E) (f : A → B) : Exit B E :=\n  match self with\n  | .Success value => Exit.Success (f value)\n  | .Failure cause => Exit.Failure cause`;
  }
  if (raw === "effect.exitMapError") {
    return `def ${leanIdent(name)} {A E E2 : Type} (self : Exit A E) (f : E → E2) : Exit A E2 :=\n  match self with\n  | .Success value => Exit.Success value\n  | .Failure cause => Exit.Failure (cause.map f)`;
  }
  return undefined;
}

const emitTopLevelStatement = Effect.fnUntraced(function* (
  stmt: ts.Statement,
  baseCtx: EmitContext,
  symbols?: ReadonlySet<string>,
): Effect.fn.Return<ReadonlyArray<string>, UnsupportedSyntaxError> {
  if (ts.isImportDeclaration(stmt)) return [];

  if (ts.isTypeAliasDeclaration(stmt)) {
    const name = stmt.name.text;
    if (symbols && !symbols.has(name)) return [];
    const union = baseCtx.unions.get(name);
    if (union) return [emitInductive(union), ""];
    const struct = baseCtx.structs.get(name);
    if (struct) return [emitStructure(struct), ""];
    const tparams =
      stmt.typeParameters && stmt.typeParameters.length > 0
        ? ` (${stmt.typeParameters.map((tp) => tp.name.text).join(" ")} : Type)`
        : "";
    const aliasLean = yield* typeNodeToLean(stmt.type, baseCtx.sourceFile);
    return [`abbrev ${name}${tparams} := ${aliasLean}`, ""];
  }

  if (ts.isInterfaceDeclaration(stmt)) {
    if (symbols && !symbols.has(stmt.name.text)) return [];
    const callSig = stmt.members.find(ts.isCallSignatureDeclaration);
    if (callSig && callSig.type) {
      const tparams =
        stmt.typeParameters && stmt.typeParameters.length > 0
          ? ` (${stmt.typeParameters.map((tp) => tp.name.text).join(" ")} : Type)`
          : "";
      const paramTypes = yield* Effect.forEach(callSig.parameters, (p) =>
        p.type ? typeNodeToLean(p.type, baseCtx.sourceFile) : Effect.succeed("Unit"),
      );
      const retType = yield* typeNodeToLean(callSig.type, baseCtx.sourceFile);
      return [`abbrev ${stmt.name.text}${tparams} := ${[...paramTypes, retType].join(" → ")}`, ""];
    }
    const struct = baseCtx.structs.get(stmt.name.text);
    return struct ? [emitStructure(struct), ""] : [];
  }

  if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
    if (symbols && !symbols.has(stmt.name.text)) return [];
    return [yield* emitFunctionDecl(stmt, baseCtx), ""];
  }

  if (ts.isVariableStatement(stmt)) {
    const chunks = yield* Effect.forEach(stmt.declarationList.declarations, (decl) =>
      Effect.gen(function* () {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) return [];
        const name = decl.name.text;
        if (symbols && !symbols.has(name)) return [];
        if (baseCtx.serviceTags.has(name)) return [];

        const internalOpt = tryEmitInternalEffectPrimitive(name, decl.initializer, baseCtx.sourceFile);
        if (internalOpt !== undefined) {
          return [internalOpt, ""];
        }

        const dualImpl = unwrapDualImpl(decl.initializer);
        if (dualImpl) {
          return [yield* emitArrowOrFnExpr(name, dualImpl, baseCtx), ""];
        }

        const schemaEmission = yield* tryEmitSchemaContract(name, decl.initializer, baseCtx);
        if (Option.isSome(schemaEmission)) {
          return schemaEmission.value.length > 0 ? [schemaEmission.value, ""] : [];
        }

        if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) {
          return [yield* emitArrowOrFnExpr(name, decl.initializer, baseCtx), ""];
        }
        if (isEffectFnCall(decl.initializer)) {
          const genFn = getEffectFnGenerator(decl.initializer);
          return genFn ? [yield* emitEffectFnDecl(name, genFn, baseCtx), ""] : [];
        }

        const typeAnnotation = decl.type
          ? ` : ${yield* typeNodeToLean(decl.type, baseCtx.sourceFile)}`
          : "";
        const expr = yield* emitExpr(decl.initializer, baseCtx);
        return [`def ${leanIdent(name)}${typeAnnotation} :=\n${indent(expr, 2)}`, ""];
      }),
    );
    return chunks.flat();
  }

  return [];
});

export function emitLeanModule(
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): string {
  return Effect.runSync(emitLeanModuleEffect(sourceFile, checker, moduleName, options));
}

export function emitLeanForProgram(
  program: ts.Program,
  verifiedDir: string,
  leanOutDir: string,
  options: EmitOptions = {},
): ReadonlyArray<EmitResult> {
  return Effect.runSync(emitLeanForProgramEffect(program, verifiedDir, leanOutDir, options));
}
