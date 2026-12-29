import {
  isNamespaceCall,
  leanIdent,
  type LintPlugin,
  type LoweringPlugin,
  propertyNameText,
  typeNodeToLean,
} from "@felsen/core";
import { Effect } from "effect";
import ts from "typescript";

function isEffectTaggedOrServiceClass(node: ts.ClassDeclaration, sourceFile: ts.SourceFile): boolean {
  if (!node.heritageClauses) return false;
  return node.heritageClauses.some((clause) =>
    clause.types.some((t) => {
      const text = t.expression.getText(sourceFile);
      return (
        text.startsWith("Data.TaggedError(") ||
        text.startsWith("Schema.TaggedError(") ||
        text.startsWith("Data.TaggedClass(") ||
        text.startsWith("Context.Service") ||
        text.startsWith("Effect.Service")
      );
    }),
  );
}

/**
 * Base Effect-TS LintPlugin: allowlists standard verifiable Effect imports and
 * Effect's nominal tagged-error / service class patterns (`Data.TaggedError`,
 * `Schema.TaggedError`, `Data.TaggedClass`, `Context.Service`, `Effect.Service`)
 * when running on top of `@felsen/core`'s pure vanilla-TS mode.
 */
export const effectLintPlugin: LintPlugin = {
  name: "effect",
  allowedEffectImports: [
    "Effect",
    "Context",
    "Data",
    "Option",
    "Schema",
    "SchemaTransformation",
    "Match",
  ],
  allowClass: isEffectTaggedOrServiceClass,
};

/**
 * Effect Core LintPlugin: allowlists concurrency, resource, STM, and Stream imports from `"effect"`.
 */
export const effectCoreLintPlugin: LintPlugin = {
  name: "effect-core",
  allowedEffectImports: [
    "Effect",
    "Context",
    "Data",
    "Option",
    "Schema",
    "SchemaTransformation",
    "Match",
    "Fiber",
    "Ref",
    "Scope",
    "STM",
    "Stream",
    "Queue",
    "Deferred",
    "Semaphore",
  ],
  allowClass: isEffectTaggedOrServiceClass,
};

/**
 * Effect Tagged-Class LoweringPlugin: lowers `Data.TaggedError("Tag")<{ ... }>`,
 * `Schema.TaggedError`, and `Data.TaggedClass` declarations into pure Lean 4
 * `structure` types with zero OOP inheritance.
 */
export const effectTaggedClassLoweringPlugin: LoweringPlugin = {
  name: "effect-tagged-class",
  lowerClass: (stmt, ctx) =>
    Effect.gen(function* () {
      if (!stmt.name || !stmt.heritageClauses) return undefined;
      for (const clause of stmt.heritageClauses) {
        for (const base of clause.types) {
          const exprText = base.expression.getText(ctx.sourceFile);
          const isTagged =
            exprText.startsWith("Data.TaggedError(") ||
            exprText.startsWith("Schema.TaggedError(") ||
            exprText.startsWith("Data.TaggedClass(");
          if (!isTagged) continue;

          const fields: Array<{ readonly name: string; readonly leanType: string }> = [];
          const fieldsTypeArg = base.typeArguments?.[0];
          if (fieldsTypeArg && ts.isTypeLiteralNode(fieldsTypeArg)) {
            for (const member of fieldsTypeArg.members) {
              if (!ts.isPropertySignature(member) || !member.type) continue;
              const fname = propertyNameText(member.name);
              const ftype = yield* typeNodeToLean(member.type, ctx.sourceFile);
              fields.push({ name: fname, leanType: ftype });
            }
          }

          const structName = stmt.name.text;
          const fieldLines =
            fields.length > 0
              ? fields.map((f) => `  ${leanIdent(f.name)} : ${f.leanType}`)
              : [`  unit : Unit := ()`];
          return [
            `structure ${structName} where`,
            ...fieldLines,
            `  deriving Repr, DecidableEq`,
          ].join("\n");
        }
      }
      return undefined;
    }),
};

/**
 * Effect Core LoweringPlugin: lowers concurrent, scoped, STM, and Stream TypeScript calls
 * directly into `FelsenEffect.Core` AST constructors (`Scope`, `Ref`, `STM`, `Stream`, `Instr`).
 */
export const effectCoreLoweringPlugin: LoweringPlugin = {
  name: "effect-core",
  extraImports: ["FelsenEffect"],
  lowerCall: (expr, ctx, { emitExpr, wrapArg }) =>
    Effect.gen(function* () {
      // Scope / resource acquisition
      if (isNamespaceCall(expr, "Scope", "addFinalizer") && expr.arguments.length === 2) {
        const scope = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const fin = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.Scope.addFinalizer ${scope} { id := ${fin} })`;
      }
      if (isNamespaceCall(expr, "Scope", "close") && expr.arguments.length === 1) {
        const scope = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Scope.close ${scope})`;
      }

      // Ref operations
      if (isNamespaceCall(expr, "Ref", "get") && expr.arguments.length === 1) {
        const r = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Ref.get ${r})`;
      }
      if (isNamespaceCall(expr, "Ref", "set") && expr.arguments.length === 2) {
        const r = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const v = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.Ref.set ${r} ${v})`;
      }
      if (isNamespaceCall(expr, "Ref", "update") && expr.arguments.length === 2) {
        const r = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const f = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.Ref.update ${r} ${f})`;
      }

      // Fiber / Concurrency instructions
      if (isNamespaceCall(expr, "Effect", "fork") && expr.arguments.length === 1) {
        const body = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Instr.fork ${body})`;
      }
      if (isNamespaceCall(expr, "Effect", "forkDaemon") && expr.arguments.length === 1) {
        const body = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Instr.forkDaemon ${body})`;
      }
      if (isNamespaceCall(expr, "Fiber", "interrupt") && expr.arguments.length === 1) {
        const id = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Instr.interrupt ${id})`;
      }

      // STM / TRef operations
      if (isNamespaceCall(expr, "STM", "readTRef") && expr.arguments.length === 1) {
        const id = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.STM.readTRef ${id})`;
      }
      if (isNamespaceCall(expr, "STM", "writeTRef") && expr.arguments.length === 2) {
        const id = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const val = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.STM.writeTRef ${id} ${val})`;
      }
      if (isNamespaceCall(expr, "STM", "commit") && expr.arguments.length === 2) {
        const tx = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const store = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.STM.commitGlobal ${tx} ${store})`;
      }

      // Stream operations
      if (isNamespaceCall(expr, "Stream", "fromIterable") && expr.arguments.length === 1) {
        const xs = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Stream.fromList ${xs})`;
      }
      if (isNamespaceCall(expr, "Stream", "take") && expr.arguments.length === 2) {
        const s = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const n = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.Stream.take ${n} ${s})`;
      }
      if (isNamespaceCall(expr, "Stream", "ensuring") && expr.arguments.length === 2) {
        const s = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        const fin = wrapArg(yield* emitExpr(expr.arguments[1]!, ctx));
        return `(FelsenEffect.Core.Stream.ensuring ${fin} ${s})`;
      }
      if (isNamespaceCall(expr, "Stream", "runCollect") && expr.arguments.length === 1) {
        const s = wrapArg(yield* emitExpr(expr.arguments[0]!, ctx));
        return `(FelsenEffect.Core.Stream.runCollect ${s})`;
      }

      return undefined;
    }),
};
