/**
 * Structured Lean 4 AST & pretty printer for emitted modules.
 *
 * Guarantees deduplicated imports/opens, clean `mutual ... end` blocks for
 * mutually recursive SCCs, and deterministic formatting.
 */
export type LeanDecl =
  | { readonly kind: "raw"; readonly code: string; readonly isTypeDecl?: boolean }
  | { readonly kind: "mutual"; readonly members: ReadonlyArray<string> };

export interface LeanNamespaceBlock {
  readonly moduleName: string;
  readonly opens: ReadonlyArray<string>;
  readonly decls: ReadonlyArray<LeanDecl>;
}

export interface LeanModule {
  readonly sourceBasename: string;
  readonly imports: ReadonlyArray<string>;
  readonly body: LeanNamespaceBlock;
}

export function renderLeanDecl(decl: LeanDecl): string {
  if (decl.kind === "raw") return decl.code.trimEnd();
  return ["mutual", ...decl.members.map((m) => m.trimEnd()), "end"].join("\n\n");
}

export function renderLeanNamespaceBlock(block: LeanNamespaceBlock): string {
  const uniqueOpens = Array.from(new Set(block.opens.filter((o) => o.length > 0)));
  const renderedDecls = block.decls
    .map(renderLeanDecl)
    .filter((d) => d.length > 0);

  return [
    `namespace ${block.moduleName}`,
    ``,
    ...uniqueOpens.map((o) => `open ${o}`),
    ``,
    ...renderedDecls.flatMap((d) => [d, ``]),
    `end ${block.moduleName}`,
    ``,
  ].join("\n");
}

export function renderLeanModule(mod: LeanModule): string {
  const uniqueImports = Array.from(new Set(mod.imports.filter((i) => i.length > 0)));
  return [
    `-- AUTO-GENERATED FROM ${mod.sourceBasename} BY effect-lean — DO NOT EDIT`,
    ...uniqueImports.map((i) => `import ${i}`),
    ``,
    renderLeanNamespaceBlock(mod.body).trimEnd(),
    ``,
  ].join("\n");
}
