import effectLean from "effect-lean/vite";

/**
 * Drop-in Vite config for automatic `lint -> ts2lean -> lake build`
 * whenever files in `src/verified/` (.ts or collocated .lean proofs) change.
 */
export default {
  plugins: [
    effectLean({
      verifiedDir: "src/verified",
      outDir: ".effect-lean/Generated",
      modulePrefix: "Generated",
    }),
  ],
};
