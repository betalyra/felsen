#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import process from "node:process";

const lakeProjects = [
  "packages/core/lean",
  "packages/effect/lean",
  "examples/vanilla-ts",
  "examples/payments",
  "examples/effect-option",
  "examples/effect-uai",
  "examples/effect-distributed",
];

const proofSuites = [
  { verifiedDir: "packages/core/lean/TsLean", lakeDir: "packages/core/lean" },
  { verifiedDir: "examples/vanilla-ts/src/verified", lakeDir: "examples/vanilla-ts" },
  { verifiedDir: "examples/payments/src/verified", lakeDir: "examples/payments" },
  { verifiedDir: "packages/effect/lean/EffectLean", lakeDir: "packages/effect/lean" },
  { verifiedDir: "examples/effect-option/EffectOption", lakeDir: "examples/effect-option" },
  { verifiedDir: "examples/effect-uai/src/verified", lakeDir: "examples/effect-uai" },
  { verifiedDir: "examples/effect-distributed/src/verified", lakeDir: "examples/effect-distributed" },
];

for (const dir of lakeProjects) {
  const res = spawnSync("lake", ["-d", dir, "build"], { stdio: "inherit" });
  if (res.status !== 0) process.exit(res.status ?? 1);
}

for (const suite of proofSuites) {
  const res = spawnSync(
    process.execPath,
    [
      "packages/cli/dist/cli.js",
      "check-proofs",
      "--verified-dir",
      suite.verifiedDir,
      "--lake-dir",
      suite.lakeDir,
      "--verify-axioms",
      "true",
    ],
    { stdio: "inherit" },
  );
  if (res.status !== 0) process.exit(res.status ?? 1);
}
