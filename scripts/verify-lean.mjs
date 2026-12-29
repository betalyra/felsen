#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import process from "node:process";

const lakeProjects = [
  "packages/core/lean",
  "packages/effect/lean",
  "examples/vanilla-ts",
  "examples/payments",
  "examples/effect-uai",
  "examples/effect-distributed",
];

const proofSuites = [
  { verifiedDir: "packages/core/lean/TsLean", lakeDir: "packages/core/lean", dialect: "vanilla", checkTamper: false },
  { verifiedDir: "examples/vanilla-ts/src/verified", lakeDir: "examples/vanilla-ts", dialect: "vanilla", checkTamper: true },
  { verifiedDir: "examples/payments/src/verified", lakeDir: "examples/payments", dialect: "effect", checkTamper: true },
  { verifiedDir: "packages/effect/lean/EffectLean", lakeDir: "packages/effect/lean", dialect: "effect", checkTamper: false },
  { verifiedDir: "examples/effect-uai/src/verified", lakeDir: "examples/effect-uai", dialect: "effect", checkTamper: true },
  { verifiedDir: "examples/effect-distributed/src/verified", lakeDir: "examples/effect-distributed", dialect: "effect", checkTamper: true },
];

for (const dir of lakeProjects) {
  const res = spawnSync("lake", ["-d", dir, "build"], { stdio: "inherit" });
  if (res.status !== 0) process.exit(res.status ?? 1);
}

for (const suite of proofSuites) {
  const args = [
    "packages/cli/dist/cli.js",
    "check-proofs",
    "--dialect",
    suite.dialect,
    "--verified-dir",
    suite.verifiedDir,
    "--lake-dir",
    suite.lakeDir,
    "--verify-axioms",
    "true",
  ];
  if (suite.checkTamper) {
    args.push("--check-tamper", "true");
  }
  const res = spawnSync(process.execPath, args, { stdio: "inherit" });
  if (res.status !== 0) process.exit(res.status ?? 1);
}
