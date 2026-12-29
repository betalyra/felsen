#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import process from "node:process";

const extraBins = [
  path.join(os.homedir(), ".elan", "bin"),
  path.dirname(process.execPath),
  "/opt/homebrew/bin",
  "/usr/local/bin",
];
const lakeBin =
  extraBins.map((d) => path.join(d, "lake")).find((p) => fs.existsSync(p)) ?? "lake";
const env = {
  ...process.env,
  PATH: [...extraBins, process.env.PATH ?? ""].filter(Boolean).join(path.delimiter),
};

const lakeProjects = [
  "packages/core/lean",
  "packages/effect/lean",
  "examples/vanilla-ts",
  "examples/payments",
  "examples/effect-uai",
  "examples/effect-distributed",
];

const proofSuites = [
  { verifiedDir: "packages/core/lean/Felsen", lakeDir: "packages/core/lean", dialect: "vanilla", checkTamper: false },
  { verifiedDir: "examples/vanilla-ts/src/verified", lakeDir: "examples/vanilla-ts", dialect: "vanilla", checkTamper: true },
  { verifiedDir: "examples/payments/src/verified", lakeDir: "examples/payments", dialect: "effect", checkTamper: true },
  { verifiedDir: "packages/effect/lean/FelsenEffect", lakeDir: "packages/effect/lean", dialect: "effect", checkTamper: false },
  { verifiedDir: "examples/effect-uai/src/verified", lakeDir: "examples/effect-uai", dialect: "effect", checkTamper: true },
  { verifiedDir: "examples/effect-distributed/src/verified", lakeDir: "examples/effect-distributed", dialect: "effect", checkTamper: true },
];

for (const dir of lakeProjects) {
  const res = spawnSync(lakeBin, ["build"], { cwd: dir, env, stdio: "inherit" });
  if (res.error) console.error(res.error);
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
  const res = spawnSync(process.execPath, args, { env, stdio: "inherit" });
  if (res.status !== 0) process.exit(res.status ?? 1);
}

if (
  process.argv.includes("--float") &&
  fs.existsSync("packages/core/lean-float/.lake/packages/floatlib")
) {
  const buildRes = spawnSync(lakeBin, ["build"], {
    cwd: "packages/core/lean-float",
    env,
    stdio: "inherit",
  });
  if (buildRes.status !== 0) process.exit(buildRes.status ?? 1);

  const floatProofs = [
    "../../../examples/float-math/src/verified/RoundingProofs.lean",
    "../../../examples/float-math/src/verified/AgentGuardProofs.lean",
  ];
  for (const file of floatProofs) {
    const res = spawnSync(lakeBin, ["env", "lean", file], {
      cwd: "packages/core/lean-float",
      env,
      stdio: "inherit",
    });
    if (res.status !== 0) process.exit(res.status ?? 1);
  }
}
