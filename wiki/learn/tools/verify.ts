// bun run verify checks the Omega examples and the numbered source annotations.
// Set OMEGA_EXE to override the debug compiler or ONLY to select one chapter.
// Keep fixtures under scratch/verify so package review survives between runs.
import { applicationBuild, chapters } from "../src/chapters";
import { mkdirSync, writeFileSync, existsSync, rmSync, readFileSync } from "fs";
import { join } from "path";

const REPO = join(import.meta.dir, "..", "..", "..");
const OMEGA = process.env.OMEGA_EXE ?? join(REPO, "target", "debug", process.platform === "win32" ? "omega.exe" : "omega");
const SYSTEM = process.env.OMEGA_SYSTEM ?? join(REPO, "source", "library", "system");
if (!process.env.OMEGA_LIBRARY_ROOT) process.env.OMEGA_LIBRARY_ROOT = join(SYSTEM, "..");
const JOBS = 4;
const FIXTURES = join(import.meta.dir, "..", "scratch", "verify");

let failures = 0;
let keyed = 0;

const fail = (msg: string) => { failures++; console.error(`  ✗ ${msg}`); };

const run = async (args: string[], cwd: string) => {
  const proc = Bun.spawn(args, { cwd, stdout: "pipe", stderr: "pipe" });
  const out = (await Promise.all([proc.stdout.text(), proc.stderr.text()])).join("\n");
  return { code: await proc.exited, out };
};

const check = (dir: string, buildCode: string | null) =>
  run([OMEGA, "--check", join(dir, buildCode ? "build.omg" : "main.omg")], dir);

// `omega packages update` writes review-<target>.txt; pending rows flip to `accept`,
// then `--resume` publishes omega.lock. Mirrors the sample gate's accept_review.
const acceptReview = async (dir: string, target: string) => {
  await run([OMEGA, "packages", "update", "--project", dir, "--target", target], dir);
  const review = join(dir, "build", "package-manager", `review-${target}.txt`);
  if (!existsSync(review)) return;
  const text = readFileSync(review, "utf8");
  if (!/^decision row [0-9a-f]+ pending$/m.test(text)) return;
  writeFileSync(review, text.replace(/^(decision row [0-9a-f]+) pending$/gm, "$1 accept"));
  await run([OMEGA, "packages", "update", "--project", dir, "--resume"], dir);
};

const ACCEPTANCE =
  /accepted program-entry binding|source identity changed|immutable content differs|unsupported package lock|review is pending|accepted lock|run `?omega packages update`?/i;

// --check against the fixture dir, completing the package review for each
// bound target when the compiler asks for it.
const checkAccepted = async (dir: string, buildCode: string | null) => {
  let r = await check(dir, buildCode);
  for (let attempt = 0; attempt < 2 && r.code !== 0 && ACCEPTANCE.test(r.out); attempt++) {
    if (/immutable content differs|unsupported package lock/i.test(r.out)) {
      rmSync(join(dir, "omega.lock"), { force: true });
      rmSync(join(dir, "build"), { recursive: true, force: true });
    }
    const targets = buildCode
      ? [...buildCode.matchAll(/Build::bind\(\s*builder\s*,\s*(\w+)::ProgramEntry/g)].map((m) => m[1])
      : [];
    for (const target of targets.length ? targets : ["windows_x86_64"]) {
      await acceptReview(dir, target);
    }
    r = await check(dir, buildCode);
  }
  return r;
};

type Job = { reject?: string; where: string; dir: string; buildCode: string | null };
const jobs: Job[] = [];

for (const ch of chapters) {
  ch.staves.forEach((staff, si) => {
    const where = `${ch.id} staff ${si + 1}${staff.title ? ` "${staff.title}"` : ""}`;
    const fig = staff.figure;
    if (fig.kind !== "code") return;
    if (process.env.ONLY && !where.includes(process.env.ONLY)) return;

    const lines = fig.code.split("\n");
    for (const n of staff.notes) {
      if (n.for == null) continue;
      keyed++;
      if (n.for < 1 || n.for > lines.length) {
        fail(`${where}: note key ${n.for} out of range (block has ${lines.length} lines)`);
      } else if (lines[n.for - 1].trim() === "") {
        fail(`${where}: note key ${n.for} points at a blank line`);
      }
    }
    for (const h of fig.highlight ?? []) {
      if (h < 1 || h > lines.length || lines[h - 1].trim() === "")
        fail(`${where}: highlight ${h} is out of range or blank`);
    }

    const dir = join(FIXTURES, `${ch.id}-s${si + 1}`);
    mkdirSync(dir, { recursive: true });
    const buildPath = join(dir, "build.omg");
    const isBuild = fig.filename === "build.omg";
    const main = isBuild ? fig.companion : fig.code;
    if (!main) throw new Error(`${where}: build example needs main.omg`);
    writeFileSync(join(dir, "main.omg"), main + "\n");
    // Check the actual build entry. Checking main.omg alone would select
    // the default build and ignore the dependency and entry declarations.
    const buildCode = isBuild ? fig.code : fig.companion ?? (/\buse\s+\{system\}\//.test(main) ? applicationBuild : null);
    if (buildCode) writeFileSync(buildPath, buildCode + "\n");
    else rmSync(buildPath, { force: true });
    jobs.push({ where, dir, buildCode, reject: fig.reject });
  });
}

if (!jobs.length) fail("No matching code figures");
let rejected = 0;
for (let i = 0; i < jobs.length; i += JOBS) {
  const batch = jobs.slice(i, i + JOBS);
  const results = await Promise.all(batch.map(({ dir, buildCode }) => checkAccepted(dir, buildCode)));
  for (const [index, { where, reject }] of batch.entries()) {
    const { code, out } = results[index];
    const errors = out.split("\n").filter(line => /^\s*error:/i.test(line));
    if (reject) {
      if (code === 1 && errors.length === 1 && errors[0].includes(reject)) {
        console.log(`  ✓ ${where}: rejected as expected (${reject})`);
        rejected++;
      } else {
        fail(`${where}: expected refusal containing "${reject}", got exit ${code}\n${out}`);
      }
    } else if (code !== 0 || /error:/i.test(out)) {
      fail(`${where}: omega --check failed\n${out}`);
    } else {
      console.log(`  ✓ ${where}: compiles`);
    }
  }
}

console.log(`\n${jobs.length} figures checked; ${rejected} expected rejection(s) confirmed; ${keyed} note keys validated; ${failures} failure(s)`);
process.exit(failures ? 1 : 0);
