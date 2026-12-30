# Local testing

Run focused checks proving your change works, then land via
[admission and a squash merge](landing.md). Admission stays light and compiles
or tests no Rust code; heavy checks run on LAN VMs, never GitHub runners
([AGENTS.md](../../AGENTS.md#heavy-checks-run-on-the-lan-vms)).

[AGENTS.md](../../AGENTS.md) covers the standard workflow; this guide covers
test selection, evidence records, and platform setup.
[.github/workflows/](../../.github/workflows/) defines what CI actually runs;
historical notes below never revive retired checks.

Repository-aware `xtask` commands target the nearest Omega workspace containing
the current working directory, even if the binary came from another checkout,
and fail outside a checkout instead of guessing. Explicit flags like
`fmt --repository` and `rust-producer-omission --root` still override inputs
(`fmt` already defaults to the current directory).

Put crate-local Rust test inputs in
`tests/fixtures/<feature>/<tier>/<case>/`, shared inputs in repository
`tests/fixtures/`, and shared Rust harness code in `tests/support/`. Bootstrap
tests live in `tests/bootstrap/` grouped by candidate, with `interpreted/`
holding rung and cross-rung gates; copy portable
[bootstrap checks](../../tests/bootstrap/conformance/README.md) beside a chosen
chain. Git history preserves retired gates and fixtures.

## Validation scope

Test the changed code and a small radius around it: if it passes, land; if it
fails, fix it. There is no fixture corpus or ledger—the `tests/omega/` corpus
(`corpus_runner`, `./target/release/xtask corpus`, `./target/release/xtask corpus-gate`, row
measurements, and published ledger) was deleted on 2026-11-13
([tests/README.md](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/README.md)
explains recovery from history). Test programs live beside their tests under
`tests/fixtures/`.

Iterate on focused tests. Landing proves your change works and explains any
affected failures; releases run the full matrix. An unrelated broken base need
not block a checkpoint, though it blocks a release. Add tests only for behavior
no existing test distinguishes, not combinations or counts.

Between compiler tasks, an agent may take a development-health task to fix
a slow build or test gap: name the bottleneck and target bar, fix it, measure
the result, and stop. Do not let feature work drift into profiling or broad
reruns.

Routine changes (including `advance`) run their regression tests, affected-crate
checks/Clippy, and relevant integration tests—chosen by affected behavior and
consumers, not because a worktree is fresh. Prose-only edits check consistency,
links, and skill metadata without building Rust; run source audits only when
their rules change. Bug fixes need a reproducer test and affected-behavior
checks. Reuse passing results when inputs are unchanged. Full-workspace runs are
user-triggered only (baseline, health, or release), never routine work.

Diagnose unexpected failures from their diagnostics and dependencies instead of
before/after runs against a moving `main`. Confirmed unrelated failures do not
block landing: record command, revision, and evidence without fixing them in the
same PR. Fix new or unexplained failures in affected behavior before landing,
and never run broad suites just to bisect one test.

### Merge validation budget

Run unit tests and Clippy on affected crates, nearby tests for the same
mechanism, and known affected samples, reusing warm compiler builds when inputs
match. Empty test filters prove nothing. Compiled program acceptance still
requires real Psi and native runs. If resource limits block a run, report the
blocker; never trigger retired `compiler.yml` or `compiler-regression.yml`
workflows.

For each planned build or test, note what it proves, why existing results fall
short, and its estimated time (including compile time). Reuse results only when
revision, toolchain, config, dependencies, and dependents still match, noting
cold vs. warm builds along with command, inputs, and outcome.

If a run exceeds budget, inspect progress, CPU, logs, and blockers, then
continue, narrow, or pivot and note why—never wait blindly, restart, or widen
the suite. Budgets are neither timeouts nor passes. Reviewers rerun checks only
to close real evidence gaps. Required CI and release gates still apply.

Before building, jot a brief plan in the PR or claim: changed behavior, minimal
checks, reusable results, and expected time. Pick checks by affected behavior,
not every test touched in a session—a whole-feature acceptance bar is not the
suite for every checkpoint PR.

Routine merge checks should take minutes; rethink scope if a plan exceeds ~15
minutes (including builds: 7 seconds of tests can hide a 25-minute compile).
Reuse warm builds, narrow crates/tests, or use a hosted check covering the same
behavior. Genuinely needed slow checks may run if justified, and skipped checks
never count as passes.

Routine PRs do not need full Product compilation, self-hosting, bootstrap
rebuilds, broad runtime suites, or release qualification unless explicitly
required. Do not bolt unrelated compiler performance fixes onto an otherwise
ready PR—log them separately, fix affected-behavior failures, and land.

Once scoped checks and required reviews pass, push and follow
[admission and squash-merge landing](landing.md) without padding extra suites or
rebuilding unchanged code. Semantic reviews inspect changed behavior and
controls without redoing earlier reviews. Keep revision, command, and outcome in
the PR or claim, reporting pending or failed extended tests honestly.

### Historical pilot records

The old pilot workflow was removed in #2080; use Rust qualification below for
new runs. Old records keep their source, compiler, profile, and executor
identities; judge reuse by the
[execution evidence rule](#execution-evidence-and-replay-inputs). See the
[historical pilot protocol](https://github.com/CathedralOS/Omega/blob/868574432568c7bb2586952397d3e8a217ad79a0/tools/testing.md#exact-fixtures-on-a-hosted-pilot)
for details.

### Current Rust qualification

`./target/release/xtask qualify` runs up to 200 named samples through the CLI sample gate and
saves full evidence. Pass exact paths via `--samples samples/project,...` and a
fresh directory via `--output` (existing directories fail to prevent mixing).
Expectations validate before building the compiler. `--target <host>` defaults
to and must match the current host, and each sample must bind that target. Dirty
working trees fail so only committed sources qualify.

Before sample execution, qualification compares the two Build optimization
catalogs and runs the Rust optimizer verifier tests with `dag-bytes`.
The `optimizer-tests` receipt covers the `aegraph::byte_` suite, including
deliberately incomplete cases. The `optimizer-minima` receipt covers a
second run of the positive dot product trace and scalar generator with
`OMEGA_DAG_REQUIRE_EXACT=1`, `OMEGA_DAG_REQUIRE_MINIMA=1`,
`OMEGA_DAG_REQUIRE_CALLS=1` and `OMEGA_DAG_REQUIRE_LINEAGE=1`. Qualification
clears inherited `OMEGA_DAG_*` options and sets the generator to 64 cases
per architecture. Each run retains its command, logs and passing test names.
A failed command, ignored test, missing required case or incomplete
positive population fails qualification.

The dot product fixture supplies 93 region visits per architecture and
eight exact arithmetic obligations in total. The second run checks the
proposal and region minima on x86-64 and Arm64 for both populations.
The paired Linux captures include indexed proof lineage for all 186
regions. Each has 32 function visits and 37 retained invocation records.
Three targets per architecture are opaque external boundaries. These checks
exercise the verifier on fixed inputs. They do not certify each requested
sample's optimizations or establish parity with the Omega compiler.

```sh
./target/release/xtask qualify \
  --samples samples/cli/facts/core/length/local \
  --output build/qualification-local
```

Run on the matching host and keep the output directory even on failure.
Acceptance requires native and Psi exits matching authored values, agreement,
and any output oracle; negative samples must match their intended diagnostic.
The output holds the request, commit/tree and Git ZIP archive, command logs and
exit receipts, parsed outcomes, Cargo artifacts/fingerprints, binary hashes,
build inputs, before/after source identities, accepted review decisions, and
consumed locks. Never commit this directory; a failed summary is unfinished
qualification. Qualification records observations without approving designs or
replacing review and [landing](landing.md).

### Optimized validation compilers

Gates build their executables with Cargo (or `mbx` when configured) from the
current checkout and tie each binary hash to Cargo's optimized profile,
fingerprint, and active Rust flags, rejecting opt-level 0, hidden response-file
flags, missing fingerprints, or mid-build source/binary changes. Receipts store
toolchain, host, jobs, flags, and profile—never credentials or full
environments.

Compiler builds have no timeout (waiting on shared build slots is not a failure)
and log a null `timeout_ms`; other commands, native runs, and Psi budgets keep
their limits.

Shared commands run under `bounded-process` in a Unix process group or suspended
Windows Job Object (stopping and reaping on Windows assignment/resume errors).
On timeout, wait error, normal exit, or panic, it kills remaining children and
reaps the command without touching other jobs. Receipts store actual status,
raw stdout/stderr, container ID, and cleanup errors (cleanup failures cannot
pass). `timeout_cleanup.reaped` records reaping the owned command rather than
claiming orphaned Unix descendants were adopted; non-timeout runs log this as
`container_cleanup`.

### Execution evidence and replay inputs

State what a command actually ran: source check, target build, native run, or
Psi run. Exit 0 from a compiler or a target flag never proves execution. Runtime
acceptance records each engine's exit and expected output/writeback; negative
twins must fail for their intended reason, not missing imports or stale setup.
Keep source refusals, unsupported builds, and runtime failures distinct, name
untested hosts, and check CLI help before combining unfamiliar flags.

For a frozen package replay, finish package review in the selected project
and keep the lock there. Record its digest. The full Rust sample gate runs
package update for locked projects and resumes any pending row decisions. To replay the reviewed project, run
`omega --emit-psi <program.psi> <build.omg>` with the same target and
`--build-input` arguments used during review. Record the manifest ID printed
by the producer. After it exits, run `omega run --trusted-artifact <manifest-id>
<program.psi>` from a separate directory with the original stdin. Compare
the guest's stdout, stderr and exit with the frozen expectations. Source-mode
`omega run <build.omg>` executes a staged Build with its own grants.

A fresh replay project contains only sources, resources, and expectation files
(no build dirs, caches, binaries, or review state; include a lock only when it
is an explicit input). Leave old compilers, artifacts, and locks untouched,
update generated files outside active captures, and log setup failures honestly
instead of mislabeling them as compiler results.

Log evidence briefly in qualification or claim records: claimed behavior,
source/compiler IDs, library/toolchain/environment, target/engine, command,
exit/diagnostic, source/oracle/artifact hashes, and reuse/rerun rationale, tied
to the observed revision.

### Main-change validation

Record evidence on one fixed revision with source/oracle hashes, compiler binary
and source commit, toolchain, target, and environment without altering frozen
expectations or controls. Keep your starting base until published: a new `main`
SHA alone never justifies pulling, rebasing, rebuilding, or re-reviewing—only
real conflicts, prerequisites, or edits to affected code do.

Use [`./target/release/xtask qualify`](#current-rust-qualification) when a release or
trust-boundary task asks for sample qualification; routine PRs need scoped
evidence and passing admission. After justified edits, rerun affected checks and
keep original identities on reused results:

- Resolve text conflicts while preserving both intents; unaffected checks need
  no rerun.
- Changes to exercised compiler semantics, libraries, runtime, readers,
  fixtures, or environment require rerunning affected checks with a compiler
  built from the repaired code.
- Unchanged samples may reuse verified binaries and results when governing
  inputs match, proving only the recorded producer's behavior.

Inspect the full old/new diff and its consumer closure before judging reuse.
Trace true/false branches, negation, and short-circuit paths with selected
operator semantics (for builtin integer equality, a false `value == constant` branch
excludes `constant` even without `!=`). Text search alone misses schema, default-field,
codec, lowering, and admission paths that execute even without the new feature,
and compiler checks/lints inspect source regardless of runtime reachability.

Explain how changes relate to each check and why reuse or rerun applies; if
uncertain or slower to analyze than rerun, rerun it. Never relabel an old run as
a new one. Share finished replay artifacts across reviewers when allowed instead
of rebuilding manifests from scratch, without waiving needed reruns or integrity
checks.

Match test depth to change scope: owning-layer fixture for local edits, consumer
or public API across boundaries, end-to-end when whole-program behavior is the
target. Because [admission](landing.md) compiles nothing, authors run affected
tests and Clippy before merging and rerun after edits, conflict fixes, or
changed assumptions. Post-merge verification checks the merged commit and
admission status without rebuilding or requalifying.

### Independent semantic review

When required, give reviewers the exact diff and base, governing spec passages,
source IDs, baseline results, positives/controls, current vs. reused evidence,
and known limits. Review
[requirements and evidence](../../AGENTS.md#requirements-and-evidence) including
rewrite premises, subjects/actuals, effects/lifetimes, formation, and
permissions. For every `samples/cli/facts/` test, check the runtime
counterfactual beside the static negative twin: if `Psi 06–08` or `Omega 00–09`
flipped the branch, hit a wildcard, skipped cleanup, or miscomputed a slot
offset, would `main()` trap? Tests whose branches return the same value or clean
only a dying temporary fail review just like a missing `invalid/main.omg`.
Inspect raw evidence (counts or reviewer names prove nothing) and pick
independent replays from affected scope.

Reviewers return accept/reject for that exact diff, blocking findings with
file/line or evidence links, needed checks, and limits—separating defects from
open concerns and baseline failures. Workers fix findings and land; approvals
apply to the reviewed source, never requiring re-review just for a squash SHA or
routine `main` movement.

## Running one test

Run a single crate's tests by package and filter:

```bash
cargo test --release -p isa-x86_64 encode
# or with cargo-nextest if installed:
cargo nextest run --release -p isa-x86_64 encode
```

Test compiler behavior with a Rust test on the changed code. If it needs an
Omega program, keep it in `tests/fixtures/<feature>/<tier>/<name>/` (see
`source-rust/subsystems/compiler/tests/README.md`)—keep only the few programs a
test reads, never a matrix.

## xtask host tests

Use the default plan for the isolated tests. Run `omega run --tests --exclude-tag host tools/xtask/build.omg`.

The `host_tests` profile builds a separate native program with xtask's host
providers. Run it only in a trusted checkout. It needs Git on the search path,
a writable temporary directory and ordinary process access. Clear any Git
environment overrides that redirect the working tree, index or Git directory.
The tests create disposable repositories with local Git remotes and synthetic
session files. They do not need a GitHub token or access to the shared claims
registry.

```sh
omega build --offline --profile host_tests --build-dir target/xtask-host tools/xtask/build.omg
./target/xtask-host/xtask_host_tests
```

On Windows run `.\target\xtask-host\xtask_host_tests.exe`. The program prints
each test name before calling it. A failed assertion traps in that test.
A successful run exits zero after `xtask host tests passed`. Keep the calls in
`run_host_tests` alongside the cases in [tests_integration.omg](../../tools/xtask/tests_integration.omg).

To check isolation separately, run
`omega build --offline --build-dir target/xtask-isolated --compare-tests --tag host tools/xtask/build.omg`.
Expect a nonzero exit and `not scheduled` for the host cases. The tag selects
tests and grants no process access. This refusal happens before any assertion
runs. See [test runner authority](../spec/build/testing.md#test-runner-filesystem-slot).

## Sample check gate

`./target/release/xtask sample-gate` builds and runs samples against native and Psi oracles
using role-aware [project discovery](../../samples/README.md#project-roles-and-discovery)
(including nested roots and non-`main.omg` entries; libraries qualify via
consumers; external submodules use their own gates).

It builds the opt-level 1 CLI from the current checkout via Cargo (or `mbx` when
configured, validating Cargo artifacts, fingerprints, and Rust flags; `--cli` is
rejected) in the checkout's Cargo target dir (`target/` or `CARGO_TARGET_DIR`). By default it
updates each project's lock with `omega packages update`, then builds and runs
the sample; projects setting `"package_workflow": "staged"` in `sample.json` use
authored Build stages instead. Default inputs include files, assets, and module
subdirs (stopping at nested `build.omg`/`sample.json` projects), overridable via
`source_inputs`, passed consistently to preparation, checking, and execution.
Samples needing more interpreter steps can set `psi_work_budget` in
`sample.json`, passed to `omega run --psi-work-budget`. Using opt-level 1
(matching the dev profile and `cargo build -p omega`) cuts std-sample review time
dramatically (66 s vs. 436 s across 31 projects). Both `sample-gate` and
`qualify` set `OMEGA_LIBRARY_ROOT` to the checkout's `source/library` so cached
binaries do not read another worktree's library, and verify source stability and
post-run binary hashes.

Runs log under `build/sample-gate-runs/` (per worktree) with `producer/`
evidence and per-sample receipts. Runnable apps execute compiled binaries and
interpreted source in separate empty dirs with identical stdin, comparing
termination, stdout, and stderr against expectations (`native-outputs/`,
`psi-outputs/`, and `termination.tsv`). Because Unix wait status exposes only
the low exit byte, Linux x86-64 uses `strace` when available to log
`native-process.trace` and recover the full signed exit code at reported
process-exit instructions, while macOS reads Darwin's child-exit signal status
and checks its low byte. Nonzero signed status distinguishes process exit from
unit return even when the low byte is zero; signed zero or wait-byte-only hosts
leave explicit Psi exits unverified. Unit returns require wait status 0 and a
program excluding process exit. Stale local package state retries once cleanly
as `retried`; real compiler defects reproduce. Samples without `ProgramEntry`
run as check-only probes (scored separately, still failing the gate).
Intended-invalid projects skip acceptance/execution and must exit 1 matching all
diagnostic fragments. Projects with `expected_native_error.txt` must pass
`--check` and fail native build with every non-empty line present
(`native-rejected`).

Useful selectors: `./target/release/xtask sample-gate --programs-only` (skip probes/controls),
`./target/release/xtask sample-gate --facts` (only `samples/cli/facts`), `--filter` (path
fragments, comma-separated or repeated), and `--exact` (exact repo-relative
paths such as `--exact --filter samples/cli/facts/core/float_comparison_route`,
checking missing paths before building). Default concurrency runs one worker per
CPU up to the configured CPU budget (`--jobs <count>` overrides), dividing the CPU budget across
each compiler's Rayon pool (respecting smaller `RAYON_NUM_THREADS`).
`--out <file.json>` writes a structured report.

For fast triage:
- `./target/release/xtask sample-gate --source-only --out build/source.json` runs
  `omega --check` and checks intended rejections (`checked`).
- `./target/release/xtask sample-gate --check-only --out build/check.json` adds package
  review (`reviewed` for locked projects, `checked` for staged). Verify fixes
  with the full gate.
- `./target/release/xtask sample-gate --summarize build/check.json` clusters failures by
  first diagnostic (grouping quoted names) so you can reproduce and fix the
  largest shared root cause in one PR, verifying native behavior on each target
  host.

Programs read `input.txt` (or empty stdin) and compare `expected_stdout.txt`,
`expected_stderr.txt`, and `expected_native_exit.<target>.txt` (fallback
`expected_native_exit.txt`): signed integers specify exit codes, while `trap`
requires native trap termination and a Psi `Trap` crash (source headers fill
gaps without files). Close stdin (`< /dev/null`, or `$null |` in PowerShell)
when running `omega` in the background so `omega run` does not block waiting on
stdin. Check the `provider absent on this host` cluster before treating missing
host providers as regressions.

## Bootstrap gates

Run topology and Alpha-to-Beta checks from the repo root (building the verifier
first with `omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg`):

```sh
sh tools/bootstrap/check-chain-hygiene.sh
sh tests/bootstrap/interpreted/alpha-beta-edge.sh --edge
```

See the [Linux cold-build harness](../../tests/bootstrap/linux_x86_64/README.md),
[route reports](bootstrap/README.md), and
[proof tests](../../tests/bootstrap/proofs/README.md).

## Full baseline

Only the user triggers a full checkout baseline; agents run scoped checks under
[validation scope](#validation-scope) instead.

```bash
./target/release/xtask check-boundary
./target/release/xtask fmt --check
cargo clippy --workspace --all-targets -- -D warnings
cargo check --workspace --all-targets
cargo test --workspace --lib --no-fail-fast
```

`./target/release/xtask check-boundary` audits Cargo production path edges (including
optional, build, and target dependencies): numbered-stage direction, lexer and
parser walls, and source/package/interpreter reachability from
`native-compiler`. Source stages may link representations they read but never
another stage's crate; stages 04, 05, and 06 build products through issuer
crates linkable only by that stage and its representation (even in tests).
Package dependency editing has a scoped Build-text-reader allowance, and
`./target/release/xtask check-boundary --ownership` isolates package/Build routing. Because
crates only reach each other via `Cargo.toml`, dependency edges enforce the
firewall without item-level audits ([dependency rules](../../tools/xtask/boundary/dependencies.omg)
· [transitive graph checks](../../tools/xtask/boundary/linear_pipeline.omg)).

Both modes also parse the Omega files under `source/subsystems/` and report
file, manifest, import and registration counts.
Each Omega file needs a subsystem owner and an enclosing `build.omg`.
A named import must resolve through a direct registration of that package.
The audit checks the imported file, its stage, reachable package roots, cycles
and forbidden dependency chains. For example, the lexer and its
benchmark both register the [token package](../../source/subsystems/compiler/source-to-psi/representations/tokens/build.omg)
and import `{psi_tokens}/ingest.omg` for the cursor type.

The two compiler roots expose `source_to_psi_envelope.omg` and
`psi_to_code_envelope.omg` to check their registered children. This
permission applies to direct registrations under the declared directories
of that compiler half. Stage and driver imports retain their own rules.

The [repository audit](../../tools/xtask/boundary/source_graph.omg)
recognizes direct local and bundled dependency calls in the Build entry,
including simple immutable bindings. It reports calls it cannot resolve,
including registrations in other helper files. This scan never executes Build.

Use [evaluated boundaries](../../tools/xtask/boundary/evaluated.omg) to
check the dependencies selected by a specific subsystem Build invocation.

```sh
./target/release/xtask check-boundary --evaluate source/subsystems/compiler/psi/artifact/wire/build.omg
./target/release/xtask check-boundary --evaluate source/subsystems/source/build.omg --target linux_arm64
```

The first run builds the planner-enabled tool. It opens the named
`source/subsystems/` entry offline through the production package manager,
waits for Build rechecks, and checks resolved package identities and paths
against the same subsystem and stage rules. The report separates Build and
Product edges. Add `--profile <name>` and put Build arguments after `--`.
The default target is the host.

To audit overlapping roots together, list their entries after `--evaluate`.
Use `--all-hosted` to request all six hosted targets in one opening per root.

```sh
./target/release/xtask check-boundary --evaluate source/subsystems/compiler/psi/artifact/wire/build.omg source/subsystems/compiler/psi/artifact/codec/build.omg --all-hosted
```

Each root runs its own Build and checks each requested target. The offline
planner can reuse a completed dependency handoff when the source, Build
observations, package inputs and target match. The audit reports the number
of handoffs reused. It discards this bounded in-memory data when it exits.
Profiles and trailing Build arguments apply to every entry.

A clean result covers the selected invocation. Run each configuration you
ship, keep the repository scan for inactive files and import checks, and use
`omega build --compare-tests` to verify test execution.

The Rust CLI gives each registered Psi test 100 million work units by
default. Set `--psi-work-budget` to a positive integer with `run --tests`,
`build --tests` or `build --compare-tests` to choose a different limit.
Each test gets the full allowance even when several share a loaded program.
A test that runs out of work leaves the comparison incomplete. Native
execution keeps its own limits.

Set `OMEGA_TEST_TIMINGS=1` to see the Psi work used and allowed per test
(`psi_work`) and the reason for each unsuccessful test (`test_error`) before
the final report. An exhausted run gives a lower bound on the work needed,
not a prediction of the total. Compare work counts under the same schedule.

```sh
omega build --compare-tests --target linux_x86_64 --psi-work-budget 400000000 source/application/project_build/source_to_native/build.omg
```

`cargo test --workspace --lib --no-fail-fast` (or
`cargo nextest run --workspace --lib --no-fail-fast` when `cargo-nextest` is
installed) runs all portable library tests without retries (`--no-fail-fast` is
recommended); platform integration tests run separately and explicitly skip when
unsupported. Report scoped runs as scoped, never as a full baseline.

## Library cross-target check

`./target/release/xtask check-portable-services` reads `std` source (under a second, no
build) to verify every portable call enforces the same refusals and limits
across all hosted targets
([three layers](../spec/build/platform_services.md#three-layers)). For each
service `std/build.omg` provides on all five targets, it traces each member
through target raw providers (including file-mapped machines) and flags
target-only refusals, guard limits, constants, and clamps.

Expected OS differences sit in `tools/ratchets/portable_services.txt` tagged
`noise`, `allowed`, or `known`. The
check fails on unlisted or stale rows (reviews may group members like
`Filesystem.{read,write}` while comparing individually). Inspect both adapters
on new rows, then fix or record them. `--list` prints all rows; `--observe`
reports without failing (admission does not run this check).

## Checking local matches and terminal transitions

Both compilers enforce [local matches and terminal transitions](../spec/language/patterns.md#local-work-and-terminal-dispatch).
Use `omega source parse path/to/file.omg` for the structural checks on one file.
Run `omega --check path/to/project/build.omg` to check imports and detect
user-defined operator calls in transition operands. Both checks run before
optimization, including on branches that can never be taken.

Keep conditional work on the selected path. Bind shared inputs once and give
each successor explicit parameters for the values it needs. In particular,
check the number of effects and the stack bound on recursive paths.

```bash
timeout 5m cargo test --locked --release -p source-parser --test parsing_sample_files </dev/null
timeout 5m cargo test --locked --release -p omega --test control_flow terminal_dispatch </dev/null
```

Set `OMEGA_HOSTED_CLI` to the separately built Omega compiler to run the
paired acceptance and rejection cases through both command implementations.

## Requirements and commands

Builds require Git and the pinned Rust toolchain (`rust-toolchain.toml`).
`./target/release/xtask doctor` verifies the environment in one pass:
compiles/links/runs a probe binary (catching stale Xcode linkers), checks the
pinned Rust toolchain, optional tool versions, the claims ref, and
`pull.rebase`. Exit 1 flags failures; warnings print remedies.

`cargo-nextest` (0.9.140+, install at
<https://nexte.st/docs/installation/pre-built-binaries/>) is optional and
useful for faster parallel test runs and reverse-dependency queries preserving
workspace features:

```sh
cargo nextest run --workspace --lib --no-fail-fast -E 'rdeps(=x86_64-encoding)'
```

[Nextest configuration](../../.config/nextest.toml) disables retries, isolates
process-limit tests, and schedules slow package tests early without a global
thread cap (doctests stay separate).

Windows MSVC builds select bundled `rust-lld` via `.cargo/config.toml` (naming
it explicitly because the flavor alone looks for `lld` on `PATH`) because
Microsoft `link.exe` failed with LNK1104 on a 266-character managed dependency
path that LLD linked cleanly, keeping the MSVC ABI and SDK/runtime libraries
without affecting Omega native codegen.

## Slow builds

Separate compile, test, and landing costs, and avoid running unrelated tests.
For standardized compiler throughput and runtime benchmarks, see
[wiki/benchmarks](../benchmarks/README.md).

If tiny crates stall for seconds before parsing, check `target/debug/deps`:
hundreds of thousands of stale hashed artifacts slow rustc scans, and
`cargo clean` fixes it.

### Application check memory on Linux

The Rust CLI normally keeps freed pages available for reuse. When RAM is
tight, scope mimalloc's purge options to a single check. Start with a
one-second delay. On Linux hosts with transparent huge pages, the allocator
can then return unused memory in whole huge pages.

```sh
OMEGA_LIBRARY_ROOT="$PWD/source/library" OMEGA_WORKERS=4 \
  MIMALLOC_PURGE_DELAY=1000 MIMALLOC_PURGE_DECOMMITS=1 \
  MIMALLOC_ALLOW_LARGE_OS_PAGES=1 MIMALLOC_ALLOW_THP=2 \
  ./target/release/omega --check source/application/build.omg
```

For the lowest peak measured here, use a shorter delay. Reusing discarded
memory costs more page faults and can significantly slow checking.

```sh
OMEGA_LIBRARY_ROOT="$PWD/source/library" OMEGA_WORKERS=4 \
  MIMALLOC_PURGE_DELAY=10 MIMALLOC_PURGE_DECOMMITS=1 \
  MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ALLOW_THP=1 \
  ./target/release/omega --check source/application/build.omg
```

[Three release checks](https://github.com/CathedralOS/Omega/pull/29375)
on the same 2,036-file application tree at `dc60951da99` produced identical
diagnostics. The runs used four workers on Linux x86-64 with a 32 GiB limit
and no swap. The experimental binaries set the equivalent allocator options
in the CLI. Each row is one run.

| Policy | Peak RSS | Elapsed |
| --- | ---: | ---: |
| Default | 15.88 GiB | 48m 56s |
| 1 s delay with huge page alignment | 14.27 GiB | 63m 22s |
| 10 ms delay | 13.80 GiB | 78m 11s |

These options set no hard memory cap. Leave them unset for normal runs.
The [shared-host scheduling rule](../../AGENTS.md) still applies.

## Optional `mbx` alternative

Standard `cargo` works everywhere without extra tooling. For multi-worktree
agents or hosts that already have [Mr Boxington (`mbx`)](https://mr-boxington.jdx.dev/)
([source](https://github.com/jdx/mr-boxington)) set up, `mbx` remains supported
as an optional drop-in Cargo wrapper for shared cross-worktree artifact caching
and host CPU ceilings (version pinned in `tools/mbx-version`, workspace config
in `.mbx.toml`).

By default `mbx` keeps edited crates and dependents in the editing worktree's
private cache. When multiple worktrees need the same revision, run
`MBX_LEARNED_INCREMENTAL=0 mbx build --locked -p omega` in the first one so `mbx`
shares newly compiled crates across matching checkouts for that command.

### Run a Linux cloud baseline on current main

Prefix measurement commands with the launcher from an Omega checkout:

```sh
bash tools/cloud_baseline.sh mbx build --locked -p omega
```

It fetches `main` from `origin` (or GitHub if absent), runs the command in a
separate checkout of that commit, and prints commit, mbx version, host, and path
to stderr (with no args, prints a shell entry command). For older cloud images
predating the launcher, add this to environment setup:

```bash
set -e
remote=origin
git remote get-url origin >/dev/null 2>&1 || remote=https://github.com/CathedralOS/Omega.git
git fetch --no-tags --no-write-fetch-head "$remote" +refs/heads/main:refs/omega/cloud-baseline/main
launcher=$(mktemp)
git show refs/omega/cloud-baseline/main:tools/cloud_baseline.sh > "$launcher"
install -Dm755 "$launcher" "$HOME/.local/bin/omega-baseline"
rm -f "$launcher"
```

Then run `~/.local/bin/omega-baseline mbx build --locked -p omega`. Repeated
runs reuse the same commit's checkout and cached mbx binary if you persist
`${XDG_CACHE_HOME:-$HOME/.cache}/omega-mbx` (or `OMEGA_MBX_INSTALL_CACHE`).
Newer `main` commits create sibling checkouts; reclaim finished ones with
`git worktree remove <printed-checkout-path>`.

### Warm build for cloud sessions

Cold `mbx build -p omega` in a 4-CPU Claude Code cloud container takes ~11
minutes (688 s, 2026-11-11). `omega-linux` builds `main` in a matching container
and pushes ~270 MB compressed target archives to
`ghcr.io/cathedralos/omega-warm-build:<slot>` (`primary` and `worker`, never
GitHub releases). Sessions must allow `ghcr.io` and
`pkg-containers.githubusercontent.com`. `.claude/settings.json` runs
`bash tools/warm_build.sh session-start` on startup to unpack into primary
`target/` and `.agents/worktree/worker-1/target` (managed Codex setups run the
same command; `CODEX_ENVIRONMENT_ID` opts in just like `CLAUDE_CODE_REMOTE=true`,
while local Codex does not). Archives include mbx external generated files
(requiring matching checkout path, mbx cache path, and Rust toolchain while
preserving existing cached files). On commit `fd5aef2f7`, restore took 14 s,
cutting primary build to 30 s (4 crates + `compiler` build script) and worker
build to 5 s.

The startup hook may restore `.agents/worktree/worker-1` at the published
commit. After acquiring a slot, follow [AGENTS.md](../../AGENTS.md) to
fast-forward to the latest `origin/main` and verify the worker head. Keep
the restored cache. Changes to compiler inputs can still require a rebuild
(a `language-core` edit three commits later took 673 s).

Publication is manual from `omega-linux` when cloud sessions drift too far
behind `main`:

```sh
GH_TOKEN="$(gh auth token)" ~/omega-agent/bin/vm-heavy warm-build \
  bash tools/warm_build.sh publish-from-vm [commit]
```

This builds both slots in fresh `ubuntu:24.04` containers at `/workspace/Omega`
and pushes both tags using the VM's `gh` login (token passed via env only;
2026-11-23 commit `4854044f9603` took ~10 min to publish and 11 s / 19 s to
restore with zero recompilation).

### Checksum-capable mbx setup

Omega pins stable Rust 1.100.1. Use the exact mbx version in
`tools/mbx-version`. Plain stable Cargo relies on timestamps and can miss edits
that preserve both file size and modification time. When switching from an older
stable build made without the qualified wrapper, start with an empty target
directory so each unit gets a content dependency.

The `.cargo/mbx-content` file enables content checks for this workspace. The
wrapper reads rustc's dependency list after compilation or cache restoration,
records the input paths under the target directory, and adds a per-unit
`env-dep` digest to Cargo's dependency information. The next invocation hashes
the inputs again before Cargo decides which units to reuse. The marker also
lists extra inputs read by each build script. Update it when a build script
starts watching another file or directory. On filesystems without a reliable
change token, mbx checks the bytes before accepting a cached digest.

`tools/mbx-version` pins the qualified build. Both `tools/agent_setup.sh` and
warm-build containers run `tools/xtask/mbx/bootstrap-mbx.sh`, verifying the bootstrap
release SHA-256, checking out upstream `7fa83b28d239bd39d1079127ffd2f8b0f92df00a`,
and applying `tools/xtask/mbx/mbx-checksum.patch` (preserving the flag, dep-info
checksums, build-script watch checks, and bypassing shared caching on weak
filesystems like Linux NFS) followed by `tools/xtask/mbx/mbx-host-ceiling.patch`
(enforcing the host CPU ceiling in
[host build budget](build_slot.md#the-host-cpu-ceiling)), then
`tools/xtask/mbx/mbx-stable.patch` for stable Cargo content tracking.

The installer builds with opt-level 3, no LTO, 16 codegen units, unwind, and
stripped symbols, caching the binary under
`${XDG_CACHE_HOME:-$HOME/.cache}/omega-mbx/artifacts/` keyed on source, patch,
installer, profile, compiler, and flags. An isolated build workspace and lock
prevent concurrent mutation; failures clean up temporary files while stale locks
need inspection, and mid-install source changes abort. Warm-build keeps only
completed artifacts, bootstrapping with `build_script_execution = false` and
collection disabled (Windows uses Git Bash and bundled LLD).

Install mbx alone with `bash tools/agent_setup.sh --mbx-only` (or
`--install-dir DIRECTORY`). `mbx reserve --cpus <N> -- ./target/release/xtask doctor` checks the qualified patch
identity and warns on unqualified newer versions. Verify checksum caching on a
host with:

```sh
bash tools/xtask/mbx/check-mbx-checksum.sh /absolute/path/to/mbx NEW_OUTPUT_DIRECTORY
```

It primes an isolated store, deletes probe outputs to force a cache hit,
checks that an unchanged build stays fresh, then changes an included constant from 1 to 2 while restoring exact file size and nanosecond
mtime, and requires rustc to rebuild via checksum freshness and print 2. Never
disable content fingerprints or strip checksum flags for cache hits.

When disk usage hits budget, mbx collects idle worker targets before assigned
ones using the worktree `topic` file configured in `.mbx.toml` (written on
acquire, removed on release). Assigned targets can still be collected if idle
space is insufficient; explicit `target.keep`, `target.evict_first`, age limits,
running leases, and Cargo locks still apply (`mbx gc --dry-run --json` previews
collection). Remove shared pool paths from legacy global `target.keep` entries
to enable assignment ordering. The session hook also defaults `gc.min_free_size`
to 5 GiB so containers with ~30 GB quota on a 252 GB disk do not immediately
cross the 25 GiB default floor.

### Build cache placement

`mbx` enforces `gc.min_free_size` per disk (default 10% clamped to [5 GiB, 50 GiB];
check `mbx settings ls` and `mbx gc --help`). Leaving `cache_dir` at macOS's
default `~/Library/Caches/mbx` on a 460 GiB system disk gives a ~46 GiB floor
that evicts live worktrees when disk free space dips: on 2026-10-20 GC logged
`43.7 GiB free on the disk holding
/Users/jarod/Library/Caches/mbx, under the 45.0 GiB minimum`, and it `removed 2
target directories (1.9 GiB logical, 0 abandoned and 2 live)`—wiping
`target/debug/deps` and deleting a freshly built `corpus_runner`.

When `target/debug/omega` vanishes, a missing binary prints nothing and a
pipeline can appear to succeed. Always verify `test -x target/debug/omega`
before measurements, treat `exit 127` as a
missing binary, and copy binaries out or chain runs for long measurements.

Fix both eviction pressure and slow copies with
`mbx settings set cache_dir <volume holding the checkout>` (e.g.,
`/Volumes/Crucial/mbx-cache`): the floor moves to the large volume, cache and
target share a filesystem so `mbx doctor` reports
`<cache> -> <worktree>/target: cloning is supported`, and `gc.max_size` (5%
clamped to [5 GiB, 500 GiB]) scales up (`185.0 GiB budget` vs. ~23 GiB).

If mbx collects a target between commands, the worktree stays usable: run with
default target placement (`mbx build --release -p omega < /dev/null`) so mbx
1.29.2 recreates its managed view. Passing `CARGO_TARGET_DIR=$PWD/target` or
`--target-dir target` bypasses managed placement and leaves a dangling link,
causing `Not a directory (os error 20)`
([target placement in mbx 1.29.2](https://github.com/jdx/mr-boxington/blob/v1.29.2/crates/mbx/src/target.rs#L813-L838)).
After changing `cache_dir`, inspect `ls -ld target`, unlink verified dangling
links to the old cache with `rm target` (or `rmdir target` on empty dirs) from
the owning worktree, and rebuild; never remove live links, populated dirs, or
explicit targets
([managed link recognition in mbx 1.29.2](https://github.com/jdx/mr-boxington/blob/v1.29.2/crates/mbx/src/target.rs#L1298-L1318)).
Verify builds on the new root before deleting the old cache, and repeat any run
whose binary vanished. On macOS, `/usr/bin/rsync` (`openrsync`) rejects GNU
flags like `--info=...` and `rsync ... | tail -1` masks failure with exit 0; use
`ditto` or `rsync -aH` and never read a pipeline's exit code as the tool's.
