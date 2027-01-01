# AGENTS.md

Canonical instructions for every coding agent in this repository. Agent-specific files point here instead of copying these rules. Repository skills live in `.agents/skills/`; Pi and Codex read them directly, and Claude Code uses an ignored `.claude/skills` junction/symlink (`New-Item -ItemType Directory -Force .claude; New-Item -ItemType Junction -Path .claude/skills -Target (Resolve-Path .agents/skills)` on PowerShell, or `mkdir -p .claude && ln -s ../.agents/skills .claude/skills` on POSIX).

## Authorized scope and environment

This is a first-party, owner-authorized systems compiler, runtime, and language repository (`CathedralOS/Omega`). Local and cloud agent sessions (including Codex Cloud) are explicitly authorized to edit repository sources, run Cargo builds and tests, inspect locally compiled binaries and object files (`objdump`, `llvm-objdump`, `otool`, `nm`, `readelf`), profile local test executables, and run owner-configured LAN VM jobs (`./target/release/xtask vm`). All work stays within the repository worktree and its designated build/cache directories; do not access unrelated host files, modify system security controls, or touch external services/credentials outside the documented workflow.

**Invoke skills manually only.** Use a repository skill only when the user explicitly asks for it in chat (including in workers and links between skills).

**Never work in the main checkout.** Acquire an isolated pool slot under `.agents/worktree/worker-N` via `./target/release/xtask worktree acquire <lane>-<topic>` before editing, building, or committing so the main checkout stays clean.

**Start every new task at the latest `origin/main`.** After `./target/release/xtask worktree acquire` or `./target/release/xtask worktree begin`, run the following in the clean, detached worker before inspecting task code, editing or building. A restored build may point to an older commit. Keep the cache and update the source even if the warm-start message recommends staying behind.

```bash
git fetch origin main &&
git merge-base --is-ancestor HEAD origin/main &&
git merge --ff-only origin/main &&
test "$(git rev-parse HEAD)" = "$(git rev-parse origin/main)"
```

If the fetch fails, resolve it before starting. If the worker has changes or commits outside main, preserve them and acquire a clean slot for the new task. Resume existing work on its own head.

**Check `origin/main` before debugging out-of-scope failures.** Run `git fetch origin main` and `git log --oneline HEAD..origin/main` first; rebase if `main` already touched that area.

**Stop runaway runs.** Never wait while a build or test balloons in memory or hangs. Wrap every long build, test, or scan in a hard wall-clock timeout (`timeout 600..1500` or bounded cap) with unbuffered `stderr` progress so stalls surface immediately, and never pass `--verbose` on all-waves scans (`diagnose_bodies` stalls `16+ min`/wave). Kill any stalled job, diagnose the cause, and iterate on a small reproducer before re-running large suites.

**Never run recursive scans over build or worktree trees.** Never run `Get-ChildItem -Recurse`, `find`, or `rg --no-ignore` over `target/`, `.agents/worktree/`, or the repository root — those trees hold dozens of worktrees and gigabytes of build outputs and stall for minutes. Probe exact paths or single-level globs (`target/release/omega*`, `.agents/worktree/worker-*/target/release/omega*`), use `git ls-files` for tracked files, and set a short timeout / `NotificationTimeoutSeconds` (30–60 s) so stalled commands surface immediately.

## Repository map and authority

Omega is a proof-checked systems language whose programs are data-oriented state machines:
- [source-rust/](source-rust/README.md): Rust compiler, CLI, interpreter, and package manager.
- `source/application/` and `source/subsystems/compiler/`: Omega-written product compiler.
- `source/library/`: bundled `omega::` packages (`name.omg` or `name/mod.omg`).
- [`bootstrap/`](bootstrap/README.md): multi-language bootstrap routes (Alpha, Beta, Gamma, Delta, Epsilon) with host checks in `tests/bootstrap/` and route logs in [the development wiki](wiki/development/bootstrap/README.md).

**Public naming:** Follow [public names](wiki/README.md#public-names). The portable IR, artifact, interpreter, and CLI subsystem are **Psi**; **Terminal Psi** is an internal stage name only and never appears in help, reports, or guides. `omega run app.omg` is the program interpreter: it lowers to Psi and interprets the entry directly with streaming stdout/stderr and no extra exit banner (`--tests` runs registered Psi tests; `--target` selects the environment). Native/Psi comparison belongs to `omega build --compare-tests`, and native execution is verified by building and running the published executable on its target host ([CLI contract](wiki/spec/build/embedding.md#standalone-interpretation)).

**Goal and authority:** Ship a complete compiler across all six release gates (`repository`, `source semantics`, `build and packages`, `native matrix`, `diagnostics`, `representative programs`) and six hosted targets (`linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`, `windows_x86_64`, `windows_arm64`).
- [wiki/spec/](wiki/spec/) is the sole language specification. Zac and Jarod decide spec changes; when an owner makes a ruling, apply it to the governing docs/spec and update references in the same PR. Surface rare unresolved spec or design questions directly to the user in chat or open a GitHub issue with existing text, proposed text, and rationale.
- Psi wire encoding lives beside its codec in [encoding.md](source-rust/subsystems/compiler/psi/artifact/wire/encoding.md); update it with codec changes (`cargo test --release -p terminal-wire --lib spec_tag_tables`).

## Bootstrap mandate

For bootstrap work, [bootstrap/MINIMIZATION.md](bootstrap/MINIMIZATION.md) governs and authorizes competing peer variants, topology/IR changes, lifting arbitrary private capacity limits, and accelerators (ordinary Omega safety and proof semantics remain required in Omega-in-Omega and the Rust comparator). **Name bootstrap compilers by language rung (`Alpha`, `Beta`, `Gamma`, `Delta`, `Epsilon`, `Omega-in-Epsilon`, `Omega-in-Omega`, and `the Rust compiler`) — never use invented labels like `Stage 0`, `Stage 1`, `Stage 2`, `omega0`, `OMEGA-C`, or `OMEGA-D`.** **Omega-in-Epsilon (`bootstrap/omega`) is check-light and its feature surface is frozen:** adding new Omega language features, static proof/bounds/termination/borrow checkers, or `SUBSET.md` widenings to `bootstrap/omega/compiler/` is design-blocked and requires an explicit owner ruling (surface directly to the user or open a GitHub issue). Simplify `source/` to stay within the subset rather than widening Epsilon.

**Keep both source trees navigable.** Give each area a recognizable entrance that shows who calls it and where the next decision happens. Group mixed responsibilities by the work they do. Keep uniform catalogs such as independent commands together. When either implementation has the clearer route, use it in both trees where the responsibilities match. Preserve real package and target boundaries. Update the caller, build plans, bootstrap inputs, tests and navigation links together. See the [paired source map](source/README.md).

For the Omega-written product compiler in `source/subsystems/compiler/`, follow the shared pipeline architecture: numbered phase buckets (`00_ingest`..`03_check`, `00_admit`..`03_emit`) with `NN_x-to-y` / `NN_x-to-x` stage packages, disjoint additive zero-copy side-tables over frozen `Ast` and `TerminalPsi`, `source-rust/` as the differential behavioral oracle, and measured wins transferred across `source/` and `source-rust/` (including structural slab/arena/Fact-DAG rewrites that preserve stage boundaries, soundness verdicts, and sample gates). **Both compilers use additive zero-copy side-tables over frozen syntax trees — never reintroduce cloned ASTs.** In `source-rust/`, the legacy crate directories `representations/{symbol-resolved-trees,typed-trees,prepared-source}` already hold pure additive side-tables keyed by dense `u32` syntax handles; in `source/`, augment `resolved_syntax_side_table`, `typed_syntax_side_table`, and `prepared_syntax_side_table` over frozen `Ast` (`source/`'s `representations/{symbol-resolved-trees,typed-trees}` are locked by `./target/release/xtask check-boundary`).

**Prevent cargo-cult Rust porting and dead compiler caches:**
- **Behavioral parity, never file-for-file Rust mirroring:** `source/` and `source-rust/` must agree on specification behavior, Psi artifacts, diagnostics, and native outputs — not internal Rust types, helpers, caches, or module layouts. Before porting any Rust file or helper into `source/`, verify that `omega build` or `omega run` actually needs it, that `wiki/spec/` or a live stage contract requires it, and that an idiomatic Omega design is not simpler. Never copy Rust workarounds (`OnceLock`/`Weak` caches, `RecordWriter`/`RecordReader` codecs, dead stores, or unused options) into `source/`.
- **Update `source/` in the same PR:** Whenever a PR changes specification behavior, diagnostics, lowering or proof semantics, build planning, or target emission in `source-rust/` for a stage that already exists in `source/`, land the idiomatic Omega parity update and focused `source/` package tests in the same PR rather than letting `source/` drift. Only omit `source/` when that stage does not yet exist in `source/`, and state that explicitly in the PR body.
- **The compiler is in-memory:** Never add on-disk build caches, object-file or machine-code snapshot caches (`OMGNTV*`), persistent IR/proof/interface caches (`OMGS6*`), or LRU disk eviction layers to the compiler. Only package-manager source acquisition writes to `OMEGA_CACHE_DIR`, and `--build-dir` receives only final published outputs.
- **Wire it or don't land it:** Do not land speculative incremental stores, caching layers, or parallel driver paths whose only callers are their own unit tests. Any new compiler subsystem must run on the real `omega build` or `omega run` path in the same PR unless explicitly authorized by the owner.
- **Delete both twins together:** When retiring a cache, fallback, or subsystem from `source-rust/`, check `source/` for any ported copy (and vice versa) and delete both in the same PR or immediate follow-up so dead mirrors do not rot in the other tree.

## Explain the change

Lead PR descriptions, commit bodies, reports, and docs with the problem, what changed, and why it matters in plain, active prose, then give context, concrete examples, limits, and exact validation commands. Check claims against the actual diff and observed output, and tie historical numbers to their recorded sources.

**Never claim a campaign is "around the corner" or "almost done" from fail-fast single-error output:** A fail-fast run only shows the first failure in the first failing wave and says nothing about how many failures remain downstream. Only state progress or remaining distance from a complete end-to-end scan / full-range histogram with exact measured counts (`passed / total`, `%` scanned, and every remaining bucket).

End every PR description and commit body with the portable audit line from `./target/release/xtask provenance`:
```text
Agent: <name> | Model: <model> | Effort: <effort> | Tokens: <in> in (<cached> cached), <out> out | Steps: <N> | Time: <duration> | Steers: <N>
```
where `<name>` is `Claude Code`, `Codex`, `ChatGPT`, `Cursor`, `Devin`, `Antigravity`, `Dot`, or `Human`. Add it automatically (replacing any harness trailer like `Co-Authored-By`).

Compiler-lane PRs (`psi`, `omega`, `backend`, `compiler`, `build`, `packages`, `library`) also include:
- `Gate: <release-gate> | <what the change makes work>` (`repository`, `source semantics`, `build and packages`, `native matrix`, `diagnostics`, or `representative programs`)
- `Spec: <wiki/spec/...md[#anchor]>[, ...]` (or `Spec: none | <reason>`, noting any intentional departure)
- `Proof: <tests on the change and surrounding area> | <clean, or failure diagnosis>`

Validate PR metadata locally with `./target/release/xtask check-rules --title "<lane>: <subject>" --body-file <path>`.

## Law of completion

When you take a failing program or open PR, own every fix it needs across stages and bundled libraries until it compiles, runs, and lands on `main` (or closes). Small checkpoint PRs do not finish the parent assignment; keep working on the original acceptance until it passes, or record exact revision, acceptance, remaining failure, and next action in the task/PR if handing off.

[The lowered-form checker](source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/verdict.rs) is the compiler's only verdict. Valid programs must reach publication with proved obligations, and invalid programs must be refused at the responsible obligation. Never weaken the checker to make a program compile.

### Decision-making framing for compiler completion

1. **Fix shared causes, not single programs:** Implement the spec mechanism that solves every program hitting the same failure.
2. **Fail closed when unsure:** Refuse anything the compiler cannot prove. Never return `true` on `None`, drop an unhandled form, or weaken proof/ownership obligations. Never write silent `_ => {}`, `_ => continue`, `None => true`, or non-boolean `_ -> true` / `_ -> OK` wildcards over compiler, verifier, resolver, or admission enums and tag constantsâ€”match every valid variant exhaustively or fail closed on unknown tags. Require explicit Build admission for [native borrow operations](wiki/spec/resources/native_borrows.md), and treat any `Unsafe` in a library as malicious.
3. **Track fields independently:** Record facts, borrows ("loans"), and restoration obligations at the exact field path (`root.field` or variant payload) so writing `a.x` invalidates `a.x` and `a`, not `a.y`.
4. **Test the behavior promised:** Check Terminal Psi and native execution independently against expected output, then compare termination, stdout, stderr, and declared outputs (`omega build --compare-tests build.omg` for registered tests; `./target/release/xtask sample-gate --filter <sample-path>` for samples; [comparison contract](wiki/spec/build/testing.md#comparing-native-and-psi-tests)).
5. **Close tracking items cleanly:** Close or update the corresponding GitHub issue when verified work lands.
6. **Generalize instead of special-casing (whole-table audit on first hit):** If a fix needs a duplicate structure or location-specific branch, widen the underlying mechanism in the same PR. Whenever a Stage 05/06/07 opcode, origin, terminator, or pattern `match` misses a case, audit every sibling variant in that same switch in the same PR instead of patching one variant per wave.
7. **Fix broken stage contracts at the owner:** When the same check or refusal repeats across a stage, move the missing fact to its producing owner, delete copies, and update both stage READMEs.

## The sample loop

Because facts belong to values in the lowered-form checker, language features work uniformly across locals, fields, arguments, and return values with a positive/negative twin differing only in the tested construct. Test the changed code and a small surrounding area, then land; if something fails there, investigate that failure rather than widening the run.

Keep test inputs under the crate's `tests/fixtures/<feature>/<tier>/<case>/` (shared inputs under `tests/fixtures/`). Never weaken a test program to make it pass. Tests follow the spec, not current internals: when a structural refactor breaks tests that pin internal tables or helpers, rewrite, merge, or delete those tests in the same PR while re-proving the spec-required behavior through the public surface, and note those test edits in `Proof:`.

**Priority order:** (1) explicit user scope, (2) unclaimed active `main` regressions, (3) open GitHub issues and failing `samples/`, (4) structural defects or failures from `./target/release/xtask sample-gate --source-only` / host sweeps.

### Requirements and evidence

- **Establishment and composition:** Guards, entry contracts, calls, and joins establish and preserve facts without caller hacks.
- **Identity, lifetime, and soundness:** Snapshots and loans track exact storage versions while respecting erased math vs. executable values.
- **Typed-to-Terminal Psi:** Lower and check in target-neutral Terminal Psi (`PSITERM\0`) with explicit affine cleanup, restoration windows, crash routes, and ranking edges.
- **Native realization:** Lower through ABI plans, instruction selection, and ELF/Mach-O/PE/Wasm emission with native/Psi agreement.

## Commands

Use standard `cargo` (`cargo build`, `cargo test`, `cargo clippy`) for all Rust builds, Clippy checks, and tests. For platform setup, test selection, and optional caching helpers, see [wiki/development/testing.md](wiki/development/testing.md).
- Never run `lldb` or `gdb` in headless shells on macOS (`debugserver` hangs silently waiting for TTY/authorization); inspect crashes with `otool -tV` / `objdump -d` and exit-code probes instead.
- Always redirect `< /dev/null` and set a bounded timeout on test and benchmark commands so no background job can hang silently.
- **Never use debug builds when iterating:** Default to `--release` for all iteration — `xtask` (`omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg` / `.\target\release\xtask.exe <subcommand>`), `omega` (`cargo build --release -p omega`), and tests (`cargo test --release ...`).
- Build the pure-Omega `xtask` CLI with `omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg`, then invoke `./target/release/xtask <subcommand>` (`.\target\release\xtask.exe <subcommand>` on Windows).
- **Batch edits before compiling or testing:** Apply all planned related edits across files before running a build or test pass rather than rebuilding after every small edit.
- **Batch verification runs & focused fast verification per PR:** Group independent tests and pre-push checks instead of running single-edit build loops. Verify Stage 05/06/07 PRs with focused `--compare-tests` or standalone harnesses (`5–30s`), batch 4–6 disjoint PRs onto `main`, and run one shared Stage 2 rebuild per batch rather than rebuilding all ~2,400 compiler files per PR.
- **Reuse one built `omega` binary for `.omg`-only work:** When changing only `source/**/*.omg` (no `source-rust/` edits), reuse a single already-built release `omega` binary with `OMEGA_LIBRARY_ROOT=<worktree>/source/library` set for the target worktree rather than running redundant per-worktree `cargo build --release -p omega` Rust builds.
- **Fan-out focused snipers, fan-in to one integrator check/PR:** When multiple parallel workers edit disjoint `source/` stages for a shared milestone, each worker runs only fast focused package tests on its touched packages, formats its `.omg` files, pushes its branch/Draft PR, and stops — never run a per-worker full `source/application/build.omg --check` or per-worker Stage 2 rebuild. One integrator worker combines the disjoint branches into one PR, runs one full `source/application/build.omg --check` (offloaded to a LAN VM when available), passes `admission`, squash-merges once, and runs one Stage 2 build.

```bash
# Default to --release for all iteration (xtask, omega, and tests); never use debug builds:
omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg < /dev/null
cargo build --release -p omega < /dev/null  # for .omg-only work, reuse an existing release binary with OMEGA_LIBRARY_ROOT=<worktree>/source/library

# Focused tests (always --release) and sample native/Psi comparison:
cargo test --release -p <crate> --test <test> < /dev/null
./target/release/xtask sample-gate --filter <sample_path> < /dev/null

# Pre-push rules, formatting, lint, boundary, canary, perf gate, and review packet:
omega source format <edited_source_omg>...
./target/release/xtask check-rules --base origin/main --title "<lane>: <subject>" --body-file <path>
./target/release/xtask fmt --check --base origin/main
cargo clippy -p <crate> --all-targets -- -D warnings
./target/release/xtask check-boundary
./target/release/xtask sample-gate --canary < /dev/null
./target/release/xtask bench gate --baseline wiki/benchmarks/data/<host>.json --only <workload>
./target/release/xtask audit-diff --no-diff
```

Format any `source/**/*.omg` files you edit or add with `omega source format <path>...` before committing (`./target/release/xtask fmt --check --base origin/main` checks both changed Rust hunks and touched `source/**/*.omg` files; do not bulk-reformat untouched `.omg` files).

> **Optional `mbx` alternative:** Agents or hosts that already have [`mbx`](wiki/development/testing.md#optional-mbx-alternative) installed (version pinned in `tools/mbx-version`, workspace config in `.mbx.toml`) may substitute `mbx build/test/clippy` for cross-worktree build caching and `mbx reserve --cpus <N> -- ...` for host CPU ceilings (`bash tools/agent_setup.sh --mbx-only`).

<a id="heavy-checks-run-on-the-lan-vms"></a>
**Heavy checks run on the LAN VMs, never on a GitHub runner.** Run full-workspace tests, Clippy, complexity comparisons, status-page sweeps, benchmarks, and compiler/Wasm qualification via `./target/release/xtask vm` (`start`, `fetch`, `complexity`, `status-refresh`, `bench-refresh`, `qualify`) under `~/omega-agent/bin/vm-heavy` ([build_slot.md](wiki/development/build_slot.md#on-the-test-vms)); keep one heavy job per VM. Only light [admission](.github/workflows/admission.yml), [Pages publication](.github/workflows/pages.yml), and branch cleanup run on GitHub Actions — no GitHub self-hosted runners. Run affected crates' all-target Clippy early before long runtime/perf runs, and check all consumers when changing shared Rust APIs. On shared workstations, keep host CPU usage bounded (`CARGO_BUILD_JOBS` / `-j`, or `mbx reserve --cpus <N> -- ...` when `mbx` is configured; see [build_slot.md](wiki/development/build_slot.md)).
- **LAN VM disk hygiene:** Before starting heavy builds on any LAN VM (`omega-linux`, `omega-mac`, `omega-mac-intel`, etc.), check free disk space (`df -h ~`). After runs finish, clean up temporary build artifacts (`target/`, `~/.cache/mbx`, `~/Library/Caches/mbx`, `~/Library/Caches/CathedralOS`, `~/Library/Caches/omega-*`, finished `~/omega-agent/jobs/*`, and stale worktree `target/` directories — running `chmod -R u+w` first on read-only snapshot directories) so VMs never run out of disk space.

## The Psi/Omega firewall

- [Chi](wiki/spec/chi/chi.md) separates source preparation from shared lowering within the current `source-to-psi` pipeline. Builders and wire decoders supply untrusted input. Preserve a single obligation producer and lowered-form checker. [Chi implementation](wiki/development/chi.md) requires explicit owner permission and can proceed before self-hosting. The frozen Omega-in-Epsilon subset still applies.

- [source-to-psi](source-rust/subsystems/compiler/source-to-psi/) owns target-neutral source semantics through checked Psi publication; [psi](source-rust/subsystems/compiler/psi/) owns portable IR and encoding; [interpreter](source-rust/subsystems/interpreter/) executes admitted Psi.
- [psi-to-code](source-rust/subsystems/compiler/psi-to-code/) consumes published Psi and owns target lowering, ABIs, objects, and images; [build](source-rust/subsystems/compiler/build/) runs build planning; [package-manager](source-rust/subsystems/package-manager/) manages packages; [CLI](source-rust/application/) dispatches commands.
- Follow driver stage ordering in [source driver](source-rust/subsystems/compiler/source-to-psi/driver/driver.rs) and [native driver](source-rust/subsystems/compiler/psi-to-code/driver/driver.rs). ([Source map](source-rust/subsystems/compiler/source-to-psi/README.md) · [Native map](source-rust/subsystems/compiler/psi-to-code/README.md))

## Conventions and workflow

- **Local matches and terminal dispatch** ([#29279](https://github.com/CathedralOS/Omega/issues/29279), [spec](wiki/spec/language/patterns.md#local-work-and-terminal-dispatch)). Write new Omega code with local matches that rejoin and final transitions with one exit per arm. Bind shared calls before dispatch. Keep work that only runs on one path in an explicitly parameterized successor. Run the [dispatch checks](wiki/development/testing.md#checking-local-matches-and-terminal-transitions) on changes to programs, tools and compiler sources. Keep unrelated cleanup out of feature patches.

- **Clear, semantic symbol naming:** Use full, domain-meaningful names in Rust and Omega code (`entry_index`, `array`, `destination`, `byte_count`, `remaining`), never single-letter/academic variables (`i`, `j`, `n`, `x`, `s`, `e`) or cryptic shorthand (`arr`, `dst`, `rem`, `val`, `cur`, `lim`, `np`, `op`). Write clear systems code, not math notation.
- **Entry files and single CLI:** Name a directory's driving file after the directory (`driver/driver.rs`, `driver/driver.omg`). Ship one `omega` binary with `omega <subsystem> <action>` routing.
- **No permanent compiler CLI flags for optimization, telemetry, or custom build settings (`tools/xtask/rules/cli_flags.omg`):** Optimization selections, debug/dump toggles, and compiler-development telemetry (e.g. `--no-opt`, `--disable-optimization`, `--dump-*`, `--stats`, `--timings-tsv`, or build-time `--timings`) belong in authored `build.omg` profiles (`BuildPlan.optimizations`, custom builder profiles) or dev-only tooling—never as permanent `omega` CLI flags. `xtask check-rules` enforces the spec-mandated CLI flag allowlist across both `source-rust/application/src/arguments/` and `source/application/arguments/`.
- **Linear representation pipeline (strict):** Every compiler stage consumes only its declared predecessor representation and emits only its declared successor (`X-to-Y`) or transforms in place (`Y-to-Y`). When a downstream stage is missing a fact it needs, walk up the pipeline to the owning stage, emit the canonical fact there, and thread it linearly through every intermediate representation. Never cross stage boundaries: do not reach back into `SyntaxTrees`, `SourceMap`, raw `TerminalModule`, or earlier-stage plans; do not thread shadow sidecars or lookup callbacks around intermediate stages; do not re-derive, rejoin, or string-parse upstream facts by shape-matching; and do not add hardcoded symbol, path, or DLL whitelists downstream.
- **No dual paths — one architecture per stage (strict, both `source-rust/` and `source/`):** Every stage, representation, prover, lowering pass, verifier, codec, interpreter, and pipeline has **one** canonical implementation and **one** execution path. Never leave legacy, compatibility, shadow, fallback, or side-by-side parallel engines alive next to a replacement (for example, an ad-hoc pattern-matcher beside a symbolic prover, a second resolver/lowerer/interpreter/orchestrator, or dual certificate/pass routes that run the same analysis twice). When cutting over to the canonical architecture, wire the single replacement end-to-end and **delete** every superseded path, side-table, and dead module; never add new features or fixes to a superseded engine.
- **Compositional lowering and cleanup:** Generalize across all value placements and delete superseded paths in the same commit ([compiler pipeline](source-rust/subsystems/compiler/README.md)). Before retiring a variant, check every remaining caller and contract its helper served.
- **Before classifying code as dead:** Check current reachability, who owns the code, whether development is active, and how it is meant to be integrated. Review recent changes on `origin/main`, open PRs, and active claims. A package with no current callers may be awaiting integration. If its status is unclear, leave it in place and check with the owner.
- **Data-oriented storage** — Prefer flat tables indexed by dense IDs. Compute derived data once in its owning stage and size scratch storage to the active domain.
- **No fixed-capacity constants in `source/` — use `DynamicBuffer`:** Fixed-size capacity constants (`MAX_*`, `CANONICAL_MAX_*`, `TIER_*`, `[T; MAX_*]` tables, or fixed tier ladders) are banned across `source/` compiler, codec, ledger, and IR storage. Back every variable-size table with grow-only `DynamicBuffer<T>`, and pass unbounded `@mutable [T]` slices into pure `reaches none` wire/kernel helpers so valid inputs never hit arbitrary ceilings (only tiny `<= 4 KiB` stack fast-path scratch that spills transparently to an unbounded `DynamicBuffer<T>` is allowed).
- **Banned data structures (`/lightspeed-pipeline`):** Outside `foundation/arena`, do not introduce:
  - `Vec::insert` or bare `Vec<T>` fields in AST/IR/fact/value records or hot loops — use recycled ZII `Arena<T>` handles, flat `(start, len)` ranges, or CSR slices.
  - Per-element `Box<T>` / `Option<Box<T>>` heap-boxing or recursive `Box<T>` trees (including boxing cold fields to shrink a struct — use parallel flat cold columns or sparse CSR).
  - Owned `String` / `PathBuf` fields in IR/graph records — use interned `StrId`/`PathId`/`PropId` handles.
  - `HashMap` / `BTreeMap` / `HashSet` for dense IDs, adjacency lists, or visited sets — use dense flat tables, O(1) epoch-stamped generation arrays, flat sorted slices, or CSR graphs.
  - Per-item `RwLock` / `Mutex` lookup ledgers, per-node `Arc` / `Rc` refcounting, or contested `Atomic*::fetch_*` counters — use thread-local arenas merged once after the parallel phase.
  - Fat tagged `enum`s bloating hot arrays, hot `dyn Trait` virtual dispatch, or fresh per-file/per-unit multi-MB `mmap`/`VirtualAlloc` + `munmap`/`VirtualFree` cycles (reserve and recycle caller/worker-owned grow-only arenas/buffers).
- **Mechanical ratchets** — Only the soundness checks (`fail_open_patterns`, `fail_open_silent_drops`, `wildcard_defaults`), `performance_fallbacks`, `portable_services`, `contract_status_phrases`, and `dangling_task_ids` remain enforced under `tools/ratchets/`. Never silently fall back from a SIMD or constant-time path to scalar or linear work.
- **Name the work a compiler pass does.** Use specific terms such as descriptor dataflow, contract checking, provider validation, or a determinism check. Reserve “replay” for repeating recorded steps. When repeating an analysis, document which inputs changed or which independent check requires it. Reuse results while those inputs and assumptions hold.
- **Verify at trust boundaries:** Default compilation trusts predecessor stage contracts; verifiers run in test harnesses, at foreign package boundaries, and on explicit [validator requests](wiki/spec/build/command_line.md#independent-stage-validators).

## Scope and escalation

- Track remaining work and cross-crate structural defects in GitHub issues (or fix obvious defects directly when in scope).
- When a ruling changes how the compiler works or is verified, update or delete stale instructions in `AGENTS.md`, `.agents/skills/`, and READMEs in the same PR.
- Before escalating a rare unresolved design or spec question, run `git fetch origin` and check `wiki/spec/`, recent `origin/main` PRs, and open GitHub issues so you do not re-ask settled questions; then surface the question directly to the user in chat or open a GitHub issue with existing text, proposed text, and rationale.

## Sessions and subagents

- **End-to-end autonomy:** You are trusted with your task end to end: review your diff for soundness, tests, and cost, then squash-merge once required `admission` passes (`gh pr checks <N> --required --watch`). Never block on optional checks or ask permission you already have.
- **Status requests:** Check the live job and report its last completed unit. For a one-time status request, return promptly.
- **Monitoring requests:** Attach an event-driven monitor to every requested job. Verify the job identity, the monitor and the route that delivers success, failure or interruption to this chat. A log, lock or receipt file alone cannot wake an agent. Keep the monitor attached until the job ends or the user cancels.
- **Reactive wakeup only:** Continue independent work while jobs run. Never poll in loops, sleep, schedule periodic check-ins or repeatedly extend timed waits, including through subagents. End the turn while monitoring only when the completion signal can wake the session. If background wakeup is unavailable, say so and keep a live event wait in the current chat.
- **Recovery:** On a signal, verify the exit status, expected outputs and last durable checkpoint. Report failures and lost monitors promptly. An observation timeout alone does not prove the job stopped. Check the original process before restarting, preserve completed work and reattach the monitor to any replacement.
- **Busy hosts:** Check compatible authorized alternatives, including the local machine, before waiting for a VM. Respect host budgets and locks. Record host changes and report benchmark cohorts separately.

## Commit naming

Use `lane: statement` (lowercase, declarative, max 85 chars, no trailing period, no tool attribution trailers). `./target/release/xtask check-rules` parses allowed lanes from this table:

| Lane | Responsibility and current path anchors |
| --- | --- |
| `alpha`, `beta`, `gamma`, `delta`, `epsilon` | The matching language under `bootstrap/<language>/`, its compilers and interpreters, plus the associated reference tooling and tests outside that directory. |
| `bootstrap-omega` | The Epsilon-written first Omega compiler D in `bootstrap/omega/compiler/` and its tests. Never shorten to `omega`. |
| `bootstrap` | Cross-rung reconstruction, trust-chain edges, artifact provenance, `tests/bootstrap/`, and `tools/bootstrap/`. |
| `psi` | Target-neutral source semantics and Psi publication in `source-rust/subsystems/compiler/source-to-psi/`, portable Psi in its sibling `psi/`, and Omega-written `source/subsystems/compiler/source_to_psi/`. |
| `omega` | Native planning, representations and verification in `source-rust/subsystems/compiler/psi-to-code/`, or Omega-written `source/subsystems/compiler/alpha/`. |
| `backend` | Native targets and ABIs under `psi-to-code/targets/`, and encoding, layout, objects and images in native stages 03–04. |
| `compiler` | The public compiler entry in `source-rust/subsystems/compiler/compiler.rs` and contracts spanning the two pipelines. |
| `build` | Project planning, Build execution and settings in `source-rust/subsystems/compiler/build/`, and authored `build.omg` declarations. |
| `packages` | Package acquisition, graphs, review and update in `source-rust/subsystems/package-manager/`. |
| `cli` | Command parsing, flags, help and dispatch in `source-rust/application/src/`. |
| `tooling` | Shipped developer tooling and shared host support in `source-rust/foundation/`. |
| `library` | Bundled packages in `source/library/` (`core`, `allocation`, `system`, etc.). |
| `samples` | Standalone sample content in `samples/`. A regression fixture for a compiler fix uses that compiler stage's lane. |
| `tests` | Shared test infrastructure, kept fixtures, or multi-owner gates. Stage-specific tests use their stage's lane. |
| `tools` | Repository maintenance tooling, CI/bootstrap helpers, ratchets, and pure-Omega `xtask` (`tools/xtask/`). |
| `repo` | Repository workflow, `AGENTS.md`, `.agents/skills/`, CI, and workspace configuration. |
| `docs` | Explanatory documentation-only changes in `wiki/`, READMEs, or guides. |

## Hard rules

- **Isolated worktree pool (`.agents/worktree/worker-N`); no local branches; never edit primary checkout:** Acquire with `./target/release/xtask worktree acquire <lane>-<topic>`, start new outcomes on a warm slot with `./target/release/xtask worktree begin`, push via `git push origin HEAD:refs/heads/work/<lane>-<topic>`, and release with `./target/release/xtask worktree release`.
- **No direct pushes to `main`:** Land only via squash-merged PRs (`gh pr merge <N> --squash --delete-branch`). Open a draft PR on claim and push WIP checkpoints early ([landing guide](wiki/development/landing.md#multi-host-draft-pr-slots)).
- **Rebase and verify before merging.** Admission CI compiles neither Rust nor Omega. Every PR touching `source-rust/` or `source/` must rebase onto `origin/main` and run the affected focused builds and tests on the rebased head before merging.
- **Full application check.** A standalone PR changing a public type, struct or enum field, machine signature, constant, or `requires`/`ensures` contract in `source/**/*.omg` must run `omega --check source/application/build.omg` and pass (`EXIT=0`). Record the command and result in `Proof:`. For a multi-worker batch across disjoint `source/` stages, workers run focused package tests and push draft PRs. The integrator runs the full check on the combined batch, offloading to a LAN VM when available, and merges it.
- **When the base already fails.** A PR may land with a failing application check only if all of the following hold.
  1. Run that same check on the proposed head and a clean copy of its merge base with `origin/main`. Use the same compiler binary, target, and options, with each tree's own library. Record both revisions, compiler revision, command and exit statuses in the PR.
  2. Compare complete diagnostics, using `--verbose` when the compiler groups errors. Ignore only checkout prefixes and diagnostic order. Each head error must match a distinct base error at the same source location. A new or changed error, timeout, crash, missing input or failed tool blocks the merge. The exception does not cover changes to code or compiler mechanisms responsible for any remaining error.
  3. If fewer errors remain, identify every resolved obligation in the PR. Show that the same callers still reach the check, explain the repair, and provide a passing focused case and a negative control that still fails at the intended obligation. Removing coverage, weakening a contract or check, or hiding diagnostics cannot qualify.
  4. Link the open issue tracking the base failure. In `Proof:`, state that the application check failed, why the failure is independent, and which passing focused checks exercise every changed package, including code the failure might have prevented the application check from reaching. All other required checks still apply.
- **Reuse a passing full check across unrelated changes.** Let a running check finish when `main` advances. Compare the checked revision with the rebased head, including any conflict resolutions. Rerun the full check if the diff could affect the API under test, its implementation, dependencies, consumers, or the assumptions behind the check. If unsure, rerun it. Unrelated changes anywhere in the tree, including under `source/`, do not invalidate a pass. When reusing a pass, identify the checked revision in `Proof:` and explain why the intervening changes are unrelated. A failed or interrupted check cannot be reused.
- **Shared hosts.** Run only one `application/build.omg` check at a time. Start it with at least `30 GiB` of available RAM within the host and any container limit. This allows about 3 GiB of headroom over the [26.9 GiB peak RSS measured with four workers on Linux](https://github.com/CathedralOS/Omega/pull/29309). Monitor memory pressure during the check.
- **Backend smoke tests.** For pure `source-rust/` target-backend edits (such as `target-x86_64`), keep verification fast with a smoke emit like `omega build --target <touched-target> source/subsystems/interpreter/build.omg` (including `windows_x86_64` when touching x86-64 ABI/encoding) and skip the full `source/application/build.omg` rebuild.
- **Claims (`./target/release/xtask claims`):** Register informational claims before editing shared paths; update progress with `claims note`.
- **Frozen/retired paths:** Keep `samples/cli/facts/` frozen in count, keep `tests/omega/` empty, and keep sample coverage out of the shipped CLI (`check-rules` enforces these mechanically).
- **No un-specced `omega` CLI flags:** Never add CLI flags to `omega` that are not explicitly specified in `wiki/spec/build/command_line.md` (or `wiki/spec/build/optimizations.md` / `source-rust/subsystems/source/analysis/README.md`). Build configuration belongs in `build.omg` + `--build-args`, never ad-hoc CLI flags (`check-rules` enforces the exact allowlist mechanically across both Rust and Omega argument parsers).
- **Write all scripts in Omega:** Write every new repository script and standalone automation tool in Omega (`.omg`, run via `omega run` or built natively). Do not add new Python, shell (`.sh`), PowerShell (`.ps1`), or standalone Rust scripts; retire or port existing non-Omega scripts to Omega when touching them. If an Omega compiler or standard-library gap blocks writing a script in Omega, fix the compiler or library rather than falling back to another scripting language (only bootstrap/setup entrypoints required before an `omega` binary exists are exempt).
- **No backwards compatibility, no retrofitting, no dual paths (strictly banned):** When replacing an architecture, representation, wire format, or compiler pass, delete the old representation and old pass outright and update all callers and tests in the same PR. Never keep backwards-compatibility shims, deprecated aliases, dual `Old | New` enum variants, legacy fallback branches, or wrappers that bolt new containers around an old heap-tree or whole-module pass. Never leave superseded code alive to keep internal-layout tests green—rewrite or delete internal-layout tests to verify spec behavior on the new representation directly. Reject any PR that retrofits or preserves a backwards-compatibility dual path.
- **Never violate the compiler pipeline:** A compiler stage may only read its declared input representation. If Stage `k` lacks a fact, walk up the chain to the owning stage, add the canonical fact to its emitted representation, and propagate it linearly through each stage between them. Carving a cross-boundary shortcut (reaching back to an earlier stage, threading a shadow sidecar through a driver, re-parsing formatted identities/strings, pattern-matching lowered instructions to recover upstream intent, or adding a hardcoded name/path whitelist) is strictly forbidden. When fixing a bug caused by an existing shortcut, delete the shortcut and fix the owning stage rather than extending the bypass.

## Design references

- [Omega Language Guide](wiki/language_guide/language_guide.md)
- [Compiler pipeline architecture](wiki/development/compiler_pipeline_architecture.md)
- [Compiler ownership and pipeline](source-rust/README.md#follow-a-compilation)
- [Documentation index](wiki/README.md)
- [Terminal Psi product contract](wiki/spec/terminal-psi/product.md)
