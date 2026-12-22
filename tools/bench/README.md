# Omega Compiler & Runtime Benchmark Runner (`tools/bench/`)

`tools/bench/` is Omega's standardized benchmark runner written in pure Omega
and executed on Psi via `omega run`. Published latest per-host scorecards live
in [wiki/benchmarks/](../../wiki/benchmarks/README.md) (overwritten in place on
refresh). It covers two distinct measurement suites:

1. **Compiler throughput (`suite/v1`)**: answers in one screen *Did the build
   get slower, which stage accounts for it, and did that stage receive more work
   or process the same work more slowly?*
2. **Generated-code runtime speed (`runtime/v1`)**: verifies native/Psi
   agreement on small runtime-supplied inputs, then times compiled native
   executables over runtime-supplied iteration counts (reporting in-process
   `TimeHost` kernel time, OS process wall/CPU/RSS, native binary size,
   throughput, verified checksums, and head-to-head **Omega-in-Omega Lexer vs.
   Rust `Psi 00` Lexer** parity on identical frozen source bytes).

## Evaluation rules

- **Generated-code optimizations (`runtime/v1` vs `suite/v1 --mode build`):**
  Compile wall time is the *cost*; emitted runtime throughput (`omega_lexer`
  MiB/s and tokens/s, plus `numerical`, `aggregate_memory`, `call_heavy`, and
  `simd` kernel throughput) is the *payoff*. Keep compile cost and emitted
  runtime payoff separate so a backend optimization is evaluated on its runtime
  speedup against its compile-time cost.
- **Compiler-throughput optimizations (`suite/v1`):** Always report
  per-workload and per-stage numbers (`compiler_snapshot`, `filesystem`,
  `numerical`, `proof_heavy`, `generics_heavy`, `codegen_heavy`, `scale_*_16x`,
  and `floor` fixed overhead separately). Never let an unweighted geometric mean
  over small workloads veto real wins on large workloads or target stages.

## Quick start: Single-command driver (`./target/release/xtask bench`)

Instead of passing 15+ `--run-directories-*` and `--run-program` grants manually,
use `target/release/xtask bench` (built from `tools/xtask/build.omg` with
`omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg`;
wrap with `mbx reserve --cpus <N> -- ./target/release/xtask ...` when enforcing a
host CPU ceiling), which orchestrates `tools/bench/build.omg` with all mounts,
auto-discovers `target/release/omega` and `lexing_lexer_timing`, computes SHA-256
digests, and validates the dashboard JSON:

```bash
# Build release compiler, optional Rust Psi 00 lexer comparator, and pure-Omega xtask
mbx build --release -p omega
omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run

# Run suite/v1 (--mode build), runtime/v1, the 5 real-app pillars, or all
./target/release/xtask bench suite --mode build --runs 3
./target/release/xtask bench runtime --runs 5
./target/release/xtask bench pillars --runs 3
./target/release/xtask bench pillars --only squalr --runs 3
./target/release/xtask bench all --data-file wiki/benchmarks/data/<host>.json --build-wall-s <sec> --replace-apps

# Roll pinned real-app revisions in tools/bench/apps.json to upstream HEAD
./target/release/xtask bench roll all
./target/release/xtask bench roll squalr

# Validate all wiki/benchmarks/data/*.json files and dashboard JS syntax
./target/release/xtask bench validate
```

The direct `omega run` invocations below remain supported for manual runs and
custom mounts.

## Quick start: Compiler throughput (`suite/v1`)

Build a release `omega` binary, create an output directory, and run the suite:

### Linux / macOS

```bash
mkdir -p build/bench-out
target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read out/generated \
  --run-program-timeout 120000 \
  tools/bench/build.omg -- run --runs 3 --out /out/results.tsv
```

### Windows PowerShell

```powershell
New-Item -ItemType Directory -Force build/bench-out | Out-Null
.\target\release\omega.exe run --psi-work-budget 100000000 `
  --run-directories-readonly "$(Resolve-Path tools/bench/workloads)::/workloads" `
  --run-directories-readwrite "$(Resolve-Path build/bench-out)::/out" `
  --run-allow ProgramLaunch `
  --run-program /tools/omega (Resolve-Path target/release/omega.exe) `
  --run-program-read workloads `
  --run-program-read out/generated `
  --run-program-timeout 120000 `
  tools/bench/build.omg -- run --runs 3 --out /out/results.tsv
```

The default mode measures checking. Add `--mode build` after the `run` subcommand to include native stages. The work budget applies to the interpreted runner, which can exhaust its default budget while formatting all 13 build-mode reports.

## Quick start: Generated-code runtime speed (`runtime/v1`)

1. Build the 6 frozen runtime kernels natively with `omega build` and copy them
   into `build/bench-out/bins/` (so the runner can also report exact native
   binary sizes).
2. Optionally build Rust `Psi 00`'s `lexing_lexer_timing` benchmark binary
   (`cargo bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run`)
   and pass it as `--run-program /tools/rust_lexer <path>` to include direct
   **Omega-native vs. Rust `Psi 00` Lexer** parity.

### Windows PowerShell

```powershell
$omega = (Resolve-Path target/release/omega.exe).Path
New-Item -ItemType Directory -Force build/bench-out/bins | Out-Null
foreach ($k in @('omega_lexer', 'numerical', 'aggregate_memory', 'call_heavy', 'simd', 'prism_dsp')) {
  & $omega build --build-dir "build/bench-out/build_$k" "tools/bench/runtime/$k/build.omg"
  Copy-Item -Force "build/bench-out/build_$k/omega-program.exe" "build/bench-out/bins/bench_runtime_$k.exe"
}

& $omega run --psi-work-budget 100000000 `
  --run-directories-readonly "$(Resolve-Path tools/bench/workloads)::/workloads" `
  --run-directories-readonly "$(Resolve-Path tools/bench/runtime)::/tools/bench/runtime" `
  --run-directories-readonly "$(Resolve-Path source/subsystems/source)::/source/subsystems/source" `
  --run-directories-readwrite "$(Resolve-Path build/bench-out)::/out" `
  --run-allow ProgramLaunch `
  --run-program /tools/omega $omega `
  --run-program-read workloads `
  --run-program-read tools/bench/runtime `
  --run-program-read source/subsystems/source `
  --run-program-timeout 180000 `
  --run-program /tools/rust_lexer (Resolve-Path build/bench-out/bins/rust_lexer.exe) `
  --run-program-read workloads `
  --run-program-timeout 120000 `
  --run-program /kernels/omega_lexer (Resolve-Path build/bench-out/bins/bench_runtime_omega_lexer.exe) `
  --run-program-read workloads `
  --run-program-timeout 120000 `
  --run-program /kernels/numerical (Resolve-Path build/bench-out/bins/bench_runtime_numerical.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/aggregate_memory (Resolve-Path build/bench-out/bins/bench_runtime_aggregate_memory.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/call_heavy (Resolve-Path build/bench-out/bins/bench_runtime_call_heavy.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/simd (Resolve-Path build/bench-out/bins/bench_runtime_simd.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/prism_dsp (Resolve-Path build/bench-out/bins/bench_runtime_prism_dsp.exe) `
  --run-program-timeout 120000 `
  tools/bench/build.omg -- runtime --runs 3 --out /out/runtime.tsv
```

### Linux / macOS

```bash
mkdir -p build/bench-out/bins
for k in omega_lexer numerical aggregate_memory call_heavy simd prism_dsp; do
  target/release/omega build --build-dir "build/bench-out/build_$k" "tools/bench/runtime/$k/build.omg"
  cp "build/bench-out/build_$k/omega-program" "build/bench-out/bins/bench_runtime_$k"
done

target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readonly tools/bench/runtime::/tools/bench/runtime \
  --run-directories-readonly source/subsystems/source::/source/subsystems/source \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read tools/bench/runtime \
  --run-program-read source/subsystems/source \
  --run-program-timeout 180000 \
  --run-program /kernels/omega_lexer build/bench-out/bins/bench_runtime_omega_lexer \
  --run-program-read workloads \
  --run-program-timeout 120000 \
  --run-program /kernels/numerical build/bench-out/bins/bench_runtime_numerical \
  --run-program-timeout 120000 \
  --run-program /kernels/aggregate_memory build/bench-out/bins/bench_runtime_aggregate_memory \
  --run-program-timeout 120000 \
  --run-program /kernels/call_heavy build/bench-out/bins/bench_runtime_call_heavy \
  --run-program-timeout 120000 \
  --run-program /kernels/simd build/bench-out/bins/bench_runtime_simd \
  --run-program-timeout 120000 \
  --run-program /kernels/prism_dsp build/bench-out/bins/bench_runtime_prism_dsp \
  --run-program-timeout 120000 \
  tools/bench/build.omg -- runtime --runs 3 --out /out/runtime.tsv
```

## Subcommands (after `--`)

- `list`: prints the frozen `suite/v1` compiler workload roster.
- `run [--only <workload|scale_files|scale_joins>] [--runs <1..15>] [--warmup <0..5>] [--stage-runs <1..15>] [--target <hosted-target>] [--out </out/results.tsv>] [--mode check|build]`
  - Discards untimed warmup runs before Pass 1 (`--warmup`, defaulting to `1` when `--runs >= 2`, `0` when `--runs 1`).
  - Pass 1 runs `N` uninstrumented invocations of `/tools/omega` (default `3`), each in a fresh private scratch `--build-dir`, taking median, min, max, and spread `%` of wall time plus median CPU time and peak RSS directly from OS process metrics (`CapturedRunResult`). Workloads with spread `> 10%` are flagged `NOISY`.
  - Pass 2 runs the compiler separately with `--timings-tsv` (defaulting `--stage-runs` to `min(runs, 3)` when omitted). Every repeat must report the same ordered stages, input and output units, measurement counts and compiler work counters. A mismatch fails the workload. Both passes use the upper middle observation for even sample counts.
  - Each `W` row appends `stage_runs`, `wall_min_ns`, and `wall_max_ns` after the counters (older parsers ignore trailing columns). The `measurements` field on an `S` row counts stage calls within one compiler invocation. Scaling ratio tables require `>= 5.0 ms` on the scaled tier to flag `SUPERLINEAR (>5.0x)` (marking sub-5ms jumps as `noisy (>5x, <5ms)`).
  - Any failing workload prints its stderr excerpt, records `FAIL` in `results.tsv`, and exits non-zero.
- `diff </out/baseline.tsv> </out/candidate.tsv>`
  - Compares two `# omega-bench-results/1` files stage-by-stage (`Δ wall%`, `Δ input%`, `Δ rate%`, `Δ RSS`) and shows whether a slower stage had more input or processed it at a slower rate. For a faster stage, `LESS INPUT`, `FASTER RATE`, or `LESS INPUT + FASTER RATE` distinguish the two effects. Input and rate deltas require the same named input unit in both files. The report also checks scaling ratios for regressions.
- `runtime-list`: prints the frozen `runtime/v1` generated-code kernel roster.
- `runtime [--only <kernel>] [--runs <1..15>] [--warmup <0..5>] [--iters <N>] [--out </out/runtime.tsv>] [--skip-verify] [--skip-rust-lexer]`
  - Verifies exact byte-for-byte native/Psi agreement on small runtime-supplied inputs before timing (unless `--skip-verify`), so zero wrong-code can look fast.
  - Discards untimed warmup runs (`--warmup`, defaulting to `1` when `--runs >= 2`, `0` when `--runs 1`), then runs each native binary `N` times (default `3`), requiring the requested iteration count and the same work units, work kind, token count and checksum across repetitions, taking medians and min/max spread of in-process `TimeHost` `kernel_ns`, OS `wall_ns`, `cpu_ns`, and `peak_rss_bytes`, plus native binary size (`bin_bytes`).
  - When `omega_lexer` runs and `/tools/rust_lexer` is bound, times Rust `Psi 00` on the same four frozen `compiler_snapshot` files and measures `/out/bins/rust_lexer[.exe]` binary size when present. Both lexers reuse compact tables (one kind byte and one 32-bit start per token, plus an EOF offset), including whitespace and comments. Before timing, each hashes every row, the EOF offset and all decoded literals. The comparison fails if byte counts, token counts or fingerprints differ across runs or languages. Rebuild the Rust comparator for its table mode. For a separate significant-token diagnostic, run the native Omega kernel with `<iters> --count <files...>`.
  - Writes `# omega-runtime-bench-results/1` TSV (appending `kernel_min_ns` and `kernel_max_ns` as trailing columns) when `--out` is supplied.
- `runtime-diff </out/baseline.tsv> </out/candidate.tsv>`
  - Compares two `# omega-runtime-bench-results/1` files kernel-by-kernel (`dKernel%`, `dRate%`, `dBin%`). Both files must contain the same set of kernel names, once each, in any order. A missing, extra, duplicate, or unparseable kernel row exits 1 before any timing deltas are printed. Use the same kernel filter and Rust comparator selection for both runs. Comparisons require matching iterations, work units, work kind, and token count (DIFFERENT WORK, exit 1). A changed checksum or failed run reports CHECKSUM/FAIL and exits 1.
- `collect-dashboard --data-file <json> --revision <sha> --date <YYYY-MM-DD> --build-wall-s <sec> --compile-tsv <tsv> --runtime-tsv <tsv> [--profile <id>] [--profile-name <name>] [--omega-bin <path> | --omega-sha256 <hex>] [--rust-lexer-bin <path> | --rust-lexer-sha256 <hex>] [--app-json <json>]... [--replace-apps]`
  - Parses `# omega-bench-results/1` and `# omega-runtime-bench-results/1` TSV files (capturing Product `psi_stages`, `native_stages`, non-overlapping `Build & Dependencies` phases under `overhead_stages` (`Build eval`, `Dep Builds`, `Dep handoff`, `Advisories`, `Product setup`), `unaccounted_ms`, `sub_stages` (`Psi 04` access plans, `Build/interpret`, `Build/admit`, `Build: Psi 00..07`, `Dep Builds: Psi 00..07`, `Dep handoff capture`, and Build judgment), and run dispersion), merges optional app carveout JSON files by `id`, records precomputed `--omega-sha256` / `--rust-lexer-sha256` (or streams SHA-256 over `--omega-bin` / `--rust-lexer-bin`), updates the selected compiler profile in place, and upserts the matching `(revision, profile)` point in `history[]`.

## Frozen `suite/v1` roster (compiler throughput)

The static workloads under `tools/bench/workloads/` originate at commit
`5c002ccf75663`. The writable-local syntax migration refreshed 11 declarations
across `filesystem`, `numerical`, `proof_heavy`, `generics_heavy` and
`codegen_heavy`. Collect a new compilation timing baseline for those five
workloads. The heap and bignum workloads also carry explicit range contracts
for their local machines. Start new baselines for `proof_heavy` and `codegen_heavy`
when moving from revisions that inferred those ranges across calls. The four
`compiler_snapshot` files used for lexer parity retain their original bytes.

| Workload | Source / origin (`5c002ccf75663`) | What it measures |
| --- | --- | --- |
| `floor` | `tools/bench/workloads/floor/` | Fixed startup + Build + `core` floor (reported in ms only; no noisy rates) |
| `filesystem` | Frozen from `samples/programs/systems/file_journal/` | Everyday application with `Filesystem` + `ProcessExit` providers |
| `compiler_snapshot` | Frozen from `source/subsystems/compiler/foundation/` (`arena_slab.omg`, `flat_ir.omg`, `program.omg`) | 6,660-line self-contained Omega-written compiler IR package |
| `numerical` | Frozen from `samples/programs/scientific/quantum_wavepacket_evolution/` | 7-file numerical simulation with console/exit bindings |
| `proof_heavy` | Frozen from `samples/programs/algorithms/dijkstra_binary_heap/` | Verified heap/graph algorithm stressing Stage 06 obligations and joins |
| `generics_heavy` | `tools/bench/workloads/generics_heavy/` | Generic containers, trait conformances, and 18 monomorphizations (Stages 02–05) |
| `codegen_heavy` | Frozen from `samples/programs/arithmetic/fixed_limb_bignum/` | Multi-limb arithmetic loops, carry chains, register pressure, ABI calls (Native 04–15) |
| `scale_files_{1x,4x,16x}` | Generated deterministically into `/out/generated/` | Same 16 checked machines split across 1, 4, and 16 files (`> 5.0x` superlinear flag) |
| `scale_joins_{1x,4x,16x}` | Generated deterministically into `/out/generated/` | Fixed machines with 4, 16, and 64 live locals crossing control-flow joins (`> 5.0x` flag) |

## Frozen `runtime/v1` roster (generated-code speed)

All runtime kernels live under `tools/bench/runtime/` and take runtime-supplied
CLI iteration counts and seeds (preventing constant folding) while printing a
checked checksum verified against Psi on small inputs:

| Kernel | Source | Default timed work | What it measures |
| --- | --- | --- | --- |
| `omega_lexer` | `tools/bench/runtime/omega_lexer/` (imports live `source/subsystems/source/lexer.omg`) | 200× `compiler_snapshot` (`65.07 MB` / `62.06 MiB`, `12.41M` tokens) | Real Omega-in-Omega compiler frontend lexing speed (`MiB/s` & `Mtok/s`) vs Rust `Psi 00` |
| `numerical` | `tools/bench/runtime/numerical/` | `25,000 × 256 = 6.4M` steps | Coupled IEEE-754 `f64` + wrapping `u64` math loop |
| `aggregate_memory` | `tools/bench/runtime/aggregate_memory/` | `10,000 × 256 = 2.56M` records | Multi-field `Particle` record/slice traversal & mutation (SROA, load forwarding, bounds checks) |
| `call_heavy` | `tools/bench/runtime/call_heavy/` | `40,000 × 128 = 5.12M` dispatches | 4-state dispatcher + 6-deep acyclic helper call chain (inlining, ABI frames) |
| `simd` | `tools/bench/runtime/simd/` | `40,000 × 256 = 10.24M` lanes | Packed `i32x4` / `u32x4` SIMD vector loop via `{hardware}/simd/u32x4.omg` |
| `prism_dsp` | `tools/bench/runtime/prism_dsp/` | `4,000 × 1,024 = 4.10M` ops | Absorbed `omega-prism` Mark II SIMD DSP suite (CLMUL CRC32, UDOT Adler32, PNG Paeth/Up, RGB/planar, DCT/transpose, `f32x4` FMA) |

## Module layout

- `build.omg`: Application manifest binding all six hosted targets and system services.
- `main.omg`: CLI parser, command router (`list`, `run`, `diff`, `runtime-list`, `runtime`, `runtime-diff`, `collect-dashboard`), and `suite/v1` two-pass orchestrator.
- `workloads.omg`: Frozen `suite/v1` roster and filter matching.
- `scale_gen.omg`: Deterministic `.omg` source generator for `scale_files` and `scale_joins`.
- `stage_samples.omg`: Compares stage work across repeated builds and computes elapsed-time medians.
- `timings_tsv.omg`: `# omega-timings-tsv/1` and `# omega-timings-counters/1` parser.
- `report.omg`: One-screen stage table, scaling-ratio summary, and `# omega-bench-results/1` serializer.
- `diff.omg`: Paired `suite/v1` TSV diff and slowdown-cause classifier.
- `runtime_bench.omg`: Frozen `runtime/v1` native/Psi verifier, timed native runner, Rust `Psi 00` head-to-head parity comparator, `# omega-runtime-bench-results/1` serializer, and `runtime-diff`.
- `collect_dashboard.omg`: Dashboard JSON collector (`collect-dashboard`) merging compile/runtime TSVs and app carveouts into `wiki/benchmarks/data/*.json`.
- `dashboard_tsv.omg`: `# omega-bench-results/1` and `# omega-runtime-bench-results/1` TSV parsers and rounding helpers for dashboard collection.
- `json_scan.omg`: Zero-allocation JSON value and container scanner.
- `json_writer.omg`: Buffered 2-space indented JSON file writer with ASCII-safe string escaping.
- `sha256_stream.omg`: Streaming FIPS 180-4 SHA-256 file hasher.
- `text.omg`: Overflow-checked ASCII formatting, parsing, slicing, and median sorting primitives.
- `runtime/`: Shared `harness/` package plus the 5 frozen runtime kernels (`omega_lexer/`, `numerical/`, `aggregate_memory/`, `call_heavy/`, `simd/`).

### Wave 6 Omega and Rust Stage 1

The dashboard's single-thread scanner comparison calls the compiler package's
`cursor_drain_count` in a native Omega executable and `index_unit_bitmask_reusing`
in a release Rust executable. Omega counts non-trivia tokens. Rust produces
a token-start bitmask, including trivia, and walks it after timing to check
the non-trivia count. Both read the same file before starting their clocks.

Run from the repository root:

```sh
mbx build --release -p omega < /dev/null
target/release/omega build --build-dir build/wave6/native tools/bench/runtime/wave6/build.omg < /dev/null
mbx bench -p source-lexer --bench stage1_scan --no-run < /dev/null
target/release/omega build --build-dir build/wave6/compare tools/bench/runtime/wave6/compare/build.omg < /dev/null
build/wave6/compare/omega-program build/wave6/native/omega-program "$RUST_STAGE1"
```

Set `RUST_STAGE1` to the executable printed by the third command. The runner
uses the repeated clean line from the Stage 1 peak-throughput test (4,096
copies) and the frozen compiler snapshot's `program.omg`. Each process warms the scanner on the file without its trailing newline,
then times one scan of the whole file. Rust reuses its warmed scratch buffer. The runner alternates execution order, discards two
warmups per implementation, and reports median GiB/s over ten measurements.
The JSON includes every timed duration, the corpus SHA-256 and the measured
source revision. The historical peak used a larger clean buffer, ran 20 repetitions
in one process and selected the fastest repetition.
