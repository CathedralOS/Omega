# Omega Compiler Benchmark Runner (`tools/bench/`)

`tools/bench/` is Omega's standardized compiler benchmark runner written in pure
Omega and executed on Psi via `omega run`. For each workload in the frozen
`suite/v1` roster, it answers in one screen: *Did the build get slower, which
stage accounts for it, and did that stage receive more work or process the same
work more slowly?*

## Quick start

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

## Subcommands (after `--`)

- `list`: prints the frozen `suite/v1` workload roster.
- `run [--only <workload|scale_files|scale_joins>] [--runs <1..15>] [--target <hosted-target>] [--out </out/results.tsv>] [--mode check|build]`
  - Pass 1 runs `N` uninstrumented invocations of `/tools/omega` (default `3`), each in a fresh private scratch `--build-dir`, taking median wall time, CPU time, and peak RSS directly from OS process metrics (`CapturedRunResult`).
  - Pass 2 runs 1 instrumented invocation with `--timings-tsv`, parses `# omega-timings-tsv/1` and `# omega-timings-counters/1`, and renders per-stage throughput denominated strictly in `input_units / wall_s` alongside `input -> output` counts.
  - Any failing workload prints its stderr excerpt, records `FAIL` in `results.tsv`, and exits non-zero.
- `diff </out/baseline.tsv> </out/candidate.tsv>`
  - Compares two `# omega-bench-results/1` files stage-by-stage (`Δ wall%`, `Δ input%`, `Δ rate%`, `Δ RSS`) and classifies slowdowns as `MORE INPUT`, `SLOWER RATE`, or `MORE INPUT + SLOWER`, plus scaling-ratio regression checks.

## Frozen `suite/v1` roster

All static workloads under `tools/bench/workloads/` were frozen from `origin/main`
commit `5c002ccf75663` so benchmark inputs stay invariant while `source/` and
`samples/` evolve:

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

## Module layout

- `build.omg`: Application manifest binding all six hosted targets and system services.
- `main.omg`: CLI parser, two-pass runner loop, and command router (`list`, `run`, `diff`).
- `workloads.omg`: Frozen `suite/v1` roster and filter matching.
- `scale_gen.omg`: Deterministic `.omg` source generator for `scale_files` and `scale_joins`.
- `timings_tsv.omg`: `# omega-timings-tsv/1` and `# omega-timings-counters/1` parser.
- `report.omg`: One-screen stage table, scaling-ratio summary, and `# omega-bench-results/1` serializer.
- `diff.omg`: Paired TSV diff and slowdown-cause classifier.
- `text.omg`: Overflow-checked ASCII formatting, parsing, slicing, and median sorting primitives.
