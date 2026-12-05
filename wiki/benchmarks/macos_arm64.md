# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-05
- **Source revision:** `3568fb396f8`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `aa39ed34824ce897744ce817646da2dfc3061650ae2fd182bc82b72ec437bcd1` (`162,130,496` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `5be3f31ded90b23eef71cdaba3217be179ce1742c577ceebd1f0537fa45f5f05` (`lexing_lexer_timing`)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Rung `R` — Omega in Rust (`source-rust/`)

### Cost (`suite/v1 --mode build --runs 3`)

11 of 13 workloads passed full compile + Mach-O emission; 2 failed checking (`proof_heavy`, `codegen_heavy`). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 889.7 | 2,791.8 | 533.4 | `Psi 04` 405.2 ms (47.0%), `Psi 03` 113.4 ms (13.1%), `Psi 02` 98.9 ms (11.4%) |
| `filesystem` | PASS | 14,550.5 | 31,442.2 | 2,197.7 | `Psi 06` 7,752.3 ms (52.8%), `Psi 05` 1,418.8 ms (9.6%), `Psi 04` 787.3 ms (5.3%) |
| `compiler_snapshot` | PASS | 1,098.8 | 3,811.7 | 641.5 | `Psi 06` 254.0 ms (23.3%), `Psi 03` 239.7 ms (21.9%), `Psi 02` 179.2 ms (16.4%) |
| `numerical` | PASS | 5,394.0 | 12,447.2 | 1,263.1 | `Psi 06` 1,393.4 ms (21.3%), `Psi 04` 712.3 ms (10.8%), `Psi 03` 290.9 ms (4.4%) |
| `proof_heavy` | FAIL | — | — | — | Exit 1 in `good`: exact `i32` cast unproved (counterexample `code = 2147483648`) |
| `generics_heavy` | PASS | 1,122.2 | 3,347.0 | 567.5 | `Psi 04` 529.9 ms (49.0%), `Psi 03` 114.3 ms (10.5%), `Psi 02` 101.5 ms (9.3%) |
| `codegen_heavy` | FAIL | — | — | — | Exit 1 in `check_limb`/`clear`: cannot prove index is within length 8 |
| `scale_files_1x` | PASS | 944.6 | 2,962.8 | 554.2 | `Psi 04` 417.0 ms (45.0%), `Psi 03` 118.8 ms (12.8%), `Psi 02` 103.1 ms (11.1%) |
| `scale_files_4x` | PASS | 1,049.1 | 3,159.8 | 524.1 | `Psi 04` 646.8 ms (41.1%), `Psi 03` 186.4 ms (11.8%), `Psi 02` 157.3 ms (10.0%) |
| `scale_files_16x` | PASS | 1,206.7 | 3,301.4 | 547.2 | `Psi 04` 672.2 ms (48.1%), `Psi 03` 191.4 ms (13.7%), `Psi 02` 120.9 ms (8.6%) |
| `scale_joins_1x` | PASS | 1,145.2 | 3,095.5 | 539.9 | `Psi 04` 451.1 ms (48.4%), `Psi 03` 114.0 ms (12.2%), `Psi 02` 97.8 ms (10.4%) |
| `scale_joins_4x` | PASS | 923.6 | 2,945.7 | 554.9 | `Psi 04` 406.5 ms (45.8%), `Psi 03` 112.2 ms (12.6%), `Psi 02` 98.5 ms (11.1%) |
| `scale_joins_16x` | PASS | 1,086.1 | 3,750.7 | 588.7 | `Psi 04` 411.3 ms (38.3%), `Psi 03` 123.0 ms (11.4%), `Psi 02` 104.2 ms (9.7%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.5 -> 17.9 ms`, **11.2x**), `Native 04: legalize` (`6.2 -> 50.8 ms`, **8.0x**), `Native/emit` (`14.2 -> 94.7 ms`, **6.6x**), `Native 02: lower` (`1.6 -> 9.8 ms`, **6.0x**), `Native 01: bind` (`0.7 -> 4.4 ms`, **5.6x**).
- `scale_files` (`1x -> 4x`): noisy sub-10 ms native stages flagged on `1x -> 4x` then dropped below `0.5x` on `4x -> 16x`.

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 394.9 | 422.6 | 2.3 | 224.6 | **157.1 MiB/s** (31.4 M tok/s) | `12005366965514767624` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 246.8 | 272.3 | 6.2 | — | **251.3 MiB/s** (80.9 M tok/s) | `13794785079211215907` |
| `numerical` | AGREE | 344.9 | 354.9 | 1.7 | 80.3 | **18.5 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 93.0 | 102.8 | 1.7 | 80.3 | **27.5 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 100.3 | 109.5 | 1.7 | 80.3 | **51.0 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 286.8 | 295.1 | 1.7 | 80.3 | **35.7 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **62.5% (0.62x)** of Rust `Psi 00`'s byte throughput (`157.1` vs `251.3 MiB/s` on 65.07 MB) at 2.3 MiB vs 6.2 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

---

## Self-hosted & bootstrap rungs (`O(R)`, `O(E)`, `O(O(R))`, `O(O(E))`)

| Rung | Cost (`suite/v1`) | Payoff (`runtime/v1`) | Status |
| --- | --- | --- | --- |
| `O(R)` — Omega in `[Omega in Rust]` | Not yet measured | *(same emitter as `O`)* | Pending `O` coverage of `suite/v1` |
| `O(E)` — Omega in `[Omega in Epsilon]` | Not yet measured | *(same emitter as `O`)* | Pending bootstrap Stage-1 run |
| `O(O(R))` — Stage 2 via Rust | Not yet measured | *(converges to `O(O(E))`)* | Pending Stage-2 self-host |
| `O(O(E))` — Stage 2 via Epsilon | Not yet measured | Not yet measured | Pending zero-Rust Stage-2 self-host |

---

## Replay commands

```bash
# Build release compiler and Rust lexer comparator outside timed runs
mbx build --release -p omega < /dev/null
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run < /dev/null

# 1. Cost: suite/v1 (--mode build)
mkdir -p build/bench-out/bins
target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read out/generated \
  --run-program-timeout 120000 \
  tools/bench/build.omg -- run --mode build --runs 3 --out /out/suite_build.tsv < /dev/null

# 2. Payoff: runtime/v1 (build the 5 kernels, copy Rust comparator to build/bench-out/bins/rust_lexer)
for k in omega_lexer numerical aggregate_memory call_heavy simd; do
  target/release/omega build --build-dir "build/bench-out/build_$k" "tools/bench/runtime/$k/build.omg" < /dev/null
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
  --run-program /tools/rust_lexer build/bench-out/bins/rust_lexer \
  --run-program-read workloads \
  --run-program-timeout 120000 \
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
  tools/bench/build.omg -- runtime --runs 3 --out /out/runtime.tsv < /dev/null
```
