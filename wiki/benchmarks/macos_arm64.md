# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `5d33391be10`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `7318ae8d913cf6d507e8b12c4267ad2edd0cca645969dbfa8278772d926d34ae` (`170,333,712` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `df6868ed273b72303153c6933818d5d49175588b6b868ca3954d958812905593` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `1m 53s` (`113.0 s`, warm `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 733.2 | 1,217.5 | 358.6 | `Psi 04` 229.7 ms (31.3%), `Psi 03` 99.4 ms (13.6%), `Psi 02` 93.8 ms (12.8%) |
| `filesystem` | PASS | 6,177.3 | 14,513.2 | 1,106.7 | `Psi 04` 1,167.1 ms (18.9%), `Native 02` 864.7 ms (14.0%), `Psi 05` 723.0 ms (11.7%) |
| `compiler_snapshot` | PASS | 1,175.7 | 5,866.3 | 676.4 | `Psi 06` 484.2 ms (41.2%), `Psi 03` 164.6 ms (14.0%), `Psi 02` 160.5 ms (13.7%) |
| `numerical` | PASS | 3,329.3 | 7,359.6 | 842.0 | `Psi 06` 325.5 ms (9.8%), `Psi 02` 303.7 ms (9.1%), `Psi 04` 291.3 ms (8.8%) |
| `proof_heavy` | PASS | 2,446.3 | 5,353.0 | 694.4 | `Psi 06` 281.2 ms (11.5%), `Psi 04` 244.1 ms (10.0%), `Psi 03` 115.8 ms (4.7%) |
| `generics_heavy` | PASS | 887.4 | 2,280.9 | 439.2 | `Psi 04` 246.2 ms (27.7%), `Psi 06` 182.8 ms (20.6%), `Psi 03` 104.0 ms (11.7%) |
| `codegen_heavy` | PASS | 3,376.0 | 8,041.3 | 840.1 | `Psi 06` 397.5 ms (11.8%), `Psi 02` 300.8 ms (8.9%), `Psi 04` 290.5 ms (8.6%) |
| `scale_files_1x` | PASS | 765.0 | 1,570.9 | 391.0 | `Psi 04` 240.0 ms (31.4%), `Psi 06` 118.5 ms (15.5%), `Psi 03` 104.4 ms (13.6%) |
| `scale_files_4x` | PASS | 766.8 | 1,576.6 | 386.9 | `Psi 04` 235.2 ms (30.7%), `Psi 06` 113.2 ms (14.8%), `Psi 03` 103.5 ms (13.5%) |
| `scale_files_16x` | PASS | 774.7 | 1,580.7 | 390.7 | `Psi 04` 236.8 ms (30.6%), `Psi 06` 107.5 ms (13.9%), `Psi 03` 103.6 ms (13.4%) |
| `scale_joins_1x` | PASS | 729.6 | 1,290.4 | 370.9 | `Psi 04` 236.1 ms (32.4%), `Psi 03` 100.7 ms (13.8%), `Psi 02` 95.7 ms (13.1%) |
| `scale_joins_4x` | PASS | 730.7 | 1,492.2 | 408.9 | `Psi 04` 229.9 ms (31.5%), `Psi 03` 95.9 ms (13.1%), `Psi 02` 94.9 ms (13.0%) |
| `scale_joins_16x` | PASS | 864.5 | 2,615.4 | 530.5 | `Psi 04` 227.0 ms (26.3%), `Psi 06` 140.6 ms (16.3%), `Psi 03` 106.8 ms (12.4%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): only `Native 07: allocate` (`1.7 -> 14.1 ms`, **7.8x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills). `Native 02: lower` (`5.0x`), `Native 04: legalize` (`3.8x`), and `Native/emit` (`9.2 -> 41.9 ms`, `4.5x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 218.4 | 227.9 | 2.2 | 176.5 | **284.0 MiB/s** (56.7 M tok/s) | `12005366965514767624` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 111.6 | 128.2 | 6.1 | — | **555.6 MiB/s** (178.9 M tok/s) | `13794785079211215907` |
| `numerical` | AGREE | 337.4 | 344.1 | 1.7 | 48.3 | **18.9 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 83.1 | 91.0 | 1.7 | 48.3 | **30.7 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 83.4 | 90.1 | 1.7 | 48.3 | **61.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 239.7 | 247.3 | 1.7 | 48.3 | **42.7 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **51.1% (0.51x)** of Rust `Psi 00`'s byte throughput (`284.0` vs `555.6 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

---

## Other profiles

| Profile | Compile (`suite/v1`) | Runtime (`runtime/v1`) | Status |
| --- | --- | --- | --- |
| `Omega in [Omega in Rust]` | Not yet measured | — | Pending |
| `Omega in [Omega in Epsilon]` | Not yet measured | — | Pending |
| `Omega in [Omega in [Omega in Rust]]` | Not yet measured | Not yet measured | Pending |
| `Omega in [Omega in [Omega in Epsilon]]` | Not yet measured | Not yet measured | Pending |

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
