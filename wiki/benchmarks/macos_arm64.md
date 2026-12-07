# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `369ca6654a5`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `8e350e89deae5d3a27ea7b518f66ab049f6fd96f2a148fea2982faf083926ce5` (`170,719,088` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `cfcfafe37e8e9ddb0e06775c508c284f98d68c8dafac40d9d00d1e367ee9f4cf` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `1m 02s` (`62.0 s`, warm `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 717.6 | 1,201.4 | 348.1 | `Psi 04` 232.1 ms (32.3%), `Psi 03` 99.2 ms (13.8%), `Psi 02` 92.2 ms (12.8%) |
| `filesystem` | PASS | 5,218.1 | 13,598.6 | 1,095.5 | `Psi 04` 1,159.7 ms (22.2%), `Psi 06` 715.2 ms (13.7%), `Psi 05` 712.8 ms (13.7%) |
| `compiler_snapshot` | PASS | 1,168.8 | 5,784.7 | 660.4 | `Psi 06` 501.9 ms (42.9%), `Psi 03` 156.2 ms (13.4%), `Psi 02` 155.0 ms (13.3%) |
| `numerical` | PASS | 3,282.6 | 7,293.9 | 810.8 | `Psi 06` 324.0 ms (9.9%), `Psi 02` 300.5 ms (9.2%), `Psi 04` 285.3 ms (8.7%) |
| `proof_heavy` | PASS | 2,424.5 | 5,266.5 | 688.0 | `Psi 06` 273.0 ms (11.3%), `Psi 04` 228.7 ms (9.4%), `Psi 03` 109.0 ms (4.5%) |
| `generics_heavy` | PASS | 890.2 | 2,267.2 | 430.5 | `Psi 04` 234.8 ms (26.4%), `Psi 06` 199.7 ms (22.4%), `Psi 03` 98.6 ms (11.1%) |
| `codegen_heavy` | PASS | 3,341.6 | 7,966.8 | 806.7 | `Psi 06` 413.3 ms (12.4%), `Psi 02` 279.1 ms (8.4%), `Psi 04` 274.7 ms (8.2%) |
| `scale_files_1x` | PASS | 753.3 | 1,553.6 | 380.8 | `Psi 04` 231.5 ms (30.7%), `Psi 06` 106.8 ms (14.2%), `Psi 03` 98.2 ms (13.0%) |
| `scale_files_4x` | PASS | 747.1 | 1,557.2 | 372.9 | `Psi 04` 232.0 ms (31.1%), `Psi 06` 106.5 ms (14.3%), `Psi 03` 100.5 ms (13.5%) |
| `scale_files_16x` | PASS | 754.8 | 1,561.7 | 381.9 | `Psi 04` 230.5 ms (30.5%), `Psi 06` 110.3 ms (14.6%), `Psi 03` 100.8 ms (13.4%) |
| `scale_joins_1x` | PASS | 713.7 | 1,262.5 | 364.7 | `Psi 04` 230.9 ms (32.4%), `Psi 03` 99.8 ms (14.0%), `Psi 02` 96.2 ms (13.5%) |
| `scale_joins_4x` | PASS | 727.7 | 1,473.3 | 398.1 | `Psi 04` 233.1 ms (32.0%), `Psi 03` 99.9 ms (13.7%), `Psi 02` 93.8 ms (12.9%) |
| `scale_joins_16x` | PASS | 843.2 | 2,589.5 | 532.2 | `Psi 04` 232.3 ms (27.5%), `Psi 06` 146.9 ms (17.4%), `Psi 03` 102.4 ms (12.1%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.6 -> 14.6 ms`, **8.9x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills) and `Native 02: lower` (`0.7 -> 4.1 ms`, **5.4x**). `Native 04: legalize` (`3.3x`), `Native 05: select` (`3.6x`), and `Native/emit` (`9.1 -> 41.2 ms`, `4.4x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 216.1 | 226.2 | 2.2 | 160.5 | **287.1 MiB/s** (57.4 M tok/s) | `12005366965514767624` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 111.4 | 125.7 | 6.1 | — | **556.8 MiB/s** (179.3 M tok/s) | `13794785079211215907` |
| `numerical` | AGREE | 226.0 | 233.5 | 1.7 | 48.3 | **28.3 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 87.6 | 92.1 | 1.7 | 48.3 | **29.2 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 83.5 | 90.0 | 1.7 | 48.3 | **61.2 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 226.5 | 231.3 | 1.7 | 48.3 | **45.1 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **51.5% (0.51x)** of Rust `Psi 00`'s byte throughput (`287.1` vs `556.8 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
