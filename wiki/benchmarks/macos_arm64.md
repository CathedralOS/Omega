# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `c399c1767a4`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `70d51924fa42de069d7287965be4d39bb441f77962f5912685769763a57c4181` (`171,150,080` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `26.3 s` (warm incremental `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 727.6 | 1,202.0 | 353.0 | `Psi 04` 232.5 ms (32.0%), `Psi 03` 94.8 ms (13.0%), `Psi 02` 94.6 ms (13.0%) |
| `filesystem` | PASS | 5,385.6 | 13,699.1 | 1,087.0 | `Psi 04` 1,177.7 ms (21.9%), `Psi 06` 732.0 ms (13.6%), `Psi 05` 731.0 ms (13.6%) |
| `compiler_snapshot` | PASS | 1,256.8 | 6,217.8 | 655.4 | `Psi 06` 481.5 ms (38.3%), `Psi 03` 160.5 ms (12.8%), `Psi 02` 158.2 ms (12.6%) |
| `numerical` | PASS | 3,342.6 | 7,352.6 | 812.4 | `Psi 06` 357.0 ms (10.7%), `Psi 02` 303.9 ms (9.1%), `Psi 04` 294.4 ms (8.8%) |
| `proof_heavy` | PASS | 2,436.7 | 5,306.5 | 690.2 | `Psi 06` 271.2 ms (11.1%), `Psi 04` 237.7 ms (9.8%), `Psi 02` 113.7 ms (4.7%) |
| `generics_heavy` | PASS | 880.7 | 2,289.6 | 426.6 | `Psi 04` 248.4 ms (28.2%), `Psi 06` 202.1 ms (22.9%), `Psi 02` 104.9 ms (11.9%) |
| `codegen_heavy` | PASS | 3,403.8 | 8,153.9 | 817.4 | `Psi 06` 486.9 ms (14.3%), `Psi 02` 297.2 ms (8.7%), `Psi 04` 287.9 ms (8.5%) |
| `scale_files_1x` | PASS | 767.0 | 1,552.4 | 383.7 | `Psi 04` 237.0 ms (30.9%), `Psi 06` 117.3 ms (15.3%), `Psi 03` 100.7 ms (13.1%) |
| `scale_files_4x` | PASS | 761.4 | 1,563.1 | 376.7 | `Psi 04` 236.5 ms (31.1%), `Psi 06` 118.5 ms (15.6%), `Psi 03` 100.0 ms (13.1%) |
| `scale_files_16x` | PASS | 770.6 | 1,572.6 | 374.0 | `Psi 04` 238.1 ms (30.9%), `Psi 06` 110.0 ms (14.3%), `Psi 03` 100.6 ms (13.1%) |
| `scale_joins_1x` | PASS | 733.4 | 1,285.4 | 367.3 | `Psi 04` 237.6 ms (32.4%), `Psi 03` 107.0 ms (14.6%), `Psi 02` 97.3 ms (13.3%) |
| `scale_joins_4x` | PASS | 744.7 | 1,487.4 | 405.8 | `Psi 04` 234.6 ms (31.5%), `Psi 03` 97.0 ms (13.0%), `Psi 02` 95.7 ms (12.9%) |
| `scale_joins_16x` | PASS | 855.8 | 2,560.5 | 518.4 | `Psi 04` 235.7 ms (27.5%), `Psi 06` 147.8 ms (17.3%), `Psi 03` 100.2 ms (11.7%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.6 -> 14.8 ms`, **9.0x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills). `Native 02: lower` (`4.7x`), `Native 04: legalize` (`3.4x`), `Native 05: select` (`4.4x`), and `Native/emit` (`9.0 -> 42.6 ms`, `4.7x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 166.4 | 172.8 | 2.2 | 144.5 | **372.9 MiB/s** (74.5 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 113.5 | 127.0 | 6.1 | — | **546.3 MiB/s** (176.0 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 70.7 | 75.8 | 1.7 | 48.3 | **90.4 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 47.2 | 54.1 | 1.7 | 48.3 | **54.1 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 65.2 | 70.0 | 1.7 | 48.3 | **78.5 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 39.2 | 43.8 | 1.7 | 48.3 | **260.9 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **68.2% (0.68x)** of Rust `Psi 00`'s byte throughput (`372.9` vs `546.3 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
