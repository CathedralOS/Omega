# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `7fcc04d49c3`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `990f8be66d91872db17e6605a275ef65b23d7a7f43878263186bfd4f105982c6` (`171,679,440` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `159.0 s` (`mbx build --release -p omega`, 72 crates rebuilt)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 682.4 | 1,155.3 | 352.4 | `Psi 04` 219.0 ms (32.1%), `Psi 03` 93.0 ms (13.6%), `Psi 02` 81.2 ms (11.9%) |
| `filesystem` | PASS | 5,083.5 | 14,223.2 | 1,079.9 | `Psi 04` 1,179.4 ms (23.2%), `Psi 05` 707.4 ms (13.9%), `Psi 06` 695.2 ms (13.7%) |
| `compiler_snapshot` | PASS | 1,258.4 | 6,072.7 | 665.4 | `Psi 06` 471.1 ms (37.4%), `Psi 03` 155.5 ms (12.4%), `Psi 02` 141.1 ms (11.2%) |
| `numerical` | PASS | 3,102.0 | 7,040.7 | 814.9 | `Psi 06` 348.4 ms (11.2%), `Psi 04` 276.6 ms (8.9%), `Psi 02` 270.5 ms (8.7%) |
| `proof_heavy` | PASS | 2,317.6 | 5,078.3 | 677.0 | `Psi 06` 325.7 ms (14.1%), `Psi 04` 223.2 ms (9.6%), `Psi 03` 108.5 ms (4.7%) |
| `generics_heavy` | PASS | 835.8 | 2,237.2 | 421.9 | `Psi 04` 230.3 ms (27.6%), `Psi 06` 188.3 ms (22.5%), `Psi 03` 101.0 ms (12.1%) |
| `codegen_heavy` | PASS | 3,195.3 | 7,907.1 | 796.5 | `Psi 06` 441.5 ms (13.8%), `Psi 04` 273.2 ms (8.6%), `Psi 02` 262.1 ms (8.2%) |
| `scale_files_1x` | PASS | 723.3 | 1,519.4 | 380.7 | `Psi 04` 218.9 ms (30.3%), `Psi 06` 109.0 ms (15.1%), `Psi 03` 97.0 ms (13.4%) |
| `scale_files_4x` | PASS | 716.2 | 1,517.2 | 390.5 | `Psi 04` 217.4 ms (30.4%), `Psi 06` 107.3 ms (15.0%), `Psi 03` 95.4 ms (13.3%) |
| `scale_files_16x` | PASS | 727.5 | 1,522.2 | 389.7 | `Psi 04` 223.5 ms (30.7%), `Psi 06` 117.1 ms (16.1%), `Psi 03` 98.4 ms (13.5%) |
| `scale_joins_1x` | PASS | 681.4 | 1,233.6 | 357.9 | `Psi 04` 218.6 ms (32.1%), `Psi 03` 96.9 ms (14.2%), `Psi 02` 82.5 ms (12.1%) |
| `scale_joins_4x` | PASS | 702.0 | 1,452.2 | 408.5 | `Psi 04` 220.1 ms (31.4%), `Psi 03` 97.8 ms (13.9%), `Psi 06` 92.1 ms (13.1%) |
| `scale_joins_16x` | PASS | 812.7 | 2,475.5 | 515.0 | `Psi 04` 226.5 ms (27.9%), `Psi 06` 183.3 ms (22.6%), `Psi 03` 100.6 ms (12.4%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.6 -> 15.0 ms`, **9.2x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills). `Native 02: lower` (`3.4x`), `Native 04: legalize` (`2.9x`), `Native 05: select` (`4.0x`), and `Native/emit` (`8.9 -> 39.0 ms`, `4.3x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 150.1 | 159.4 | 2.2 | 128.4 | **413.2 MiB/s** (82.6 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 112.4 | 126.0 | 6.1 | — | **551.7 MiB/s** (177.7 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 70.1 | 77.4 | 1.7 | 48.3 | **91.1 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 34.8 | 41.8 | 1.7 | 48.3 | **73.5 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 56.3 | 62.7 | 1.7 | 48.3 | **90.9 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 30.7 | 38.1 | 1.7 | 48.3 | **333.3 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.5 | 11.7 | 1.7 | 64.3 | **626.3 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **74.8% (0.74x)** of Rust `Psi 00`'s byte throughput (`413.2` vs `551.7 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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

# 2. Payoff: runtime/v1 (build the 6 kernels, copy Rust comparator to build/bench-out/bins/rust_lexer)
for k in omega_lexer numerical aggregate_memory call_heavy simd prism_dsp; do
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
  --run-program /kernels/prism_dsp build/bench-out/bins/bench_runtime_prism_dsp \
  --run-program-timeout 120000 \
  tools/bench/build.omg -- runtime --runs 5 --out /out/runtime.tsv < /dev/null
```
