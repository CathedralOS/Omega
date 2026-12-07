# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `26be61870c9`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `72ae239e11c2933a9ead67fef53846fb4a2522c979b4771b7457a2a872c16d26` (`170,924,208` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `1m 01s` (`61.0 s`, warm `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 697.9 | 1,176.9 | 355.7 | `Psi 04` 236.2 ms (33.8%), `Psi 03` 99.0 ms (14.2%), `Psi 02` 95.5 ms (13.7%) |
| `filesystem` | PASS | 5,198.4 | 13,513.3 | 1,114.4 | `Psi 04` 1,179.1 ms (22.7%), `Psi 06` 711.0 ms (13.7%), `Psi 05` 701.3 ms (13.5%) |
| `compiler_snapshot` | PASS | 1,177.3 | 6,145.4 | 656.3 | `Psi 06` 474.4 ms (40.3%), `Psi 03` 158.5 ms (13.5%), `Psi 02` 157.6 ms (13.4%) |
| `numerical` | PASS | 3,251.0 | 7,226.4 | 806.3 | `Psi 06` 315.7 ms (9.7%), `Psi 04` 290.6 ms (8.9%), `Psi 02` 285.8 ms (8.8%) |
| `proof_heavy` | PASS | 2,397.0 | 5,242.3 | 675.7 | `Psi 06` 249.1 ms (10.4%), `Psi 04` 238.2 ms (9.9%), `Psi 03` 111.1 ms (4.6%) |
| `generics_heavy` | PASS | 854.0 | 2,262.9 | 430.2 | `Psi 04` 238.3 ms (27.9%), `Psi 06` 197.9 ms (23.2%), `Psi 03` 93.7 ms (11.0%) |
| `codegen_heavy` | PASS | 3,314.3 | 8,041.0 | 821.5 | `Psi 06` 432.6 ms (13.1%), `Psi 04` 288.6 ms (8.7%), `Psi 02` 276.9 ms (8.4%) |
| `scale_files_1x` | PASS | 756.1 | 1,552.5 | 377.0 | `Psi 04` 231.4 ms (30.6%), `Psi 06` 114.0 ms (15.1%), `Psi 03` 91.5 ms (12.1%) |
| `scale_files_4x` | PASS | 751.0 | 1,560.4 | 374.7 | `Psi 04` 225.2 ms (30.0%), `Psi 06` 105.1 ms (14.0%), `Psi 03` 92.4 ms (12.3%) |
| `scale_files_16x` | PASS | 737.4 | 1,538.7 | 382.1 | `Psi 04` 235.0 ms (31.9%), `Psi 06` 107.7 ms (14.6%), `Psi 03` 98.7 ms (13.4%) |
| `scale_joins_1x` | PASS | 706.4 | 1,250.7 | 365.1 | `Psi 04` 236.8 ms (33.5%), `Psi 03` 97.9 ms (13.9%), `Psi 02` 94.5 ms (13.4%) |
| `scale_joins_4x` | PASS | 725.4 | 1,460.3 | 403.0 | `Psi 04` 236.5 ms (32.6%), `Psi 03` 99.3 ms (13.7%), `Psi 02` 94.1 ms (13.0%) |
| `scale_joins_16x` | PASS | 828.7 | 2,518.4 | 505.1 | `Psi 04` 234.3 ms (28.3%), `Psi 06` 141.1 ms (17.0%), `Psi 03` 93.1 ms (11.2%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.5 -> 14.8 ms`, **9.5x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills) and `Native 02: lower` (`0.7 -> 4.0 ms`, **5.5x**). `Native 04: legalize` (`3.4x`), `Native 05: select` (`3.4x`), and `Native/emit` (`8.7 -> 40.4 ms`, `4.6x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 168.2 | 177.3 | 2.2 | 144.5 | **368.9 MiB/s** (73.7 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 111.4 | 125.3 | 6.1 | — | **556.6 MiB/s** (179.3 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 100.3 | 108.0 | 1.7 | 48.3 | **63.8 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 60.0 | 67.1 | 1.7 | 48.3 | **42.6 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 76.1 | 81.1 | 1.7 | 48.3 | **67.2 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 99.0 | 105.7 | 1.7 | 48.3 | **103.3 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **66.2% (0.66x)** of Rust `Psi 00`'s byte throughput (`368.9` vs `556.6 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
