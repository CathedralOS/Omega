# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `5cf5392acc9`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `5880aa8332d546c1607c2ac04e28e0605bd44e464512af7413c577b97dc0c2a8` (`171,875,360` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `157.0 s` (`mbx build --release -p omega`, 66 crates rebuilt)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 578.2 | 983.3 | 323.0 | `Psi 04` 200.8 ms (34.4%), `Psi 03` 97.0 ms (16.6%), `Psi 02` 90.1 ms (15.4%) |
| `filesystem` | PASS | 4,743.1 | 12,906.3 | 1,076.3 | `Psi 04` 1,052.8 ms (22.2%), `Psi 06` 614.0 ms (12.9%), `Psi 05` 607.2 ms (12.8%) |
| `compiler_snapshot` | PASS | 1,023.0 | 4,656.8 | 651.8 | `Psi 06` 366.0 ms (34.8%), `Psi 03` 180.1 ms (17.1%), `Psi 02` 154.9 ms (14.7%) |
| `numerical` | PASS | 2,969.4 | 6,391.1 | 804.4 | `Psi 02` 297.9 ms (10.1%), `Psi 06` 273.4 ms (9.2%), `Psi 03` 227.7 ms (7.7%) |
| `proof_heavy` | PASS | 2,176.4 | 4,716.8 | 674.4 | `Psi 06` 227.9 ms (10.5%), `Psi 04` 180.5 ms (8.3%), `Psi 03` 107.7 ms (5.0%) |
| `generics_heavy` | PASS | 745.8 | 1,650.6 | 414.7 | `Psi 04` 194.1 ms (26.8%), `Psi 06` 135.9 ms (18.7%), `Psi 03` 98.1 ms (13.5%) |
| `codegen_heavy` | PASS | 3,083.8 | 7,225.3 | 811.9 | `Psi 06` 370.6 ms (12.2%), `Psi 02` 291.0 ms (9.6%), `Psi 03` 226.7 ms (7.5%) |
| `scale_files_1x` | PASS | 635.1 | 1,176.9 | 356.0 | `Psi 04` 193.8 ms (30.9%), `Psi 03` 96.8 ms (15.4%), `Psi 02` 89.5 ms (14.3%) |
| `scale_files_4x` | PASS | 630.4 | 1,175.1 | 353.3 | `Psi 04` 188.7 ms (30.1%), `Psi 03` 98.5 ms (15.7%), `Psi 02` 91.3 ms (14.6%) |
| `scale_files_16x` | PASS | 632.9 | 1,188.4 | 350.3 | `Psi 04` 186.3 ms (29.6%), `Psi 03` 99.8 ms (15.9%), `Psi 02` 91.4 ms (14.5%) |
| `scale_joins_1x` | PASS | 605.7 | 1,027.8 | 343.0 | `Psi 04` 184.9 ms (31.5%), `Psi 03` 95.2 ms (16.2%), `Psi 02` 87.6 ms (14.9%) |
| `scale_joins_4x` | PASS | 612.9 | 1,156.5 | 370.9 | `Psi 04` 182.6 ms (30.7%), `Psi 03` 99.8 ms (16.8%), `Psi 02` 90.6 ms (15.2%) |
| `scale_joins_16x` | PASS | 717.1 | 1,879.7 | 484.4 | `Psi 04` 187.5 ms (26.8%), `Psi 06` 109.1 ms (15.6%), `Psi 03` 102.5 ms (14.7%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.6 -> 5.8 ms`, `3.5x`), `Native 02: lower` (`4.3x`), `Native 04: legalize` (`3.1x`), `Native 05: select` (`2.2x`), `Native 11: encode` (`3.2x`), `Native 12: layout` (`2.7x`), and `Native/emit` (`8.1 -> 24.6 ms`, `3.0x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 128.9 | 135.5 | 2.2 | 112.4 | **481.3 MiB/s** (96.2 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 112.5 | 126.4 | 6.1 | — | **551.2 MiB/s** (177.5 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 52.4 | 58.1 | 1.7 | 48.3 | **122.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 32.0 | 37.4 | 1.7 | 48.3 | **79.9 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 56.0 | 61.4 | 1.7 | 48.3 | **91.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 30.4 | 37.8 | 1.7 | 48.3 | **336.4 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.4 | 11.8 | 1.7 | 64.3 | **633.9 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **87.3% (0.87x)** of Rust `Psi 00`'s byte throughput (`481.3` vs `551.2 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
