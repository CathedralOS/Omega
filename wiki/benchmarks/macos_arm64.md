# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `ecfb7b59409`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `f9dece05048934e57d9986a851d0befadf6b4ade2a23818437af3e788332ee8b` (`172,086,464` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `104.0 s` (`mbx build --release -p omega`, 30 crates rebuilt)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 587.5 | 977.8 | 331.2 | `Psi 04` 178.6 ms (32.0%), `Psi 03` 97.6 ms (17.5%), `Psi 02` 89.1 ms (15.9%) |
| `filesystem` | PASS | 4,745.8 | 12,712.1 | 1,090.0 | `Psi 04` 1,068.1 ms (21.6%), `Psi 06` 727.2 ms (14.7%), `Psi 05` 614.4 ms (12.4%) |
| `compiler_snapshot` | PASS | 1,068.1 | 4,432.6 | 651.4 | `Psi 06` 366.9 ms (34.7%), `Psi 03` 180.5 ms (17.1%), `Psi 02` 156.1 ms (14.8%) |
| `numerical` | PASS | 3,038.8 | 6,347.2 | 796.0 | `Psi 02` 296.7 ms (9.9%), `Psi 06` 258.8 ms (8.7%), `Psi 03` 224.7 ms (7.5%) |
| `proof_heavy` | PASS | 2,215.0 | 4,671.2 | 672.7 | `Psi 06` 260.2 ms (11.8%), `Psi 04` 174.8 ms (7.9%), `Psi 03` 111.0 ms (5.0%) |
| `generics_heavy` | PASS | 738.5 | 1,616.0 | 414.0 | `Psi 04` 185.7 ms (25.6%), `Psi 06` 143.3 ms (19.7%), `Psi 03` 100.9 ms (13.9%) |
| `codegen_heavy` | PASS | 3,045.7 | 7,047.5 | 815.1 | `Psi 06` 363.2 ms (12.2%), `Psi 02` 287.5 ms (9.6%), `Psi 03` 225.5 ms (7.5%) |
| `scale_files_1x` | PASS | 637.9 | 1,160.1 | 365.3 | `Psi 04` 171.1 ms (28.9%), `Psi 03` 94.9 ms (16.0%), `Psi 02` 87.9 ms (14.8%) |
| `scale_files_4x` | PASS | 635.2 | 1,156.0 | 356.2 | `Psi 04` 177.6 ms (29.0%), `Psi 03` 99.0 ms (16.1%), `Psi 02` 90.4 ms (14.7%) |
| `scale_files_16x` | PASS | 633.5 | 1,159.3 | 354.0 | `Psi 04` 174.7 ms (28.8%), `Psi 03` 99.2 ms (16.4%), `Psi 02` 91.4 ms (15.1%) |
| `scale_joins_1x` | PASS | 598.6 | 998.3 | 343.9 | `Psi 04` 176.6 ms (30.3%), `Psi 03` 97.5 ms (16.7%), `Psi 02` 89.3 ms (15.3%) |
| `scale_joins_4x` | PASS | 594.9 | 1,116.7 | 372.2 | `Psi 04` 175.5 ms (30.2%), `Psi 03` 98.2 ms (16.9%), `Psi 02` 88.8 ms (15.2%) |
| `scale_joins_16x` | PASS | 694.0 | 1,821.6 | 488.0 | `Psi 04` 181.3 ms (26.1%), `Psi 03` 110.5 ms (15.9%), `Psi 06` 104.0 ms (15.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.4 -> 5.8 ms`, `3.9x`), `Native 02: lower` (`3.8x`), `Native 04: legalize` (`3.3x`), `Native 05: select` (`2.4x`), `Native 11: encode` (`3.6x`), `Native 12: layout` (`3.5x`), and `Native/emit` (`7.6 -> 24.5 ms`, `3.2x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 131.0 | 139.7 | 2.2 | 112.4 | **473.7 MiB/s** (94.7 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 112.5 | 126.3 | 6.1 | — | **551.4 MiB/s** (177.6 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 52.0 | 57.0 | 1.7 | 48.3 | **122.8 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 31.9 | 36.9 | 1.7 | 48.3 | **80.2 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 55.8 | 61.5 | 1.7 | 48.3 | **91.7 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 31.6 | 38.9 | 1.7 | 48.3 | **323.3 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.3 | 11.8 | 1.7 | 64.3 | **646.4 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **85.9% (0.86x)** of Rust `Psi 00`'s byte throughput (`473.7` vs `551.4 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
