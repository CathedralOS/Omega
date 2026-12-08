# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `bee18d9261a`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `867eb4e586e5de27b7594ec05b2de880b9efc1c9a0df0a3064bc90d2c68fedde` (`172,275,136` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `174.0 s` (`mbx build --release -p omega`, 159 crates rebuilt)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 610.2 | 1,013.9 | 336.3 | `Psi 04` 227.4 ms (37.3%), `Psi 03` 91.5 ms (15.0%), `Psi 02` 79.6 ms (13.0%) |
| `filesystem` | PASS | 4,811.7 | 13,391.3 | 1,089.5 | `Psi 04` 1,135.4 ms (23.6%), `Psi 06` 648.9 ms (13.5%), `Psi 05` 648.9 ms (13.5%) |
| `compiler_snapshot` | PASS | 992.2 | 4,562.8 | 655.1 | `Psi 06` 375.3 ms (37.8%), `Psi 03` 153.1 ms (15.4%), `Psi 02` 140.7 ms (14.2%) |
| `numerical` | PASS | 2,936.2 | 6,456.3 | 819.5 | `Psi 06` 268.6 ms (9.1%), `Psi 02` 266.9 ms (9.1%), `Psi 04` 254.3 ms (8.7%) |
| `proof_heavy` | PASS | 2,161.9 | 4,682.5 | 681.0 | `Psi 06` 272.1 ms (12.6%), `Psi 04` 212.6 ms (9.8%), `Psi 03` 107.4 ms (5.0%) |
| `generics_heavy` | PASS | 785.8 | 1,706.5 | 399.9 | `Psi 04` 222.2 ms (28.3%), `Psi 06` 140.7 ms (17.9%), `Psi 03` 96.3 ms (12.3%) |
| `codegen_heavy` | PASS | 2,993.5 | 7,284.9 | 810.1 | `Psi 06` 399.6 ms (13.3%), `Psi 02` 255.9 ms (8.5%), `Psi 04` 253.5 ms (8.5%) |
| `scale_files_1x` | PASS | 664.0 | 1,228.1 | 364.3 | `Psi 04` 226.5 ms (34.1%), `Psi 03` 93.3 ms (14.1%), `Psi 02` 81.4 ms (12.3%) |
| `scale_files_4x` | PASS | 665.9 | 1,229.6 | 358.1 | `Psi 04` 213.7 ms (32.1%), `Psi 03` 96.5 ms (14.5%), `Psi 02` 82.4 ms (12.4%) |
| `scale_files_16x` | PASS | 672.0 | 1,236.9 | 373.0 | `Psi 04` 212.9 ms (31.7%), `Psi 03` 93.7 ms (13.9%), `Psi 02` 81.5 ms (12.1%) |
| `scale_joins_1x` | PASS | 636.4 | 1,079.5 | 347.0 | `Psi 04` 212.3 ms (33.4%), `Psi 03` 92.6 ms (14.6%), `Psi 02` 79.5 ms (12.5%) |
| `scale_joins_4x` | PASS | 631.0 | 1,189.2 | 376.8 | `Psi 04` 213.7 ms (33.9%), `Psi 03` 95.6 ms (15.2%), `Psi 02` 82.1 ms (13.0%) |
| `scale_joins_16x` | PASS | 738.5 | 1,941.5 | 494.5 | `Psi 04` 216.7 ms (29.3%), `Psi 06` 108.8 ms (14.7%), `Psi 03` 100.1 ms (13.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.5 -> 9.0 ms`, **5.7x**, crossing the 26-GPR hardware register limit from 0 spills to 44 spills). `Native 02: lower` (`3.4x`), `Native 04: legalize` (`2.9x`), `Native 05: select` (`2.4x`), `Native 11: encode` (`3.1x`), `Native 12: layout` (`3.6x`), and `Native/emit` (`8.2 -> 27.8 ms`, `3.3x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 139.9 | 148.3 | 2.2 | 112.4 | **443.7 MiB/s** (88.7 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 111.9 | 128.1 | 6.1 | — | **554.7 MiB/s** (178.7 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 51.3 | 58.6 | 1.7 | 48.3 | **124.7 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 32.5 | 39.5 | 1.7 | 48.3 | **78.9 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 55.1 | 59.9 | 1.7 | 48.3 | **92.8 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 30.3 | 34.8 | 1.7 | 48.3 | **338.5 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.3 | 10.9 | 1.7 | 64.3 | **646.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **80.0% (0.80x)** of Rust `Psi 00`'s byte throughput (`443.7` vs `554.7 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
