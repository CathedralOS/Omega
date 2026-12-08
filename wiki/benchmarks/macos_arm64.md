# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `e2ae1fe1334`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `e083488eb00dca76c3650ea5a4e0d35845e9c917ed69679a138be6acc7c27228` (`172,038,304` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `183.4 s` (`mbx build --release -p omega`, 159 crates rebuilt)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 673.8 | 1,131.9 | 350.6 | `Psi 04` 214.6 ms (31.8%), `Psi 03` 93.6 ms (13.9%), `Psi 02` 79.5 ms (11.8%) |
| `filesystem` | PASS | 4,939.0 | 14,120.6 | 1,087.7 | `Psi 04` 1,159.9 ms (23.5%), `Psi 06` 658.2 ms (13.3%), `Psi 05` 657.3 ms (13.3%) |
| `compiler_snapshot` | PASS | 1,142.4 | 6,116.1 | 665.7 | `Psi 06` 431.0 ms (37.7%), `Psi 03` 167.3 ms (14.6%), `Psi 02` 142.2 ms (12.4%) |
| `numerical` | PASS | 3,043.5 | 6,946.1 | 819.2 | `Psi 06` 314.7 ms (10.3%), `Psi 04` 280.6 ms (9.2%), `Psi 02` 265.6 ms (8.7%) |
| `proof_heavy` | PASS | 2,253.9 | 5,047.2 | 688.1 | `Psi 06` 274.6 ms (12.2%), `Psi 04` 215.9 ms (9.6%), `Psi 03` 106.4 ms (4.7%) |
| `generics_heavy` | PASS | 860.2 | 2,229.8 | 419.9 | `Psi 04` 238.4 ms (27.7%), `Psi 06` 205.1 ms (23.8%), `Psi 03` 97.0 ms (11.3%) |
| `codegen_heavy` | PASS | 3,078.3 | 7,813.0 | 807.0 | `Psi 06` 446.4 ms (14.5%), `Psi 04` 268.4 ms (8.7%), `Psi 02` 267.4 ms (8.7%) |
| `scale_files_1x` | PASS | 705.4 | 1,505.3 | 378.6 | `Psi 04` 219.8 ms (31.2%), `Psi 06` 110.0 ms (15.6%), `Psi 03` 97.3 ms (13.8%) |
| `scale_files_4x` | PASS | 710.7 | 1,499.3 | 374.5 | `Psi 04` 216.5 ms (30.5%), `Psi 06` 108.1 ms (15.2%), `Psi 03` 94.1 ms (13.2%) |
| `scale_files_16x` | PASS | 713.1 | 1,497.2 | 377.4 | `Psi 04` 217.6 ms (30.5%), `Psi 06` 108.2 ms (15.2%), `Psi 03` 97.5 ms (13.7%) |
| `scale_joins_1x` | PASS | 677.4 | 1,210.1 | 366.8 | `Psi 04` 214.1 ms (31.6%), `Psi 03` 93.1 ms (13.7%), `Psi 02` 79.5 ms (11.7%) |
| `scale_joins_4x` | PASS | 700.9 | 1,423.5 | 406.5 | `Psi 04` 219.9 ms (31.4%), `Psi 03` 95.1 ms (13.6%), `Psi 06` 82.8 ms (11.8%) |
| `scale_joins_16x` | PASS | 794.1 | 2,440.8 | 513.6 | `Psi 04` 222.5 ms (28.0%), `Psi 06` 137.1 ms (17.3%), `Psi 03` 101.6 ms (12.8%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.5 -> 8.4 ms`, **5.4x**, down from `15.0 ms / 9.2x` at `7fcc04d49c3`; crosses the 26-GPR hardware register limit from 0 spills to 44 spills). `Native 02: lower` (`3.1x`), `Native 04: legalize` (`3.1x`), `Native 05: select` (`3.8x`), `Native 11: encode` (`3.9x`), `Native 12: layout` (`4.3x`), and `Native/emit` (`8.2 -> 30.6 ms`, `3.7x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 143.6 | 153.8 | 2.2 | 128.4 | **431.9 MiB/s** (86.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 113.1 | 130.0 | 6.1 | — | **548.6 MiB/s** (176.7 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 71.2 | 79.0 | 1.7 | 48.3 | **89.8 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 33.4 | 41.0 | 1.7 | 48.3 | **76.5 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 55.8 | 61.5 | 1.7 | 48.3 | **91.6 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 32.6 | 39.7 | 1.7 | 48.3 | **313.5 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.3 | 12.0 | 1.7 | 64.3 | **641.9 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **78.7% (0.78x)** of Rust `Psi 00`'s byte throughput (`431.9` vs `548.6 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
