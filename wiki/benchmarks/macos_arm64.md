# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `d0950b42a7f`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `57ad2710166930b91b380a94834026b4954fb164600d66e3662a848273d53d9b` (`171,201,728` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `42.0 s` (warm incremental `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 692.7 | 1,169.7 | 348.5 | `Psi 04` 250.3 ms (36.1%), `Psi 03` 98.3 ms (14.2%), `Psi 06` 87.4 ms (12.6%) |
| `filesystem` | PASS | 5,153.0 | 13,344.7 | 1,094.6 | `Psi 04` 1,156.2 ms (22.4%), `Psi 05` 730.6 ms (14.2%), `Psi 06` 723.3 ms (14.0%) |
| `compiler_snapshot` | PASS | 1,206.5 | 6,100.4 | 659.4 | `Psi 06` 460.1 ms (38.1%), `Psi 03` 158.4 ms (13.1%), `Psi 02` 145.4 ms (12.1%) |
| `numerical` | PASS | 3,207.7 | 7,128.6 | 837.9 | `Psi 06` 362.4 ms (11.3%), `Psi 04` 276.5 ms (8.6%), `Psi 02` 270.6 ms (8.4%) |
| `proof_heavy` | PASS | 2,342.9 | 5,127.4 | 690.6 | `Psi 06` 276.1 ms (11.8%), `Psi 04` 228.8 ms (9.8%), `Psi 03` 110.5 ms (4.7%) |
| `generics_heavy` | PASS | 867.1 | 2,246.6 | 427.6 | `Psi 04` 234.3 ms (27.0%), `Psi 06` 199.4 ms (23.0%), `Psi 03` 101.7 ms (11.7%) |
| `codegen_heavy` | PASS | 3,278.3 | 7,984.8 | 817.1 | `Psi 06` 455.2 ms (13.9%), `Psi 04` 272.0 ms (8.3%), `Psi 02` 264.4 ms (8.1%) |
| `scale_files_1x` | PASS | 740.4 | 1,532.2 | 380.0 | `Psi 04` 223.6 ms (30.2%), `Psi 06` 108.9 ms (14.7%), `Psi 03` 101.2 ms (13.7%) |
| `scale_files_4x` | PASS | 736.9 | 1,518.6 | 381.5 | `Psi 04` 225.3 ms (30.6%), `Psi 06` 113.9 ms (15.5%), `Psi 03` 98.3 ms (13.3%) |
| `scale_files_16x` | PASS | 739.9 | 1,528.4 | 375.6 | `Psi 04` 226.9 ms (30.7%), `Psi 06` 117.1 ms (15.8%), `Psi 03` 98.9 ms (13.4%) |
| `scale_joins_1x` | PASS | 698.0 | 1,236.4 | 358.3 | `Psi 04` 223.2 ms (32.0%), `Psi 03` 99.2 ms (14.2%), `Psi 02` 82.1 ms (11.8%) |
| `scale_joins_4x` | PASS | 705.3 | 1,435.5 | 399.3 | `Psi 04` 224.8 ms (31.9%), `Psi 03` 97.4 ms (13.8%), `Psi 06` 83.0 ms (11.8%) |
| `scale_joins_16x` | PASS | 829.2 | 2,534.4 | 511.2 | `Psi 04` 225.9 ms (27.2%), `Psi 06` 148.1 ms (17.9%), `Psi 03` 100.2 ms (12.1%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.5 -> 15.1 ms`, **9.7x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills). `Native 02: lower` (`4.2x`), `Native 04: legalize` (`3.4x`), `Native 05: select` (`4.3x`), and `Native/emit` (`9.2 -> 42.4 ms`, `4.5x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 161.4 | 168.2 | 2.2 | 144.5 | **384.3 MiB/s** (76.8 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 113.6 | 127.5 | 6.1 | — | **546.0 MiB/s** (175.9 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 71.3 | 75.8 | 1.7 | 48.3 | **89.7 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 39.4 | 44.1 | 1.7 | 48.3 | **64.8 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 56.6 | 61.4 | 1.7 | 48.3 | **90.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 39.1 | 43.9 | 1.7 | 48.3 | **261.5 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **70.3% (0.70x)** of Rust `Psi 00`'s byte throughput (`384.3` vs `546.0 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
