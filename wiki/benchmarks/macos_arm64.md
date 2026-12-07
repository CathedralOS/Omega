# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `898d794f1d2`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `fd9330ecf357cce59901e394ea05c7f386135b5e4e4a64aa59614821dec5d0f9` (`170,760,720` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `1m 02s` (`62.0 s`, warm `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 708.2 | 1,184.6 | 341.8 | `Psi 04` 231.1 ms (32.6%), `Psi 03` 98.5 ms (13.9%), `Psi 02` 93.7 ms (13.2%) |
| `filesystem` | PASS | 5,203.6 | 13,561.3 | 1,092.0 | `Psi 04` 1,171.6 ms (22.5%), `Psi 06` 720.5 ms (13.8%), `Psi 05` 717.2 ms (13.8%) |
| `compiler_snapshot` | PASS | 1,153.7 | 5,776.1 | 662.6 | `Psi 06` 443.2 ms (38.4%), `Psi 03` 157.9 ms (13.7%), `Psi 02` 154.6 ms (13.4%) |
| `numerical` | PASS | 3,274.8 | 7,284.8 | 818.0 | `Psi 06` 308.4 ms (9.4%), `Psi 02` 305.2 ms (9.3%), `Psi 04` 285.6 ms (8.7%) |
| `proof_heavy` | PASS | 2,421.0 | 5,265.9 | 687.1 | `Psi 06` 309.0 ms (12.8%), `Psi 04` 233.8 ms (9.7%), `Psi 03` 111.4 ms (4.6%) |
| `generics_heavy` | PASS | 876.4 | 2,287.9 | 435.6 | `Psi 04` 239.5 ms (27.3%), `Psi 06` 209.4 ms (23.9%), `Psi 03` 100.2 ms (11.4%) |
| `codegen_heavy` | PASS | 3,352.5 | 7,986.0 | 833.5 | `Psi 06` 427.9 ms (12.8%), `Psi 02` 290.7 ms (8.7%), `Psi 04` 281.9 ms (8.4%) |
| `scale_files_1x` | PASS | 757.6 | 1,543.3 | 381.5 | `Psi 04` 234.1 ms (30.9%), `Psi 06` 114.4 ms (15.1%), `Psi 03` 101.5 ms (13.4%) |
| `scale_files_4x` | PASS | 762.0 | 1,554.4 | 381.7 | `Psi 04` 227.9 ms (29.9%), `Psi 06` 105.2 ms (13.8%), `Psi 03` 103.0 ms (13.5%) |
| `scale_files_16x` | PASS | 740.2 | 1,549.3 | 374.3 | `Psi 04` 236.3 ms (31.9%), `Psi 06` 109.0 ms (14.7%), `Psi 03` 101.8 ms (13.8%) |
| `scale_joins_1x` | PASS | 711.1 | 1,265.1 | 357.6 | `Psi 04` 234.7 ms (33.0%), `Psi 03` 101.9 ms (14.3%), `Psi 02` 95.7 ms (13.5%) |
| `scale_joins_4x` | PASS | 730.4 | 1,480.1 | 415.6 | `Psi 04` 237.2 ms (32.5%), `Psi 03` 96.3 ms (13.2%), `Psi 02` 92.2 ms (12.6%) |
| `scale_joins_16x` | PASS | 833.4 | 2,576.4 | 523.2 | `Psi 04` 229.3 ms (27.5%), `Psi 06` 140.0 ms (16.8%), `Psi 03` 98.7 ms (11.8%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.5 -> 14.5 ms`, **9.1x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills) and `Native 02: lower` (`0.7 -> 4.2 ms`, **5.6x**). `Native 04: legalize` (`3.6x`), `Native 05: select` (`3.2x`), and `Native/emit` (`8.8 -> 41.4 ms`, `4.6x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 177.0 | 183.2 | 2.2 | 144.5 | **350.4 MiB/s** (70.0 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 110.7 | 123.5 | 6.1 | — | **560.2 MiB/s** (180.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 225.4 | 232.7 | 1.7 | 48.3 | **28.3 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 70.3 | 76.6 | 1.7 | 48.3 | **36.3 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 77.2 | 82.4 | 1.7 | 48.3 | **66.2 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 227.1 | 235.0 | 1.7 | 48.3 | **45.0 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **62.5% (0.62x)** of Rust `Psi 00`'s byte throughput (`350.4` vs `560.2 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
