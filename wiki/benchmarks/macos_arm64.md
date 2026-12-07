# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `04af05d31ce`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `5cf42dfaa504b67babd1bab962619751f35add50fb7be8dd1145cffe06de5ce3` (`171,213,888` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `77116ae0b5a9ae1d47f92144fe9c5be98606622267cc196a15ed91ef16d4ed01` (`lexing_lexer_timing`, `3,326,112` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `193.0 s` (full 159-crate `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 689.7 | 1,151.5 | 350.0 | `Psi 04` 222.8 ms (32.3%), `Psi 03` 98.5 ms (14.3%), `Psi 02` 82.2 ms (11.9%) |
| `filesystem` | PASS | 5,096.9 | 14,281.2 | 1,093.3 | `Psi 04` 1,190.9 ms (23.4%), `Psi 05` 699.9 ms (13.7%), `Psi 06` 670.5 ms (13.2%) |
| `compiler_snapshot` | PASS | 1,184.1 | 6,044.9 | 652.4 | `Psi 06` 455.7 ms (38.5%), `Psi 03` 156.6 ms (13.2%), `Psi 02` 144.8 ms (12.2%) |
| `numerical` | PASS | 3,120.9 | 7,072.6 | 821.5 | `Psi 06` 305.4 ms (9.8%), `Psi 04` 273.5 ms (8.8%), `Psi 02` 271.4 ms (8.7%) |
| `proof_heavy` | PASS | 2,301.5 | 5,087.2 | 677.1 | `Psi 06` 289.0 ms (12.6%), `Psi 04` 224.4 ms (9.8%), `Psi 03` 111.5 ms (4.8%) |
| `generics_heavy` | PASS | 835.5 | 2,211.5 | 429.9 | `Psi 04` 233.6 ms (28.0%), `Psi 06` 186.3 ms (22.3%), `Psi 03` 98.8 ms (11.8%) |
| `codegen_heavy` | PASS | 3,171.5 | 7,946.7 | 814.7 | `Psi 06` 414.6 ms (13.1%), `Psi 04` 274.0 ms (8.6%), `Psi 02` 265.2 ms (8.4%) |
| `scale_files_1x` | PASS | 711.3 | 1,494.0 | 378.2 | `Psi 04` 228.8 ms (32.2%), `Psi 06` 112.9 ms (15.9%), `Psi 03` 100.3 ms (14.1%) |
| `scale_files_4x` | PASS | 724.2 | 1,515.2 | 391.2 | `Psi 04` 218.0 ms (30.1%), `Psi 06` 111.3 ms (15.4%), `Psi 03` 99.1 ms (13.7%) |
| `scale_files_16x` | PASS | 719.6 | 1,513.3 | 384.8 | `Psi 04` 221.7 ms (30.8%), `Psi 06` 105.3 ms (14.6%), `Psi 03` 97.3 ms (13.5%) |
| `scale_joins_1x` | PASS | 680.1 | 1,223.3 | 366.3 | `Psi 04` 220.9 ms (32.5%), `Psi 03` 96.7 ms (14.2%), `Psi 02` 81.8 ms (12.0%) |
| `scale_joins_4x` | PASS | 698.0 | 1,435.1 | 410.0 | `Psi 04` 235.4 ms (33.7%), `Psi 03` 99.2 ms (14.2%), `Psi 06` 89.7 ms (12.9%) |
| `scale_joins_16x` | PASS | 797.8 | 2,492.3 | 529.1 | `Psi 04` 224.2 ms (28.1%), `Psi 06` 140.7 ms (17.6%), `Psi 03` 102.1 ms (12.8%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`1.6 -> 15.0 ms`, **8.8x**; crosses the 26-GPR hardware register limit from 0 spills to 44 spills) and `Native 02: lower` (`0.7 -> 4.1 ms`, **5.4x**). `Native 04: legalize` (`3.2x`), `Native 05: select` (`4.1x`), and `Native/emit` (`9.1 -> 42.3 ms`, `4.6x`) stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 153.0 | 160.9 | 2.2 | 128.4 | **405.3 MiB/s** (81.0 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 112.9 | 129.4 | 6.1 | — | **549.4 MiB/s** (176.9 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 70.8 | 78.8 | 1.7 | 48.3 | **90.2 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 35.2 | 42.7 | 1.7 | 48.3 | **72.6 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 56.8 | 64.9 | 1.7 | 48.3 | **90.1 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 39.3 | 45.2 | 1.7 | 48.3 | **260.4 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **73.7% (0.73x)** of Rust `Psi 00`'s byte throughput (`405.3` vs `549.4 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
