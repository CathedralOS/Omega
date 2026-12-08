# `macos_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `9eff257f844`
- **Host:** Intel Core i9-9880H @ 2.30GHz (8 cores / 16 threads, 16 GiB RAM), macOS 15.8.1 (Build `24H32`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `53bc065d17502f75d99709b42cdf1f34341691f4fa706f65515404dd1e7687f6` (`183,076,720` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `7f4c8d23085465868fc1ac1214fcf876c5589fc7a260c073ac125e41470127d7` (`lexing_lexer_timing`, `3,495,368` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `13m 02s` (`781.8 s`, `mbx build --release -p omega`, `0` cache hits / `139` misses)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 1,930.7 | 3,361.4 | 338.2 | `Psi 04` 723.9 ms (37.5%), `Psi 03` 398.4 ms (20.6%), `Psi 02` 297.8 ms (15.4%) |
| `filesystem` | PASS | 16,504.7 | 57,917.9 | 1,095.2 | `Psi 04` 4,132.8 ms (25.0%), `Psi 06` 2,724.3 ms (16.5%), `Psi 05` 2,197.9 ms (13.3%) |
| `compiler_snapshot` | PASS | 4,305.2 | 28,460.8 | 663.1 | `Psi 06` 1,969.9 ms (45.8%), `Psi 02` 519.3 ms (12.1%), `Psi 03` 501.1 ms (11.6%) |
| `numerical` | PASS | 10,448.7 | 28,942.6 | 821.5 | `Psi 06` 1,142.4 ms (10.9%), `Psi 04` 927.7 ms (8.9%), `Psi 02` 882.9 ms (8.4%) |
| `proof_heavy` | PASS | 7,765.1 | 19,498.8 | 674.1 | `Psi 06` 901.6 ms (11.6%), `Psi 04` 698.4 ms (9.0%), `Psi 03` 479.7 ms (6.2%) |
| `generics_heavy` | PASS | 2,800.7 | 9,515.1 | 426.2 | `Psi 04` 984.4 ms (35.1%), `Psi 06` 533.7 ms (19.1%), `Psi 03` 316.7 ms (11.3%) |
| `codegen_heavy` | PASS | 10,659.9 | 32,755.3 | 805.1 | `Psi 06` 1,310.3 ms (12.3%), `Psi 02` 853.6 ms (8.0%), `Psi 05` 843.8 ms (7.9%) |
| `scale_files_1x` | PASS | 2,345.2 | 4,773.7 | 369.5 | `Psi 04` 766.2 ms (32.7%), `Psi 06` 411.2 ms (17.5%), `Psi 03` 331.4 ms (14.1%) |
| `scale_files_4x` | PASS | 2,289.8 | 4,644.5 | 370.1 | `Psi 04` 546.6 ms (23.9%), `Psi 03` 451.1 ms (19.7%), `Psi 02` 432.9 ms (18.9%) |
| `scale_files_16x` | PASS | 2,413.6 | 4,938.6 | 365.8 | `Psi 04` 630.1 ms (26.1%), `Psi 06` 507.9 ms (21.0%), `Psi 03` 318.4 ms (13.2%) |
| `scale_joins_1x` | PASS | 2,274.9 | 3,844.1 | 344.4 | `Psi 04` 624.0 ms (27.4%), `Psi 03` 319.9 ms (14.1%), `Psi 06` 305.1 ms (13.4%) |
| `scale_joins_4x` | PASS | 2,308.5 | 4,807.7 | 409.6 | `Psi 04` 953.6 ms (41.3%), `Psi 03` 340.6 ms (14.8%), `Psi 02` 280.4 ms (12.1%) |
| `scale_joins_16x` | PASS | 2,841.7 | 9,998.5 | 529.8 | `Psi 04` 587.5 ms (20.7%), `Psi 06` 577.1 ms (20.3%), `Psi 03` 483.2 ms (17.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 07: allocate` (`7.4 -> 61.0 ms`, **8.1x**), `Native 05: select` (`3.0 -> 20.6 ms`, **6.7x**), `Native/emit` (`23.6 -> 138.9 ms`, **5.8x**), `Native 02: lower` (`1.1 -> 6.5 ms`, **5.6x**), `Native 06: optimize` (`0.6 -> 3.3 ms`, **5.1x**). All `1x -> 4x` steps stayed `<= 2.1x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing and matched `macos_arm64` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 358.0 | 372.6 | 1.1 | 145.3 | **173.3 MiB/s** (34.6 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 220.9 | 262.7 | 3.4 | — | **280.8 MiB/s** (90.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 219.6 | 228.2 | 0.6 | 24.4 | **29.1 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 78.5 | 86.5 | 0.6 | 24.4 | **32.5 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 122.3 | 131.0 | 0.6 | 20.3 | **41.8 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 136.5 | 144.7 | 0.6 | 24.4 | **74.9 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 16.1 | 24.5 | 0.6 | 44.5 | **254.1 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **61.7% (0.61x)** of Rust `Psi 00`'s byte throughput (`173.3` vs `280.8 MiB/s` on 65.07 MB) at 1.1 MiB vs 3.4 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
  --run-program-timeout 180000 \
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
  --run-program-timeout 300000 \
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
