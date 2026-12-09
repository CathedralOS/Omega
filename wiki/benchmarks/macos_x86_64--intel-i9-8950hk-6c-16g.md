# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr app
benchmark measurements for `macos_x86_64` on Intel Core i9-8950HK. Overwrite
this file in place when refreshing measurements on this machine; Git history
keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `b4cffeaedb0`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `6a1a08021561f0c1645b0ca18f6dbb560bcd0ab15b5b5fb6a48a842f576154fe` (`153,652,736` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `5874e1f17add4e5a12e56d267c0b62f1fdec144022e66d6358f834497e3cbec2` (`lexing_lexer_timing`, `2,790,912` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `29m 24s` (`1,764.0 s`, `mbx build --release -p omega`, 147 crate misses / 0 hits)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3 stage runs).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 1,402.1 | 2,164.3 | 249.8 | `open_execute_build` 324.2 ms (23.1%), `Psi 05` 124.0 ms (8.8%), `Psi 06` 114.2 ms (8.1%) |
| `filesystem` | PASS | 12,229.7 | 40,425.4 | 910.3 | `Psi 04` 3,098.9 ms (25.3%), `Psi 05` 2,705.8 ms (22.1%), `Psi 06` 2,324.1 ms (19.0%) |
| `compiler_snapshot` | PASS | 4,586.8 | 21,494.0 | 437.3 | `Psi 06` 1,846.2 ms (40.3%), `Psi 05` 497.4 ms (10.8%), `Psi 02` 487.7 ms (10.6%) |
| `numerical` | PASS | 5,966.7 | 19,126.4 | 619.9 | `Psi 06` 1,305.1 ms (21.9%), `Psi 05` 692.3 ms (11.6%), `open_execute_build` 516.3 ms (8.7%) |
| `proof_heavy` | PASS | 2,778.7 | 7,333.1 | 404.2 | `Psi 06` 533.9 ms (19.2%), `open_execute_build` 490.8 ms (17.7%), `open_dep_handoff` 277.6 ms (10.0%) |
| `generics_heavy` | PASS | 1,943.8 | 5,141.7 | 334.9 | `Psi 06` 411.7 ms (21.2%), `open_execute_build` 336.2 ms (17.3%), `Psi 05` 176.4 ms (9.1%) |
| `codegen_heavy` | PASS | 5,960.9 | 21,346.5 | 606.0 | `Psi 06` 1,566.6 ms (26.3%), `Psi 05` 700.8 ms (11.8%), `open_execute_build` 499.6 ms (8.4%) |
| `scale_files_1x` | PASS | 1,591.9 | 2,952.1 | 288.6 | `open_execute_build` 311.8 ms (19.6%), `Psi 06` 292.9 ms (18.4%), `Psi 05` 122.0 ms (7.7%) |
| `scale_files_4x` | PASS | 1,726.0 | 3,104.9 | 287.7 | `open_execute_build` 334.8 ms (19.4%), `Psi 06` 317.3 ms (18.4%), `Psi 05` 114.5 ms (6.6%) |
| `scale_files_16x` | PASS | 1,628.8 | 2,982.1 | 285.1 | `open_execute_build` 351.9 ms (21.6%), `Psi 06` 286.5 ms (17.6%), `Psi 05` 119.4 ms (7.3%) |
| `scale_joins_1x` | PASS | 1,555.4 | 2,364.8 | 271.6 | `open_execute_build` 333.6 ms (21.4%), `Psi 06` 185.9 ms (12.0%), `Psi 05` 116.9 ms (7.5%) |
| `scale_joins_4x` | PASS | 1,565.6 | 3,082.8 | 295.7 | `open_execute_build` 340.6 ms (21.8%), `Psi 06` 222.2 ms (14.2%), `Psi 05` 119.8 ms (7.7%) |
| `scale_joins_16x` | PASS | 2,332.1 | 7,397.2 | 438.7 | `Psi 06` 735.9 ms (31.6%), `open_execute_build` 331.9 ms (14.2%), `Psi 05` 143.1 ms (6.1%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`; both prior `5.0x` flags at `b5b54c2bcc8` cleared).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`, `Psi exit 0`) on small inputs before timing and matched `macos_arm64` and `i9-9880H` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 263.3 | 278.9 | 1.0 | 113.0 | **235.6 MiB/s** (47.1 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 336.4 | 379.8 | 3.5 | 2,725.5 | **184.4 MiB/s** (59.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 117.7 | 127.7 | 0.6 | 20.3 | **54.3 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 82.0 | 94.3 | 0.6 | 20.3 | **31.2 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 129.3 | 139.0 | 0.6 | 20.3 | **39.5 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 11.5 | 22.4 | 0.6 | 20.3 | **883.2 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.8 | 12.2 | 0.6 | 28.4 | **2,215.2 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **127.7% (1.27x)** of Rust `Psi 00`'s byte throughput (`235.6` vs `184.4 MiB/s` on 65.07 MB, up from `90.5%` / `156.9 MiB/s` at `b5b54c2bcc8`) at 1.0 MiB vs 3.5 MiB peak RSS and 113.0 KiB vs 2,725.5 KiB binary size. (Rust counts whitespace/comment tokens separately.)
- **SIMD & DSP recovery vs. `b5b54c2bcc8`:** `simd` recovered from `225.3 ms` (`45.4 M lanes/s`) to `11.5 ms` (**883.2 M lanes/s**, **19.5x faster** and +24.2% above `c5095864ec1`'s `711.3 M lanes/s`), and `prism_dsp` recovered from `23.2 ms` (`176.0 M ops/s`, `40.5 KiB`) to `1.8 ms` (**2,215.2 M ops/s**, `28.4 KiB`, **12.6x faster**).
- **Proof-checking wins vs. `b5b54c2bcc8`:** `proof_heavy` `Psi 06` dropped `1,202.4 -> 533.9 ms` (-55.6%; total wall `3,305.8 -> 2,778.7 ms`, -15.9%; CPU `9,169.3 -> 7,333.1 ms`, -20.0%), `generics_heavy` `Psi 06` dropped `656.5 -> 411.7 ms` (-37.3%; wall `2,208.8 -> 1,943.8 ms`, -12.0%), `compiler_snapshot` wall dropped `4,820.7 -> 4,586.8 ms` (-4.9%), and `filesystem` `Psi 06` dropped `2,638.7 -> 2,324.1 ms` (-11.9%).

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust — carried forward from `ac77d0bb331`)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `macos_x86_64` in both Omega (`Squalr-Omega` at `0368a81`, compiled with `omega` at `ac77d0bb331`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `16.1 s` (Omega `omega build` on `squalr_bench_omega`) vs `59.0 s` (Rust clean `CARGO_TARGET_DIR`, `cargo build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **3.7x** faster
- **Native Mach-O binary size:** `262.2 KiB` (`268,544` bytes) vs `2,399.2 KiB` (`2,456,796` bytes) — **9.1x** smaller
- **Peak RSS (`/usr/bin/time -l`):** `3.6 MiB` vs `1.7 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array (Boyer-Moore) | BIT-EXACT | 25,600 | **103.5** | 506.3 | 20.4% | 965.9 | 197.5 | `5791667750963405605` |
| Byte Array (Masked) | BIT-EXACT | 7,680 | **17.2** | 59.2 | 29.1% | 1,740.9 | 506.9 | `309696602952549157` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **140.8** | 1,371.6 | 10.3% | 710.4 | 72.9 | `14904483589597504293` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **162.2** | 4,320.8 | 3.8% | 616.4 | 23.1 | `14904483589597504293` |
| Pointer Scan (Binary, 128 ranges) | BIT-EXACT | 32,768 | **29.8** | 593.5 | 5.0% | 4,298.6 | 215.7 | `7151474169212969765` |
| Pointer Scan (Linear, 4 ranges) | BIT-EXACT | 1,024 | **46.8** | 3,536.2 | 1.3% | 2,734.0 | 36.2 | `6232865680022020901` |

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
  --run-program-timeout 300000 \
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
