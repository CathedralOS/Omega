# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr app
benchmark measurements for `macos_x86_64` on Intel Core i9-8950HK. Overwrite
this file in place when refreshing measurements on this machine; Git history
keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `c5095864ec1`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `45c1e1ccb15830eb91aa60381b0ec95741ca779c72703d57ae6e12df0a0475df` (`152,585,112` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `bcba7045ed6a9e801134d06e1559193d46e44b07c7cfe9d5bd234f95fffb8f8d` (`lexing_lexer_timing`, `2,790,904` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench all` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `29m 46s` (`1,786.25 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3 stage runs).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 1,210.2 | 1,911.2 | 257.6 | `open_execute_build` 271.6 ms (22.4%), `Psi 05` 94.9 ms (7.8%), `nat01_bind` 83.7 ms (6.9%) |
| `filesystem` | PASS | 11,466.4 | 40,826.2 | 922.0 | `Psi 04` 2,887.2 ms (25.2%), `Psi 06` 2,728.6 ms (23.8%), `Psi 05` 2,689.1 ms (23.5%) |
| `compiler_snapshot` | PASS | 4,624.7 | 23,453.9 | 446.1 | `Psi 06` 2,105.6 ms (45.5%), `product_advisories` 542.1 ms (11.7%), `Psi 05` 460.8 ms (10.0%) |
| `numerical` | PASS | 5,645.4 | 17,469.3 | 593.1 | `Psi 06` 1,248.4 ms (22.1%), `Psi 05` 737.4 ms (13.1%), `open_execute_build` 387.4 ms (6.9%) |
| `proof_heavy` | PASS | 3,280.1 | 8,660.1 | 414.1 | `Psi 06` 965.4 ms (29.4%), `open_execute_build` 408.9 ms (12.5%), `Psi 05` 237.9 ms (7.3%) |
| `generics_heavy` | PASS | 1,969.5 | 5,191.7 | 339.4 | `Psi 06` 591.6 ms (30.0%), `open_execute_build` 295.8 ms (15.0%), `Psi 05` 142.7 ms (7.2%) |
| `codegen_heavy` | PASS | 5,722.6 | 20,266.8 | 624.3 | `Psi 06` 1,542.8 ms (27.0%), `Psi 05` 729.7 ms (12.8%), `open_execute_build` 406.3 ms (7.1%) |
| `scale_files_1x` | PASS | 1,450.7 | 2,720.8 | 279.7 | `open_execute_build` 285.3 ms (19.7%), `Psi 06` 263.1 ms (18.1%), `Psi 05` 104.7 ms (7.2%) |
| `scale_files_4x` | PASS | 1,485.0 | 2,785.2 | 288.4 | `open_execute_build` 289.1 ms (19.5%), `Psi 06` 284.3 ms (19.1%), `Psi 05` 96.2 ms (6.5%) |
| `scale_files_16x` | PASS | 1,525.1 | 2,747.5 | 280.2 | `open_execute_build` 316.7 ms (20.8%), `Psi 06` 293.5 ms (19.2%), `Psi 05` 113.7 ms (7.5%) |
| `scale_joins_1x` | PASS | 1,384.8 | 2,111.7 | 272.0 | `open_execute_build` 278.1 ms (20.1%), `Psi 06` 190.6 ms (13.8%), `nat01_bind` 98.3 ms (7.1%) |
| `scale_joins_4x` | PASS | 1,470.9 | 2,843.2 | 305.1 | `open_execute_build` 286.6 ms (19.5%), `Psi 06` 195.8 ms (13.3%), `Psi 05` 95.1 ms (6.5%) |
| `scale_joins_16x` | PASS | 2,070.9 | 6,749.0 | 423.2 | `Psi 06` 695.8 ms (33.6%), `open_execute_build` 276.5 ms (13.4%), `Psi 05` 102.6 ms (5.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`): `Product/publish: CompletedProductSource` (`5.3 -> 32.5 ms`, **6.0x**). All 6 prior native superlinear flags cleared.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`, `Psi exit 0`) on small inputs before timing and matched `macos_arm64` and `i9-9880H` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 351.2 | 366.2 | 1.1 | 109.0 | **176.6 MiB/s** (35.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 274.2 | 313.2 | 3.5 | 2,725.4 | **226.2 MiB/s** (72.8 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 117.0 | 125.1 | 0.6 | 20.3 | **54.6 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 73.6 | 83.4 | 0.6 | 20.3 | **34.7 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 110.5 | 120.6 | 0.6 | 20.3 | **46.2 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 14.3 | 23.2 | 0.6 | 20.3 | **711.3 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.8 | 10.1 | 0.6 | 28.4 | **2,244.3 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **78.0% (0.78x)** of Rust `Psi 00`'s byte throughput (`176.6` vs `226.2 MiB/s` on 65.07 MB) at 1.1 MiB vs 3.5 MiB peak RSS and 109.0 KiB vs 2,725.4 KiB binary size. (Rust counts whitespace/comment tokens separately.)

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
