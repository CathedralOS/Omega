# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr app
benchmark measurements for `macos_x86_64` on Intel Core i9-8950HK. Overwrite
this file in place when refreshing measurements on this machine; Git history
keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `ac77d0bb331`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `c4f1bd6a7da44fdb167510ded0e6e4228d6de511ad83253832bd2af419fbde72` (`182,310,032` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `33606d5eeb7c94872b8411eca08ae21e3b444b3fbf1e0ae165d89a089ddb5a85` (`lexing_lexer_timing`, `3,494,744` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and the Squalr Omega-vs-Rust scan suite ran sequentially with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `27m 32s` (`1,652.0 s`, clean `mbx build --release -p omega`, `0` cache hits / `313` crates compiled locally)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 2,384.0 | 4,221.5 | 303.7 | `Psi 04` 838.1 ms (35.2%), `Psi 03` 394.7 ms (16.6%), `Psi 02` 340.8 ms (14.3%) |
| `filesystem` | PASS | 20,408.9 | 63,535.6 | 1,052.6 | `Psi 04` 4,621.2 ms (22.6%), `Psi 06` 3,350.4 ms (16.4%), `Psi 05` 2,484.2 ms (12.2%) |
| `compiler_snapshot` | PASS | 5,764.4 | 31,409.7 | 615.3 | `Psi 06` 3,160.2 ms (54.8%), `Psi 03` 697.0 ms (12.1%), `Psi 02` 615.4 ms (10.7%) |
| `numerical` | PASS | 12,697.3 | 32,192.1 | 787.3 | `Psi 06` 1,757.8 ms (13.8%), `Psi 04` 1,068.9 ms (8.4%), `Psi 05` 972.4 ms (7.7%) |
| `proof_heavy` | PASS | 9,504.6 | 22,271.0 | 640.1 | `Psi 06` 1,298.3 ms (13.7%), `Psi 04` 889.6 ms (9.4%), `Psi 02` 450.4 ms (4.7%) |
| `generics_heavy` | PASS | 2,919.7 | 6,984.0 | 392.2 | `Psi 06` 911.1 ms (31.2%), `Psi 04` 687.3 ms (23.5%), `Psi 03` 449.5 ms (15.4%) |
| `codegen_heavy` | PASS | 12,873.4 | 36,472.2 | 782.4 | `Psi 06` 2,061.0 ms (16.0%), `Psi 04` 1,109.7 ms (8.6%), `Psi 02` 998.2 ms (7.8%) |
| `scale_files_1x` | PASS | 2,998.7 | 6,018.2 | 340.6 | `Psi 04` 721.4 ms (24.1%), `Psi 03` 442.1 ms (14.7%), `Psi 02` 377.8 ms (12.6%) |
| `scale_files_4x` | PASS | 2,847.8 | 5,509.2 | 338.9 | `Psi 04` 646.6 ms (22.7%), `Psi 06` 532.8 ms (18.7%), `Psi 03` 391.7 ms (13.8%) |
| `scale_files_16x` | PASS | 2,937.2 | 5,595.4 | 351.5 | `Psi 04` 644.1 ms (21.9%), `Psi 06` 566.7 ms (19.3%), `Psi 03` 476.1 ms (16.2%) |
| `scale_joins_1x` | PASS | 2,637.5 | 4,622.8 | 327.5 | `Psi 04` 750.3 ms (28.4%), `Psi 03` 416.9 ms (15.8%), `Psi 02` 360.0 ms (13.6%) |
| `scale_joins_4x` | PASS | 2,993.9 | 6,163.4 | 361.1 | `Psi 04` 683.5 ms (22.8%), `Psi 03` 453.7 ms (15.2%), `Psi 02` 406.4 ms (13.6%) |
| `scale_joins_16x` | PASS | 3,478.8 | 10,053.7 | 485.6 | `Psi 06` 1,375.5 ms (39.5%), `Psi 04` 1,173.9 ms (33.7%), `Psi 03` 509.0 ms (14.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 06: optimize` (`0.9 -> 9.8 ms`, **10.5x**), `Native 07: allocate` (`15.3 -> 138.2 ms`, **8.9x**), `Native 02: lower` (`1.3 -> 11.3 ms`, **8.7x**), `Native 05: select` (`4.2 -> 31.2 ms`, **7.4x**), `Native/emit` (`44.1 -> 279.9 ms`, **6.3x**), and `Native 12: layout` (`1.6 -> 10.3 ms`, **6.0x**). All `1x -> 4x` steps stayed `<= 4.6x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing and matched `macos_arm64` and `i9-9880H` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 352.9 | 366.3 | 1.1 | 137.3 | **175.8 MiB/s** (35.1 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 208.7 | 251.8 | 3.5 | — | **297.3 MiB/s** (95.8 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 233.4 | 242.8 | 0.6 | 24.4 | **27.4 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 89.4 | 98.4 | 0.6 | 24.4 | **28.6 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 117.2 | 126.6 | 0.6 | 20.4 | **43.7 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 144.1 | 153.5 | 0.6 | 20.4 | **71.0 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 17.2 | 26.2 | 0.7 | 44.6 | **237.9 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **59.1% (0.59x)** of Rust `Psi 00`'s byte throughput (`175.8` vs `297.3 MiB/s` on 65.07 MB) at 1.1 MiB vs 3.5 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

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
