# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr app
benchmark measurements for `macos_x86_64` on Intel Core i9-8950HK. Overwrite
this file in place when refreshing measurements on this machine; Git history
keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `ec1079dae3b`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `238710fc5ec3fe39db6b34246e705ca96ddd3707e0d14189f310dfc59d3743f0` (`153,956,016` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `ec1852121b1acc18b2424b465d28c5b9f5726eed22cefe4d49192bd8834bbf66` (`lexing_lexer_timing`, `2,705,944` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `28m 35s` (`1,715.0 s`, `mbx build --release -p omega`, 169 crate misses / 0 hits)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3 stage runs).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 1,329.9 | 1,975.1 | 253.1 | `open_execute_build` 316.3 ms (23.8%), `Psi 05` 120.5 ms (9.1%), `Psi 06` 97.2 ms (7.3%) |
| `filesystem` | PASS | 11,332.4 | 34,211.7 | 916.2 | `Psi 04` 2,908.5 ms (25.7%), `Psi 05` 2,561.2 ms (22.6%), `Psi 06` 1,868.3 ms (16.5%) |
| `compiler_snapshot` | PASS | 3,939.7 | 17,352.0 | 405.3 | `Psi 06` 1,291.6 ms (32.8%), `Psi 05` 498.8 ms (12.7%), `Psi 02` 464.5 ms (11.8%) |
| `numerical` | PASS | 5,244.2 | 15,313.8 | 594.2 | `Psi 06` 832.5 ms (15.9%), `Psi 05` 638.4 ms (12.2%), `open_execute_build` 428.2 ms (8.2%) |
| `proof_heavy` | PASS | 2,250.7 | 5,450.4 | 389.5 | `Psi 06` 425.6 ms (18.9%), `open_execute_build` 422.2 ms (18.8%), `open_dep_handoff` 238.1 ms (10.6%) |
| `generics_heavy` | PASS | 1,480.5 | 3,316.9 | 283.7 | `open_execute_build` 299.3 ms (20.2%), `Psi 06` 237.3 ms (16.0%), `Psi 05` 143.7 ms (9.7%) |
| `codegen_heavy` | PASS | 4,862.3 | 15,683.1 | 588.2 | `Psi 06` 978.9 ms (20.1%), `Psi 05` 572.6 ms (11.8%), `open_execute_build` 435.0 ms (8.9%) |
| `scale_files_1x` | PASS | 1,987.8 | 3,161.2 | 273.7 | `open_execute_build` 365.3 ms (18.4%), `Psi 06` 266.3 ms (13.4%), `Psi 05` 118.7 ms (6.0%) |
| `scale_files_4x` | PASS | 1,570.8 | 2,467.3 | 267.9 | `open_execute_build` 290.7 ms (18.5%), `Psi 06` 226.6 ms (14.4%), `Psi 05` 85.8 ms (5.5%) |
| `scale_files_16x` | PASS | 1,576.2 | 2,608.8 | 275.6 | `open_execute_build` 316.8 ms (20.1%), `Psi 06` 257.5 ms (16.3%), `Psi 05` 115.5 ms (7.3%) |
| `scale_joins_1x` | PASS | 1,397.0 | 2,073.0 | 260.3 | `open_execute_build` 318.4 ms (22.8%), `Psi 06` 179.1 ms (12.8%), `Psi 05` 121.7 ms (8.7%) |
| `scale_joins_4x` | PASS | 1,528.0 | 2,711.3 | 278.1 | `open_execute_build` 343.1 ms (22.5%), `Psi 06` 168.7 ms (11.0%), `Psi 05` 109.1 ms (7.1%) |
| `scale_joins_16x` | PASS | 2,054.6 | 5,845.9 | 400.7 | `Psi 06` 592.5 ms (28.8%), `open_execute_build` 333.8 ms (16.2%), `Psi 05` 123.1 ms (6.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins`: 1 flag (`Product` `Native 02: lower (psi -> abstract)` grew `0.7 -> 1.3 -> 9.5 ms`, `6.8x` on `4x -> 16x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`, `Psi exit 0`) on small inputs before timing and matched `macos_arm64` and `i9-9880H` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 257.1 | 275.5 | 1.0 | 113.0 | **241.3 MiB/s** (48.2 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 290.6 | 334.9 | 3.4 | 2,642.5 | **213.4 MiB/s** (68.7 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 113.1 | 124.1 | 0.6 | 20.3 | **56.5 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 84.6 | 95.1 | 0.6 | 20.3 | **30.2 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 123.6 | 135.9 | 0.6 | 20.3 | **41.4 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 11.3 | 21.5 | 0.6 | 20.3 | **902.6 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.7 | 13.3 | 0.6 | 28.4 | **2,286.9 M ops/s** | `11857269905083354669` |

- **Lexer parity:** Even after Rust `Psi 00` adopted the two-stage in-register SIMD bitmask scanner (`#10689`, climbing `184.4 -> 213.4 MiB/s`), `omega_lexer` reaches **113.0% (1.13x)** of Rust `Psi 00`'s byte throughput (`241.3` vs `213.4 MiB/s` on 65.07 MB) at 1.0 MiB vs 3.4 MiB peak RSS and 113.0 KiB vs 2,642.5 KiB binary size. (Rust counts whitespace/comment tokens separately.)
- **Compile throughput wins vs. `b4cffeaedb0`:** `generics_heavy` wall dropped `1,943.8 -> 1,480.5 ms` (**-23.8%**, `Psi 06` `-42.4%`), `proof_heavy` `2,778.7 -> 2,250.7 ms` (**-19.0%**, CPU `-25.7%`), `codegen_heavy` `5,960.9 -> 4,862.3 ms` (**-18.4%**, `Psi 06` `-37.5%`), `compiler_snapshot` `4,586.8 -> 3,939.7 ms` (**-14.1%**, `Psi 06` `-30.0%`), `numerical` `5,966.7 -> 5,244.2 ms` (**-12.1%**, `Psi 06` `-36.2%`), `scale_joins_16x` `2,332.1 -> 2,054.6 ms` (**-11.9%**), and `filesystem` `12,229.7 -> 11,332.4 ms` (**-7.3%**, `Psi 06` `-19.6%`).
- **Runtime kernels vs. `b4cffeaedb0`:** `omega_lexer` `235.6 -> 241.3 MiB/s` (+2.4%), `simd` `883.2 -> 902.6 M lanes/s` (+2.2%), `prism_dsp` `2,215.2 -> 2,286.9 M ops/s` (+3.2%), `numerical` `54.3 -> 56.5 M steps/s` (+4.1%), `call_heavy` `39.5 -> 41.4 M dispatches/s` (+4.8%).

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
for kernel in omega_lexer numerical aggregate_memory call_heavy simd prism_dsp; do
  target/release/omega build --build-dir "build/bench-out/build_$kernel" "tools/bench/runtime/$kernel/build.omg" < /dev/null
  cp "build/bench-out/build_$kernel/omega-program" "build/bench-out/bins/bench_runtime_$kernel"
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
