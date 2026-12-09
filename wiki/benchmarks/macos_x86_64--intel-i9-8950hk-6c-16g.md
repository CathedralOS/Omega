# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr app
benchmark measurements for `macos_x86_64` on Intel Core i9-8950HK. Overwrite
this file in place when refreshing measurements on this machine; Git history
keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `b5b54c2bcc8`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `969db5364911a8213f05aa24d1e7ae3fffaae64138d034018c7e40408cc6e928` (`153,415,592` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `d1b20e1681214bc2df6cb9c5717218b1aae3a97802232fdaf3de8f39c182476e` (`lexing_lexer_timing`, `2,790,904` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `28m 36s` (`1,716.35 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3 stage runs).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 1,357.0 | 2,169.1 | 251.9 | `open_execute_build` 325.1 ms (24.0%), `Psi 05` 105.9 ms (7.8%), `Psi 02` 103.9 ms (7.7%) |
| `filesystem` | PASS | 12,112.7 | 41,100.4 | 933.5 | `Psi 04` 3,048.1 ms (25.2%), `Psi 06` 2,638.7 ms (21.8%), `Psi 05` 2,583.5 ms (21.3%) |
| `compiler_snapshot` | PASS | 4,820.7 | 22,057.7 | 440.1 | `Psi 06` 1,923.9 ms (39.9%), `product_advisories` 505.1 ms (10.5%), `Psi 05` 491.7 ms (10.2%) |
| `numerical` | PASS | 6,164.7 | 18,980.4 | 596.3 | `Psi 06` 1,312.4 ms (21.3%), `Psi 05` 672.8 ms (10.9%), `open_execute_build` 458.9 ms (7.4%) |
| `proof_heavy` | PASS | 3,305.8 | 9,169.3 | 413.2 | `Psi 06` 1,202.4 ms (36.4%), `open_execute_build` 460.6 ms (13.9%), `open_dep_handoff` 279.1 ms (8.4%) |
| `generics_heavy` | PASS | 2,208.8 | 5,771.8 | 335.9 | `Psi 06` 656.5 ms (29.7%), `open_execute_build` 339.9 ms (15.4%), `Psi 05` 173.5 ms (7.9%) |
| `codegen_heavy` | PASS | 6,155.0 | 21,886.0 | 610.8 | `Psi 06` 1,552.0 ms (25.2%), `Psi 05` 687.3 ms (11.2%), `open_execute_build` 462.4 ms (7.5%) |
| `scale_files_1x` | PASS | 1,646.2 | 3,102.5 | 288.0 | `Psi 06` 324.8 ms (19.7%), `open_execute_build` 303.1 ms (18.4%), `Psi 05` 122.1 ms (7.4%) |
| `scale_files_4x` | PASS | 1,640.0 | 3,001.2 | 286.2 | `Psi 06` 312.7 ms (19.1%), `open_execute_build` 305.2 ms (18.6%), `Psi 05` 114.3 ms (7.0%) |
| `scale_files_16x` | PASS | 1,612.2 | 3,084.1 | 284.8 | `open_execute_build` 318.7 ms (19.8%), `Psi 06` 307.3 ms (19.1%), `nat01_bind` 110.7 ms (6.9%) |
| `scale_joins_1x` | PASS | 1,501.1 | 2,355.1 | 274.4 | `open_execute_build` 329.8 ms (22.0%), `Psi 06` 200.6 ms (13.4%), `nat01_bind` 109.9 ms (7.3%) |
| `scale_joins_4x` | PASS | 1,316.2 | 2,644.0 | 302.9 | `open_execute_build` 275.4 ms (20.9%), `Psi 06` 210.0 ms (16.0%), `Psi 05` 100.0 ms (7.6%) |
| `scale_joins_16x` | PASS | 2,289.0 | 7,355.9 | 415.9 | `Psi 06` 722.1 ms (31.5%), `open_execute_build` 337.1 ms (14.7%), `Psi 05` 127.8 ms (5.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`): `Native 02: lower (psi -> abstract)` (`1.7 -> 9.0 ms`, **5.0x**), `Native 06: optimize (insns -> opt)` (`4.8 -> 24.2 ms`, **5.0x**). The prior `Product/publish: CompletedProductSource` flag (`6.0x` at `c5095864ec1`) cleared.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`, `Psi exit 0`) on small inputs before timing and matched `macos_arm64` and `i9-9880H` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 395.3 | 408.9 | 1.0 | 105.0 | **156.9 MiB/s** (31.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 357.9 | 399.8 | 3.5 | 2,725.4 | **173.3 MiB/s** (55.8 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 112.3 | 120.8 | 0.6 | 20.3 | **56.9 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 85.3 | 94.5 | 0.6 | 20.3 | **30.0 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 133.3 | 142.8 | 0.6 | 20.3 | **38.4 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 225.3 | 233.8 | 0.6 | 20.3 | **45.4 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 23.2 | 35.1 | 0.6 | 40.5 | **176.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **90.5% (0.90x)** of Rust `Psi 00`'s byte throughput (`156.9` vs `173.3 MiB/s` on 65.07 MB) at 1.0 MiB vs 3.5 MiB peak RSS and 105.0 KiB vs 2,725.4 KiB binary size. (Rust counts whitespace/comment tokens separately.)
- **Observed runtime regression vs. `c5095864ec1`:** `simd` dropped from `14.3 ms` (`711.3 M lanes/s`) to `225.3 ms` (`45.4 M lanes/s`, **15.8x slower**), and `prism_dsp` dropped from `1.8 ms` (`2,244.3 M ops/s`, `28.4 KiB`) to `23.2 ms` (`176.0 M ops/s`, `40.5 KiB`, **12.9x slower**). Both still verify exact native/Psi agreement (`AGREE`), pointing to lost SIMD promotion or scalar fallback on `macos_x86_64` to investigate in a follow-up fix.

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
