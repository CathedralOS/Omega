# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `37f9add148a`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `0b06f3449711a303db0d251d0018c05e43e0f26639e515ca3a7a33dec63dbb89` (`169,268,736` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `d6457108aaa47a5b6e6dd834d0d161a9a76fc8a40692873cda3111e94bf0669b` (`lexing_lexer_timing`, `2,564,608` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Squalr carveout is carried forward from `24dc7dba30f`. Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 56s` (`356.2 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 488.1 | 546.9 | 281.0 | `Psi 05` 26.0 ms (5.3%), `Psi 02` 23.2 ms (4.8%), `Psi 06` 22.3 ms (4.6%) |
| `filesystem` | PASS | 3,758.2 | 9,031.2 | 900.2 | `Psi 04` 783.2 ms (20.8%), `Psi 05` 620.3 ms (16.5%), `Psi 06` 440.8 ms (11.7%) |
| `compiler_snapshot` | PASS | 1,062.2 | 5,046.9 | 474.2 | `Psi 06` 249.2 ms (23.5%), `Psi 05` 130.2 ms (12.3%), `Psi 02` 113.6 ms (10.7%) |
| `numerical` | PASS | 1,794.0 | 3,937.5 | 591.4 | `Psi 06` 178.0 ms (9.9%), `Psi 05` 151.8 ms (8.5%), `Psi 04` 90.4 ms (5.0%) |
| `proof_heavy` | PASS | 1,063.6 | 2,140.6 | 419.5 | `Psi 06` 107.6 ms (10.1%), `Psi 05` 53.5 ms (5.0%), `Psi 02` 31.2 ms (2.9%) |
| `generics_heavy` | PASS | 597.0 | 1,015.6 | 323.0 | `Psi 06` 70.1 ms (11.7%), `Psi 05` 41.0 ms (6.9%), `Psi 02` 26.1 ms (4.4%) |
| `codegen_heavy` | PASS | 1,745.0 | 4,234.4 | 587.5 | `Psi 06` 191.0 ms (10.9%), `Psi 05` 164.6 ms (9.4%), `Psi 04` 81.2 ms (4.7%) |
| `scale_files_1x` | PASS | 575.1 | 812.5 | 312.0 | `Psi 06` 79.7 ms (13.9%), `Psi 05` 27.2 ms (4.7%), `Psi 02` 26.5 ms (4.6%) |
| `scale_files_4x` | PASS | 551.2 | 687.5 | 307.9 | `Psi 06` 75.9 ms (13.8%), `Psi 05` 27.0 ms (4.9%), `Psi 02` 26.8 ms (4.9%) |
| `scale_files_16x` | PASS | 551.3 | 796.9 | 306.6 | `Psi 06` 72.4 ms (13.1%), `Psi 05` 28.0 ms (5.1%), `Psi 02` 26.8 ms (4.9%) |
| `scale_joins_1x` | PASS | 529.0 | 625.0 | 293.5 | `Psi 06` 49.7 ms (9.4%), `Psi 05` 27.0 ms (5.1%), `Psi 02` 24.8 ms (4.7%) |
| `scale_joins_4x` | PASS | 538.5 | 578.1 | 316.6 | `Psi 06` 49.8 ms (9.2%), `Psi 05` 30.2 ms (5.6%), `Psi 02` 24.7 ms (4.6%) |
| `scale_joins_16x` | PASS | 714.7 | 1,671.9 | 467.9 | `Psi 06` 135.4 ms (18.9%), `Psi 05` 29.8 ms (4.2%), `Psi 02` 25.9 ms (3.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.8 -> 3.4 -> 8.7 ms`, `1.9x -> 2.6x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 104.3 | 158.3 | 4.3 | 117.5 | **594.8 MiB/s** (118.9 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 68.0 | 155.7 | 7.7 | 2,504.5 | **911.7 MiB/s** (293.7 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 44.4 | 99.7 | 3.5 | 9.5 | **144.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 31.4 | 84.6 | 3.5 | 10.0 | **81.3 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 61.2 | 114.4 | 3.5 | 9.5 | **83.6 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.1 | 57.2 | 3.5 | 9.5 | **2,468.6 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 56.0 | 3.5 | 21.0 | **4,334.3 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **65.2% (0.65x)** of Rust `Psi 00`'s byte throughput (`594.8` vs `911.7 MiB/s` on 65.07 MB) at `4.3 MiB` vs `7.7 MiB` peak RSS and `117.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, measured at `24dc7dba30f`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `6.8 s` (Omega `omega --target windows_x86_64`) vs `25.6 s` (Rust clean `CARGO_TARGET_DIR`, `cargo +nightly-2026-02-07 build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **3.8x** faster
- **Native PE binary size:** `76.0 KiB` (`77,824` bytes) vs `980.0 KiB` (`1,003,520` bytes) — **12.9x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `3.9 MiB` vs `4.8 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,219.1** | 2,732.3 | 117.8% | 31.06 | 36.60 | `336097170023527205` |
| Byte Array Masked | BIT-EXACT | 7,680 | **688.3** | 556.2 | 123.8% | 43.59 | 53.94 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,538.6** | 3,029.8 | 116.8% | 28.26 | 33.01 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **12,708.6** | 11,657.5 | 109.0% | 7.87 | 8.58 | `15672750662771237669` |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,051.7** | 1,152.7 | 91.2% | 121.71 | 111.04 | `14117460274232697637` |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **21,981.0** | 14,621.9 | 150.3% | 5.82 | 8.75 | `5858831575567069989` |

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

```powershell
# Build release compiler and Rust lexer comparator outside timed runs
mbx build --release -p omega
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run

# 1. Cost: suite/v1 (--mode build)
mbx xtask bench suite --mode build --runs 3 --out-dir build\bench-out

# 2. Payoff: runtime/v1 (builds the 6 kernels and runs with the Rust Psi 00 lexer comparator)
mbx xtask bench runtime --runs 5 --out-dir build\bench-out --rust-lexer <path-to-lexing_lexer_timing.exe>

# 3. Collect suite/v1 + runtime/v1 into dashboard data and validate
mbx xtask bench collect `
  --omega target\release\omega.exe `
  --data-file wiki\benchmarks\data\windows_x86_64--intel-i9-12900k-16c-128g.json `
  --compile-tsv build\bench-out\suite_build.tsv `
  --runtime-tsv build\bench-out\runtime.tsv `
  --build-wall-s 356.2
```
