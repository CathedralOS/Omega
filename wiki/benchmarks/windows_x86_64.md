# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `24dc7dba30f`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `2712835e76b533ee2a867c45fba8dc1d52896ff9dc3ccc65dab293e00818fe13` (`169,294,848` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `afccd588e05623263838ff65250bf6d2017b9f9ddf2a180456b922c97dcc7c1c` (`lexing_lexer_timing`, `2,564,096` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 56s` (`356.2 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 484.5 | 515.6 | 283.3 | `Psi 05` 26.0 ms (5.4%), `Psi 06` 23.9 ms (4.9%), `Psi 02` 23.7 ms (4.9%) |
| `filesystem` | PASS | 3,696.2 | 10,203.1 | 924.8 | `Psi 04` 792.8 ms (21.4%), `Psi 05` 630.3 ms (17.1%), `Psi 06` 448.6 ms (12.1%) |
| `compiler_snapshot` | PASS | 1,051.2 | 4,781.2 | 477.9 | `Psi 06` 252.4 ms (24.0%), `Psi 05` 131.9 ms (12.5%), `Psi 02` 114.2 ms (10.9%) |
| `numerical` | PASS | 1,826.8 | 5,031.2 | 621.4 | `Psi 06` 181.8 ms (10.0%), `Psi 05` 168.0 ms (9.2%), `Psi 04` 85.7 ms (4.7%) |
| `proof_heavy` | PASS | 1,035.7 | 2,093.8 | 429.1 | `Psi 06` 102.9 ms (9.9%), `Psi 05` 53.1 ms (5.1%), `Psi 02` 31.9 ms (3.1%) |
| `generics_heavy` | PASS | 592.1 | 1,125.0 | 324.6 | `Psi 06` 73.2 ms (12.4%), `Psi 05` 40.3 ms (6.8%), `Psi 02` 26.8 ms (4.5%) |
| `codegen_heavy` | PASS | 1,733.1 | 4,500.0 | 594.4 | `Psi 06` 188.7 ms (10.9%), `Psi 05` 152.9 ms (8.8%), `Psi 04` 80.5 ms (4.6%) |
| `scale_files_1x` | PASS | 546.5 | 968.8 | 305.0 | `Psi 06` 75.6 ms (13.8%), `Psi 05` 27.7 ms (5.1%), `Psi 02` 26.3 ms (4.8%) |
| `scale_files_4x` | PASS | 540.3 | 656.2 | 311.3 | `Psi 06` 75.3 ms (13.9%), `Psi 05` 26.9 ms (5.0%), `Psi 02` 25.8 ms (4.8%) |
| `scale_files_16x` | PASS | 549.7 | 781.2 | 308.0 | `Psi 06` 75.4 ms (13.7%), `Psi 05` 26.7 ms (4.9%), `Psi 02` 25.5 ms (4.6%) |
| `scale_joins_1x` | PASS | 534.1 | 671.9 | 291.5 | `Psi 06` 49.3 ms (9.2%), `Psi 05` 27.4 ms (5.1%), `Psi 02` 25.7 ms (4.8%) |
| `scale_joins_4x` | PASS | 538.2 | 718.8 | 324.4 | `Psi 06` 52.6 ms (9.8%), `Psi 05` 28.9 ms (5.4%), `Psi 02` 24.9 ms (4.6%) |
| `scale_joins_16x` | PASS | 705.7 | 1,703.1 | 463.5 | `Psi 06` 140.6 ms (19.9%), `Psi 05` 29.1 ms (4.1%), `Psi 02` 25.5 ms (3.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.8 -> 3.3 -> 9.7 ms`, `1.8x -> 2.9x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 105.9 | 159.6 | 4.3 | 117.5 | **585.8 MiB/s** (117.1 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 67.7 | 157.6 | 7.7 | 2,504.0 | **915.7 MiB/s** (295.0 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 44.3 | 96.6 | 3.5 | 9.5 | **144.3 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 33.7 | 86.5 | 3.5 | 10.0 | **75.8 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 63.1 | 117.9 | 3.5 | 9.5 | **81.0 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.1 | 57.1 | 3.5 | 9.5 | **2,478.8 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 55.2 | 3.5 | 21.0 | **4,348.1 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **63.9% (0.64x)** of Rust `Psi 00`'s byte throughput (`585.8` vs `915.7 MiB/s` on 65.07 MB after `#10700` pushed Rust `Psi 00` up +50% from 611.2 MiB/s) at `4.3 MiB` vs `7.7 MiB` peak RSS and `117.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, built with `omega.exe` at `24dc7dba30f`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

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

# 3. Collect suite/v1 + runtime/v1 + Squalr JSON into dashboard data and validate
mbx xtask bench collect `
  --omega target\release\omega.exe `
  --data-file wiki\benchmarks\data\windows_x86_64--intel-i9-12900k-16c-128g.json `
  --compile-tsv build\bench-out\suite_build.tsv `
  --runtime-tsv build\bench-out\runtime.tsv `
  --app-json <path-to-squalr_app.json> `
  --build-wall-s 356.2
```
