# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `61f20339727`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `17f789a5409461013186a8b9826c7c7819fefd6edb875e3a2484be1beb6021fe` (`169,467,904` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `cc4744b933fd413a68a832cb5c5e2aadd772f009f532f63b4a785bad978ed4d0` (`lexing_lexer_timing`, `2,650,624` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `3m 06s` (`186.0 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 545.5 | 828.1 | 276.3 | `Psi 05` 29.2 ms (5.4%), `Psi 06` 27.1 ms (5.0%), `Psi 02` 23.9 ms (4.4%) |
| `filesystem` | PASS | 4,058.3 | 11,031.2 | 928.1 | `Psi 04` 870.3 ms (21.4%), `Psi 05` 703.4 ms (17.3%), `Psi 06` 457.0 ms (11.3%) |
| `compiler_snapshot` | PASS | 1,242.2 | 5,593.8 | 500.3 | `Psi 06` 376.0 ms (30.3%), `Psi 05` 145.3 ms (11.7%), `Psi 02` 120.6 ms (9.7%) |
| `numerical` | PASS | 1,986.5 | 5,640.6 | 630.5 | `Psi 06` 258.6 ms (13.0%), `Psi 05` 178.1 ms (9.0%), `Psi 04` 84.4 ms (4.2%) |
| `proof_heavy` | PASS | 1,118.4 | 2,250.0 | 436.5 | `Psi 06` 124.0 ms (11.1%), `Psi 05` 64.6 ms (5.8%), `Psi 02` 32.7 ms (2.9%) |
| `generics_heavy` | PASS | 631.8 | 1,562.5 | 379.6 | `Psi 06` 87.5 ms (13.8%), `Psi 05` 44.1 ms (7.0%), `Psi 02` 28.1 ms (4.4%) |
| `codegen_heavy` | PASS | 1,938.2 | 5,625.0 | 626.8 | `Psi 06` 265.4 ms (13.7%), `Psi 05` 181.0 ms (9.3%), `Psi 04` 83.8 ms (4.3%) |
| `scale_files_1x` | PASS | 598.9 | 687.5 | 327.6 | `Psi 06` 87.3 ms (14.6%), `Psi 05` 31.7 ms (5.3%), `Psi 02` 28.7 ms (4.8%) |
| `scale_files_4x` | PASS | 601.9 | 937.5 | 321.0 | `Psi 06` 88.8 ms (14.8%), `Psi 05` 30.6 ms (5.1%), `Psi 02` 28.1 ms (4.7%) |
| `scale_files_16x` | PASS | 629.2 | 1,203.1 | 330.5 | `Psi 06` 85.9 ms (13.7%), `Psi 05` 30.4 ms (4.8%), `Psi 02` 28.0 ms (4.5%) |
| `scale_joins_1x` | PASS | 555.7 | 703.1 | 288.3 | `Psi 06` 58.9 ms (10.6%), `Psi 05` 29.5 ms (5.3%), `Psi 02` 25.9 ms (4.7%) |
| `scale_joins_4x` | PASS | 578.7 | 656.2 | 345.7 | `Psi 06` 56.5 ms (9.8%), `Psi 05` 32.5 ms (5.6%), `Psi 02` 26.1 ms (4.5%) |
| `scale_joins_16x` | PASS | 765.2 | 2,390.6 | 482.3 | `Psi 06` 156.5 ms (20.5%), `Psi 05` 33.6 ms (4.4%), `Psi 02` 26.5 ms (3.5%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.7 -> 3.3 -> 10.0 ms`, `1.9x -> 3.0x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 105.0 | 166.4 | 4.3 | 117.5 | **590.8 MiB/s** (118.1 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 120.1 | 227.4 | 8.0 | 2,588.5 | **516.3 MiB/s** (166.3 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 45.0 | 111.2 | 3.5 | 9.5 | **142.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 33.9 | 94.2 | 3.5 | 10.0 | **75.4 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 60.4 | 116.8 | 3.5 | 9.5 | **84.7 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.1 | 86.9 | 3.5 | 9.5 | **2,484.8 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 84.9 | 3.5 | 21.0 | **4,316.1 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **114.4% (1.14x)** of Rust `Psi 00`'s byte throughput (`590.8` vs `516.3 MiB/s` on 65.07 MB) at `4.3 MiB` vs `8.0 MiB` peak RSS and `117.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, built with `omega.exe` at `61f20339727`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `8.1 s` (Omega `omega --target windows_x86_64`) vs `44.7 s` (Rust clean `CARGO_TARGET_DIR`, `cargo +nightly-2026-02-07 build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **5.5x** faster
- **Native PE binary size:** `76.0 KiB` (`77,824` bytes) vs `980.0 KiB` (`1,003,520` bytes) — **12.9x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `3.9 MiB` vs `4.8 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,083.5** | 2,740.4 | 112.5% | 32.4 | 36.5 | `336097170023527205` |
| Byte Array Masked | BIT-EXACT | 7,680 | **646.7** | 562.7 | 114.9% | 46.4 | 53.3 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,501.5** | 3,029.0 | 115.6% | 28.6 | 33.0 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **12,413.7** | 11,678.0 | 106.3% | 8.1 | 8.6 | `15672750662771237669` |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,046.7** | 1,142.0 | 91.7% | 122.3 | 112.1 | `14117460274232697637` |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **21,811.0** | 14,445.8 | 151.0% | 5.9 | 8.9 | `5858831575567069989` |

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
  --build-wall-s 186.0
```
