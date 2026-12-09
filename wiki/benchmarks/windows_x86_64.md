# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `fb652cfba7f`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `13efe5e099d45510a0e85129f625b00c09fc406ba2e1f7a90cd4c207d8aa5ad7` (`168,367,104` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `a88f105c40d797a4f29abd01dfafe9938f7837c84be21fa4c604928ec60d3c00` (`lexing_lexer_timing`, `2,648,064` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 51s` (`350.9 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 548.7 | 781.2 | 286.5 | `Psi 05` 31.4 ms (5.7%), `Native 01` 30.0 ms (5.5%), `Psi 02` 25.5 ms (4.6%) |
| `filesystem` | PASS | 4,611.5 | 12,359.4 | 924.2 | `Psi 04` 915.5 ms (19.9%), `Psi 05` 805.6 ms (17.5%), `Psi 06` 560.4 ms (12.2%) |
| `compiler_snapshot` | PASS | 1,325.1 | 6,468.8 | 518.8 | `Psi 06` 393.1 ms (29.7%), `Psi 05` 145.6 ms (11.0%), `Psi 02` 119.1 ms (9.0%) |
| `numerical` | PASS | 2,199.8 | 5,281.2 | 618.4 | `Psi 06` 251.6 ms (11.4%), `Psi 05` 232.7 ms (10.6%), `Psi 04` 88.2 ms (4.0%) |
| `proof_heavy` | PASS | 1,384.8 | 3,296.9 | 426.0 | `Psi 06` 339.5 ms (24.5%), `Psi 05` 68.2 ms (4.9%), `Native 01` 33.4 ms (2.4%) |
| `generics_heavy` | PASS | 850.0 | 1,734.4 | 397.5 | `Psi 06` 177.4 ms (20.9%), `Psi 05` 46.0 ms (5.4%), `Native 01` 30.1 ms (3.5%) |
| `codegen_heavy` | PASS | 2,204.5 | 6,500.0 | 602.4 | `Psi 06` 310.4 ms (14.1%), `Psi 05` 234.3 ms (10.6%), `Psi 04` 86.4 ms (3.9%) |
| `scale_files_1x` | PASS | 669.1 | 1,078.1 | 328.1 | `Psi 06` 98.8 ms (14.8%), `Psi 05` 32.8 ms (4.9%), `Native 01` 29.3 ms (4.4%) |
| `scale_files_4x` | PASS | 699.3 | 1,046.9 | 318.3 | `Psi 06` 89.5 ms (12.8%), `Psi 05` 30.0 ms (4.3%), `Native 01` 29.0 ms (4.1%) |
| `scale_files_16x` | PASS | 666.2 | 1,187.5 | 317.4 | `Psi 06` 88.0 ms (13.2%), `Psi 05` 31.3 ms (4.7%), `Native 01` 29.0 ms (4.4%) |
| `scale_joins_1x` | PASS | 615.2 | 921.9 | 309.2 | `Psi 06` 61.6 ms (10.0%), `Psi 05` 31.6 ms (5.1%), `Native 01` 28.0 ms (4.6%) |
| `scale_joins_4x` | PASS | 636.6 | 1,093.8 | 363.0 | `Psi 06` 56.4 ms (8.9%), `Psi 05` 30.9 ms (4.9%), `Native 01` 29.8 ms (4.7%) |
| `scale_joins_16x` | PASS | 807.9 | 2,000.0 | 493.1 | `Psi 06` 150.4 ms (18.6%), `Psi 02` 34.3 ms (4.2%), `Psi 05` 34.1 ms (4.2%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.2 -> 1.8 -> 3.8 ms`, `1.5x -> 2.1x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 171.7 | 255.8 | 4.4 | 112.0 | **361.5 MiB/s** (72.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 120.5 | 257.6 | 8.1 | 2,586.0 | **515.1 MiB/s** (165.9 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 45.4 | 144.3 | 3.5 | 9.5 | **140.9 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 31.3 | 115.3 | 3.5 | 10.5 | **81.8 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 65.4 | 147.4 | 3.5 | 9.5 | **78.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 12.8 | 95.2 | 3.5 | 9.5 | **801.0 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 85.4 | 3.5 | 20.5 | **4,338.5 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **70.2% (0.70x)** of Rust `Psi 00`'s byte throughput (`361.5` vs `515.1 MiB/s` on 65.07 MB) at 4.4 MiB vs 8.1 MiB peak RSS and `112.0 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, built with `omega.exe` at `fb652cfba7f`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `9.0 s` (Omega `omega --target windows_x86_64`) vs `41.9 s` (Rust clean `CARGO_TARGET_DIR`, `cargo +nightly-2026-02-07 build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **4.7x** faster
- **Native PE binary size:** `74.5 KiB` (`76,288` bytes) vs `980.0 KiB` (`1,003,520` bytes) — **13.2x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `3.9 MiB` vs `4.8 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array (Boyer-Moore) | BIT-EXACT | 25,600 | **2,987.3** | 2,709.6 | 110.2% | 33.5 | 36.9 | `336097170023527205` |
| Byte Array (Masked) | BIT-EXACT | 7,680 | **646.6** | 564.9 | 114.5% | 46.4 | 53.1 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,620.4** | 2,979.7 | 121.5% | 27.6 | 33.6 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **11,784.4** | 11,676.7 | 100.9% | 8.5 | 8.6 | `15672750662771237669` |
| Pointer Scan (Binary, 128 ranges) | BIT-EXACT | 32,768 | **1,140.2** | 1,150.0 | 99.1% | 112.3 | 111.3 | `14117460274232697637` |
| Pointer Scan (Linear, 4 ranges) | BIT-EXACT | 1,024 | **23,409.4** | 14,641.0 | 159.9% | 5.5 | 8.7 | `5858831575567069989` |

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
mbx xtask bench runtime --runs 3 --out-dir build\bench-out --rust-lexer <path-to-lexing_lexer_timing.exe>

# 3. Collect suite/v1 + runtime/v1 + Squalr JSON into dashboard data and validate
mbx xtask bench collect `
  --omega target\release\omega.exe `
  --data-file wiki\benchmarks\data\windows_x86_64--intel-i9-12900k-16c-128g.json `
  --compile-tsv build\bench-out\suite_build.tsv `
  --runtime-tsv build\bench-out\runtime.tsv `
  --app-json <path-to-squalr_app.json> `
  --build-wall-s 350.9
```
