# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `c76780296c5`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `e9377be7ad849032090d7dacf3915bbb2949ee4d6df9bebb949dec162fa6217a` (`169,269,248` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `8a685d113079b8b741b1b4183938ff9dde8d4165dacd2c11d2f96718bb953b5d` (`lexing_lexer_timing`, `2,579,968` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 56s` (`356.2 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 520.7 | 796.9 | 291.1 | `Psi 05` 27.3 ms (5.2%), `Psi 06` 26.6 ms (5.1%), `Psi 02` 23.3 ms (4.5%) |
| `filesystem` | PASS | 4,004.0 | 10,281.2 | 926.2 | `Psi 04` 809.3 ms (20.2%), `Psi 05` 682.9 ms (17.1%), `Psi 06` 515.0 ms (12.9%) |
| `compiler_snapshot` | PASS | 1,188.1 | 5,359.4 | 510.7 | `Psi 06` 314.6 ms (26.5%), `Psi 05` 133.7 ms (11.3%), `Psi 02` 113.0 ms (9.5%) |
| `numerical` | PASS | 1,836.9 | 5,203.1 | 629.9 | `Psi 06` 195.9 ms (10.7%), `Psi 05` 171.4 ms (9.3%), `Psi 04` 82.6 ms (4.5%) |
| `proof_heavy` | PASS | 1,093.2 | 1,843.8 | 434.5 | `Psi 06` 121.8 ms (11.1%), `Psi 05` 53.9 ms (4.9%), `Psi 02` 32.5 ms (3.0%) |
| `generics_heavy` | PASS | 629.3 | 1,203.1 | 386.0 | `Psi 06` 81.2 ms (12.9%), `Psi 05` 41.5 ms (6.6%), `Psi 02` 26.7 ms (4.2%) |
| `codegen_heavy` | PASS | 1,767.3 | 4,828.1 | 613.9 | `Psi 06` 196.2 ms (11.1%), `Psi 05` 154.3 ms (8.7%), `Psi 04` 88.5 ms (5.0%) |
| `scale_files_1x` | PASS | 587.9 | 703.1 | 323.2 | `Psi 06` 81.0 ms (13.8%), `Psi 02` 26.5 ms (4.5%), `Psi 05` 25.5 ms (4.3%) |
| `scale_files_4x` | PASS | 552.5 | 781.2 | 326.9 | `Psi 06` 79.3 ms (14.4%), `Psi 05` 27.1 ms (4.9%), `Psi 02` 26.4 ms (4.8%) |
| `scale_files_16x` | PASS | 575.1 | 906.2 | 337.6 | `Psi 06` 82.3 ms (14.3%), `Psi 05` 26.9 ms (4.7%), `Psi 02` 26.5 ms (4.6%) |
| `scale_joins_1x` | PASS | 556.2 | 656.2 | 303.5 | `Psi 06` 55.8 ms (10.0%), `Psi 05` 27.8 ms (5.0%), `Psi 02` 24.0 ms (4.3%) |
| `scale_joins_4x` | PASS | 544.4 | 765.6 | 350.6 | `Psi 06` 52.3 ms (9.6%), `Psi 05` 28.1 ms (5.2%), `Psi 02` 24.8 ms (4.6%) |
| `scale_joins_16x` | PASS | 728.2 | 2,093.8 | 498.3 | `Psi 06` 150.8 ms (20.7%), `Psi 05` 31.7 ms (4.4%), `Psi 02` 25.8 ms (3.5%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.7 -> 3.4 -> 8.7 ms`, `2.0x -> 2.6x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 104.7 | 186.8 | 4.3 | 117.5 | **592.3 MiB/s** (118.4 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 101.5 | 233.4 | 9.1 | 2,519.5 | **611.2 MiB/s** (196.9 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 45.1 | 128.0 | 3.5 | 9.5 | **141.6 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 34.0 | 114.8 | 3.5 | 10.0 | **75.1 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 59.9 | 140.6 | 3.5 | 9.5 | **85.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.1 | 84.6 | 3.5 | 9.5 | **2,475.8 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 80.2 | 3.5 | 21.0 | **4,352.8 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **96.9% (0.97x)** of Rust `Psi 00`'s byte throughput (`592.3` vs `611.2 MiB/s` on 65.07 MB) at `4.3 MiB` vs `9.1 MiB` peak RSS and `117.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, built with `omega.exe` at `c76780296c5`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `7.9 s` (Omega `omega --target windows_x86_64`) vs `35.2 s` (Rust clean `CARGO_TARGET_DIR`, `cargo +nightly-2026-02-07 build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **4.5x** faster
- **Native PE binary size:** `76.0 KiB` (`77,824` bytes) vs `980.0 KiB` (`1,003,520` bytes) — **12.9x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `3.9 MiB` vs `4.8 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,242.5** | 2,822.1 | 114.9% | 30.84 | 35.43 | `336097170023527205` |
| Byte Array Masked | BIT-EXACT | 7,680 | **691.0** | 583.3 | 118.5% | 43.42 | 51.43 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,616.7** | 3,111.2 | 116.2% | 27.65 | 32.14 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **12,629.6** | 11,940.7 | 105.8% | 7.92 | 8.37 | `15672750662771237669` |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,052.1** | 1,190.1 | 88.4% | 121.66 | 107.56 | `14117460274232697637` |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **22,273.7** | 14,728.0 | 151.2% | 5.75 | 8.69 | `5858831575567069989` |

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
