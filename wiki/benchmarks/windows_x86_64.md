# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-10
- **Source revision:** `c6231d52ae0`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `84252c354c49ce697437aebaf817d38cd6b3277115af9b02eebabf7a2776418f` (`168,038,400` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `d56d2535ba7570ef3856c20c54fdad5cccf8393e7fdf7e2f0b90a1c59d4e4e71` (`lexing_lexer_timing`, `3,137,536` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 39s` (`339.0 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 349.8 | 421.9 | 271.0 | `Psi 02` 22.2 ms (6.3%), `Psi 05` 18.4 ms (5.3%), `Native 01` 10.9 ms (3.1%) |
| `filesystem` | PASS | 3,566.3 | 9,546.9 | 882.1 | `Psi 04` 709.7 ms (19.9%), `Psi 05` 653.5 ms (18.3%), `Native 06` 482.1 ms (13.5%) |
| `compiler_snapshot` | PASS | 197.6 | 218.8 | 175.1 | `Psi 02` 6.6 ms (3.3%), `Psi 03` 3.0 ms (1.5%), `Psi 04` 2.3 ms (1.2%) |
| `numerical` | PASS | 1,357.6 | 4,000.0 | 628.8 | `Psi 06` 166.7 ms (12.3%), `Psi 05` 149.9 ms (11.0%), `Psi 02` 53.4 ms (3.9%) |
| `proof_heavy` | PASS | 690.2 | 1,515.6 | 418.3 | `Psi 06` 103.5 ms (15.0%), `Psi 05` 51.0 ms (7.4%), `Psi 02` 28.9 ms (4.2%) |
| `generics_heavy` | PASS | 466.5 | 1,078.1 | 336.1 | `Psi 06` 47.7 ms (10.2%), `Psi 05` 40.1 ms (8.6%), `Psi 02` 25.3 ms (5.4%) |
| `codegen_heavy` | PASS | 1,329.9 | 4,625.0 | 632.7 | `Psi 06` 176.1 ms (13.2%), `Psi 05` 137.5 ms (10.3%), `Psi 02` 48.0 ms (3.6%) |
| `scale_files_1x` | PASS | 393.5 | 609.4 | 324.3 | `Psi 02` 24.3 ms (6.2%), `Psi 06` 21.2 ms (5.4%), `Psi 05` 17.8 ms (4.5%) |
| `scale_files_4x` | PASS | 393.4 | 718.8 | 325.7 | `Psi 02` 23.9 ms (6.1%), `Psi 06` 21.1 ms (5.4%), `Psi 05` 17.2 ms (4.4%) |
| `scale_files_16x` | PASS | 393.5 | 750.0 | 317.6 | `Psi 02` 22.9 ms (5.8%), `Psi 06` 20.4 ms (5.2%), `Psi 05` 17.8 ms (4.5%) |
| `scale_joins_1x` | PASS | 375.3 | 406.2 | 306.6 | `Psi 02` 22.3 ms (5.9%), `Psi 05` 17.7 ms (4.7%), `Psi 06` 12.4 ms (3.3%) |
| `scale_joins_4x` | PASS | 409.0 | 765.6 | 326.8 | `Psi 06` 23.8 ms (5.8%), `Psi 02` 22.5 ms (5.5%), `Psi 05` 18.2 ms (4.4%) |
| `scale_joins_16x` | PASS | 584.6 | 1,640.6 | 456.8 | `Psi 06` 147.3 ms (25.2%), `Psi 02` 28.8 ms (4.9%), `Psi 05` 23.4 ms (4.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): `Psi 06: check` (`12.4 -> 23.8 -> 147.3 ms`, `1.9x -> 6.1x`, flagged `>5.0x` on `4x -> 16x`). `Native 07: allocate` stayed linear (`1.9 -> 3.5 -> 10.4 ms`, `1.8x -> 2.9x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 105.5 | 189.9 | 4.4 | 110.5 | **588.3 MiB/s** (117.6 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 68.9 | 193.4 | 7.6 | 3,064.0 | **900.3 MiB/s** (290.0 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 45.3 | 124.6 | 3.5 | 9.0 | **141.2 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 33.3 | 112.7 | 3.5 | 9.0 | **76.9 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 59.2 | 139.5 | 3.5 | 8.5 | **86.5 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.0 | 81.6 | 3.5 | 9.0 | **2,592.4 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.0 | 88.5 | 3.5 | 18.5 | **4,045.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **65.3% (0.65x)** of Rust `Psi 00`'s byte throughput (`588.3` vs `900.3 MiB/s` on 65.07 MB) at `4.4 MiB` vs `7.6 MiB` peak RSS and `110.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, measured at `c6231d52ae0`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `6.9 s` (Omega `omega --target windows_x86_64`) vs `35.3 s` (Rust clean `CARGO_TARGET_DIR`, `cargo +nightly-2026-02-07 build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **5.1x** faster
- **Native PE binary size:** `69.0 KiB` (`70,656` bytes) vs `980.0 KiB` (`1,003,520` bytes) — **14.2x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `3.9 MiB` vs `4.8 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,535.7** | 2,791.7 | 126.7% | 28.28 | 35.82 | `336097170023527205` |
| Byte Array Masked | BIT-EXACT | 7,680 | **765.1** | 568.6 | 134.6% | 39.21 | 52.76 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,599.5** | 3,018.9 | 119.2% | 27.78 | 33.12 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **11,786.5** | 11,709.9 | 100.7% | 8.48 | 8.54 | `15672750662771237669` |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,073.1** | 1,177.3 | 91.1% | 119.28 | 108.72 | `14117460274232697637` |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **24,239.7** | 14,712.5 | 164.8% | 5.28 | 8.70 | `5858831575567069989` |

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

# 3. Collect suite/v1 + runtime/v1 + Squalr into dashboard data and validate
mbx xtask bench collect `
  --omega target\release\omega.exe `
  --data-file wiki\benchmarks\data\windows_x86_64--intel-i9-12900k-16c-128g.json `
  --compile-tsv build\bench-out\suite_build.tsv `
  --runtime-tsv build\bench-out\runtime.tsv `
  --app-json <path-to-squalr_app.json> `
  --build-wall-s 339.0
```
