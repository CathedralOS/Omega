# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and **5-Pillar Real-Application** measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-11
- **Source revision:** `0b1c068fdb2`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `46e648db0d0b69df0ef0622aaa164e63129e31634d120c38846ae61d11a859d5` (`168,279,040` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `82f8d80f3f758fe51e7f1932d9d1e9c849620068a1bdcf2707a8d2a5fe587e25` (`lexing_lexer_timing`, `3,093,504` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and all 5 real-application pillars ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `7m 22s` (`442.0 s`, `mbx build --release -p omega`)

### Real-Application Benchmarks · 5 Pillars (`mbx xtask bench pillars --runs 3`)

#### 1. Omega Self-Host (`@ 0b1c068fdb2`, `4/4 CHECKED`)

| Workload | Verify | Omega | Comparator | Share | Omega (ms) | Comparator (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Wave 6 SIMD Lexer (vs Rust `Psi 00`) | CHECKED | **579.5 MiB/s** | 907.5 MiB/s | 63.9% | 214.20 | 136.77 |
| Interpreter Package (`--check`) | CHECKED | **747.5 KiB/s** | — | — | 3,894.4 | — |
| Compiler Psi Package (`--check`) | CHECKED | **10,998.7 KiB/s** | — | — | 1,400.9 | — |
| Source-to-Psi Compiler (`--check`) | CHECKED | **326.1 KiB/s** | — | — | 54,855.5 | — |

#### 2. Squalr-Omega (`@ 7bca9ab7b97` vs Rust `Squalr @ 568aa7589b6`, `6/6 BIT-EXACT`)

- **Build wall:** `5.7 s` (Omega) vs `15.6 s` (Rust incremental) · **Native PE binary:** `109 KiB` vs `856 KiB` (**7.9× smaller**)

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,221.8** | 2,744.7 | 117.4% | 31.04 | 36.43 |
| Byte Array Masked | BIT-EXACT | 7,680 | **690.5** | 569.1 | 121.3% | 43.45 | 52.72 |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,497.2** | 3,295.8 | 106.1% | 28.59 | 30.34 |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **11,651.3** | 10,313.7 | 113.0% | 8.58 | 9.70 |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,063.1** | 1,159.6 | 91.7% | 120.40 | 110.38 |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **22,628.0** | 14,619.5 | 154.8% | 5.66 | 8.76 |

#### 3. Omega-Prism (`@ bb030746276` vs `FFmpeg -threads 1`, `5/5 VERIFIED`, `4 BIT-EXACT`)

- **Build wall:** `20.6 s` · **Native PE binary:** `816 KiB`

| Workload | Verify | Omega (MiB/s) | FFmpeg (MiB/s) | Share | Omega (ms/fr) | FFmpeg (ms/fr) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1080p PNG Encode | BIT-EXACT | **133.1** | 97.0 | 137.2% | 59.45 | 81.51 |
| 1080p PNG Decode | BIT-EXACT | **1,086.6** | 322.1 | 337.3% | 7.28 | 24.56 |
| 1080p WebP (VP8L) Decode | BIT-EXACT | **109.0** | 272.4 | 40.0% | 72.57 | 29.04 |
| 1080p JPEG Decode | EXACT-FRAME | **327.3** | 2,816.7 | 11.6% | 24.17 | 2.81 |
| 48 kHz Stereo FLAC Encode | BIT-EXACT | **292.6** | 102.8 | 284.6% | 6.26 | 17.81 |

#### 4. Omega-Tensor (`@ 63a1324d63c` vs Rust `-C target-cpu=native`, `2/2 BIT-EXACT`)

- **Build wall:** `34.6 s` (`stories15m` CLI) vs `0.2 s` (Rust comparator) · **Native PE binary:** `78 KiB` vs `185 KiB` (**2.4× smaller**)

| Workload | Verify | Omega | Rust | Share | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `stories15M` 64-Token Decode | BIT-EXACT | **222.9 tok/s** | 137.9 tok/s | 161.6% | 287.1 | 464.2 |
| FP32 GEMV (`32,000 × 2,048`) | BIT-EXACT | **18,526.1 MiB/s** | 8,944.6 MiB/s | 207.1% | 67.5 | 139.8 |

#### 5. Omega-Proofs (`@ ecc4a442239`, `199/224 PROVED` via `omega --check`)

- **Total check wall:** `40.5 s` across 199 verified Lean 4 / Mathlib proof files

| Proof Family | Proved | Throughput (KiB/s) | Wall (ms) |
| --- | ---: | ---: | ---: |
| Nat & Int Arithmetic Proofs | 28/28 | **32.4** | 5,514.6 |
| Fixed-Width Word Proofs | 62/78 | **9.6** | 12,933.5 |
| Lists & Folds Proofs | 18/18 | **14.2** | 3,976.5 |
| Logic, Algebra & Type Proofs | 91/100 | **6.9** | 18,033.7 |

---

### Compiler Health & Scaling (`suite/v1 --mode build --runs 3`)

9 of 9 workloads passed full compile + Windows PE emission (`0` failed).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Binary (KiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| `floor` | PASS | 326.8 | 343.8 | 269.1 | 1.0 |
| `generics_heavy` | PASS | 465.7 | 1,375.0 | 336.1 | 5.5 |
| `codegen_heavy` | PASS | 1,217.8 | 4,343.8 | 618.5 | 7.5 |
| `scale_files_1x` | PASS | 383.6 | 796.9 | 315.8 | 2.0 |
| `scale_files_4x` | PASS | 400.8 | 671.9 | 321.0 | 2.0 |
| `scale_files_16x` | PASS | 391.6 | 718.8 | 318.4 | 2.0 |
| `scale_joins_1x` | PASS | 385.2 | 500.0 | 306.6 | 2.5 |
| `scale_joins_4x` | PASS | 382.3 | 796.9 | 318.5 | 5.0 |
| `scale_joins_16x` | PASS | 537.7 | 1,546.9 | 450.5 | 17.5 |

### Runtime & Codegen Micro-Diagnostics (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) before timing.

| Kernel | Verify | Kernel (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput |
| --- | --- | ---: | ---: | ---: | ---: |
| `omega_lexer` (Wave 6 SIMD) | AGREE | 215.7 | 4.2 | 49.0 | **575.4 MiB/s** (115.1 M tok/s) |
| `rust_psi00_lexer` (Rust `Psi 00`) | SKIP | 135.0 | 7.6 | 3,021.0 | **919.7 MiB/s** (296.2 M tok/s) |
| `numerical` | AGREE | 44.0 | 3.5 | 9.0 | **145.4 M steps/s** |
| `aggregate_memory` | AGREE | 32.6 | 3.5 | 9.0 | **78.6 M records/s** |
| `call_heavy` | AGREE | 58.7 | 3.5 | 8.5 | **87.1 M dispatches/s** |
| `simd` | AGREE | 4.5 | 3.5 | 9.5 | **2,262.7 M lanes/s** |

- **Lexer parity:** Wave 6 `omega_lexer` reaches **62.6% (0.63×)** of Rust `Psi 00`'s byte throughput (`575.4` vs `919.7 MiB/s` on 130.15 MB) at `4.2 MiB` vs `7.6 MiB` peak RSS and `49.0 KiB` vs `3,021.0 KiB` native PE size (**62× smaller**).

---

## Replay commands

```powershell
# Build release compiler and Rust lexer comparator outside timed runs
mbx build --release -p omega
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run

# Run suite/v1 + runtime/v1 + all 5 real-app pillars + collect + validate in one command
mbx xtask bench all `
  --mode build `
  --runs 3 `
  --runtime-runs 5 `
  --data-file wiki\benchmarks\data\windows_x86_64--intel-i9-12900k-16c-128g.json `
  --build-wall-s 442.0 `
  --replace-apps
```
