# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and **5-Pillar Real-Application** measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-10
- **Source revision:** `778fb4a2a19`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `6669bf5e139576cf71e7a237b2ad031584d9e78b816d009547a3d76268fab89e` (`167,201,280` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `86cffeb2d28f42804c07cdcbfc5ae28370ec2fc7599f36fddc4308e28c09a45e` (`lexing_lexer_timing`, `3,138,560` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and all 5 real-application pillars ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 46s` (`346.0 s`, `mbx build --release -p omega`)

### Real-Application Benchmarks · 5 Pillars (`mbx xtask bench pillars --runs 3`)

#### 1. Omega Self-Host (`@ 778fb4a2a19`, `3/3 CHECKED`)

| Workload | Verify | Omega | Comparator | Share | Omega (ms) | Comparator (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Wave 6 SIMD Lexer (vs Rust `Psi 00`) | CHECKED | **502.9 MiB/s** | 898.6 MiB/s | 56.0% | 246.84 | 138.13 |
| Interpreter Package (`--check`) | CHECKED | **396.6 KiB/s** | — | — | 4,230.3 | — |
| Compiler Psi Package (`--check`) | CHECKED | **8,055.4 KiB/s** | — | — | 1,387.7 | — |

#### 2. Squalr-Omega (`@ 7bca9ab7b97` vs Rust `Squalr @ 568aa7589b6`, `6/6 BIT-EXACT`)

- **Build wall:** `7.7 s` (Omega) vs `13.7 s` (Rust incremental) · **Native PE binary:** `116 KiB` vs `856 KiB` (**7.4× smaller**)

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,425.6** | 2,780.4 | 123.2% | 29.19 | 35.97 |
| Byte Array Masked | BIT-EXACT | 7,680 | **721.3** | 561.0 | 128.6% | 41.59 | 53.47 |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,524.1** | 3,235.6 | 108.9% | 28.38 | 30.91 |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **12,604.8** | 9,899.0 | 127.3% | 7.93 | 10.10 |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,057.3** | 1,154.0 | 91.6% | 121.06 | 110.92 |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **23,435.9** | 14,703.2 | 159.4% | 5.46 | 8.71 |

#### 3. Omega-Prism (`@ bb030746276` vs `FFmpeg -threads 1`, `5/5 VERIFIED`, `4 BIT-EXACT`)

- **Build wall:** `27.7 s` · **Native PE binary:** `759 KiB`

| Workload | Verify | Omega (MiB/s) | FFmpeg (MiB/s) | Share | Omega (ms/fr) | FFmpeg (ms/fr) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1080p PNG Encode | BIT-EXACT | **794.6** | 96.5 | 823.4% | 9.95 | 82.00 |
| 1080p PNG Decode | BIT-EXACT | **1,851.3** | 320.1 | 578.4% | 4.27 | 24.71 |
| 1080p WebP (VP8L) Decode | BIT-EXACT | **110.6** | 270.1 | 40.9% | 71.53 | 29.29 |
| 1080p JPEG Decode | EXACT-FRAME | **397.9** | 2,603.0 | 15.3% | 19.88 | 3.04 |
| 48 kHz Stereo FLAC Encode | BIT-EXACT | **405.9** | 101.8 | 398.7% | 4.51 | 17.99 |

#### 4. Omega-Tensor (`@ 63a1324d63c` vs Rust `-C target-cpu=native`, `2/2 BIT-EXACT`)

- **Build wall:** `38.7 s` (`stories15m` CLI) vs `1.7 s` (Rust comparator) · **Native PE binary:** `78 KiB` vs `185 KiB` (**2.4× smaller**)

| Workload | Verify | Omega | Rust | Share | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `stories15M` 64-Token Decode | BIT-EXACT | **226.3 tok/s** | 142.4 tok/s | 158.9% | 282.8 | 449.5 |
| FP32 GEMV (`32,000 × 2,048`) | BIT-EXACT | **3,567.0 MiB/s** | 9,455.2 MiB/s | 37.7% | 350.4 | 132.2 |

#### 5. Omega-Proofs (`@ ecc4a442239`, `199/224 PROVED` via `omega --check`)

- **Total check wall:** `45.5 s` across 199 verified Lean 4 / Mathlib proof files

| Proof Family | Proved | Throughput (KiB/s) | Wall (ms) |
| --- | ---: | ---: | ---: |
| Nat & Int Arithmetic Proofs | 28/28 | **23.4** | 7,629.5 |
| Fixed-Width Word Proofs | 62/78 | **9.0** | 13,718.8 |
| Lists & Folds Proofs | 18/18 | **15.9** | 3,564.1 |
| Logic, Algebra & Type Proofs | 91/100 | **6.0** | 20,624.1 |

---

### Compiler Health & Scaling (`suite/v1 --mode build --runs 3`)

9 of 9 workloads passed full compile + Windows PE emission (`0` failed).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Binary (KiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| `floor` | PASS | 455.5 | 640.6 | 270.8 | 1.0 |
| `generics_heavy` | PASS | 502.1 | 1,218.8 | 338.7 | 6.0 |
| `codegen_heavy` | PASS | 1,325.1 | 4,515.6 | 617.9 | 7.5 |
| `scale_files_1x` | PASS | 424.6 | 890.6 | 323.9 | 2.0 |
| `scale_files_4x` | PASS | 396.2 | 718.8 | 319.1 | 2.0 |
| `scale_files_16x` | PASS | 402.7 | 812.5 | 321.4 | 2.0 |
| `scale_joins_1x` | PASS | 418.5 | 437.5 | 310.4 | 2.5 |
| `scale_joins_4x` | PASS | 402.4 | 781.2 | 323.5 | 5.0 |
| `scale_joins_16x` | PASS | 619.2 | 1,562.5 | 453.7 | 17.5 |

### Runtime & Codegen Micro-Diagnostics (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) before timing.

| Kernel | Verify | Kernel (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput |
| --- | --- | ---: | ---: | ---: | --- |
| `omega_lexer` (Wave 6 SIMD) | AGREE | 236.0 | 4.2 | 51.0 | **525.8 MiB/s** (105.1 M tok/s) |
| `rust_psi00_lexer` (Rust `Psi 00`) | SKIP | 164.6 | 7.6 | 3,065.0 | **753.6 MiB/s** (242.7 M tok/s) |
| `numerical` | AGREE | 59.7 | 3.5 | 9.0 | **107.2 M steps/s** |
| `aggregate_memory` | AGREE | 50.4 | 3.5 | 9.0 | **50.8 M records/s** |
| `call_heavy` | AGREE | 65.3 | 3.5 | 8.5 | **78.4 M dispatches/s** |
| `simd` | AGREE | 4.7 | 3.5 | 9.0 | **2,183.4 M lanes/s** |

- **Lexer parity:** Wave 6 `omega_lexer` reaches **69.7% (0.70×)** of Rust `Psi 00`'s byte throughput (`525.8` vs `753.6 MiB/s` on 130.15 MB) at `4.2 MiB` vs `7.6 MiB` peak RSS and `51.0 KiB` vs `3,065.0 KiB` native PE size (**60× smaller**).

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
  --build-wall-s 346.0 `
  --replace-apps
```
