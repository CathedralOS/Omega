# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and **5-Pillar Real-Application** measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-12
- **Source revision:** `123e121590b`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `a16b374da3966e32b71131a5a59d350c914796c7536437d5dc2f9833da5e334c` (`169,843,200` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `4a4ed374e9c27c6bbb6d54c1224e3946e11a640e17201ce16647786f5de84107` (`lexing_lexer_timing`, `3,154,432` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and all 5 real-application pillars ran sequentially on an active developer workstation with concurrent background work (some compile-wall and `floor` noise expected). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `12m 28s` (`748.1 s`, `mbx build --release -p omega`, under concurrent workstation activity)

### Real-Application Benchmarks · 5 Pillars (`./target/release/xtask bench pillars --runs 3`)

#### 1. Omega Self-Host (`@ 123e121590b`, `4/4 CHECKED`)

| Workload | Verify | Omega | Comparator | Share | Omega (ms) | Comparator (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Wave 6 SIMD Lexer (vs Rust `Psi 00`) | CHECKED | **551.7 MiB/s** | 884.6 MiB/s | 62.4% | 224.96 | 140.31 |
| Interpreter Package (`--check`) | CHECKED | **834.0 KiB/s** | — | — | 3,929.1 | — |
| Compiler Psi Package (`--check`) | CHECKED | **16,649.4 KiB/s** | — | — | 1,029.4 | — |
| Source-to-Psi Compiler (`--check`) | CHECKED | **269.9 KiB/s** | — | — | 104,930.8 | — |

#### 2. Squalr-Omega (`@ 7bca9ab7b97` vs Rust `Squalr @ 568aa7589b6`, `6/6 BIT-EXACT`)

- **Build wall:** `4.8 s` (Omega) vs `3.7 s` (Rust incremental) · **Native PE binary:** `99 KiB` vs `856 KiB` (**8.6× smaller**)

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,153.6** | 2,751.2 | 114.6% | 31.71 | 36.35 |
| Byte Array Masked | BIT-EXACT | 7,680 | **683.1** | 555.1 | 123.1% | 43.92 | 54.05 |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,603.7** | 3,249.0 | 110.9% | 27.75 | 30.78 |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **10,698.5** | 10,247.7 | 104.4% | 9.35 | 9.76 |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,340.1** | 1,148.8 | 116.7% | 95.52 | 111.42 |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **20,427.7** | 14,502.6 | 140.9% | 6.27 | 8.83 |

#### 3. Omega-Prism (`@ bb030746276` vs `FFmpeg -threads 1`, `5/5 VERIFIED`, `4 BIT-EXACT`)

- **Build wall:** `34.9 s` · **Native PE binary:** `751 KiB`

| Workload | Verify | Omega (MiB/s) | FFmpeg (MiB/s) | Share | Omega (ms/fr) | FFmpeg (ms/fr) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1080p PNG Encode | BIT-EXACT | **138.2** | 90.8 | 152.2% | 57.22 | 87.16 |
| 1080p PNG Decode | BIT-EXACT | **997.6** | 311.7 | 320.1% | 7.93 | 25.38 |
| 1080p WebP (VP8L) Decode | BIT-EXACT | **106.7** | 258.2 | 41.3% | 74.12 | 30.64 |
| 1080p JPEG Decode | EXACT-FRAME | **346.0** | 2,733.6 | 12.7% | 22.86 | 2.89 |
| 48 kHz Stereo FLAC Encode | BIT-EXACT | **308.1** | 103.6 | 297.4% | 5.94 | 17.68 |

#### 4. Omega-Tensor (`@ 63a1324d63c` vs Rust `-C target-cpu=native`, `2/2 BIT-EXACT`)

- **Build wall:** `19.0 s` (`stories15m` CLI) vs `0.1 s` (Rust comparator) · **Native PE binary:** `76 KiB` vs `185 KiB` (**2.4× smaller**)

| Workload | Verify | Omega | Rust | Share | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `stories15M` 64-Token Decode | BIT-EXACT | **240.6 tok/s** | 142.2 tok/s | 169.2% | 266.0 | 450.0 |
| FP32 GEMV (`32,000 × 2,048`) | BIT-EXACT | **20,557.0 MiB/s** | 9,427.1 MiB/s | 218.1% | 60.8 | 132.6 |

#### 5. Omega-Proofs (`@ ecc4a442239`, `105/224 PROVED` via `omega --check`)

- **Total check wall:** `22.4 s` across 105 verified Lean 4 / Mathlib proof files (`nat_int_arithmetic` and `lists_and_folds` currently fail `--check` at this compiler revision)

| Proof Family | Proved | Throughput (KiB/s) | Wall (ms) |
| --- | ---: | ---: | ---: |
| Fixed-Width Word Proofs | 62/78 | **10.9** | 11,352.8 |
| Logic, Algebra & Type Proofs | 43/100 | **1.2** | 11,032.0 |

---

### Compiler Health & Scaling (`suite/v1 --mode build --runs 3`)

9 of 9 workloads passed full compile + Windows PE emission (`0` failed).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Binary (KiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| `floor` | PASS | 600.9 | 609.4 | 288.2 | 1.0 |
| `generics_heavy` | PASS | 494.0 | 1,109.4 | 339.5 | 5.0 |
| `codegen_heavy` | PASS | 1,303.2 | 4,171.9 | 613.1 | 7.0 |
| `scale_files_1x` | PASS | 466.9 | 1,062.5 | 322.3 | 2.0 |
| `scale_files_4x` | PASS | 453.7 | 875.0 | 327.6 | 2.0 |
| `scale_files_16x` | PASS | 461.8 | 921.9 | 319.4 | 2.0 |
| `scale_joins_1x` | PASS | 434.4 | 750.0 | 307.3 | 2.5 |
| `scale_joins_4x` | PASS | 444.2 | 765.6 | 320.3 | 5.0 |
| `scale_joins_16x` | PASS | 630.1 | 1,562.5 | 453.6 | 17.5 |

### Runtime & Codegen Micro-Diagnostics (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) before timing.

| Kernel | Verify | Kernel (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput |
| --- | --- | ---: | ---: | ---: | --- |
| `omega_lexer` (Wave 6 SIMD) | AGREE | 224.5 | 4.2 | 50.5 | **553.0 MiB/s** (110.6 M tok/s) |
| `rust_psi00_lexer` (Rust `Psi 00`) | SKIP | 137.7 | 7.6 | 3,080.5 | **901.3 MiB/s** (290.3 M tok/s) |
| `numerical` | AGREE | 44.4 | 3.5 | 9.0 | **144.2 M steps/s** |
| `aggregate_memory` | AGREE | 32.3 | 3.5 | 9.0 | **79.3 M records/s** |
| `call_heavy` | AGREE | 58.4 | 3.5 | 8.5 | **87.7 M dispatches/s** |
| `simd` | AGREE | 3.9 | 3.5 | 9.0 | **2,612.2 M lanes/s** |

- **Lexer parity:** Wave 6 `omega_lexer` reaches **61.4% (0.61×)** of Rust `Psi 00`'s byte throughput (`553.0` vs `901.3 MiB/s` on 130.15 MB) at `4.2 MiB` vs `7.6 MiB` peak RSS and `50.5 KiB` vs `3,080.5 KiB` native PE size (**61× smaller**).

---

## Replay commands

```powershell
# Build release compiler and Rust lexer comparator outside timed runs
mbx build --release -p omega
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run

# Run suite/v1 + runtime/v1 + all 5 real-app pillars + collect + validate in one command
.\target\release\xtask.exe bench all `
  --mode build `
  --runs 3 `
  --runtime-runs 5 `
  --data-file wiki\benchmarks\data\windows_x86_64--intel-i9-12900k-16c-128g.json `
  --build-wall-s 748.1 `
  --replace-apps
```
