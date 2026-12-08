# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `2fd7c7b9f5e`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `d3b92efde64e7bad8e6294a353b215e8346463fac79643b571f9a835a0f46dde` (`156,167,168` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `fc5772bf8be106d1c17ff536bda6b01968311c25141b05e607725797e28c730a` (`lexing_lexer_timing`, `2,640,896` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 52s` (`351.5 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 995.1 | 1,343.8 | 361.5 | `Psi 04` 304.7 ms (30.6%), `Psi 03` 150.8 ms (15.2%), `Psi 02` 125.0 ms (12.6%) |
| `filesystem` | PASS | 7,490.9 | 22,859.4 | 1,183.0 | `Psi 04` 1,877.7 ms (25.1%), `Psi 06` 1,277.5 ms (17.1%), `Psi 05` 1,213.9 ms (16.2%) |
| `compiler_snapshot` | PASS | 1,733.6 | 10,656.2 | 778.6 | `Psi 06` 684.3 ms (39.5%), `Psi 02` 384.1 ms (22.2%), `Psi 03` 285.8 ms (16.5%) |
| `numerical` | PASS | 4,774.1 | 11,406.2 | 852.9 | `Psi 06` 519.8 ms (10.9%), `Psi 04` 431.2 ms (9.0%), `Psi 02` 397.0 ms (8.3%) |
| `proof_heavy` | PASS | 3,670.9 | 8,296.9 | 717.5 | `Psi 06` 569.4 ms (15.5%), `Psi 04` 492.5 ms (13.4%), `Psi 03` 210.8 ms (5.7%) |
| `generics_heavy` | PASS | 1,641.2 | 3,875.0 | 514.6 | `Psi 04` 474.5 ms (28.9%), `Psi 06` 339.5 ms (20.7%), `Psi 03` 253.0 ms (15.4%) |
| `codegen_heavy` | PASS | 5,532.4 | 13,406.2 | 839.2 | `Psi 06` 802.9 ms (14.5%), `Psi 02` 686.3 ms (12.4%), `Psi 04` 637.9 ms (11.5%) |
| `scale_files_1x` | PASS | 1,147.0 | 1,875.0 | 432.5 | `Psi 04` 303.3 ms (26.4%), `Psi 06` 164.4 ms (14.3%), `Psi 03` 141.8 ms (12.4%) |
| `scale_files_4x` | PASS | 1,113.4 | 1,968.8 | 436.3 | `Psi 04` 299.0 ms (26.9%), `Psi 06` 153.7 ms (13.8%), `Psi 03` 138.7 ms (12.5%) |
| `scale_files_16x` | PASS | 1,125.3 | 2,156.2 | 435.2 | `Psi 04` 303.0 ms (26.9%), `Psi 06` 157.1 ms (14.0%), `Psi 03` 151.0 ms (13.4%) |
| `scale_joins_1x` | PASS | 1,065.6 | 1,656.2 | 391.6 | `Psi 04` 293.6 ms (27.6%), `Psi 03` 146.9 ms (13.8%), `Psi 02` 121.6 ms (11.4%) |
| `scale_joins_4x` | PASS | 1,041.2 | 1,968.8 | 473.2 | `Psi 04` 314.1 ms (30.2%), `Psi 03` 137.7 ms (13.2%), `Psi 02` 115.8 ms (11.1%) |
| `scale_joins_16x` | PASS | 1,262.9 | 4,187.5 | 602.5 | `Psi 04` 303.8 ms (24.1%), `Psi 06` 185.5 ms (14.7%), `Psi 03` 146.3 ms (11.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): `Native 07: allocate` (`1.1 -> 4.8 -> 26.1 ms`, **4.1x** then **5.3x** — down from `209.3 ms` at `04292d99ee9`). `Native 11: encode` (`0.4 -> 1.4 -> 5.1 ms`, `3.1x -> 3.5x`) and `Native/emit` (`6.5 -> 15.1 -> 57.7 ms`, `2.3x -> 3.8x`) are now within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 187.5 | 267.7 | 4.3 | 130.5 | **330.9 MiB/s** (66.1 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 112.0 | 241.2 | 8.0 | — | **554.0 MiB/s** (178.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 145.1 | 223.4 | 3.5 | 11.5 | **44.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 44.0 | 124.6 | 3.5 | 11.5 | **58.1 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 64.0 | 144.7 | 3.5 | 11.0 | **79.9 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 125.0 | 215.7 | 3.5 | 12.0 | **81.9 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 12.0 | 90.0 | 3.5 | 34.0 | **339.7 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **59.7% (0.59x)** of Rust `Psi 00`'s byte throughput (`330.9` vs `554.0 MiB/s` on 65.07 MB, up from `47.1%` at `04292d99ee9`) at 4.3 MiB vs 8.0 MiB peak RSS and `130.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`samples/apps/squalr` at `33acfb3`, last measured with `omega.exe` at `04292d99ee9`, updated mechanically in a temporary staging copy for current core domain paths, writable locals, and explicit `requires`/`terminates?` signatures) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `7.5 s` (Omega `omega build --target windows_x86_64`) vs `36.7 s` (Rust clean `CARGO_TARGET_DIR`, `cargo build --release -p squalr-engine-scanning --bin squalr_bench_rust`)
- **Native PE binary size:** `246.0 KiB` (`251,904` bytes) vs `988.5 KiB` (`1,012,224` bytes) — **4.0x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `5.1 MiB` vs `4.7 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array (Boyer-Moore) | BIT-EXACT | 25,600 | **185.4** | 2,803.6 | 6.6% | 539.2 | 35.7 | `336097170023527205` |
| Byte Array (Masked) | BIT-EXACT | 7,680 | **70.0** | 571.7 | 12.2% | 428.6 | 52.5 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **289.3** | 2,828.6 | 10.2% | 345.6 | 35.4 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **264.5** | 11,360.2 | 2.3% | 378.1 | 8.8 | `15672750662771237669` |
| Pointer Scan (Binary, 128 ranges) | BIT-EXACT | 32,768 | **39.9** | 1,045.1 | 3.8% | 3,211.3 | 122.5 | `14117460274232697637` |
| Pointer Scan (Linear, 4 ranges) | BIT-EXACT | 1,024 | **52.4** | 2,591.8 | 2.0% | 2,443.2 | 49.4 | `5858831575567069989` |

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
New-Item -ItemType Directory -Force build\bench-out\bins | Out-Null
$omega = (Resolve-Path target\release\omega.exe).Path
& $omega run --psi-work-budget 100000000 `
  --run-directories-readonly "$(Resolve-Path tools\bench\workloads)::/workloads" `
  --run-directories-readwrite "$(Resolve-Path build\bench-out)::/out" `
  --run-allow ProgramLaunch `
  --run-program /tools/omega $omega `
  --run-program-read workloads `
  --run-program-read out/generated `
  --run-program-timeout 180000 `
  tools\bench\build.omg -- run --mode build --runs 3 --out /out/suite_build.tsv

# 2. Payoff: runtime/v1 (build the 6 kernels, copy Rust comparator to build\bench-out\bins\rust_lexer.exe)
foreach ($k in @('omega_lexer', 'numerical', 'aggregate_memory', 'call_heavy', 'simd', 'prism_dsp')) {
  & $omega build --build-dir "build\bench-out\build_$k" "tools\bench\runtime\$k\build.omg"
  Copy-Item -Force "build\bench-out\build_$k\omega-program.exe" "build\bench-out\bins\bench_runtime_$k.exe"
}
& $omega run --psi-work-budget 100000000 `
  --run-directories-readonly "$(Resolve-Path tools\bench\workloads)::/workloads" `
  --run-directories-readonly "$(Resolve-Path tools\bench\runtime)::/tools/bench/runtime" `
  --run-directories-readonly "$(Resolve-Path source\subsystems\source)::/source/subsystems/source" `
  --run-directories-readwrite "$(Resolve-Path build\bench-out)::/out" `
  --run-allow ProgramLaunch `
  --run-program /tools/omega $omega `
  --run-program-read workloads `
  --run-program-read tools/bench/runtime `
  --run-program-read source/subsystems/source `
  --run-program-timeout 180000 `
  --run-program /tools/rust_lexer (Resolve-Path build\bench-out\bins\rust_lexer.exe) `
  --run-program-read workloads `
  --run-program-timeout 120000 `
  --run-program /kernels/omega_lexer (Resolve-Path build\bench-out\bins\bench_runtime_omega_lexer.exe) `
  --run-program-read workloads `
  --run-program-timeout 120000 `
  --run-program /kernels/numerical (Resolve-Path build\bench-out\bins\bench_runtime_numerical.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/aggregate_memory (Resolve-Path build\bench-out\bins\bench_runtime_aggregate_memory.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/call_heavy (Resolve-Path build\bench-out\bins\bench_runtime_call_heavy.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/simd (Resolve-Path build\bench-out\bins\bench_runtime_simd.exe) `
  --run-program-timeout 120000 `
  --run-program /kernels/prism_dsp (Resolve-Path build\bench-out\bins\bench_runtime_prism_dsp.exe) `
  --run-program-timeout 120000 `
  tools\bench\build.omg -- runtime --runs 3 --out /out/runtime.tsv
```
