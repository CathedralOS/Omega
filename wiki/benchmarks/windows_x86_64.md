# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `04292d99ee9`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `cargo build --release -p omega` (clean release build outside timed runs; `mbx` bypassed due to local host deadlock)
- **Release `omega.exe` SHA-256:** `e97cb989cb8440f66082efeaf96050d6ca4c07ec942259066eb5fb0916994b7e` (`155,182,080` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `5eb53ef45427de009ceb079f6ba098755a88f8a63be7e01a7366ade6232b8599` (`lexing_lexer_timing`, `2,640,384` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 30s` (`329.8 s`, clean `cargo build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 1,081.5 | 1,468.8 | 363.9 | `Psi 04` 341.5 ms (31.6%), `Psi 03` 156.1 ms (14.4%), `Psi 02` 139.5 ms (12.9%) |
| `filesystem` | PASS | 8,517.6 | 23,390.6 | 1,188.6 | `Psi 04` 1,709.1 ms (20.1%), `Psi 06` 1,178.1 ms (13.8%), `Psi 05` 1,098.9 ms (12.9%) |
| `compiler_snapshot` | PASS | 1,728.2 | 11,187.5 | 780.5 | `Psi 06` 655.1 ms (37.9%), `Psi 03` 213.0 ms (12.3%), `Psi 02` 211.4 ms (12.2%) |
| `numerical` | PASS | 4,974.5 | 11,546.9 | 814.8 | `Psi 06` 486.0 ms (9.8%), `Psi 04` 433.2 ms (8.7%), `Psi 02` 397.5 ms (8.0%) |
| `proof_heavy` | PASS | 3,680.0 | 8,234.4 | 694.6 | `Psi 06` 473.8 ms (12.9%), `Psi 04` 325.5 ms (8.8%), `Psi 03` 158.5 ms (4.3%) |
| `generics_heavy` | PASS | 1,316.4 | 3,312.5 | 509.6 | `Psi 04` 345.6 ms (26.3%), `Psi 06` 263.1 ms (20.0%), `Psi 03` 143.8 ms (10.9%) |
| `codegen_heavy` | PASS | 5,058.5 | 13,093.8 | 836.3 | `Psi 06` 617.0 ms (12.2%), `Psi 04` 448.1 ms (8.9%), `Psi 02` 391.6 ms (7.7%) |
| `scale_files_1x` | PASS | 1,152.7 | 1,937.5 | 424.5 | `Psi 04` 325.3 ms (28.2%), `Psi 06` 155.5 ms (13.5%), `Psi 03` 141.7 ms (12.3%) |
| `scale_files_4x` | PASS | 1,185.0 | 2,203.1 | 417.1 | `Psi 04` 318.2 ms (26.9%), `Psi 06` 155.3 ms (13.1%), `Psi 03` 141.2 ms (11.9%) |
| `scale_files_16x` | PASS | 1,166.3 | 2,109.4 | 432.3 | `Psi 04` 324.6 ms (27.8%), `Psi 06` 155.1 ms (13.3%), `Psi 03` 144.5 ms (12.4%) |
| `scale_joins_1x` | PASS | 1,071.8 | 1,593.8 | 385.5 | `Psi 04` 322.7 ms (30.1%), `Psi 03` 146.9 ms (13.7%), `Psi 02` 129.1 ms (12.0%) |
| `scale_joins_4x` | PASS | 1,063.3 | 1,953.1 | 484.9 | `Psi 04` 325.0 ms (30.6%), `Psi 03` 169.3 ms (15.9%), `Psi 02` 136.8 ms (12.9%) |
| `scale_joins_16x` | PASS | 1,481.3 | 4,375.0 | 601.8 | `Psi 04` 323.4 ms (21.8%), `Native 07` 209.3 ms (14.1%), `Psi 06` 171.2 ms (11.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): `Native 07: allocate` (`1.0 -> 23.7 -> 209.3 ms`, **22.7x** then **8.8x** as x86-64 exhausts general-purpose registers and spills), `Native 11: encode` (`0.5 -> 9.4 -> 5.3 ms`, **18.5x** on `1x -> 4x`, `0.5x` on `4x -> 16x`), and `Native/emit` (`6.8 -> 41.9 -> 247.0 ms`, **6.0x** then **5.8x**). `Native 02: lower` (`4.7x`), `Native 04: legalize` (`3.4x`), and `Native 05: select` (`4.3x`) stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 242.1 | 308.1 | 4.4 | 154.5 | **256.4 MiB/s** (51.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 114.0 | 238.7 | 8.1 | — | **544.4 MiB/s** (175.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 145.5 | 209.2 | 3.5 | 12.5 | **44.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 69.6 | 129.2 | 3.5 | 12.5 | **36.8 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 85.1 | 152.8 | 3.5 | 11.5 | **60.1 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 126.6 | 188.1 | 3.5 | 13.0 | **80.9 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** `omega_lexer` reaches **47.1% (0.47x)** of Rust `Psi 00`'s byte throughput (`256.4` vs `544.4 MiB/s` on 65.07 MB) at 4.4 MiB vs 8.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`samples/apps/squalr` at `33acfb3`, compiled with `omega.exe` at `04292d99ee9`, updated mechanically in a temporary staging copy for current core domain paths, writable locals, and explicit `requires`/`terminates?` signatures) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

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
cargo build --release -p omega
cargo bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run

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
  --run-program-timeout 120000 `
  tools\bench\build.omg -- run --mode build --runs 3 --out /out/suite_build.tsv

# 2. Payoff: runtime/v1 (build the 5 kernels, copy Rust comparator to build\bench-out\bins\rust_lexer.exe)
foreach ($k in @('omega_lexer', 'numerical', 'aggregate_memory', 'call_heavy', 'simd')) {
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
  tools\bench\build.omg -- runtime --runs 3 --out /out/runtime.tsv
```
