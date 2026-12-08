# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `2b04dfffb31`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `c0bf21cf57c90cdff8ce580b01f353a6469d98871490e2cfe7b6a3a36800a848` (`155,985,920` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `f3cd716a405ae2a913f4c60c17bb8e44168dc0990a9965feece5c9bdf90e751` (`lexing_lexer_timing`, `2,640,896` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `8m 17s` (`497.4 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 954.1 | 1,531.2 | 357.0 | `Psi 04` 280.7 ms (29.4%), `Psi 03` 141.1 ms (14.8%), `Psi 02` 131.8 ms (13.8%) |
| `filesystem` | PASS | 7,104.8 | 20,484.4 | 1,181.1 | `Psi 04` 1,611.1 ms (22.7%), `Psi 06` 973.4 ms (13.7%), `Psi 05` 954.6 ms (13.4%) |
| `compiler_snapshot` | PASS | 1,498.9 | 8,484.4 | 741.5 | `Psi 06` 473.0 ms (31.6%), `Psi 03` 246.8 ms (16.5%), `Psi 02` 217.9 ms (14.5%) |
| `numerical` | PASS | 4,762.3 | 10,828.1 | 826.8 | `Psi 02` 420.5 ms (8.8%), `Psi 06` 417.9 ms (8.8%), `Psi 04` 361.0 ms (7.6%) |
| `proof_heavy` | PASS | 3,428.9 | 7,093.8 | 728.5 | `Psi 06` 387.6 ms (11.3%), `Psi 04` 288.9 ms (8.4%), `Psi 03` 154.7 ms (4.5%) |
| `generics_heavy` | PASS | 1,183.0 | 2,640.6 | 467.9 | `Psi 04` 294.5 ms (24.9%), `Psi 06` 208.0 ms (17.6%), `Psi 03` 150.7 ms (12.7%) |
| `codegen_heavy` | PASS | 4,665.7 | 11,656.2 | 850.2 | `Psi 06` 641.7 ms (13.8%), `Psi 02` 403.5 ms (8.6%), `Psi 04` 358.0 ms (7.7%) |
| `scale_files_1x` | PASS | 997.7 | 1,546.9 | 385.4 | `Psi 04` 307.2 ms (30.8%), `Psi 03` 187.5 ms (18.8%), `Psi 02` 158.6 ms (15.9%) |
| `scale_files_4x` | PASS | 998.7 | 1,593.8 | 386.1 | `Psi 04` 268.6 ms (26.9%), `Psi 03` 145.1 ms (14.5%), `Psi 02` 128.5 ms (12.9%) |
| `scale_files_16x` | PASS | 979.2 | 1,656.2 | 385.3 | `Psi 04` 269.3 ms (27.5%), `Psi 03` 139.7 ms (14.3%), `Psi 02` 127.8 ms (13.1%) |
| `scale_joins_1x` | PASS | 939.0 | 1,390.6 | 367.2 | `Psi 04` 271.8 ms (28.9%), `Psi 03` 134.5 ms (14.3%), `Psi 02` 122.7 ms (13.1%) |
| `scale_joins_4x` | PASS | 1,013.3 | 1,812.5 | 434.0 | `Psi 04` 285.2 ms (28.1%), `Psi 03` 147.8 ms (14.6%), `Psi 02` 127.7 ms (12.6%) |
| `scale_joins_16x` | PASS | 1,108.9 | 3,187.5 | 597.9 | `Psi 04` 249.5 ms (22.5%), `Psi 03` 151.0 ms (13.6%), `Psi 06` 141.7 ms (12.8%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` dropped to `1.1 -> 3.2 -> 11.6 ms`, `2.7x -> 3.5x`, and `Native/emit` dropped to `6.2 -> 13.6 -> 39.5 ms`, `2.1x -> 2.8x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 188.7 | 305.6 | 4.3 | 130.0 | **328.7 MiB/s** (65.7 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 113.0 | 297.6 | 8.1 | — | **548.8 MiB/s** (176.8 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 55.2 | 104.4 | 3.5 | 10.5 | **115.7 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 42.4 | 92.2 | 3.5 | 11.0 | **60.2 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 63.8 | 113.8 | 3.5 | 10.5 | **80.1 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 124.3 | 175.2 | 3.5 | 11.5 | **82.3 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 11.9 | 61.9 | 3.5 | 34.0 | **341.9 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **59.8% (0.59x)** of Rust `Psi 00`'s byte throughput (`328.7` vs `548.8 MiB/s` on 65.07 MB) at 4.3 MiB vs 8.1 MiB peak RSS and `130.0 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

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
