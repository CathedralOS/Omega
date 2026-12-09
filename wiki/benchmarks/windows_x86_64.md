# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `09ef8f7d331`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `0ea70f50a6e6be4458197dd78e37ff16d51aa79ac6cbaecd14dce579aefa2a36` (`168,098,816` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `dee00c09d8eda41450b69032f65cf3ceaf6b2cf9177a8ef6d56bf2a9597e11ef` (`lexing_lexer_timing`, `2,648,064` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 46s` (`346.0 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 547.5 | 734.4 | 285.0 | `Psi 05` 30.7 ms (5.6%), `Native 01` 28.8 ms (5.3%), `Psi 02` 24.4 ms (4.5%) |
| `filesystem` | PASS | 4,497.5 | 12,484.4 | 949.6 | `Psi 04` 917.4 ms (20.4%), `Psi 05` 808.4 ms (18.0%), `Psi 06` 600.9 ms (13.4%) |
| `compiler_snapshot` | PASS | 1,258.9 | 6,093.8 | 518.8 | `Psi 06` 444.9 ms (35.3%), `Psi 05` 131.1 ms (10.4%), `Psi 02` 117.6 ms (9.3%) |
| `numerical` | PASS | 2,128.0 | 5,703.1 | 620.5 | `Psi 06` 242.3 ms (11.4%), `Psi 05` 229.6 ms (10.8%), `Psi 04` 81.6 ms (3.8%) |
| `proof_heavy` | PASS | 1,330.7 | 2,765.6 | 436.1 | `Psi 06` 368.0 ms (27.7%), `Psi 05` 71.8 ms (5.4%), `Psi 02` 33.9 ms (2.5%) |
| `generics_heavy` | PASS | 743.4 | 1,828.1 | 392.4 | `Psi 06` 175.1 ms (23.6%), `Psi 05` 44.7 ms (6.0%), `Native 01` 29.3 ms (3.9%) |
| `codegen_heavy` | PASS | 1,971.9 | 6,140.6 | 607.4 | `Psi 06` 276.3 ms (14.0%), `Psi 05` 228.1 ms (11.6%), `Psi 04` 81.9 ms (4.2%) |
| `scale_files_1x` | PASS | 592.7 | 1,015.6 | 322.0 | `Psi 06` 84.4 ms (14.2%), `Psi 05` 29.5 ms (5.0%), `Native 01` 28.7 ms (4.8%) |
| `scale_files_4x` | PASS | 598.2 | 1,093.8 | 323.9 | `Psi 06` 86.3 ms (14.4%), `Psi 05` 30.6 ms (5.1%), `Native 01` 28.5 ms (4.8%) |
| `scale_files_16x` | PASS | 607.5 | 921.9 | 327.6 | `Psi 06` 89.3 ms (14.7%), `Native 01` 29.5 ms (4.9%), `Psi 05` 29.4 ms (4.8%) |
| `scale_joins_1x` | PASS | 551.6 | 921.9 | 301.7 | `Psi 06` 57.7 ms (10.5%), `Psi 05` 29.1 ms (5.3%), `Native 01` 28.0 ms (5.1%) |
| `scale_joins_4x` | PASS | 558.6 | 781.2 | 365.5 | `Psi 06` 55.0 ms (9.8%), `Psi 05` 30.7 ms (5.5%), `Native 01` 28.4 ms (5.1%) |
| `scale_joins_16x` | PASS | 719.7 | 1,921.9 | 488.4 | `Psi 06` 150.0 ms (20.8%), `Psi 05` 33.8 ms (4.7%), `Native 01` 31.6 ms (4.4%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.1 -> 1.6 -> 3.6 ms`, `1.4x -> 2.1x`, and `Native/emit` was `6.9 -> 11.7 -> 33.0 ms`, `1.6x -> 2.8x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 3`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 168.4 | 224.4 | 4.3 | 111.5 | **368.4 MiB/s** (73.6 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 119.7 | 217.5 | 8.1 | 2,586.0 | **518.0 MiB/s** (166.8 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 42.2 | 91.2 | 3.5 | 9.5 | **151.3 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 33.9 | 86.3 | 3.5 | 10.0 | **75.4 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 59.8 | 109.8 | 3.5 | 9.5 | **85.4 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.3 | 61.9 | 3.5 | 9.0 | **2,331.5 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 51.5 | 3.5 | 20.5 | **4,376.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **71.1% (0.71x)** of Rust `Psi 00`'s byte throughput (`368.4` vs `518.0 MiB/s` on 65.07 MB) at 4.3 MiB vs 8.1 MiB peak RSS and `111.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`samples/apps/squalr` at `33acfb3`, built with `omega.exe` at `09ef8f7d331`, updated mechanically in a temporary staging copy for current core domain paths, writable locals, and explicit `requires`/`terminates?`/domain-strip casts) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `5.3 s` (Omega `omega build --target windows_x86_64`) vs `38.6 s` (Rust clean `CARGO_TARGET_DIR`, `cargo build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **7.3x** faster
- **Native PE binary size:** `183.0 KiB` (`187,392` bytes) vs `983.0 KiB` (`1,006,592` bytes) — **5.4x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `5.0 MiB` vs `4.7 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array (Boyer-Moore) | BIT-EXACT | 25,600 | **475.2** | 2,692.8 | 17.6% | 210.4 | 37.1 | `336097170023527205` |
| Byte Array (Masked) | BIT-EXACT | 7,680 | **125.0** | 559.5 | 22.3% | 240.0 | 53.6 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **301.6** | 2,959.4 | 10.2% | 331.6 | 33.8 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **330.3** | 11,373.8 | 2.9% | 302.8 | 8.8 | `15672750662771237669` |
| Pointer Scan (Binary, 128 ranges) | BIT-EXACT | 32,768 | **137.9** | 1,049.2 | 13.1% | 928.2 | 122.0 | `14117460274232697637` |
| Pointer Scan (Linear, 4 ranges) | BIT-EXACT | 1,024 | **341.4** | 10,403.4 | 3.3% | 375.0 | 12.3 | `5858831575567069989` |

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
  --build-wall-s 346.0
```
