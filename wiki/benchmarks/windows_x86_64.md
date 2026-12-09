# `windows_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) and Squalr application measurements for
`windows_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `2e2f4902477`
- **Host:** Intel Core i9-12900K (16 cores / 24 logical CPUs, 128 GiB RAM), Windows 11 Pro (`10.0.26200`, Build `26200`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (`mbx 1.29.2-omega.3`, outside timed runs)
- **Release `omega.exe` SHA-256:** `5d13369110fe148a5142b2be942cf8906cb3340e393070a6d740a92f88e201e9` (`169,043,456` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `b39e2764e4f99717f0a62f22b5a71c9c767f01179b6318d62e4d361e6d5a6354` (`lexing_lexer_timing`, `2,562,560` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and Squalr ran sequentially with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 32s` (`331.9 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Windows PE emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3-run medians).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 582.4 | 578.1 | 288.3 | `Psi 05` 30.0 ms (5.2%), `Psi 06` 27.6 ms (4.7%), `Psi 02` 24.8 ms (4.3%) |
| `filesystem` | PASS | 4,246.8 | 11,062.5 | 915.3 | `Psi 04` 937.3 ms (22.1%), `Psi 05` 685.4 ms (16.1%), `Psi 06` 573.3 ms (13.5%) |
| `compiler_snapshot` | PASS | 1,206.0 | 6,281.2 | 516.3 | `Psi 06` 315.6 ms (26.2%), `Psi 05` 139.0 ms (11.5%), `Psi 02` 118.9 ms (9.9%) |
| `numerical` | PASS | 2,014.1 | 5,796.9 | 677.1 | `Psi 06` 235.9 ms (11.7%), `Psi 05` 163.8 ms (8.1%), `Psi 04` 81.8 ms (4.1%) |
| `proof_heavy` | PASS | 1,147.3 | 2,187.5 | 432.6 | `Psi 06` 122.8 ms (10.7%), `Psi 05` 62.6 ms (5.5%), `Psi 02` 32.6 ms (2.8%) |
| `generics_heavy` | PASS | 718.1 | 1,765.6 | 391.2 | `Psi 06` 84.8 ms (11.8%), `Psi 05` 42.3 ms (5.9%), `Psi 02` 26.9 ms (3.7%) |
| `codegen_heavy` | PASS | 1,985.6 | 6,125.0 | 654.7 | `Psi 06` 266.2 ms (13.4%), `Psi 05` 161.6 ms (8.1%), `Psi 04` 80.1 ms (4.0%) |
| `scale_files_1x` | PASS | 666.5 | 718.8 | 332.7 | `Psi 06` 88.6 ms (13.3%), `Psi 02` 30.1 ms (4.5%), `Psi 05` 29.5 ms (4.4%) |
| `scale_files_4x` | PASS | 589.9 | 796.9 | 323.7 | `Psi 06` 84.6 ms (14.3%), `Psi 05` 27.5 ms (4.7%), `Psi 02` 27.5 ms (4.7%) |
| `scale_files_16x` | PASS | 600.8 | 984.4 | 328.2 | `Psi 06` 86.9 ms (14.5%), `Psi 05` 29.4 ms (4.9%), `Psi 02` 27.5 ms (4.6%) |
| `scale_joins_1x` | PASS | 547.8 | 578.1 | 300.0 | `Psi 06` 59.6 ms (10.9%), `Psi 05` 29.3 ms (5.3%), `Psi 02` 26.0 ms (4.7%) |
| `scale_joins_4x` | PASS | 546.3 | 906.2 | 354.4 | `Psi 06` 57.3 ms (10.5%), `Psi 05` 29.6 ms (5.4%), `Psi 02` 27.0 ms (4.9%) |
| `scale_joins_16x` | PASS | 739.0 | 1,796.9 | 509.8 | `Psi 06` 151.1 ms (20.4%), `Psi 05` 31.4 ms (4.2%), `Psi 02` 25.8 ms (3.5%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x -> 16x`, 4 -> 16 -> 64 live locals across joins): none (`0` superlinear flags; `Native 07: allocate` was `1.8 -> 3.3 -> 8.9 ms`, `1.8x -> 2.7x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 104.7 | 158.3 | 4.3 | 117.5 | **592.5 MiB/s** (118.4 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 113.6 | 200.7 | 8.0 | 2,502.5 | **546.0 MiB/s** (175.9 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 45.3 | 98.9 | 3.5 | 9.5 | **141.2 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 34.5 | 91.2 | 3.5 | 10.0 | **74.0 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 62.3 | 116.8 | 3.5 | 9.5 | **82.1 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 4.2 | 57.8 | 3.5 | 9.5 | **2,409.4 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.9 | 52.7 | 3.5 | 21.0 | **4,357.4 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **108.5% (1.08x)** of Rust `Psi 00`'s byte throughput (`592.5` vs `546.0 MiB/s` on 65.07 MB) at `4.3 MiB` vs `8.0 MiB` peak RSS and `117.5 KiB` native PE size. (Rust counts whitespace/comment tokens separately.)

### App Benchmarks: Squalr (`squalr-engine-scanning`, Omega vs. Rust)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `windows_x86_64` in both Omega (`CathedralOS/Squalr-Omega` at `ae6c629`, built with `omega.exe` at `2e2f4902477`) and upstream Rust (`Squalr/Squalr` at pinned commit `568aa7589b68`, `nightly-2026-02-07 --release`, `RAYON_NUM_THREADS=1`). Medians are over 3 runs after 1 warmup run; all 6 workloads verified exact match counts and FNV-1a address/value checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `3.0 s` (Omega `omega --target windows_x86_64`) vs `32.4 s` (Rust clean `CARGO_TARGET_DIR`, `cargo +nightly-2026-02-07 build --release -p squalr-engine-scanning --bin squalr_bench_rust`) — **10.8x** faster
- **Native PE binary size:** `76.0 KiB` (`77,824` bytes) vs `980.0 KiB` (`1,003,520` bytes) — **12.9x** smaller
- **Peak working set (Win32 `GetProcessMemoryInfo`):** `3.9 MiB` vs `4.8 MiB`

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Share | Omega (ms) | Rust (ms) | Checksum (FNV-1a) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **3,175.3** | 2,726.5 | 116.5% | 31.49 | 36.68 | `336097170023527205` |
| Byte Array Masked | BIT-EXACT | 7,680 | **679.9** | 564.1 | 120.5% | 44.13 | 53.19 | `3031459206005545765` |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **3,554.5** | 2,997.2 | 118.6% | 28.13 | 33.36 | `15672750662771237669` |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **12,322.3** | 11,042.2 | 111.6% | 8.12 | 9.06 | `15672750662771237669` |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **1,032.6** | 1,153.8 | 89.5% | 123.96 | 110.94 | `14117460274232697637` |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **22,681.0** | 13,828.3 | 164.0% | 5.64 | 9.26 | `5858831575567069989` |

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
  --build-wall-s 331.9
```
