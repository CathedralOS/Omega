# `macos_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `c2a2e8c97c9`
- **Host:** Intel Core i9-9880H @ 2.30GHz (8 cores / 16 threads, 16 GiB RAM), macOS 15.8.1 (Build `24H32`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `1c01a55f4c8963c439a58e72aa1d097a5829d83c9d1a8afa6b8f97908ddcf0de`
- **Rust Psi 00 lexer comparator SHA-256:** `75bda67f0657c1f2a5d80197c860d3ab55df85b34740367506c507dad4d469a6`
- **Conditions:** Measured on a developer laptop. The compiler suite ran first, and the full runtime suite was rerun with the Rust lexer comparator path supplied explicitly.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** 680.7 s.

### Compiler throughput (`suite/v1 --mode build --runs 3`)

All 13 workloads passed compilation and Mach-O emission. Wall time, CPU time, and peak RSS are medians over three runs. Stage times come from the separate instrumented runs.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (ms) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 707.0 | 1,073.2 | 259.3 | `Psi 05` 57.9, `Psi 02` 46.3, `Psi 06` 44.2 |
| `filesystem` | PASS | 5,322.7 | 16,535.0 | 949.4 | `Psi 04` 1,404.5, `Psi 05` 1,167.0, `Psi 06` 733.6 |
| `compiler_snapshot` | PASS | 1,777.4 | 8,554.8 | 432.6 | `Psi 06` 454.2, `Psi 05` 249.9, `Psi 02` 207.6 |
| `numerical` | PASS | 2,584.0 | 7,502.2 | 614.0 | `Psi 06` 320.6, `Psi 05` 295.6, `Psi 04` 150.8 |
| `proof_heavy` | PASS | 1,341.2 | 3,143.9 | 398.2 | `Psi 06` 190.5, `Psi 05` 104.8, `Psi 02` 61.6 |
| `generics_heavy` | PASS | 886.4 | 2,076.6 | 312.9 | `Psi 06` 121.1, `Psi 05` 83.6, `Psi 02` 52.7 |
| `codegen_heavy` | PASS | 2,566.7 | 8,354.7 | 613.9 | `Psi 06` 352.0, `Psi 05` 290.4, `Psi 04` 147.4 |
| `scale_files_1x` | PASS | 812.2 | 1,403.3 | 284.6 | `Psi 06` 125.6, `Psi 05` 56.7, `Psi 02` 51.2 |
| `scale_files_4x` | PASS | 799.5 | 1,401.7 | 282.4 | `Psi 06` 125.0, `Psi 05` 56.7, `Psi 02` 52.2 |
| `scale_files_16x` | PASS | 803.8 | 1,392.5 | 282.9 | `Psi 06` 125.8, `Psi 05` 58.6, `Psi 02` 53.4 |
| `scale_joins_1x` | PASS | 739.9 | 1,118.5 | 274.9 | `Psi 06` 84.0, `Psi 05` 58.9, `Psi 02` 49.3 |
| `scale_joins_4x` | PASS | 777.8 | 1,379.4 | 288.1 | `Psi 06` 83.4, `Psi 05` 58.5, `Psi 02` 48.5 |
| `scale_joins_16x` | PASS | 1,068.2 | 3,200.4 | 438.6 | `Psi 06` 250.6, `Psi 05` 63.3, `Psi 02` 50.5 |

Neither scaling family triggered a superlinear flag. The `scale_joins` 4x to 16x step recorded a 5.6x change in Native 02 at 4.8 ms, below the suite’s 5 ms threshold.

### Native runtime (`runtime/v1 --runs 3`)

All seven kernels passed. All six Omega-emitted executables verified native/Psi agreement before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` | AGREE | 186.8 | 201.2 | 1.1 | 113.1 | 332.2 MiB/s (66.4 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` | SKIP | 121.7 | 157.4 | 3.4 | 2,630.1 | 510.1 MiB/s (164.3 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 88.7 | 98.8 | 0.6 | 20.4 | 72.1 M steps/s | `4220119318516040904` |
| `aggregate_memory` | AGREE | 57.5 | 69.5 | 0.6 | 20.4 | 44.5 M records/s | `407038399449500783` |
| `call_heavy` | AGREE | 95.4 | 105.4 | 0.6 | 20.4 | 53.7 M dispatches/s | `14097135984413816762` |
| `simd` | AGREE | 9.1 | 19.8 | 0.6 | 20.4 | 1,120.0 M lanes/s | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.5 | 11.1 | 0.6 | 28.4 | 2,767.1 M ops/s | `11857269905083354669` |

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

Build the release compiler and comparator. Pass the comparator executable path printed by `mbx bench` in `RUST_LEXER`.

```bash
mbx build --release -p omega < /dev/null
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run < /dev/null
mbx xtask bench suite --mode build --runs 3 < /dev/null
mbx xtask bench runtime --runs 3 --rust-lexer "$RUST_LEXER" < /dev/null
mbx xtask bench validate < /dev/null
```
