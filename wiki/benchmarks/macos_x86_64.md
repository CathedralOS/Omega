# `macos_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-09
- **Source revision:** `13a5db63d06`
- **Host:** Intel Core i9-9880H @ 2.30GHz (8 cores / 16 threads, 16 GiB RAM), macOS 15.8.1 (Build `24H32`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `058621b9527e216ca8b95542f47cc81705b5b621fa562420ab5f33b2fb5dc6ae`
- **Rust Psi 00 lexer comparator SHA-256:** `41f2805d0f4c15255bdde131371b63a3c5f672f41b596fcaa515558987457e9d`
- **Conditions:** The compiler and runtime suites ran sequentially on a developer laptop.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** 968.5 s.

### Compiler throughput (`suite/v1 --mode build --runs 3`)

All 13 workloads passed compilation and Mach-O emission. Wall time, CPU time, and peak RSS are medians over three runs. Stage times come from the separate instrumented runs.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (ms) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 2,287.7 | 2,784.6 | 258.4 | `Psi 02` 172.0, `Psi 05` 163.5, `Psi 06` 119.1 |
| `filesystem` | PASS | 16,892.4 | 33,458.6 | 903.2 | `Psi 04` 4,571.8, `Psi 05` 3,632.2, `Psi 06` 2,298.6 |
| `compiler_snapshot` | PASS | 6,025.5 | 15,827.0 | 442.6 | `Psi 06` 1,472.3, `Psi 02` 899.7, `Psi 05` 755.3 |
| `numerical` | PASS | 8,187.0 | 16,333.1 | 606.4 | `Psi 05` 979.8, `Psi 06` 830.4, `Psi 04` 457.3 |
| `proof_heavy` | PASS | 4,144.8 | 7,507.5 | 401.2 | `Psi 06` 575.1, `Psi 05` 319.4, `Psi 02` 176.8 |
| `generics_heavy` | PASS | 3,028.7 | 4,771.4 | 310.2 | `Psi 06` 302.3, `Psi 05` 212.0, `Psi 02` 159.5 |
| `codegen_heavy` | PASS | 8,839.9 | 17,182.1 | 602.9 | `Psi 06` 1,107.3, `Psi 05` 892.7, `Psi 04` 519.4 |
| `scale_files_1x` | PASS | 2,554.9 | 3,483.4 | 289.1 | `Psi 06` 381.5, `Psi 05` 164.3, `Psi 02` 155.2 |
| `scale_files_4x` | PASS | 2,641.6 | 3,435.9 | 281.0 | `Psi 06` 366.8, `Psi 02` 182.5, `Psi 05` 164.2 |
| `scale_files_16x` | PASS | 1,111.9 | 1,863.0 | 284.5 | `Psi 06` 154.9, `Psi 05` 66.8, `Psi 02` 59.9 |
| `scale_joins_1x` | PASS | 1,095.4 | 1,645.7 | 272.4 | `Psi 06` 96.5, `Psi 05` 64.6, `Psi 02` 55.4 |
| `scale_joins_4x` | PASS | 1,197.8 | 1,855.0 | 295.5 | `Psi 06` 129.8, `Psi 05` 77.8, `Psi 02` 59.1 |
| `scale_joins_16x` | PASS | 1,597.5 | 4,392.0 | 436.9 | `Psi 06` 359.5, `Psi 05` 83.5, `Psi 02` 62.8 |

### Native runtime (`runtime/v1 --runs 3`)

All seven kernels passed. All six Omega-emitted executables verified native/Psi agreement before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` | AGREE | 234.3 | 244.9 | 1.1 | 113.1 | 264.9 MiB/s (53.0 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` | SKIP | 122.4 | 153.2 | 3.4 | 2,626.2 | 507.1 MiB/s (163.3 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 97.1 | 104.6 | 0.6 | 20.4 | 65.9 M steps/s | `4220119318516040904` |
| `aggregate_memory` | AGREE | 66.1 | 75.8 | 0.6 | 20.4 | 38.8 M records/s | `407038399449500783` |
| `call_heavy` | AGREE | 115.3 | 125.7 | 0.6 | 20.4 | 44.4 M dispatches/s | `14097135984413816762` |
| `simd` | AGREE | 11.1 | 21.6 | 0.6 | 20.4 | 925.7 M lanes/s | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.5 | 10.7 | 0.6 | 28.4 | 2,745.2 M ops/s | `11857269905083354669` |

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
