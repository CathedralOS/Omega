# `macos_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-10
- **Source revision:** `d57866be4f7`
- **Host:** Intel Core i9-9880H @ 2.30GHz (8 cores / 16 threads, 16 GiB RAM), macOS 15.8.1 (Build `24H32`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `6625e8001755c23dbc27118cc1391bb5d54dbbce5a196ec2ee53ae84e5fcc6bf`
- **Rust Psi 00 lexer comparator SHA-256:** `c99809bfbe89793c65c21a0d3603f72fa03e4248b552a29dc1be35e274007b11`
- **Conditions:** The compiler and runtime suites ran sequentially on a developer laptop.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** 820.3 s.

### Compiler throughput (`suite/v1 --mode build --runs 3`)

All 13 workloads passed compilation and Mach-O emission. Wall time, CPU time, and peak RSS are medians over three runs. Stage times come from the separate instrumented runs.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (ms) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 474.4 | 881.4 | 245.3 | `Psi 02` 52.6, `Psi 05` 38.3, `Psi 06` 24.7 |
| `filesystem` | PASS | 5,079.8 | 17,718.0 | 928.3 | `Psi 04` 1,365.8, `Psi 05` 1,240.2, `Psi 06` 734.3 |
| `compiler_snapshot` | PASS | 223.4 | 376.0 | 132.3 | `Psi 02` 13.2, `Psi 03` 5.1, `Psi 04` 5.0 |
| `numerical` | PASS | 2,135.9 | 7,796.5 | 624.4 | `Psi 06` 318.6, `Psi 05` 289.6, `Psi 02` 136.2 |
| `proof_heavy` | PASS | 990.5 | 3,074.8 | 393.9 | `Psi 06` 169.4, `Psi 05` 93.0, `Psi 02` 62.8 |
| `generics_heavy` | PASS | 716.0 | 2,175.4 | 302.6 | `Psi 05` 85.2, `Psi 06` 83.0, `Psi 02` 55.8 |
| `codegen_heavy` | PASS | 2,165.3 | 8,522.2 | 629.9 | `Psi 06` 350.1, `Psi 05` 289.3, `Psi 02` 126.6 |
| `scale_files_1x` | PASS | 561.0 | 1,259.7 | 287.3 | `Psi 02` 55.3, `Psi 06` 40.7, `Psi 05` 38.0 |
| `scale_files_4x` | PASS | 568.6 | 1,287.3 | 289.3 | `Psi 02` 55.9, `Psi 06` 42.9, `Psi 05` 37.6 |
| `scale_files_16x` | PASS | 564.7 | 1,277.1 | 288.7 | `Psi 02` 54.3, `Psi 06` 43.1, `Psi 05` 38.2 |
| `scale_joins_1x` | PASS | 550.6 | 1,052.3 | 281.5 | `Psi 02` 53.2, `Psi 05` 40.1, `Psi 06` 26.0 |
| `scale_joins_4x` | PASS | 573.6 | 1,254.8 | 292.2 | `Psi 02` 53.8, `Psi 06` 44.3, `Psi 05` 40.6 |
| `scale_joins_16x` | PASS | 850.7 | 2,938.3 | 418.2 | `Psi 06` 208.7, `Psi 02` 55.1, `Psi 05` 43.2 |

### Native runtime (`runtime/v1 --runs 3`)

All seven kernels passed. All six Omega-emitted executables verified native/Psi agreement before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` | AGREE | 167.4 | 179.4 | 1.1 | 113.1 | 370.8 MiB/s (74.1 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` | SKIP | 114.8 | 148.7 | 3.4 | 3,134.9 | 540.8 MiB/s (174.2 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 81.9 | 89.5 | 0.6 | 20.4 | 78.1 M steps/s | `4220119318516040904` |
| `aggregate_memory` | AGREE | 54.7 | 61.8 | 0.6 | 20.4 | 46.8 M records/s | `407038399449500783` |
| `call_heavy` | AGREE | 83.5 | 91.4 | 0.6 | 16.3 | 61.3 M dispatches/s | `14097135984413816762` |
| `simd` | AGREE | 7.2 | 15.7 | 0.6 | 20.4 | 1,420.2 M lanes/s | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.5 | 10.8 | 0.6 | 28.4 | 2,746.6 M ops/s | `11857269905083354669` |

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
