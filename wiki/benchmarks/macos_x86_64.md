# `macos_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-10
- **Source revision:** `df00142a253`
- **Host:** Intel Core i9-9880H @ 2.30GHz (8 cores / 16 threads, 16 GiB RAM), macOS 15.8.1 (Build `24H32`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `6d5a70ca8adca7a0fcfdb3aeea78e1a2fc51cb3f2b3ae05ba9ffb620610d6245`
- **Rust Psi 00 lexer comparator SHA-256:** `1e1dda40863ce74a1557b7d9f54eb6046927a83d2926286861fa4d2cbdf52426`
- **Conditions:** The compiler and runtime suites ran sequentially on a developer laptop.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** 765.0 s.

### Compiler throughput (`suite/v1 --mode build --runs 3`)

All 13 workloads passed compilation and Mach-O emission. Wall time, CPU time, and peak RSS are medians over three runs. Stage times come from the separate instrumented runs.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (ms) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 498.6 | 933.1 | 247.5 | `Psi 02` 45.6, `Psi 05` 39.0, `Psi 06` 24.2 |
| `filesystem` | PASS | 4,915.5 | 16,935.4 | 901.2 | `Psi 04` 1,310.1, `Psi 05` 1,257.7, `Psi 06` 704.8 |
| `compiler_snapshot` | PASS | 224.7 | 370.2 | 129.8 | `Psi 02` 12.4, `Psi 03` 4.9, `Psi 04` 4.5 |
| `numerical` | PASS | 2,130.9 | 7,603.8 | 615.9 | `Psi 06` 326.2, `Psi 05` 298.6, `Psi 02` 109.3 |
| `proof_heavy` | PASS | 1,029.7 | 3,161.3 | 393.2 | `Psi 06` 175.1, `Psi 05` 100.5, `Psi 02` 54.8 |
| `generics_heavy` | PASS | 729.9 | 2,183.7 | 313.0 | `Psi 05` 83.9, `Psi 06` 80.1, `Psi 02` 48.5 |
| `codegen_heavy` | PASS | 2,123.7 | 8,338.6 | 624.6 | `Psi 06` 333.9, `Psi 05` 273.5, `Psi 02` 98.5 |
| `scale_files_1x` | PASS | 587.6 | 1,310.9 | 285.6 | `Psi 02` 47.7, `Psi 06` 40.6, `Psi 05` 37.7 |
| `scale_files_4x` | PASS | 603.0 | 1,316.2 | 287.4 | `Psi 02` 48.3, `Psi 06` 41.3, `Psi 05` 37.2 |
| `scale_files_16x` | PASS | 596.1 | 1,308.5 | 295.3 | `Psi 02` 47.6, `Psi 06` 40.6, `Psi 05` 37.2 |
| `scale_joins_1x` | PASS | 559.8 | 1,042.2 | 279.1 | `Psi 02` 45.3, `Psi 05` 38.3, `Psi 06` 25.2 |
| `scale_joins_4x` | PASS | 595.4 | 1,254.4 | 284.4 | `Psi 02` 45.9, `Psi 06` 43.0, `Psi 05` 40.0 |
| `scale_joins_16x` | PASS | 873.8 | 2,939.6 | 420.7 | `Psi 06` 208.7, `Psi 02` 47.0, `Psi 05` 42.3 |

### Native runtime (`runtime/v1 --runs 3`)

All seven kernels passed. All six Omega-emitted executables verified native/Psi agreement before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` | AGREE | 165.0 | 173.9 | 1.1 | 113.1 | 376.1 MiB/s (75.2 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` | SKIP | 110.9 | 136.7 | 3.3 | 3,122.9 | 559.6 MiB/s (180.2 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 79.5 | 85.7 | 0.6 | 20.4 | 80.5 M steps/s | `4220119318516040904` |
| `aggregate_memory` | AGREE | 50.3 | 56.1 | 0.6 | 20.4 | 50.9 M records/s | `407038399449500783` |
| `call_heavy` | AGREE | 87.6 | 94.1 | 0.6 | 16.3 | 58.4 M dispatches/s | `14097135984413816762` |
| `simd` | AGREE | 6.0 | 11.8 | 0.6 | 20.4 | 1,715.6 M lanes/s | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.3 | 7.2 | 0.6 | 28.4 | 3,147.8 M ops/s | `11857269905083354669` |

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
./target/release/xtask bench suite --mode build --runs 3 < /dev/null
./target/release/xtask bench runtime --runs 3 --rust-lexer "$RUST_LEXER" < /dev/null
./target/release/xtask bench validate < /dev/null
```
