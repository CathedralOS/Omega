# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `8cc2caae56d`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `e793ced8781219b286fe970354b5e687c36c1633b5ceefd15d420b3ef7b2cb63` (`130,621,792` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `afbd511b761214237f5d13d5c6aa330316232444dcdabde995727e4fd6843e8a` (`lexing_lexer_timing`, `2,595,056` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench` with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `130.0 s` (`mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass (including `Build & Dependencies` stage attribution).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 564.5 | 921.9 | 326.4 | `Psi 04` 171.7 ms (30.4%), `Psi 03` 123.4 ms (21.9%), `Psi 02` 114.4 ms (20.3%) |
| `filesystem` | PASS | 4,794.5 | 12,487.1 | 1,104.6 | `Psi 04` 1,036.9 ms (21.6%), `Psi 05` 894.3 ms (18.7%), `Psi 02` 701.9 ms (14.6%) |
| `compiler_snapshot` | PASS | 1,015.9 | 4,643.9 | 654.0 | `Psi 06` 313.5 ms (30.9%), `Psi 03` 205.2 ms (20.2%), `Psi 02` 181.7 ms (17.9%) |
| `numerical` | PASS | 2,970.6 | 6,483.8 | 794.7 | `Psi 02` 719.2 ms (24.2%), `Psi 03` 592.4 ms (19.9%), `Psi 05` 382.4 ms (12.9%) |
| `proof_heavy` | PASS | 2,185.3 | 4,615.7 | 686.2 | `Psi 02` 507.6 ms (23.2%), `Psi 03` 476.3 ms (21.8%), `Psi 06` 364.5 ms (16.7%) |
| `generics_heavy` | PASS | 1,110.7 | 1,770.8 | 396.5 | `Psi 04` 244.6 ms (22.0%), `Psi 06` 165.1 ms (14.9%), `Psi 03` 137.2 ms (12.4%) |
| `codegen_heavy` | PASS | 4,160.3 | 7,782.7 | 786.2 | `Psi 02` 723.8 ms (17.4%), `Psi 03` 608.4 ms (14.6%), `Psi 06` 477.2 ms (11.5%) |
| `scale_files_1x` | PASS | 626.0 | 1,132.9 | 348.1 | `Psi 04` 178.3 ms (28.5%), `Psi 03` 131.0 ms (20.9%), `Psi 02` 119.9 ms (19.2%) |
| `scale_files_4x` | PASS | 630.8 | 1,144.3 | 348.4 | `Psi 04` 176.7 ms (28.0%), `Psi 03` 124.0 ms (19.7%), `Psi 02` 118.2 ms (18.7%) |
| `scale_files_16x` | PASS | 837.7 | 1,248.1 | 338.7 | `Psi 04` 203.4 ms (24.3%), `Psi 03` 128.4 ms (15.3%), `Psi 02` 122.8 ms (14.7%) |
| `scale_joins_1x` | PASS | 784.6 | 1,076.1 | 335.9 | `Psi 04` 240.9 ms (30.7%), `Psi 03` 144.2 ms (18.4%), `Psi 02` 139.7 ms (17.8%) |
| `scale_joins_4x` | PASS | 797.7 | 1,218.7 | 364.3 | `Psi 04` 245.9 ms (30.8%), `Psi 03` 138.8 ms (17.4%), `Psi 02` 124.7 ms (15.6%) |
| `scale_joins_16x` | PASS | 890.8 | 1,970.8 | 493.3 | `Psi 04` 233.4 ms (26.2%), `Psi 03` 149.0 ms (16.7%), `Psi 06` 143.3 ms (16.1%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 04: legalize` (`5.1 -> 14.3 ms`, `2.7x`), `Native 05: select` (`1.7 -> 4.4 ms`, `2.5x`), `Native 11: encode` (`1.1 -> 2.7 ms`, `2.3x`), `Psi 06: check` (`62.8 -> 141.0 ms`, `2.2x`), `Native 07: allocate` (`3.5 -> 7.8 ms`, `2.1x`), and `Native/emit` (`20.8 -> 44.4 ms`, `2.1x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 131.7 | 139.5 | 2.2 | 112.4 | **471.1 MiB/s** (94.2 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 113.8 | 128.6 | 6.1 | — | **545.2 MiB/s** (175.6 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 51.7 | 57.9 | 1.7 | 48.3 | **123.7 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 31.6 | 39.9 | 1.7 | 48.3 | **80.9 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 54.9 | 62.5 | 1.7 | 48.3 | **93.1 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 30.8 | 39.5 | 1.7 | 48.3 | **332.2 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.3 | 15.2 | 1.7 | 64.3 | **651.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **86.4% (0.86x)** of Rust `Psi 00`'s byte throughput (`471.1` vs `545.2 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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

```bash
# Build release compiler and Rust lexer comparator outside timed runs
mbx build --release -p omega < /dev/null
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run < /dev/null

# 1. Cost: suite/v1 (--mode build --runs 3)
mbx xtask bench suite --runs 3 < /dev/null

# 2. Payoff: runtime/v1 (--runs 5, with Rust lexer comparator)
RUST_LEXER=$(find target/release -name 'lexing_lexer_timing-*' -perm -111 -type f | head -n 1)
mbx xtask bench runtime --runs 5 --rust-lexer "$RUST_LEXER" < /dev/null

# 3. Collect into wiki/benchmarks/data/ and validate
mbx xtask bench collect \
  --data-file wiki/benchmarks/data/macos_arm64--apple-m4-pro-14c-48g.json \
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --rust-lexer "$RUST_LEXER" \
  --build-wall-s 130.0 < /dev/null
mbx xtask bench validate < /dev/null
```
