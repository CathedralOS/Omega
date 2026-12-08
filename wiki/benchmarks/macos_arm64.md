# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `56df6c7e1ac`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `17a519ff069b70ebcab1343910d678653ac35a5c3eb79da9334ed12ffb9924be` (`140,011,792` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `0c5bf235ec8591bba25737db509a8f105f20f3a069ce7725da8da8d7dc742920` (`lexing_lexer_timing`, `2,613,328` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially on an idle workstation with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `56.9 s` (`mbx build --release -p omega`, warm `mbx` cache)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 runs (+1 warmup); stage medians are collected on the same runs (`--timings-tsv`).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 337.1 | 558.2 | 276.5 | `Psi 05` 22.8 ms (6.8%), `Native 01` 21.1 ms (6.3%), `Psi 06` 19.5 ms (5.8%) |
| `filesystem` | PASS | 2,647.9 | 7,885.9 | 980.8 | `Psi 04` 608.3 ms (23.0%), `Psi 05` 568.6 ms (21.5%), `Psi 06` 358.1 ms (13.5%) |
| `compiler_snapshot` | PASS | 822.1 | 3,820.3 | 497.4 | `Psi 06` 260.9 ms (31.7%), `Psi 05` 103.2 ms (12.6%), `Psi 02` 83.3 ms (10.1%) |
| `numerical` | PASS | 1,307.3 | 3,511.0 | 665.6 | `Psi 05` 170.4 ms (13.0%), `Psi 06` 162.2 ms (12.4%), `Psi 04` 57.9 ms (4.4%) |
| `proof_heavy` | PASS | 775.2 | 2,003.5 | 461.6 | `Psi 06` 216.6 ms (27.9%), `Psi 05` 49.5 ms (6.4%), `Native 01` 22.2 ms (2.9%) |
| `generics_heavy` | PASS | 491.8 | 1,184.8 | 372.2 | `Psi 06` 119.7 ms (24.3%), `Psi 05` 36.0 ms (7.3%), `Native 01` 22.1 ms (4.5%) |
| `codegen_heavy` | PASS | 1,299.4 | 3,870.8 | 666.2 | `Psi 06` 188.3 ms (14.5%), `Psi 05` 171.1 ms (13.2%), `Psi 04` 57.0 ms (4.4%) |
| `scale_files_1x` | PASS | 393.2 | 755.7 | 319.4 | `Psi 06` 58.6 ms (14.9%), `Psi 05` 23.3 ms (5.9%), `Native 01` 21.7 ms (5.5%) |
| `scale_files_4x` | PASS | 396.3 | 757.2 | 309.8 | `Psi 06` 58.3 ms (14.7%), `Psi 05` 23.7 ms (6.0%), `Native 01` 21.9 ms (5.5%) |
| `scale_files_16x` | PASS | 390.6 | 762.0 | 323.3 | `Psi 06` 60.8 ms (15.6%), `Psi 05` 23.8 ms (6.1%), `Native 01` 21.8 ms (5.6%) |
| `scale_joins_1x` | PASS | 366.8 | 610.7 | 300.8 | `Psi 06` 41.6 ms (11.3%), `Psi 05` 24.0 ms (6.5%), `Native 01` 21.3 ms (5.8%) |
| `scale_joins_4x` | PASS | 449.3 | 692.5 | 307.1 | `Psi 06` 105.2 ms (23.4%), `Psi 05` 23.8 ms (5.3%), `Native 01` 21.8 ms (4.9%) |
| `scale_joins_16x` | PASS | 921.1 | 1,198.3 | 406.7 | `Psi 06` 557.1 ms (60.5%), `Psi 05` 24.8 ms (2.7%), `Native 01` 23.3 ms (2.5%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Psi 06: check` (`105.2 -> 557.0 ms`, `5.2x`, flagged `SUPERLINEAR (>5.0x)`). Native backend stages remain well within `<= 5.0x`: `Native 02: lower` (`0.5 -> 1.8 ms`, `3.5x`), `Native 06: optimize` (`0.5 -> 1.7 ms`, `2.9x`), `Native 11: encode` (`0.5 -> 1.5 ms`, `2.9x`), `Native 04: legalize` (`2.5 -> 7.3 ms`, `2.8x`), `Native 05: select` (`2.6 -> 4.9 ms`, `1.8x`), `Native 07: allocate` (`3.3 -> 5.0 ms`, `1.4x`), and `Native/emit` (`11.4 -> 24.9 ms`, `2.1x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 118.6 | 125.3 | 2.2 | 112.4 | **523.2 MiB/s** (104.6 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 110.5 | 122.2 | 6.1 | — | **561.7 MiB/s** (180.9 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 49.8 | 53.9 | 1.7 | 48.3 | **128.5 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 22.5 | 26.8 | 1.7 | 48.3 | **113.7 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 47.1 | 51.1 | 1.7 | 48.3 | **108.6 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 3.0 | 7.0 | 1.7 | 48.3 | **3,418.2 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.8 | 4.8 | 1.7 | 48.3 | **4,847.6 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **93.1% (0.93x)** of Rust `Psi 00`'s byte throughput (`523.2` vs `561.7 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
  --build-wall-s 56.9 < /dev/null
mbx xtask bench validate < /dev/null
```
