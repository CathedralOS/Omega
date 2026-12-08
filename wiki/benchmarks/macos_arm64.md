# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `c4ba22dccbc`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `7f01dd149e1c3169f956533c59285bc998f07d2be93d85b8e399229a040a6c57` (`139,270,784` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `8c0b1c0a24801cf408ae8f388975f20a4e779fc24ddc7d33b74083ebb18167fa` (`lexing_lexer_timing`, `2,613,280` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench all` with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `210.4 s` (`mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 runs (+1 warmup); stage medians are collected on the same runs (`--timings-tsv`).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 370.0 | 607.9 | 318.0 | `Psi 02` 35.3 ms (9.5%), `Psi 05` 31.5 ms (8.5%), `Psi 03` 24.6 ms (6.6%) |
| `filesystem` | PASS | 2,751.9 | 8,119.7 | 1,091.2 | `Psi 04` 627.8 ms (22.8%), `Psi 05` 601.6 ms (21.9%), `Psi 06` 374.4 ms (13.6%) |
| `compiler_snapshot` | PASS | 914.2 | 4,334.5 | 552.0 | `Psi 06` 275.9 ms (30.2%), `Psi 05` 108.9 ms (11.9%), `Psi 02` 103.8 ms (11.4%) |
| `numerical` | PASS | 1,466.8 | 3,879.4 | 753.3 | `Psi 06` 216.2 ms (14.7%), `Psi 05` 201.8 ms (13.8%), `Psi 02` 69.1 ms (4.7%) |
| `proof_heavy` | PASS | 995.0 | 2,256.7 | 512.2 | `Psi 06` 255.3 ms (25.7%), `Psi 05` 86.8 ms (8.7%), `Psi 02` 46.1 ms (4.6%) |
| `generics_heavy` | PASS | 705.9 | 1,228.8 | 416.0 | `Psi 06` 150.1 ms (21.3%), `Psi 05` 81.9 ms (11.6%), `Psi 02` 45.9 ms (6.5%) |
| `codegen_heavy` | PASS | 2,168.9 | 4,700.6 | 782.8 | `Psi 06` 500.5 ms (23.1%), `Psi 05` 346.9 ms (16.0%), `Psi 04` 102.0 ms (4.7%) |
| `scale_files_1x` | PASS | 623.5 | 779.7 | 343.2 | `Psi 06` 92.7 ms (14.9%), `Psi 02` 47.6 ms (7.6%), `Psi 05` 45.1 ms (7.2%) |
| `scale_files_4x` | PASS | 578.2 | 755.9 | 343.0 | `Psi 06` 84.2 ms (14.6%), `Psi 05` 48.2 ms (8.3%), `Psi 04` 41.2 ms (7.1%) |
| `scale_files_16x` | PASS | 587.1 | 784.9 | 347.4 | `Psi 06` 86.2 ms (14.7%), `Psi 05` 46.2 ms (7.9%), `Psi 02` 39.5 ms (6.7%) |
| `scale_joins_1x` | PASS | 546.3 | 640.1 | 336.3 | `Psi 06` 57.0 ms (10.4%), `Psi 02` 42.3 ms (7.7%), `Psi 05` 41.1 ms (7.5%) |
| `scale_joins_4x` | PASS | 533.0 | 762.7 | 374.4 | `Psi 06` 49.8 ms (9.3%), `Psi 02` 38.3 ms (7.2%), `Psi 05` 34.3 ms (6.4%) |
| `scale_joins_16x` | PASS | 540.3 | 1,455.3 | 528.2 | `Psi 06` 131.0 ms (24.2%), `Psi 02` 38.2 ms (7.1%), `Psi 05` 34.7 ms (6.4%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 06: optimize` (`0.5 -> 1.5 ms`, `3.0x`), `Native 11: encode` (`0.6 -> 1.7 ms`, `2.6x`), `Native 04: legalize` (`3.3 -> 8.2 ms`, `2.4x`), `Native 05: select` (`3.0 -> 4.9 ms`, `1.6x`), `Native 07: allocate` (`3.5 -> 5.6 ms`, `1.5x`), and `Native/emit` (`15.1 -> 26.7 ms`, `1.7x`) all stay well within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 133.5 | 145.5 | 2.2 | 112.4 | **464.7 MiB/s** (92.9 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 114.4 | 132.3 | 6.1 | — | **542.1 MiB/s** (174.6 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 51.6 | 60.2 | 1.7 | 48.3 | **123.9 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 31.2 | 36.2 | 1.7 | 48.3 | **82.0 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 55.2 | 60.5 | 1.7 | 48.3 | **92.5 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 3.0 | 7.8 | 1.7 | 48.3 | **3,369.5 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.7 | 5.4 | 1.7 | 48.3 | **5,527.6 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **85.7% (0.85x)** of Rust `Psi 00`'s byte throughput (`464.7` vs `542.1 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
  --build-wall-s 210.4 < /dev/null
mbx xtask bench validate < /dev/null
```
