# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `2b8881b84a3`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `1f05b1d61afac72a552e9dc4a4c416f78b7c9d289f6aaeaf942b7d0c0bd3beba` (`139,706,544` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `8c0b1c0a24801cf408ae8f388975f20a4e779fc24ddc7d33b74083ebb18167fa` (`lexing_lexer_timing`, `2,613,280` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench all` with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `73.0 s` (`mbx build --release -p omega`, warm `mbx` cache)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 runs (+1 warmup); stage medians are collected on the same runs (`--timings-tsv`).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 362.2 | 595.3 | 289.3 | `Psi 05` 24.2 ms (6.7%), `Native 01` 21.7 ms (6.0%), `Psi 06` 20.2 ms (5.6%) |
| `filesystem` | PASS | 2,729.3 | 7,931.2 | 1,004.2 | `Psi 04` 631.0 ms (23.1%), `Psi 05` 577.4 ms (21.2%), `Psi 06` 369.3 ms (13.5%) |
| `compiler_snapshot` | PASS | 855.3 | 3,999.5 | 535.0 | `Psi 06` 260.1 ms (30.4%), `Psi 05` 104.2 ms (12.2%), `Psi 02` 83.8 ms (9.8%) |
| `numerical` | PASS | 1,345.0 | 3,605.5 | 671.6 | `Psi 05` 170.9 ms (12.7%), `Psi 06` 160.0 ms (11.9%), `Psi 04` 56.9 ms (4.2%) |
| `proof_heavy` | PASS | 730.7 | 2,085.3 | 471.0 | `Psi 06` 185.1 ms (25.3%), `Psi 05` 50.4 ms (6.9%), `Native 01` 22.0 ms (3.0%) |
| `generics_heavy` | PASS | 499.8 | 1,206.8 | 379.4 | `Psi 06` 121.3 ms (24.3%), `Psi 05` 36.7 ms (7.3%), `Native 01` 22.6 ms (4.5%) |
| `codegen_heavy` | PASS | 1,339.0 | 4,091.8 | 682.5 | `Psi 06` 211.9 ms (15.8%), `Psi 05` 168.8 ms (12.6%), `Psi 04` 57.3 ms (4.3%) |
| `scale_files_1x` | PASS | 406.2 | 771.7 | 314.8 | `Psi 06` 59.8 ms (14.7%), `Psi 05` 23.4 ms (5.8%), `Native 01` 22.0 ms (5.4%) |
| `scale_files_4x` | PASS | 410.1 | 783.1 | 317.8 | `Psi 06` 60.2 ms (14.7%), `Psi 05` 24.7 ms (6.0%), `Native 01` 21.8 ms (5.3%) |
| `scale_files_16x` | PASS | 403.5 | 767.1 | 320.1 | `Psi 06` 60.9 ms (15.1%), `Psi 05` 24.6 ms (6.1%), `Native 01` 21.9 ms (5.4%) |
| `scale_joins_1x` | PASS | 379.9 | 633.2 | 309.2 | `Psi 06` 41.7 ms (11.0%), `Psi 05` 24.1 ms (6.3%), `Native 01` 21.3 ms (5.6%) |
| `scale_joins_4x` | PASS | 388.4 | 749.0 | 343.8 | `Psi 06` 41.1 ms (10.6%), `Psi 05` 24.8 ms (6.4%), `Native 01` 22.6 ms (5.8%) |
| `scale_joins_16x` | PASS | 501.1 | 1,416.5 | 484.6 | `Psi 06` 120.7 ms (24.1%), `Psi 05` 26.5 ms (5.3%), `Native 01` 24.5 ms (4.9%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 04: legalize` (`2.3 -> 8.1 ms`, `3.3x`), `Native 11: encode` (`0.5 -> 1.6 ms`, `2.9x`), `Native 06: optimize` (`0.5 -> 1.5 ms`, `2.8x`), `Native 05: select` (`2.8 -> 4.8 ms`, `1.7x`), `Native 07: allocate` (`3.5 -> 5.5 ms`, `1.5x`), and `Native/emit` (`12.3 -> 26.2 ms`, `2.1x`) all stay well within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 136.2 | 145.3 | 2.2 | 112.4 | **455.5 MiB/s** (91.0 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 116.2 | 131.3 | 6.0 | — | **533.6 MiB/s** (171.8 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 53.6 | 63.1 | 1.7 | 48.3 | **119.4 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 22.7 | 31.7 | 1.7 | 48.3 | **112.7 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 49.5 | 59.4 | 1.7 | 48.3 | **103.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 3.0 | 12.1 | 1.7 | 48.3 | **3,392.9 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.8 | 8.0 | 1.7 | 48.3 | **4,801.8 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **85.3% (0.85x)** of Rust `Psi 00`'s byte throughput (`455.5` vs `533.6 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.0 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
  --build-wall-s 73.0 < /dev/null
mbx xtask bench validate < /dev/null
```
