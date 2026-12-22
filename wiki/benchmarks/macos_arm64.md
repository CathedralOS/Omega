# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `8dd26bd49cb`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `f935004fd702455e2c55fb42ed83034edd0c67de9d69871ad1937bbb70485902` (`140,095,008` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `dcebee9450629bc1e85163519a3a4ce868b2e1c1841b06532e22a8ecf2600345` (`lexing_lexer_timing`, `2,613,328` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially on an idle workstation with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `162.0 s` (`mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 runs (+1 warmup); stage medians are collected on the same runs (`--timings-tsv`).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 286.6 | 528.1 | 280.8 | `Psi 05` 23.5 ms (8.2%), `Native 01` 21.4 ms (7.5%), `Psi 06` 19.4 ms (6.8%) |
| `filesystem` | PASS | 2,489.3 | 7,724.1 | 993.9 | `Psi 04` 606.5 ms (24.4%), `Psi 05` 562.8 ms (22.6%), `Psi 06` 344.2 ms (13.8%) |
| `compiler_snapshot` | PASS | 782.9 | 3,734.2 | 491.5 | `Psi 06` 263.1 ms (33.6%), `Psi 05` 104.4 ms (13.3%), `Psi 02` 82.8 ms (10.6%) |
| `numerical` | PASS | 1,177.0 | 3,421.5 | 633.8 | `Psi 05` 172.1 ms (14.6%), `Psi 06` 156.4 ms (13.3%), `Psi 04` 56.0 ms (4.8%) |
| `proof_heavy` | PASS | 700.6 | 1,958.1 | 439.2 | `Psi 06` 221.2 ms (31.6%), `Psi 05` 50.3 ms (7.2%), `Native 01` 22.1 ms (3.2%) |
| `generics_heavy` | PASS | 438.5 | 1,144.4 | 375.4 | `Psi 06` 124.4 ms (28.4%), `Psi 05` 36.5 ms (8.3%), `Native 01` 22.6 ms (5.2%) |
| `codegen_heavy` | PASS | 1,181.9 | 3,775.4 | 634.9 | `Psi 06` 198.7 ms (16.8%), `Psi 05` 168.8 ms (14.3%), `Psi 04` 55.5 ms (4.7%) |
| `scale_files_1x` | PASS | 340.5 | 711.4 | 308.8 | `Psi 06` 61.8 ms (18.1%), `Psi 05` 24.0 ms (7.0%), `Native 01` 21.8 ms (6.4%) |
| `scale_files_4x` | PASS | 335.3 | 722.3 | 310.5 | `Psi 06` 59.3 ms (17.7%), `Psi 05` 23.7 ms (7.1%), `Native 01` 22.1 ms (6.6%) |
| `scale_files_16x` | PASS | 338.0 | 717.4 | 311.6 | `Psi 06` 59.5 ms (17.6%), `Psi 05` 23.4 ms (6.9%), `Native 01` 21.9 ms (6.5%) |
| `scale_joins_1x` | PASS | 310.7 | 568.8 | 304.1 | `Psi 06` 41.6 ms (13.4%), `Psi 05` 24.0 ms (7.7%), `Native 01` 21.8 ms (7.0%) |
| `scale_joins_4x` | PASS | 318.7 | 688.3 | 353.2 | `Psi 06` 38.3 ms (12.0%), `Psi 05` 24.4 ms (7.7%), `Native 01` 21.9 ms (6.9%) |
| `scale_joins_16x` | PASS | 424.0 | 1,273.3 | 469.3 | `Psi 06` 102.2 ms (24.1%), `Psi 05` 25.8 ms (6.1%), `Native 01` 23.7 ms (5.6%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`; `Psi 06: check` dropped from `557.1 ms` / `5.2x` to `102.2 ms` / `2.67x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 116.7 | 124.7 | 2.2 | 112.4 | **531.5 MiB/s** (106.2 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 110.3 | 122.7 | 6.1 | — | **562.1 MiB/s** (181.0 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 47.7 | 52.5 | 1.7 | 48.3 | **134.1 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 22.3 | 25.9 | 1.7 | 48.3 | **114.3 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 46.3 | 50.0 | 1.7 | 48.3 | **110.5 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 2.9 | 6.3 | 1.7 | 48.3 | **3,448.9 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 0.8 | 4.4 | 1.7 | 48.3 | **5,100.8 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **94.5% (0.94x)** of Rust `Psi 00`'s byte throughput (`531.5` vs `562.1 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
./target/release/xtask bench suite --runs 3 < /dev/null

# 2. Payoff: runtime/v1 (--runs 5, with Rust lexer comparator)
RUST_LEXER=$(find target/release -name 'lexing_lexer_timing-*' -perm -111 -type f | head -n 1)
./target/release/xtask bench runtime --runs 5 --rust-lexer "$RUST_LEXER" < /dev/null

# 3. Collect into wiki/benchmarks/data/ and validate
./target/release/xtask bench collect \
  --data-file wiki/benchmarks/data/macos_arm64--apple-m4-pro-14c-48g.json \
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --rust-lexer "$RUST_LEXER" \
  --build-wall-s 56.9 < /dev/null
./target/release/xtask bench validate < /dev/null
```
