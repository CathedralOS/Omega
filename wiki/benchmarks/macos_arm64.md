# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `8af32a8170f`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (Build `26A434`, `arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `a1ca0f9e9d7a42f49df994b35319178a7644f8129f328f51addb8579036a531a` (`130,582,416` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `44c72b8bc75e2b884ad4a092873529fd66dd2ac5ce6def0598a48a18ef91369b` (`lexing_lexer_timing`, `2,595,056` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `mbx xtask bench` with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `151.0 s` (`mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass (now including `Build & Dependencies` stage attribution).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 552.9 | 918.9 | 319.5 | `Psi 04` 168.3 ms (30.4%), `Psi 03` 120.7 ms (21.8%), `Psi 02` 111.8 ms (20.2%) |
| `filesystem` | PASS | 4,601.3 | 12,182.9 | 1,118.7 | `Psi 04` 1,016.7 ms (22.1%), `Psi 05` 856.4 ms (18.6%), `Psi 02` 664.8 ms (14.4%) |
| `compiler_snapshot` | PASS | 1,017.5 | 4,657.3 | 637.1 | `Psi 06` 320.2 ms (31.5%), `Psi 03` 202.2 ms (19.9%), `Psi 02` 178.7 ms (17.6%) |
| `numerical` | PASS | 2,838.5 | 6,337.9 | 791.6 | `Psi 02` 717.4 ms (25.3%), `Psi 03` 592.3 ms (20.9%), `Psi 05` 381.5 ms (13.4%) |
| `proof_heavy` | PASS | 2,161.2 | 4,601.0 | 682.4 | `Psi 02` 491.7 ms (22.8%), `Psi 03` 457.4 ms (21.2%), `Psi 06` 329.2 ms (15.2%) |
| `generics_heavy` | PASS | 701.2 | 1,567.9 | 395.4 | `Psi 04` 174.2 ms (24.8%), `Psi 06` 137.0 ms (19.5%), `Psi 03` 121.7 ms (17.4%) |
| `codegen_heavy` | PASS | 3,339.5 | 7,454.7 | 798.0 | `Psi 02` 714.2 ms (21.4%), `Psi 03` 591.7 ms (17.7%), `Psi 06` 462.2 ms (13.8%) |
| `scale_files_1x` | PASS | 616.4 | 1,113.0 | 353.2 | `Psi 04` 168.3 ms (27.3%), `Psi 03` 121.4 ms (19.7%), `Psi 02` 113.6 ms (18.4%) |
| `scale_files_4x` | PASS | 613.7 | 1,112.9 | 347.8 | `Psi 04` 168.4 ms (27.4%), `Psi 03` 117.5 ms (19.1%), `Psi 02` 113.3 ms (18.5%) |
| `scale_files_16x` | PASS | 620.0 | 1,118.8 | 349.4 | `Psi 04` 167.8 ms (27.1%), `Psi 03` 122.9 ms (19.8%), `Psi 02` 116.3 ms (18.8%) |
| `scale_joins_1x` | PASS | 579.8 | 964.0 | 336.9 | `Psi 04` 168.8 ms (29.1%), `Psi 03` 118.8 ms (20.5%), `Psi 02` 112.8 ms (19.5%) |
| `scale_joins_4x` | PASS | 583.7 | 1,080.4 | 378.3 | `Psi 04` 169.1 ms (29.0%), `Psi 03` 119.5 ms (20.5%), `Psi 02` 113.5 ms (19.4%) |
| `scale_joins_16x` | PASS | 682.4 | 1,805.1 | 501.0 | `Psi 04` 169.1 ms (24.8%), `Psi 03` 124.9 ms (18.3%), `Psi 02` 115.7 ms (17.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 02: lower` (`0.48 -> 1.95 ms`, `4.06x`), `Native 07: allocate` (`1.71 -> 5.83 ms`, `3.41x`), `Native 11: encode` (`0.65 -> 2.17 ms`, `3.36x`), `Native 04: legalize` (`2.39 -> 7.72 ms`, `3.23x`), `Native 05: select` (`1.59 -> 3.62 ms`, `2.27x`), `Psi 06: check` (`42.92 -> 106.49 ms`, `2.48x`), and `Native/emit` (`8.34 -> 24.95 ms`, `2.99x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 133.1 | 140.1 | 2.2 | 112.4 | **466.4 MiB/s** (93.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 112.8 | 129.4 | 6.1 | — | **550.0 MiB/s** (177.2 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 51.2 | 56.6 | 1.7 | 48.3 | **125.1 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 31.3 | 37.1 | 1.7 | 48.3 | **81.7 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 56.1 | 61.6 | 1.7 | 48.3 | **91.3 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 30.3 | 35.4 | 1.7 | 48.3 | **337.5 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 6.3 | 11.8 | 1.7 | 64.3 | **649.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **84.8% (0.85x)** of Rust `Psi 00`'s byte throughput (`466.4` vs `550.0 MiB/s` on 65.07 MB) at 2.2 MiB vs 6.1 MiB peak RSS. (Rust counts whitespace/comment tokens separately.)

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
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --rust-lexer "$RUST_LEXER" \
  --build-wall-s 151.0 < /dev/null
mbx xtask bench validate < /dev/null
```
