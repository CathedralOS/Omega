# `linux_x86_64` Benchmark Scorecard (`Intel Core i7-11800H`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`linux_x86_64` on Intel Core i7-11800H. Overwrite this file in place when
refreshing measurements on this machine; Git history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-08
- **Source revision:** `eb46ad17eeb`
- **Host:** 11th Gen Intel(R) Core(TM) i7-11800H @ 2.30GHz (8 cores / 16 threads, up to 4.60 GHz, AVX2/AVX-512/FMA/BMI2/PCLMULQDQ, 32 GiB RAM), CachyOS Linux (`Linux 7.3.1-1-cachyos x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `45803063ff779a50c85c17ff0d3222588c00b1823b827126daccc3ec9e73a6f1` (`161,438,008` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `3196977aff0ced54eeddd6012d6c2434cea0aca5a0f102518e797a770fb8b5ac` (`lexing_lexer_timing`, `3,196,856` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially via `./target/release/xtask bench` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `302.4 s` (`mbx build --release -p omega`, `96` cache hits / `91` misses)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + ELF emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass. Minimal `x86_64` ELF outputs use `0x1000` (4 KiB) page alignment and elide 64 KiB padding on `FileSiz = 0` RW segments (`4.0 KiB` for `floor`).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 455.7 | 874.9 | 539.3 | `Psi 02` 56.3 ms (12.4%), `Psi 05` 48.2 ms (10.6%), `Psi 03` 40.3 ms (8.8%) |
| `filesystem` | PASS | 4,518.8 | 15,187.3 | 1,351.1 | `Psi 04` 1,094.1 ms (24.2%), `Psi 05` 994.9 ms (22.0%), `Psi 06` 797.0 ms (17.6%) |
| `compiler_snapshot` | PASS | 1,487.0 | 9,255.5 | 858.8 | `Psi 06` 606.9 ms (40.8%), `Product advisories` 194.5 ms (13.1%), `Psi 02` 166.3 ms (11.2%) |
| `numerical` | PASS | 2,117.7 | 6,745.8 | 1,023.7 | `Psi 06` 418.7 ms (19.8%), `Psi 05` 283.7 ms (13.4%), `Psi 02` 110.3 ms (5.2%) |
| `proof_heavy` | PASS | 1,104.6 | 3,610.7 | 844.8 | `Psi 06` 385.1 ms (34.9%), `Psi 05` 104.8 ms (9.5%), `Open \| dep handoff` 76.1 ms (6.9%) |
| `generics_heavy` | PASS | 742.0 | 2,131.9 | 649.9 | `Psi 06` 232.6 ms (31.3%), `Psi 05` 64.9 ms (8.7%), `Psi 02` 61.9 ms (8.3%) |
| `codegen_heavy` | PASS | 2,269.9 | 8,821.8 | 1,052.0 | `Psi 06` 700.1 ms (30.8%), `Psi 05` 286.4 ms (12.6%), `Psi 04` 109.8 ms (4.8%) |
| `scale_files_1x` | PASS | 557.7 | 1,185.4 | 627.0 | `Psi 06` 112.1 ms (20.1%), `Psi 02` 60.6 ms (10.9%), `Psi 05` 47.6 ms (8.5%) |
| `scale_files_4x` | PASS | 581.2 | 1,220.9 | 621.7 | `Psi 06` 110.9 ms (19.1%), `Psi 02` 62.0 ms (10.7%), `Psi 05` 47.9 ms (8.2%) |
| `scale_files_16x` | PASS | 563.3 | 1,223.1 | 604.1 | `Psi 06` 113.6 ms (20.2%), `Psi 02` 60.9 ms (10.8%), `Psi 05` 46.6 ms (8.3%) |
| `scale_joins_1x` | PASS | 505.3 | 962.6 | 576.9 | `Psi 06` 72.0 ms (14.2%), `Psi 02` 58.9 ms (11.7%), `Psi 05` 46.0 ms (9.1%) |
| `scale_joins_4x` | PASS | 544.8 | 1,278.1 | 629.3 | `Psi 06` 74.2 ms (13.6%), `Psi 02` 59.0 ms (10.8%), `Psi 05` 46.5 ms (8.5%) |
| `scale_joins_16x` | PASS | 698.8 | 3,024.9 | 805.5 | `Psi 06` 199.6 ms (28.6%), `Psi 02` 59.3 ms (8.5%), `Psi 05` 48.1 ms (6.9%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- None (`0` superlinear flags across both `scale_files` and `scale_joins`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `Native 02 lowering` (`0.55 -> 2.17 ms`, `3.99x`), `Native 11: encode` (`0.90 -> 3.23 ms`, `3.57x`), `Native 06: optimize` (`1.19 -> 3.86 ms`, `3.23x`), `Native 04: legalize` (`3.83 -> 11.24 ms`, `2.93x`), `Native 05: select` (`1.83 -> 5.28 ms`, `2.88x`), `Psi 06: check` (`72.58 -> 198.11 ms`, `2.73x`), and `Native/emit` (`12.32 -> 33.41 ms`, `2.71x`) all stay within `<= 5.0x`.
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native ELF executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing and matched cross-host checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 222.1 | 225.5 | 0.38 | 92.9 | **279.4 MiB/s** (55.9 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 157.2 | 168.2 | 5.10 | — | **394.7 MiB/s** (127.1 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 80.4 | 81.3 | 0.29 | 11.1 | **79.6 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 60.9 | 63.3 | 0.29 | 10.9 | **42.0 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 81.2 | 83.3 | 0.29 | 10.3 | **63.1 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 7.2 | 8.2 | 0.29 | 10.4 | **1,415.2 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 1.0 | 1.9 | 0.29 | 17.9 | **4,016.8 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **70.8% (0.71x)** of Rust `Psi 00`'s byte throughput (`279.4` vs `394.7 MiB/s` on 65.07 MB) at `0.38 MiB` vs `5.10 MiB` Peak RSS. (Rust counts whitespace/comment tokens separately.)
- **Comparator variance:** `rust_psi00_lexer` (the Rust comparator binary, not an Omega kernel) showed `10.3%` run-to-run spread (`141.7..158.0 ms`, median `157.2 ms`), while all 6 Omega kernels were quiet (`1.0%–7.5%` spread, `0` `NOISY` flags).
- **Peak RSS:** `bounded-process` launches Linux children via a sealed low-RSS spawn trampoline, so `wait4` `ru_maxrss` reports each child's own Peak RSS (`0.29–0.38 MiB` for Omega kernels, `5.10 MiB` for the Rust comparator) instead of inheriting the parent `omega` process's RSS.
- **ELF footprint:** `0x1000`-aligned minimal `linux_x86_64` binaries omit 64 KiB padding when the RW segment has `FileSiz = 0`: `floor` is `4.0 KiB` (`4,137 B`), the 5 minimal runtime kernels are `10.3–17.9 KiB` (`10,520–18,280 B`), and `omega_lexer` is `92.9 KiB` (`95,096 B`).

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
./target/release/xtask bench suite --mode build --runs 3 < /dev/null

# 2. Payoff: runtime/v1 (--runs 5, with Rust lexer comparator)
RUST_LEXER=$(find -L target/release -name 'lexing_lexer_timing-*' -perm -111 -type f | head -n 1)
./target/release/xtask bench runtime --runs 5 --rust-lexer "$RUST_LEXER" < /dev/null

# 3. Collect into wiki/benchmarks/data/ and validate
./target/release/xtask bench collect \
  --data-file wiki/benchmarks/data/linux_x86_64--intel-i7-11800h-8c-32g.json \
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --rust-lexer "$RUST_LEXER" \
  --build-wall-s 302.4 \
  --revision eb46ad17eeb < /dev/null
./target/release/xtask bench validate < /dev/null
```
