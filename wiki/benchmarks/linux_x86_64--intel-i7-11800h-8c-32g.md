# `linux_x86_64` Benchmark Scorecard (`Intel Core i7-11800H`)

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`linux_x86_64` on Intel Core i7-11800H. Overwrite this file in place when
refreshing measurements on this machine; Git history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `1867ff53961`
- **Host:** 11th Gen Intel(R) Core(TM) i7-11800H @ 2.30GHz (8 cores / 16 threads, up to 4.60 GHz, AVX2/AVX-512/FMA/BMI2/PCLMULQDQ, 32 GiB RAM), CachyOS Linux (`Linux 7.3.1-1-cachyos x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `ce700680af3840348781c5ee84939abde42d90d9a2d405ef3563cd50ef726c7e` (`205,382,560` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `0fdbe1cfaee3977950021ffa331ffc56705247cbc9e4ab41cb466e3515fc7f7f` (`lexing_lexer_timing`, `3,860,288` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `5m 14s` (`314.0 s`, clean `mbx build --release -p omega`, `0` cache hits / `308` crates compiled locally)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + ELF emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 955.9 | 1,560.8 | 693.2 | `Psi 04` 291.0 ms (31.5%), `Psi 03` 165.1 ms (17.9%), `Psi 02` 141.0 ms (15.2%) |
| `filesystem` | PASS | 8,254.5 | 25,235.8 | 1,305.4 | `Psi 04` 1,796.1 ms (21.9%), `Psi 06` 1,151.1 ms (14.0%), `Psi 05` 988.9 ms (12.0%) |
| `compiler_snapshot` | PASS | 1,839.2 | 10,726.6 | 868.2 | `Psi 06` 668.1 ms (37.8%), `Psi 03` 293.2 ms (16.6%), `Psi 02` 247.9 ms (14.0%) |
| `numerical` | PASS | 5,023.2 | 11,819.5 | 1,033.1 | `Psi 06` 520.8 ms (10.3%), `Psi 02` 494.1 ms (9.7%), `Psi 03` 395.5 ms (7.8%) |
| `proof_heavy` | PASS | 3,792.5 | 8,598.4 | 925.2 | `Psi 06` 476.9 ms (12.6%), `Psi 04` 317.9 ms (8.4%), `Psi 03` 200.0 ms (5.3%) |
| `generics_heavy` | PASS | 1,248.1 | 2,907.5 | 724.0 | `Psi 04` 302.8 ms (25.0%), `Psi 06` 267.8 ms (22.1%), `Psi 03` 166.1 ms (13.7%) |
| `codegen_heavy` | PASS | 5,186.5 | 14,011.4 | 1,044.5 | `Psi 06` 741.0 ms (14.4%), `Psi 02` 481.7 ms (9.4%), `Psi 03` 396.2 ms (7.7%) |
| `scale_files_1x` | PASS | 1,068.0 | 1,899.8 | 740.9 | `Psi 04` 314.1 ms (29.8%), `Psi 03` 166.8 ms (15.8%), `Psi 02` 144.8 ms (13.7%) |
| `scale_files_4x` | PASS | 1,033.7 | 1,898.6 | 746.9 | `Psi 04` 295.4 ms (28.0%), `Psi 03` 179.8 ms (17.0%), `Psi 02` 157.7 ms (14.9%) |
| `scale_files_16x` | PASS | 1,039.5 | 1,891.7 | 758.5 | `Psi 04` 291.0 ms (27.5%), `Psi 03` 172.8 ms (16.3%), `Psi 02` 152.8 ms (14.4%) |
| `scale_joins_1x` | PASS | 993.1 | 1,618.5 | 771.6 | `Psi 04` 292.5 ms (30.2%), `Psi 03` 165.6 ms (17.1%), `Psi 02` 145.1 ms (15.0%) |
| `scale_joins_4x` | PASS | 1,024.6 | 1,978.2 | 780.5 | `Psi 04` 292.4 ms (30.1%), `Psi 03` 166.3 ms (17.1%), `Psi 02` 143.4 ms (14.7%) |
| `scale_joins_16x` | PASS | 1,193.8 | 3,999.8 | 804.4 | `Psi 04` 293.4 ms (24.1%), `Psi 06` 253.3 ms (20.8%), `Psi 03` 170.3 ms (14.0%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).
- `scale_joins`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`). On `4x -> 16x` (16 -> 64 live locals across joins), `Native 06: optimize` scaled `4.5x` (`0.4 -> 1.8 ms`), `Native 07: allocate` scaled `4.3x` (`3.3 -> 14.7 ms`), `Native/emit` scaled `3.6x` (`12.7 -> 46.9 ms`), and `Psi 06: check` scaled `3.1x` (`79.8 -> 253.3 ms`).

### Payoff (`runtime/v1 --runs 5`)

7 of 7 kernels passed; all 6 Omega-emitted native ELF executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing and matched cross-host checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 238.7 | 248.9 | 663.1 | 128.0 | **259.9 MiB/s** (51.9 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 150.9 | 168.7 | 656.2 | — | **411.0 MiB/s** (132.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 90.8 | 98.9 | 657.3 | 64.0 | **70.4 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 59.4 | 67.7 | 657.9 | 64.0 | **43.0 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 80.4 | 88.2 | 658.2 | 64.0 | **63.6 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 126.7 | 134.6 | 659.0 | 64.0 | **80.7 M lanes/s** | `9325280819600760624` |
| `prism_dsp` | AGREE | 12.9 | 20.4 | 659.0 | 64.0 | **317.0 M ops/s** | `11857269905083354669` |

- **Lexer parity:** `omega_lexer` reaches **63.2% (0.63x)** of Rust `Psi 00`'s byte throughput (`259.9` vs `411.0 MiB/s` on 65.07 MB). (Rust counts whitespace/comment tokens separately.)
- **Peak RSS note:** On Linux, `CapturedRunResult` reads `getrusage(RUSAGE_CHILDREN)` high-water RSS, so later child processes within one `tools/bench` session inherit the peak RSS of earlier `omega` compiler/verifier invocations (~656–663 MiB).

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

# 1. Cost: suite/v1 (--mode build)
mkdir -p build/bench-out/bins
target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read out/generated \
  --run-program-timeout 300000 \
  tools/bench/build.omg -- run --mode build --runs 3 --out /out/suite_build.tsv < /dev/null

# 2. Payoff: runtime/v1 (build the 6 kernels, copy Rust comparator to build/bench-out/bins/rust_lexer)
for k in omega_lexer numerical aggregate_memory call_heavy simd prism_dsp; do
  target/release/omega build --build-dir "build/bench-out/build_$k" "tools/bench/runtime/$k/build.omg" < /dev/null
  cp "build/bench-out/build_$k/omega-program" "build/bench-out/bins/bench_runtime_$k"
done
target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readonly tools/bench/runtime::/tools/bench/runtime \
  --run-directories-readonly source/subsystems/source::/source/subsystems/source \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read tools/bench/runtime \
  --run-program-read source/subsystems/source \
  --run-program-timeout 300000 \
  --run-program /tools/rust_lexer build/bench-out/bins/rust_lexer \
  --run-program-read workloads \
  --run-program-timeout 120000 \
  --run-program /kernels/omega_lexer build/bench-out/bins/bench_runtime_omega_lexer \
  --run-program-read workloads \
  --run-program-timeout 120000 \
  --run-program /kernels/numerical build/bench-out/bins/bench_runtime_numerical \
  --run-program-timeout 120000 \
  --run-program /kernels/aggregate_memory build/bench-out/bins/bench_runtime_aggregate_memory \
  --run-program-timeout 120000 \
  --run-program /kernels/call_heavy build/bench-out/bins/bench_runtime_call_heavy \
  --run-program-timeout 120000 \
  --run-program /kernels/simd build/bench-out/bins/bench_runtime_simd \
  --run-program-timeout 120000 \
  --run-program /kernels/prism_dsp build/bench-out/bins/bench_runtime_prism_dsp \
  --run-program-timeout 120000 \
  tools/bench/build.omg -- runtime --runs 5 --out /out/runtime.tsv < /dev/null

# 3. Collect dashboard JSON
target/release/omega run --psi-work-budget 100000000 \
  --run-allow ProgramLaunch \
  --run-directories-readonly build/bench-out::/out \
  --run-directories-readwrite wiki/benchmarks/data::/data \
  tools/bench/build.omg -- collect-dashboard \
    --data-file /data/linux_x86_64--intel-i7-11800h-8c-32g.json \
    --revision 1867ff53961 \
    --date 2026-12-07 \
    --build-wall-s 314.0 \
    --compile-tsv /out/suite_build.tsv \
    --runtime-tsv /out/runtime.tsv < /dev/null
```
