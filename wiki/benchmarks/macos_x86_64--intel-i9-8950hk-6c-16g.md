# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1`, `runtime/v1`, and 5-pillar
real-application suite) measurements for `macos_x86_64` on Intel Core i9-8950HK.
Overwrite this file in place when refreshing measurements on this machine; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-12
- **Source revision:** `e34f943ca0d`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `c8a9307ccbc03d44b85eea7ebfcfd5df610db44ff04bbc7a0866f2503d2327d9` (`155,613,872` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `d8a1d84732809d9b333320202f7d636af06bae745f89f8a8cc81bf748979fe1e` (`lexing_lexer_timing`, `3,156,336` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and the available real-app pillars ran sequentially via `mbx xtask bench` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `32m 58s` (`1,978.1 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

9 of 9 workloads under the 5-pillar suite passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3 stage runs).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 897.0 | 1,625.4 | 237.9 | `open_execute_build` 108.5 ms (12.1%), `Psi 05` 68.0 ms (7.6%), `Psi 02` 66.2 ms (7.4%) |
| `generics_heavy` | PASS | 1,424.0 | 4,129.8 | 299.3 | `open_execute_build` 231.4 ms (16.2%), `Psi 06` 217.3 ms (15.3%), `Psi 05` 169.8 ms (11.9%) |
| `codegen_heavy` | PASS | 4,082.7 | 15,401.5 | 573.2 | `Psi 06` 870.9 ms (21.3%), `Psi 05` 561.1 ms (13.7%), `open_dep_handoff` 185.5 ms (4.5%) |
| `scale_files_1x` | PASS | 1,072.0 | 2,331.8 | 274.4 | `open_execute_build` 219.6 ms (20.5%), `Psi 06` 95.7 ms (8.9%), `Psi 05` 72.4 ms (6.8%) |
| `scale_files_4x` | PASS | 1,093.7 | 2,363.6 | 277.0 | `open_execute_build` 217.1 ms (19.9%), `Psi 06` 92.1 ms (8.4%), `Psi 02` 69.4 ms (6.3%) |
| `scale_files_16x` | PASS | 1,105.6 | 2,385.5 | 270.3 | `open_execute_build` 234.1 ms (21.2%), `Psi 06` 94.2 ms (8.5%), `Psi 02` 75.6 ms (6.8%) |
| `scale_joins_1x` | PASS | 1,027.6 | 1,965.7 | 272.6 | `open_execute_build` 227.9 ms (22.2%), `Psi 02` 64.6 ms (6.3%), `Psi 05` 63.3 ms (6.2%) |
| `scale_joins_4x` | PASS | 1,134.9 | 2,236.2 | 285.7 | `open_execute_build` 221.2 ms (19.5%), `Psi 06` 95.0 ms (8.4%), `Psi 05` 74.6 ms (6.6%) |
| `scale_joins_16x` | PASS | 1,763.2 | 5,687.8 | 389.4 | `Psi 06` 517.4 ms (29.3%), `open_execute_build` 233.9 ms (13.3%), `Psi 05` 78.4 ms (4.4%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins`: 2 flags on `4x -> 16x` (`Product` `Psi 06: check (lowered -> checked)` grew `51.3 -> 95.0 -> 517.4 ms`, `5.4x`; `Product` `Native 02: lower (psi -> abstract)` grew `0.8 -> 1.4 -> 12.0 ms`, `8.0x`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

**Compile throughput vs. `ec1079dae3b`:** `floor` dropped `1,329.9 -> 897.0 ms` (**-32.6%**), `scale_files_1x` `1,987.8 -> 1,072.0 ms` (**-46.1%**), `scale_files_4x` `1,570.8 -> 1,093.7 ms` (**-30.4%**), `scale_files_16x` `1,576.2 -> 1,105.6 ms` (**-29.9%**), `scale_joins_1x` `1,397.0 -> 1,027.6 ms` (**-26.4%**), `scale_joins_4x` `1,528.0 -> 1,134.9 ms` (**-25.7%**), `codegen_heavy` `4,862.3 -> 4,082.7 ms` (**-16.0%**), `scale_joins_16x` `2,054.6 -> 1,763.2 ms` (**-14.2%**), and `generics_heavy` `1,480.5 -> 1,424.0 ms` (**-3.8%**).

### Payoff (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`, `Psi exit 0`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 442.5 | 458.1 | 1.0 | 52.6 | **280.5 MiB/s** (56.1 M tok/s) | `2384960689081541930` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 423.0 | 470.2 | 3.5 | 3,082.4 | **293.5 MiB/s** (94.5 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 112.4 | 126.0 | 0.6 | 20.4 | **57.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 70.6 | 84.7 | 0.6 | 20.4 | **36.3 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 118.6 | 134.8 | 0.6 | 16.3 | **43.2 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 8.9 | 24.2 | 0.6 | 20.4 | **1,155.0 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** On the doubled `130.15 MB` workload (`400` iterations), `omega_lexer` reaches **95.5% (0.95x)** of Rust `Psi 00`'s byte throughput (`280.5` vs `293.5 MiB/s`, up from `241.3 MiB/s` at `ec1079dae3b`, **+16.2%**) at `1.0 MiB` vs `3.5 MiB` peak RSS and `52.6 KiB` vs `3,082.4 KiB` binary size (down from `113.0 KiB`, **-53.5%**).
- **Runtime kernels vs. `ec1079dae3b`:** `simd` jumped `902.6 -> 1,155.0 M lanes/s` (**+28.0%**), `aggregate_memory` `30.2 -> 36.3 M records/s` (**+20.2%**), `call_heavy` `41.4 -> 43.2 M dispatches/s` (**+4.3%**), and `numerical` `56.5 -> 57.0 M steps/s` (**+0.9%**).

---

### Real-Application Pillars (`xtask bench pillars --runs 3`)

3 of 5 real-app pillars completed on this host (`omega_self_host`, `squalr`, `omega_proofs`):
- **`omega_prism` skipped:** `ffmpeg` is not installed on this host.
- **`omega_tensor` blocked on `macos_x86_64`:** pinned `omega-tensor @ 63a1324d63c` omits `macos_x86_64` entry/mmap bindings in `build_cli.omg` and fails source checking with an uncovered `Trap` crash route on `ordered_dot` -> `f32x8::mul`.

#### Pillar 1: Omega Self-Host (`omega_self_host` @ `e34f943ca0d`, 4/4 CHECKED)

- **Wave 6 SIMD lexer build:** `32.5 s` (`52 KiB` Mach-O binary)

| Workload | Verify | Omega (ms) | Omega Rate | Rust `Psi 00` (ms) | Rust Rate |
| --- | --- | ---: | ---: | ---: | ---: |
| Wave 6 SIMD Lexer (vs Rust `Psi 00`) | CHECKED | 455.03 | **272.8 MiB/s** | 407.10 | 304.9 MiB/s |
| Interpreter Package (`--check`) | CHECKED | 14,170.3 | **231.6 KiB/s** | — | — |
| Compiler Psi Package (`--check`) | CHECKED | 3,776.8 | **4,537.7 KiB/s** | — | — |
| Source-to-Psi Compiler (`--check`) | CHECKED | 267,214.7 | **106.1 KiB/s** | — | — |

#### Pillar 2: Squalr-Omega (`squalr` @ `7bca9ab7b97`, 6/6 BIT-EXACT)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `macos_x86_64` in both Omega (`Squalr-Omega` @ `7bca9ab7b97`) and upstream Rust (`Squalr/Squalr` @ `568aa7589b6`, `nightly-2026-02-07 --release -C target-cpu=native`, single-threaded). All 6 workloads verified exact match counts and FNV-1a checksums (**6/6 BIT-EXACT**).

- **Clean build wall time:** `7.9 s` (Omega) vs `98.7 s` (Rust) — **12.5x** faster
- **Native Mach-O binary size:** `117 KiB` vs `2,345 KiB` — **20.0x** smaller

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Ratio | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **1,117.1** | 664.2 | **1.68x** | 89.51 | 150.55 |
| Byte Array Masked | BIT-EXACT | 7,680 | **252.7** | 147.1 | **1.72x** | 118.73 | 203.92 |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **1,246.3** | 1,045.0 | **1.19x** | 80.24 | 95.69 |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **3,427.8** | 2,861.1 | **1.20x** | 29.17 | 34.95 |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **547.1** | 593.0 | 0.92x | 233.96 | 215.86 |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **9,714.2** | 5,090.3 | **1.91x** | 13.18 | 25.15 |

#### Pillar 5: Omega-Proofs (`omega_proofs` @ `ecc4a442239`, 105/224 PROVED)

Formal Lean 4 / Mathlib proof corpus checked via `omega --check` (`60.9 s` total proved wall time):

| Family | Verify | Omega (ms) | Throughput |
| --- | --- | ---: | ---: |
| Fixed-Width Word Proofs | 62/78 PROVED | 32,067.2 | **3.9 KiB/s** |
| Logic, Algebra & Type Proofs | 43/100 PROVED | 28,879.0 | **0.4 KiB/s** |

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

# Run suite/v1, runtime/v1, and available real-app pillars
RUST_LEXER=$(find target/release/build/source-compiler -name 'lexing_lexer_timing-*' -type f -perm +111 | head -n 1)
mbx xtask bench suite --mode build --runs 3 --out-dir build/bench-out < /dev/null
mbx xtask bench runtime --runs 5 --out-dir build/bench-out --rust-lexer "$RUST_LEXER" < /dev/null
mbx xtask bench pillars --only omega_self_host --runs 3 --out-dir build/bench-out --rust-lexer "$RUST_LEXER" < /dev/null
mbx xtask bench pillars --only squalr --runs 3 --out-dir build/bench-out < /dev/null
mbx xtask bench pillars --only omega_proofs --runs 3 --out-dir build/bench-out < /dev/null

# Collect and validate dashboard JSON
mbx xtask bench collect \
  --omega target/release/omega \
  --rust-lexer "$RUST_LEXER" \
  --data-file wiki/benchmarks/data/macos_x86_64--intel-i9-8950hk-6c-16g.json \
  --build-wall-s 1978.1 \
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --app-json build/bench-out/pillars/omega_self_host.json \
  --app-json build/bench-out/pillars/squalr.json \
  --app-json build/bench-out/pillars/omega_proofs.json \
  --replace-apps < /dev/null
mbx xtask bench validate --skip-js-check < /dev/null
```
