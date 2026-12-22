# `macos_x86_64` Benchmark Scorecard (`Intel Core i9-8950HK`)

Latest standardized `tools/bench` (`suite/v1`, `runtime/v1`, and 5-pillar
real-application suite) measurements for `macos_x86_64` on Intel Core i9-8950HK.
Overwrite this file in place when refreshing measurements on this machine; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-12
- **Source revision:** `0e41acfde67`
- **Host:** Intel Core i9-8950HK @ 2.90GHz (6 cores / 12 threads, 16 GiB RAM), macOS 15.2 (Build `24C101`, `x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `5bdae65aff68c9aaab97b6df7ab41ad40e5dd119aaead2dceb32d8a7faedc897` (`156,995,280` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `d8a1d84732809d9b333320202f7d636af06bae745f89f8a8cc81bf748979fe1e` (`rust_lexer`, `3,156,336` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and the available real-app pillars ran sequentially via `./target/release/xtask bench` with no concurrent repo builds; host is a developer laptop (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `30m 02s` (`1,802.3 s`, `mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3`)

9 of 9 workloads under the 5-pillar suite passed full compile + Mach-O emission (`0` failed). Medians are over 3 uninstrumented runs (+1 warmup); top stages come from the separate `--timings-tsv` pass (3 stage runs).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 935.8 | 1,692.3 | 231.5 | `open_execute_build` 101.5 ms (10.8%), `Psi 02` 69.3 ms (7.4%), `Psi 05` 65.8 ms (7.0%) |
| `generics_heavy` | PASS | 1,467.0 | 4,107.2 | 302.9 | `open_execute_build` 235.9 ms (16.1%), `Psi 06` 213.4 ms (14.5%), `Psi 05` 178.9 ms (12.2%) |
| `codegen_heavy` | PASS | 4,171.0 | 15,987.4 | 571.0 | `Psi 06` 851.8 ms (20.4%), `Psi 05` 558.0 ms (13.4%), `open_dep_handoff` 184.2 ms (4.4%) |
| `scale_files_1x` | PASS | 1,150.7 | 2,380.7 | 281.7 | `open_execute_build` 228.3 ms (19.8%), `Psi 06` 97.2 ms (8.4%), `Psi 02` 71.7 ms (6.2%) |
| `scale_files_4x` | PASS | 1,091.9 | 2,388.3 | 283.9 | `open_execute_build` 224.1 ms (20.5%), `Psi 06` 96.8 ms (8.9%), `Psi 05` 74.7 ms (6.8%) |
| `scale_files_16x` | PASS | 1,116.2 | 2,369.1 | 278.7 | `open_execute_build` 219.9 ms (19.7%), `Psi 06` 87.3 ms (7.8%), `Psi 02` 71.6 ms (6.4%) |
| `scale_joins_1x` | PASS | 1,009.4 | 1,799.2 | 268.8 | `open_execute_build` 244.8 ms (24.3%), `Psi 02` 70.7 ms (7.0%), `Psi 05` 69.0 ms (6.8%) |
| `scale_joins_4x` | PASS | 1,075.7 | 2,308.9 | 274.8 | `open_execute_build` 238.4 ms (22.2%), `Psi 06` 95.4 ms (8.9%), `Psi 02` 75.3 ms (7.0%) |
| `scale_joins_16x` | PASS | 1,618.5 | 5,578.5 | 362.1 | `Psi 06` 424.2 ms (26.2%), `open_execute_build` 227.2 ms (14.0%), `Psi 05` 84.3 ms (5.2%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins`: 1 flag on `4x -> 16x` (`Product` `Native 02: lower (psi -> abstract)` grew `0.7 -> 1.5 -> 8.5 ms`, `5.5x`, down from `12.0 ms / 8.0x` at `e34f943ca0d`). The previous `Psi 06` superlinear flag cleared (`54.9 -> 95.4 -> 424.2 ms`, `4.4x ok`, down from `517.4 ms / 5.4x`), and `Native 04` now scales sublinearly (`3.4 -> 7.7 -> 19.8 ms`, `2.5x ok`).
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`).

**Compile throughput vs. `e34f943ca0d`:** `scale_joins_16x` dropped `1,763.2 -> 1,618.5 ms` (**-8.2%**, peak RSS `389.4 -> 362.1 MiB`, **-7.0%**), `scale_joins_4x` dropped `1,134.9 -> 1,075.7 ms` (**-5.2%**), and `scale_joins_1x` dropped `1,027.6 -> 1,009.4 ms` (**-1.8%**). `floor`, `generics_heavy`, `codegen_heavy`, and `scale_files` stayed within laptop thermal variance (`-0.2%` to `+7.3%`).

### Payoff (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native Mach-O executables verified exact native/Psi agreement (`AGREE`, `Psi exit 0`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 502.9 | 514.9 | 1.0 | 56.7 | **246.8 MiB/s** (49.3 M tok/s) | `2384960689081541930` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 394.5 | 430.8 | 3.5 | 3,082.4 | **314.6 MiB/s** (101.3 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 100.0 | 108.6 | 0.6 | 20.4 | **64.0 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 62.5 | 73.6 | 0.6 | 20.4 | **40.9 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 119.7 | 131.8 | 0.6 | 16.3 | **42.7 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 8.8 | 21.4 | 0.7 | 24.4 | **1,164.5 M lanes/s** | `9325280819600760624` |

- **Lexer parity:** On the doubled `130.15 MB` workload (`400` iterations), `omega_lexer` reaches **78.4% (0.78x)** of Rust `Psi 00`'s byte throughput (`246.8` vs `314.6 MiB/s`; spread `11.9%` / `26.5%` under laptop thermal throttling) at `1.0 MiB` vs `3.5 MiB` peak RSS and `56.7 KiB` vs `3,082.4 KiB` binary size (`54.4x` smaller).
- **Runtime kernels vs. `e34f943ca0d`:** `aggregate_memory` jumped `36.3 -> 40.9 M records/s` (**+12.7%**), `numerical` jumped `57.0 -> 64.0 M steps/s` (**+12.3%**), `simd` rose `1,155.0 -> 1,164.5 M lanes/s` (**+0.8%**), and `call_heavy` stayed flat (`43.2 -> 42.7 M dispatches/s`, `-1.2%`).

---

### Real-Application Pillars (`xtask bench pillars --runs 3`)

3 of 5 real-app pillars completed on this host (`omega_self_host`, `squalr`, `omega_proofs`):
- **`omega_prism` skipped:** `ffmpeg` is not installed on this host.
- **`omega_tensor` blocked on `macos_x86_64`:** pinned `omega-tensor @ 63a1324d63c` omits `macos_x86_64` entry/mmap bindings in `build_cli.omg` and fails source checking with an uncovered `Trap` crash route on `ordered_dot` -> `f32x8::mul`.

#### Pillar 1: Omega Self-Host (`omega_self_host` @ `0e41acfde67`, 4/4 CHECKED)

- **Wave 6 SIMD lexer build:** `36.4 s` (`56 KiB` Mach-O binary)
- **Self-host checking throughput vs. `e34f943ca0d`:** `interpreter --check` rose `231.6 -> 311.3 KiB/s` (**+34.4%** across `4,972 KiB`), `compiler/psi --check` rose `4,537.7 -> 5,181.0 KiB/s` (**+14.2%** across `21,086 KiB`), and `source-to-psi --check` rose `106.1 -> 120.5 KiB/s` (**+13.6%** across `33,093 KiB`).

| Workload | Verify | Omega (ms) | Omega Rate | Rust `Psi 00` (ms) | Rust Rate |
| --- | --- | ---: | ---: | ---: | ---: |
| Wave 6 SIMD Lexer (vs Rust `Psi 00`) | CHECKED | 481.83 | **257.6 MiB/s** | 434.67 | 285.6 MiB/s |
| Interpreter Package (`--check`) | CHECKED | 15,975.2 | **311.3 KiB/s** | — | — |
| Compiler Psi Package (`--check`) | CHECKED | 4,070.0 | **5,181.0 KiB/s** | — | — |
| Source-to-Psi Compiler (`--check`) | CHECKED | 274,661.8 | **120.5 KiB/s** | — | — |

#### Pillar 2: Squalr-Omega (`squalr` @ `7bca9ab7b97`, 6/6 BIT-EXACT)

6 real `squalr-engine-scanning` scan kernels built and executed natively on `macos_x86_64` in both Omega (`Squalr-Omega` @ `7bca9ab7b97`) and upstream Rust (`Squalr/Squalr` @ `568aa7589b6`, `nightly-2026-02-07 --release -C target-cpu=native`, single-threaded). All 6 workloads verified exact match counts and FNV-1a checksums (**6/6 BIT-EXACT**).

- **Build wall time:** `13.9 s` (Omega clean build) vs `8.5 s` (Rust warm target cache in sibling checkout)
- **Native Mach-O binary size:** `117 KiB` vs `2,345 KiB` — **20.0x** smaller

| Workload | Verify | Matches | Omega (MiB/s) | Rust (MiB/s) | Ratio | Omega (ms) | Rust (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Byte Array Boyer-Moore | BIT-EXACT | 25,600 | **931.4** | 669.9 | **1.39x** | 107.36 | 149.28 |
| Byte Array Masked | BIT-EXACT | 7,680 | **230.7** | 149.6 | **1.54x** | 130.06 | 200.48 |
| Element Scan u32 (Scalar) | BIT-EXACT | 102,400 | **1,170.8** | 1,063.3 | **1.10x** | 85.41 | 94.05 |
| Element Scan u32 (Vector) | BIT-EXACT | 102,400 | **4,134.0** | 2,719.8 | **1.52x** | 24.19 | 36.77 |
| Pointer Scan (Binary 128) | BIT-EXACT | 32,768 | **502.8** | 565.1 | 0.89x | 254.56 | 226.50 |
| Pointer Scan (Linear 4) | BIT-EXACT | 1,024 | **4,757.9** | 4,971.5 | 0.96x | 26.90 | 25.75 |

#### Pillar 5: Omega-Proofs (`omega_proofs` @ `ecc4a442239`, 105/224 PROVED)

Formal Lean 4 / Mathlib proof corpus checked via `omega --check` (`62.5 s` total proved wall time):

| Family | Verify | Omega (ms) | Throughput |
| --- | --- | ---: | ---: |
| Fixed-Width Word Proofs | 62/78 PROVED | 31,913.8 | **3.9 KiB/s** |
| Logic, Algebra & Type Proofs | 43/100 PROVED | 30,549.7 | **0.4 KiB/s** |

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
# Build release compiler outside timed runs
mbx build --release -p omega < /dev/null

# Run suite/v1, runtime/v1, and available real-app pillars
./target/release/xtask bench suite --mode build --runs 3 --out-dir build/bench-out < /dev/null
./target/release/xtask bench runtime --runs 5 --build-rust-lexer --out-dir build/bench-out < /dev/null
./target/release/xtask bench pillars --only omega_self_host --runs 3 --out-dir build/bench-out < /dev/null
./target/release/xtask bench pillars --only squalr --runs 3 --out-dir build/bench-out < /dev/null
./target/release/xtask bench pillars --only omega_proofs --runs 3 --out-dir build/bench-out < /dev/null

# Collect and validate dashboard JSON
./target/release/xtask bench collect \
  --omega target/release/omega \
  --data-file wiki/benchmarks/data/macos_x86_64--intel-i9-8950hk-6c-16g.json \
  --build-wall-s 1802.3 \
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --app-json build/bench-out/pillars/omega_self_host.json \
  --app-json build/bench-out/pillars/squalr.json \
  --app-json build/bench-out/pillars/omega_proofs.json \
  --replace-apps \
  --skip-js-check < /dev/null
./target/release/xtask bench validate --skip-js-check < /dev/null
```
