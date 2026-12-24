# `macos_arm64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1` + real-app pillars) measurements for
`macos_arm64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-23
- **Source revision:** `e7d0e83c799`
- **Host:** Apple M4 Pro (14 CPUs, 48 GiB RAM), macOS 27.0.1 (`arm64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs; Rust `1.100.1`, `mbx 1.29.2-omega.4`)
- **Release `omega` SHA-256:** `341b32c80356a840ebb3160e83345db6f21bab48596c4f4d4adcaa633a510ad8` (`122,156,512` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `1dd185dada5eaf0a1af09e00851e92298cabde6bc9dd52ec8f95b6a5c6d7e141` (`lexing_lexer_timing`, `3,188,336` bytes)
- **Conditions:** `suite/v1`, `runtime/v1`, and real-app pillars ran sequentially on an idle workstation with no concurrent repo builds; host is a developer workstation (not an isolated lab). Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `146.0 s` (`mbx build --release -p omega`)

### Cost (`suite/v1 --mode build --runs 3 --stage-runs 1`)

9 of 9 workloads passed full compile + Mach-O emission (`0` failed). Medians are over 3 runs (+1 warmup); stage timings are collected with `--timings-tsv` (`--stage-runs 1`).

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Binary (KiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `floor` | PASS | 85.4 | 103.5 | 134.3 | 16.3 | `Psi 03` 7.7 ms, `Psi 06` 7.2 ms, `Native 01` 5.9 ms |
| `generics_heavy` | PASS | 114.4 | 214.2 | 155.9 | 18.7 | `Psi 06` 15.3 ms, `Native 05` 8.7 ms, `Psi 03` 8.0 ms |
| `codegen_heavy` | PASS | 735.8 | 1,156.9 | 469.8 | 34.2 | `Psi 06` 36.3 ms, `Psi 03` 15.1 ms, `Psi 05` 11.7 ms |
| `scale_files_1x` | PASS | 115.7 | 166.4 | 147.1 | 17.0 | `Psi 06` 27.3 ms, `Psi 03` 8.0 ms, `Native 05` 5.6 ms |
| `scale_files_4x` | PASS | 116.0 | 163.4 | 147.5 | 17.0 | `Psi 06` 26.6 ms, `Psi 03` 8.2 ms, `Native 05` 5.9 ms |
| `scale_files_16x` | PASS | 117.4 | 169.7 | 148.0 | 17.0 | `Psi 06` 25.8 ms, `Psi 03` 7.9 ms, `Native 01` 5.8 ms |
| `scale_joins_1x` | PASS | 97.2 | 120.2 | 140.5 | 16.4 | `Psi 06` 12.9 ms, `Psi 03` 7.9 ms, `Native 01` 5.9 ms |
| `scale_joins_4x` | PASS | 140.2 | 167.8 | 148.8 | 16.4 | `Psi 06` 51.7 ms, `Psi 03` 7.8 ms, `Psi 02` 5.6 ms |
| `scale_joins_16x` | PASS | 469.5 | 497.3 | 214.2 | 16.4 | `Psi 06` 381.2 ms, `Native 05` 8.8 ms, `Psi 03` 8.4 ms |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_files`: none (`0` superlinear flags across `1x -> 4x` and `4x -> 16x`; total wall stays flat `115.7 -> 116.0 -> 117.4 ms`).
- `scale_joins`: `Psi 06: check` (`12.9 -> 51.7 -> 381.2 ms`, `4.0x` then `7.3x`) and `Product/publish` (`0.2 -> 0.9 -> 7.8 ms`, `3.5x` then `8.4x`).

### Payoff (`runtime/v1 --runs 5`)

6 of 6 kernels passed; all 5 Omega-emitted native executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing.

| Kernel | Verify | Kernel (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput |
| --- | --- | ---: | ---: | ---: | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 169.9 | 3.6 | 145.3 | **793.7 MiB/s** (238.0 M tok/s) |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 58.5 | 3.3 | 3,113.6 | **2,306.5 MiB/s** (691.5 M tok/s) |
| `numerical` | AGREE | 70.7 | 1.7 | 35.4 | **90.6 M steps/s** |
| `aggregate_memory` | AGREE | 10.6 | 1.7 | 35.6 | **240.6 M records/s** |
| `call_heavy` | AGREE | 45.3 | 1.7 | 35.8 | **113.0 M dispatches/s** |
| `simd` | AGREE | 10.3 | 1.7 | 36.2 | **996.1 M lanes/s** |

- **Lexer parity:** `omega_lexer` reaches **34.4% (0.34x)** of Rust `Psi 00`'s compact-table throughput (`793.7` vs `2,306.5 MiB/s` on 141.39 MB with exact checksum & token-count match) at `145.3 KiB` vs `3,113.6 KiB` binary size.

### Real-App Pillars (`--runs 3`)

- **Omega Self-Host (`e7d0e83c799`, `4/4 CHECKED`):** Wave 6 SIMD Lexer **1,381.3 MiB/s** vs Rust `Psi 00` **2,305.8 MiB/s** (`97.62 ms` vs `58.48 ms`); `compiler_psi --check` `149.9 ms`, `interpreter --check` `4.09 s`, `source-to-psi --check` `23.53 s`.
- **Squalr-Omega (`080f99667fa`, `6/6 BIT-EXACT` vs Rust Squalr `568aa7589b6`):** clean build **1.5 s** vs Rust **12.2 s** (`8.1x` faster), native binary **172 KiB** vs **2,505 KiB** (`14.6x` smaller); Omega wins 5/6 scan kernels (`byte_array_boyer_moore` `4,790.0` vs `4,261.8 MiB/s`, `byte_array_masked` `996.5` vs `844.3 MiB/s`, `element_scan_u32_scalar` `6,618.8` vs `2,133.0 MiB/s`, `pointer_scan_binary` `1,877.1` vs `1,490.7 MiB/s`, `pointer_scan_linear` `20,418.9` vs `7,577.0 MiB/s`; `element_scan_u32_vector` `8,987.7` vs `9,849.3 MiB/s`).
- **Omega-Prism (`e1e761e9`, compiled with `Omega f487aff118d` vs Homebrew FFmpeg `8.1.2` / `libdav1d` / `libopus`, `62/62` = `100.0%` `< 1.00×`, `minflt=0/0`, 100% exact/spec parity):** full 62-workload report in [`omega-prism/bench/census/m4-pro-f487aff1.md`](https://github.com/CathedralOS/omega-prism/blob/main/bench/census/m4-pro-f487aff1.md). Highlights (1T unless marked MT; `9/9` Video, `13/13` Audio, `5/5` Fused Pipelines, `24/24` Images, `11/11` MT Pool, `5/5` M4 regression gate):
  - **Video (1T, 9/9 win):** `h264/dec 1080p` `47.16` vs `48.56 ms` (**`0.97×`**, `254.5 fps`), `av1/dec 720p` `38.88` vs `45.05 ms` `libdav1d` (**`0.863×`**), `hevc/dec 720p` `37.59` vs `46.85 ms` (**`0.802×`**), `vp9/dec 720p` `7.58` vs `9.61 ms` (**`0.789×`**), `prores/dec 1080p` (**`0.682×`**), `mpeg2/dec 1080p` (**`0.698×`**), `mpeg4/dec 1080p` (**`0.770×`**), `dnxhd/dec 1080p` (**`0.822×`**), `h264/transcode 720p` (**`0.33×`**).
  - **Images & Pipelines (1T, 29/29 win):** `png/dec 1080p` **`0.75×`** (`9.76` vs `13.01 ms`), `png/dec 4K` **`0.75×`** (`48.34` vs `64.78 ms`), `avif/dec 512×512` **`0.991×`** (`4.48` vs `4.52 ms` `libdav1d`, `EXACT`), `webp/dec vp8` **`0.69×`**, `webp/dec vp8l` **`0.27×`**, `jpeg/enc 1080p` **`0.52×`**, `jpeg/dec 1080p` **`0.94×`**, `png/enc 1080p` **`0.01×`**, `exr/enc_none 1080p` **`0.959×`** (`35.63 GB/s`), `exr/dec_zip16` **`0.269×`**, `4K YUV→1080p RGBA` **`0.17×`** (`31.25 GB/s`).
  - **Audio (1T, 13/13 win):** `opus/dec` **`0.83×`**, `opus/enc` **`0.54×`**, `mp3/dec` **`0.70×`**, `alac/dec` **`0.83×`**, `alac/enc` **`0.65×`**, `flac/dec` **`0.79×`**, `flac/enc` **`0.51×`**, `aac/dec` **`0.82×`**, `aac/enc` **`0.27×`**, `wav` **`0.53×–0.55×`**, `swr` **`0.60×–0.77×`**.
  - **Multi-Threaded Pool (11/11 win, 14 workers vs FFmpeg `-t 0`):** `av1/dec 720p (14f)` **`0.423×`** (`871.0 fps`), `h264/dec 1080p (168f)` **`0.650×`** (`3,166.7 fps`), `vp9/dec 720p (14f)` **`0.864×`** (`1,077.9 fps`), `hevc` **`0.683×`**, `prores` **`0.493×`**, `dnxhd` **`0.743×`**, `4K YUV→RGBA` **`0.017×`** (`309.5 GB/s`).
- **Omega-Proofs (`ecc4a442239`, `50/224 PROVED`):** `3.4 s` total (`34/78` fixed-width word proofs, `16/100` logic/algebra/type proofs).
- (`omega_tensor` skipped pending upstream `{system}/` module path migration.)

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
# Build release compiler, Rust lexer comparator, and pure-Omega xtask outside timed runs
mbx build --release -p omega < /dev/null
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run < /dev/null
target/release/omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg < /dev/null
cp target/release/omega-xtask-build/omega-program target/release/xtask

# 1. Cost: suite/v1 (--mode build --runs 3 --stage-runs 1)
./target/release/xtask bench suite --mode build --runs 3 --stage-runs 1 < /dev/null

# 2. Payoff: runtime/v1 (--runs 5, with Rust lexer comparator)
RUST_LEXER=$(find target/release -name 'lexing_lexer_timing-*' -perm -111 -type f | head -n 1)
./target/release/xtask bench runtime --runs 5 --rust-lexer "$RUST_LEXER" < /dev/null

# 3. Pillars (--runs 3)
./target/release/xtask bench pillars --only omega_self_host --runs 3 < /dev/null
./target/release/xtask bench pillars --only squalr --runs 3 < /dev/null
./target/release/xtask bench pillars --only omega_proofs --runs 3 < /dev/null

# 4. Collect into wiki/benchmarks/data/ and validate
./target/release/xtask bench collect \
  --data-file wiki/benchmarks/data/macos_arm64--apple-m4-pro-14c-48g.json \
  --compile-tsv build/bench-out/suite_build.tsv \
  --runtime-tsv build/bench-out/runtime.tsv \
  --rust-lexer "$RUST_LEXER" \
  --build-wall-s 146.0 \
  --app-json build/bench-out/pillars/omega_self_host.json \
  --app-json build/bench-out/pillars/squalr.json \
  --app-json build/bench-out/pillars/omega_proofs.json \
  --replace-apps < /dev/null
./target/release/xtask bench validate < /dev/null
```
