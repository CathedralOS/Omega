# Mark IV Differential Coverage, CLI Adversarial & Saved-Psi Interoperability Report (Wave 3 `cfa113d07ad` & Wave 5 `bcfceb508470`)

**Cohort & differential baselines:**
- **`omega-win` (`windows_x86_64`, Wave 5 `bcfceb508470`):** `Rust0_ea3` (`ea3c39c1645`) vs `Stage1_w4_win` (`omega_w4_stage1.exe`, `7,799,808 B`).
- **Local Windows (`windows_x86_64`, Wave 3 `cfa113d07ad`):** `Rust0_w82` (`e44e1d16b6f`) vs `Stage1_B_win` (`7,653,376 B`).
- **`omega-mac` (`macos_arm64`, Wave 5 `bcfceb508470`):** `Rust0_ca1` (`ca145107200`) vs `Stage1_mac` (`omega_w4_stage1_mac`, `6,550,208 B`).
- **`omega-linux` (`linux_x86_64`, Wave 3 & Wave 5):** `Rust0_8c6` (`8c6bed13ff4`) vs `Rust0_br`/`Rust0_branch` (`cfa113d07ad`) running against `cfa113d07ad` (Wave 3) and `bcfceb508470` (Wave 5).

---

## 1. Compiler Test Suites & Workloads Matrix

### 1.1 Wave 5 (`bcfceb508470`) Three-Host LAN VM Matrix

| Suite / Workload | `omega-win` `Rust0_ea3` | `omega-win` `Stage1_w4_win` | `omega-mac` `Rust0_ca1` | `omega-mac` `Stage1_mac` | `omega-linux` `Rust0_8c6` | First Divergent Stage / Classification |
| --- | --- | --- | --- | --- | --- | --- |
| `floor` (`tools/bench/workloads/floor`) | **PASS** (`1781 ms` emit-psi) | **PASS** (`rc=0`, `40.96 ms`, exec `48.37 ms`) | **PASS** (`rc=0`, `106.67 ms`, 33,056 B, exec `5.14 ms`) | **PASS** (`rc=0`, `6.14 ms`, 66,168 B, exec `5.17 ms`) | **PASS** (`rc=0`, `261.40 ms`, 4,152 B, exec `2.75 ms`) | **Agree across all 3 OS targets** (Stage-1 compiles & executes on Windows and macOS). |
| `generics_heavy` (`build`) | **PASS** (`2298 ms` emit-psi) | **FAIL** (`stage=lex, err=6, pos=0`) | **PASS** (`rc=0`, `238.75 ms`, 33,056 B, exec `5.26 ms`) | **CRASH** (`rc=-11` / SIGSEGV, `5.91 ms`) | **PASS** (`rc=0`, `682.00 ms`, 7,944 B, exec `2.74 ms`) | Experimental `Stage1` diverges (`lex err=6` on Windows, `SIGSEGV` on macOS); `--emit-psi` fails `fold_ring8` proof on both (`stage=check, err=7`). |
| `tools/bench/runtime/simd` | **PASS** (`3.63 s`, 738 MiB) | **FAIL** (`io: cannot read source file`) | **PASS** (`1.43 s`, 49,472 B, exec `7.64 ms`) | — | **PASS** (`2.70 s`, 10,744 B, exec `10.46 ms`) | Stage-1 Windows fails reading `simd/build.omg`. (`prism_dsp` absent in repo). |
| `math-kernel --tests` (87 files, 22 tests) | **PASS** (`rc=0`, **22/22** Psi+native, `349.63 s`) | **FAIL** (`streaming mode cannot execute registered tests`; `build` hits `emit err=6` at `levels.omg:109:16`) | **PASS** (`rc=0`, **22/22** Psi+native, `186.96 s`) | **FAIL** (`build` hits `emit err=6` at `levels.omg:74:13`) | **PASS** (`rc=0`, **22/22** Psi+native, `275.96 s`) | All three `Rust0` cohorts pass `22/22`; both Wave 4 `Stage1` binaries clear `ProjectPool` + `index` (`11/11`) and diverge at `stage=emit` in `levels.omg`. |
| `mark4_phase0_repro --tests` (9 tests) | **PASS** (`rc=0`, **9/9** Psi+native, `59.11 s`) | **FAIL** (`stage=index, err=6`, `jump_threading.omg`, `89/99` indexed) | **PASS** (`rc=0`, **9/9** Psi+native, `25.26 s`) | **FAIL** (`unresolved package dependency`) | **PANIC** (`rc=101`, `guided.rs:2316:51`) | Pre-existing Linux `Rust0` `guided.rs` panic (`min=128, max=127`); Windows/macOS `Rust0` pass `9/9`. |
| `mark4_adversarial_tests --tests` (20 tests) | **PASS** (`rc=0`, **20/20** Psi+native, `83.31 s`) | **FAIL** (`ProjectPool` cap at `121/167` indexed, `access_and_calling_catalog.omg`) | **PASS** (`rc=0`, **20/20** Psi+native, `34.90 s`) | **FAIL** (`unresolved package dependency`) | **PANIC** (`rc=101`, `guided.rs:2316:51`) | Windows/macOS `Rust0` pass `20/20`; Linux `Rust0` hits pre-existing `guided.rs` panic. |
| `mark4_bench --tests` (4 tests) | **PASS** (`rc=0`, **4/4** Psi+native, `84.45 s`) | **FAIL** (`stage=index, err=6`, `jump_threading.omg`, `81/102` indexed) | **PASS** (`rc=0`, **4/4** Psi+native, `36.63 s`) | **FAIL** (`unresolved package dependency`) | **PANIC** (`rc=101`, `guided.rs:2316:51`) | Windows/macOS `Rust0` pass `4/4`; Linux `Rust0` hits pre-existing `guided.rs` panic. |
| `mark4_bench/probe` (native exec) | **PASS** (`108.41 s` build + `2.99 s` run, `resolve_layouts_match=1`) | — | **FAIL** (`rc=1`, `41.29 s`): `16,163,264 B` frame path > `8,388,608 B` Mach-O stack | — | **PANIC** (`rc=101`, `guided.rs:2316:51`) | Genuine `macos_arm64` 8 MiB loader-stack limit on 16 MiB probe path; pre-existing Linux `guided.rs` panic. |
| `psi-to-native --tests` (46 tests) | — | — | **FAIL** (`rc=1`, **45/46** pass; `30.78 s`) | — | — | Single failure on `omega-mac`: `product_combine_arm64_emit` (`LayoutStorageEmitTests::run`) passes Psi interpreter, **native fails (`signal 11`)**. `Wave1HonestyCorrespTests::run` (`w1_*`, `w4b_*`) passed. |
| `source-to-psi --tests` (3-group subset) | **TIMEOUT** (`rc=124`, `600.83 s`, Peak WS `5.84 GiB`) | — | — | — | **PANIC** (`rc=101`, `guided.rs:2316:51`, `min=4090, max=4088`) | Windows timed out inside `SoundnessTests::run` (initial run failed `--group SimdLexerTests::run`, requiring full group path `pipeline::00_ingest::00_source-bytes-to-token-stream::SimdLexerTests::run`). |

### 1.2 External Workloads (Local Windows `Rust0_w82` / `worker-92`)

| External Repository Target | Revision / Cohort | Result | Exact Error / Blocker |
| --- | --- | --- | --- |
| `C:\Development\Squalr-Omega\squalr-engine-scanning\build.omg` | Wave 5 re-check (`Rust0_w82` with both `worker-92` and `worker-82` libs) | **FAIL** (`rc=1`) | Pre-existing repo/stdlib mismatch (`no allowed source file filesystem_authority.omg`, `source-unit 30` / `326`). |
| `C:\Development\omega-prism\codecs\image\png\build.omg` | Wave 5 re-check (`Rust0_w82`, `bcfceb508470` libs) | **FAIL** (`rc=1`) | Pre-existing syntax error in `C:\Development\omega-prism\frame\filter\format.omg:11:63: token is not valid in Omega syntax` (`omega-prism/codecs/png/` does not exist; PNG lives under `codecs/image/png/`). |
| Wave 3 `omega-prism\codecs\png` & `dsp` (prior `omega-prism` checkout) | Wave 3 (`Rust0_w82` vs `Stage1_B_win`) | `Rust0_w82` **PASS** / `Stage1_B_win` **FAIL** | Recorded in Wave 3 before `omega-prism` moved PNG to `codecs/image/png/` (`Stage1_B_win` hit `ProjectPool` on `simd/dispatch.omg` and `stage=lex err=6` on `dsp`). |

---

## 2. CLI Adversarial Fixtures (`cli_01..cli_09`, Wave 5 `bcfceb508470`)

Tested across `omega-win` (`Rust0_ea3` vs `Stage1_w4_win`), `omega-mac` (`Rust0_ca1` vs `Stage1_mac`), and `omega-linux` (Wave 3 `Rust0_8c6` vs `Rust0_branch`):

| Fixture & Command | `omega-win` `Rust0_ea3` | `omega-win` `Stage1_w4_win` | `omega-mac` `Rust0_ca1` | `omega-mac` `Stage1_mac` | `omega-linux` (`8c6`/`br`) | Differential Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| `cli_01_use_past_8kib`: `--check main.omg`, `--check main_pos.omg`, `run` | `33` / `78` files, `--check` ok | `.err`/`.out` empty (`80..90 ms`, `22..24 MiB` WS) | `rc=0` (`--check`, 33 files) | `rc=0` (`0.01 s`, `.err` empty) | `rc=0` / `rc=0` | `use` past 8 KiB succeeds across checked cohorts. |
| `cli_02_excl_targets_over_16`: `build build.omg` | `rc=1` (`Svc18` reachable) | `err=164, stage=check: Build::exclude_service operand or syntax invalid` | `rc=1` (`no bound required root slot macos_arm64::ProgramEntry`) | `rc=1` (`unresolved package dependency`) | `rc=1` (`Svc18` reachable) | All fail closed; macOS fixture only binds Windows root slot. |
| `cli_03_batch_manifest_513b`: `batch-check` / `packages audit` | `batch-check`: `rc=64` (usage); `audit`: `rc=0` (3,305 B) | `batch-check`: `rc=1` (`FAIL batch-check manifest line exceeds 512 bytes`); `audit`: `rc=0` | `batch-check`: `rc=64` | `batch-check`: `rc=1` (`FAIL batch-check manifest line exceeds 512 bytes`) | `audit`: `rc=0` | Both Wave 4 `Stage1` binaries reject >512 B manifest lines cleanly (`rc=1`, `ok=0 fail=1`). |
| `cli_04_malformed_dep_build`: `build` / `--check build.omg` | `rc=1` (`dep\build.omg:2:16: expected identifier`) | `err=39, stage=index: no direct product dependency named cli_04_dep supplies mod.omg` | `rc=1` (`dep/build.omg:2:16`) | `rc=1` (`err=39, stage=index`: missing `cli_04_dep`) | `rc=1` | Both `Rust0` and `Stage1` fail closed (`Rust0` at build parse, `Stage1` at index). |
| `cli_05_packages_audit_corrupt`: `packages audit` | `--kind local`: `rc=0` (`files: 3`); `--project`: fresh-analysis unavailable (`corrupt_extra.omg:7:9`) | `--kind local`: `cannot read build.omg`; `--project`: `dependency graph, snapshot, directory audit, or source parse failed` | `--project`: fresh-analysis unavailable (`corrupt_extra.omg:7:9`) | `--project`: `rc=1` (`dependency graph... failed`) | `--project`: `rc=1`; `--kind local`: `rc=0` | `--project` agrees fail-closed across all cohorts. |
| `cli_06_allow_network_and_keep`: `build --allow Network`, `run --keep` | `allow Network`: `31` files (`wrote_output=false`); `run --keep`: `build dir kept` | `--allow Network`: `unsupported by this host`; `--keep`: `unsupported by this driver` | `run --keep`: `rc=0` (`build dir kept`) | `run --keep`: `rc=2` (`--keep is unsupported by this driver`) | `rc=0` / `rc=0` | `Stage1` consistently fails closed (`rc=2`) on unimplemented host/driver flags. |
| `cli_07_streaming_validator`: `build --every-validator` | `rc=0`: `TargetOperationCorrespondence`, `FixedFrameCorrespondence`, `FactTransportAccounting` all passed | `wall=46.41 ms`, `0` B stdout/stderr *(exit unset in step45; `--validator TOC` ok)* | `rc=1` (`no bound macos_arm64::ProgramEntry`, prints validator roster) | `rc=1` (`build.omg does not bind ProgramEntry for requested target`) | `rc=0` (`TOC` + `FFC` passed) | Note: `cli_07` roster grew in Wave 4 to include `FactTransportAccounting` (`Rust0` passes all 3 on Windows). |
| `cli_08_saved_psi_corrupt`: emit + flip bytes `12..13` | emit `1,981 B` (see §3 below) | — | — | — | `inspect`: `rc=1`; `run`: `rc=200` | See §3. |
| `cli_09_uncalled_generic_false`: `--check build.omg` | `rc=1` (`cannot prove ensures contract for exit from uncalled_bad_generic`) | `err=14, stage=check, pos=185: result == 1 && result == 2 [inst=4 op=50]` | `rc=1` | `rc=1` (`err=14, stage=check, pos=185`) | `rc=1` | **EXACT AGREEMENT** across all 3 platforms (`Rust0` and `Stage1`). |

---

## 3. `2×2` Saved-Psi Interoperability Matrix

### 3.1 `omega-mac` (`Rust0_ca1` × `Stage1_mac`, Wave 5 `bcfceb508470`)

| Producer | Artifact (`B`) | Consumer: `Rust0_ca1` (`psi inspect` / `run`) | Consumer: `Stage1_mac` (`psi inspect` / `run`) | Exact Diagnostic / First Divergent Stage |
| --- | --- | --- | --- | --- |
| `Rust0_ca1` | `r0_floor.psi` (`155,823 B`) | **`rc=0` / `rc=0`** (`21.0 MiB` / `58.7 MiB` RSS) | **`rc=1` / `rc=1`** | `Stage1_mac` rejects Rust `.psi`: `inspect` -> `invalid semantic module header or identities`; `run` -> `invalid canonical .psi semantic prefix`. |
| `Stage1_mac` | `s1_floor.psi` (`2,000 B`) | **`rc=1` / `rc=200`** | **`rc=0`** (`fp=df5af28b...`) / **`rc=1`** | **`Rust0_ca1` rejects Wave 4 `s1_floor.psi`** on both `inspect` and `run` with `Semantic(UnsupportedFormatMarker(323))`; `Stage1_mac` self-inspects `s1_floor.psi` (`rc=0`), fails `run` (`psi host service call rejected or failed`). |
| `Rust0_ca1` | `r0_gen.psi` (`1,180,168 B`) | **`rc=0` / `rc=0`** (`29.4 MiB` / `71.9 MiB` RSS) | **`rc=1` / `rc=1`** | `Stage1_mac` fails `invalid semantic module header or identities` / `invalid canonical .psi semantic prefix`. |
| `Stage1_mac` | `generics_heavy` (`--emit-psi`) | — | **`rc=1` (emit failed)** | Fails at `stage=check, err=7, pos=5918` (`cannot prove requires contract for call fold_ring8 from main [inst=88 op=13]`, `main.omg:211:19`). |

### 3.2 `omega-win` (`Rust0_ea3` × `Stage1_w4_win`, Wave 5 `bcfceb508470`) & Wave 3 (`Rust0_w82` × `Stage1_B_win`)

On `omega-win` Wave 5, `--emit-psi` produced `r0_floor.psi` (`134,942 B`), `r0_gen.psi` (`1,159,327 B`), `r0_cli08.psi` -> `corrupt_cli08.psi` (`1,981 B`), and `s1_floor.psi` (`2,000 B`), while `Stage1_w4_win --emit-psi generics_heavy` failed identically to macOS at **`stage=check, err=7, pos=5918` (`fold_ring8` proof contract at `main.omg:211:19`, `1,910.605 ms`)** — advancing beyond Wave 3's profile rejection (`exceeds the supported portable Psi profile`) into actual proof checking. *(Note: `psi_insp_*` and `psi_run_*` timings executed in `wave5-win-step45` — e.g. `psi_insp_r0_s1_floor.psi` `79.0 ms` / `6.0 MiB`, `psi_run_r0_s1_floor.psi` `81.6 ms` / `7.3 MiB` — but `$art`/`$Art` case-collision suppressed their `.err`/`.out` stdout captures and exit codes; Wave 3 `Rust0_w82` × `Stage1_B_win` `2×2` `.err` captures remain recorded and Linux `Rust0_8c6` × `Rust0_branch` passed `4/4` cross-`inspect` and `run` on `161,089 B` `floor.psi` and `1,185,434 B` `gen.psi`.)*
