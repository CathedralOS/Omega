# Mark IV Differential Coverage, CLI Adversarial & Saved-Psi Interoperability Report (`cfa113d07ad`)

**Differential baselines:**
- **Linux:** `Rust0_8c6` (`origin/main` `8c6bed13ff4`) vs `Rust0_branch` (`cfa113d07ad`).
- **Windows:** `Rust0_w82` (`worker-82` `e44e1d16b6f`, `origin/main` + 1 backend commit) vs `Stage1_B_win` (`cfa113d07ad` compiled `omega 0.1.0 (mark4)`).

---

## 1. Compiler Test Suites & Workloads Matrix

| Suite / Workload | Linux `Rust0_8c6` | Linux `Rust0_branch` | Windows `Rust0_w82` | Windows `Stage1_B_win` | First Divergent Stage / Notes |
| --- | --- | --- | --- | --- | --- |
| `tools/bench/workloads/floor` | **PASS** (`rc=0`, 4,152 B) | **PASS** (`rc=0`, 4,152 B) | **PASS** (`rc=0`, 1,024 B) | **PASS** (`rc=0`, 66,560 B) | Agree across all 4 compilers; Stage-1 B binary executes `5/5` (`rc=0`). |
| `tools/bench/workloads/generics_heavy` | **PASS** (`rc=0`, 7,944 B) | **PASS** (`rc=0`, 7,944 B) | **PASS** (`rc=0`, 5,120 B) | **FAIL** (`rc=1`) | Stage-1 B diverges at `stage=lex, err=6, pos=0: malformed lowered IR`. |
| `tools/bench/runtime/simd` | **PASS** (`rc=0`, 10,744 B) | **PASS** (`rc=0`, 10,744 B) | **PASS** (`rc=0`, 9,216 B) | **FAIL** (`rc=1`) | Stage-1 B diverges at `stage=index, err=184, pos=730: file import alias names a builtin type` (`simd/main.omg:16:32`). Note: `tools/bench/runtime/prism_dsp/` absent in `worker-92`. |
| `math-kernel --tests` (87 files, 21 groups) | **PASS** (`rc=0`, 21/21 Psi + native) | **PASS** (`rc=0`, 21/21 Psi + native) | **PASS** (`rc=0`, 21/21 Psi + native) | **FAIL** (`rc=1`) | Stage-1 B diverges at `ProjectPool` loading (`871,051 B`, blocker `math_kernel_test.omg`). |
| `mark4_phase0_repro --tests` (9 tests) | **PANIC** (`rc=101`, `guided.rs:2316:51`) | **PANIC** (`rc=101`, `guided.rs:1989:51`) | **PASS** (`rc=0`, 9/9 Psi + native, 199 files) | **FAIL** (`rc=1`) | Linux Rust panics at `03_check/06` (`min = 128, max = 127`); Stage-1 B diverges at `stage=index, err=6` (`jump_threading.omg`). |
| `mark4_adversarial_tests --tests` (20 tests) | **PANIC** (`rc=101`, `guided.rs:2316:51`) | **PANIC** (`rc=101`, `guided.rs:1989:51`) | **PASS** (`rc=0`, 20/20 Psi + native, 265 files) | **FAIL** (`rc=1`) | Linux Rust panics at `03_check/06` (`min = 128, max = 127`); Stage-1 B diverges at `ProjectPool` (`167 files, 9,491,762 B`). |
| `mark4_bench --tests` (4 tests) | N/A (local to `worker-92`) | N/A (local to `worker-92`) | **PASS** (`rc=0`, 4/4 Psi + native, 202 files) | **FAIL** (`rc=1`) | Stage-1 B diverges at `stage=index, err=6` (`jump_threading.omg`). |
| `mark4_bench/probe` (native exec) | N/A (local to `worker-92`) | N/A (local to `worker-92`) | **PASS** (`rc=0`, 2,436,608 B) | **FAIL** (`rc=1`) | Stage-1 B diverges at `ProjectPool` (`103 files, 7,862,688 B`, blocker `console.omg`). (`omega run` on Windows hits pre-existing `tag 38, fact 252`). |

### 1.1 External Workloads (Windows `Rust0_w82` vs `Stage1_B_win`)

| External Repository Target | Denominator / Files | `Rust0_w82` | `Stage1_B_win` | Blocker / First Divergent Stage |
| --- | --- | --- | --- | --- |
| `C:\Development\omega-prism\codecs\png\build.omg` | 271 files (library) | **PASS** (`rc=0`) | **FAIL** (`rc=1`) | Stage-1 B hits `ProjectPool` (`23 files, 959,709 B`, blocker `simd/dispatch.omg`). |
| `C:\Development\omega-prism\dsp\build.omg` | 274 files (library) | **PASS** (`rc=0`) | **FAIL** (`rc=1`) | Stage-1 B hits `stage=lex, err=6: malformed lowered IR`. |
| `C:\Development\omega-prism\cli\build.omg` | app | **FAIL** (`rc=1`) | — | Pre-existing repo syntax error in `containers/matroska/build.omg:1:63: token is not valid in Omega syntax`. |
| `C:\Development\Squalr-Omega\squalr-engine-scanning\build.omg` | 30+ units | **FAIL** (`rc=1`) | **FAIL** (`rc=1`) | Pre-existing stdlib drift: `no allowed source file filesystem_authority.omg` (`source-unit 30`); Stage-1 B fails reading `numeric_policy/numeric_policy.omg`. |
| `C:\Development\Squalr-Omega\squalr-tests\build.omg` | 44+ units | **FAIL** (`rc=1`) | — | Pre-existing stdlib drift: `no allowed source file filesystem_authority.omg` (`source-unit 44`). |
| `C:\Development\Squalr-Omega\build.omg` | workspace root | **FAIL** (`rc=1`) | — | `error: a workspace declaration does not name a Product source owner`. |

---

## 2. CLI Adversarial Fixtures (`mark4_adversarial_tests/fixtures/cli/cli_01..cli_09`)

Tested on `omega-linux` (`Rust0_8c6` vs `Rust0_branch`) and Windows (`Rust0_w82` vs `Stage1_B_win`):

| Fixture & Command | Linux `Rust0_8c6` & `Rust0_branch` | Windows `Rust0_w82` | Windows `Stage1_B_win` | Agreement / Divergence Analysis |
| --- | --- | --- | --- | --- |
| `cli_01_use_past_8kib`: `omega --check main.omg` / `main_pos.omg`; `omega run main.omg` / `main_pos.omg` | `rc=0` / `rc=0` | `rc=0` / `rc=0` | `rc=0` / `rc=0` | **AGREE (`--check`, `run`)**: `use` past 8 KiB works. Note: `omega build build.omg` returns `rc=0` on Rust0, `rc=1` (`err=6, stage=lex`) on `Stage1_B_win`. |
| `cli_02_excl_targets_over_16`: `omega build build.omg` | `rc=1` (`behavior exclusion violated: service Svc18 is reachable`) | `rc=1` (`Svc18` reachable) | `rc=1` (`err=164, stage=check`: `Build::exclude_service operand or syntax invalid`) | **Both fail closed (`rc=1`)**; Stage-1 B rejects `>16` exclusions directly at Build check, Rust0 rejects reachable `Svc18`. |
| `cli_03_batch_manifest_513b`: `omega batch-check manifest_513b.txt` / `packages audit --project ok_pkg` | `audit`: `rc=0` | `batch-check`: `rc=64` (hosted-only subcmd) | `batch-check`: `rc=1` (`FAIL batch-check manifest line exceeds 512 bytes`) | **Stage-1 B fails closed cleanly (`rc=1`, never truncates)**; `ok_pkg` passes Rust `audit` (`rc=0`). |
| `cli_04_malformed_dep_build`: `omega build` / `--check build.omg` | `rc=1` (`dep/build.omg:2:16: expected identifier, found punctuation '{'`) | `rc=1` (`dep\build.omg:2:16`) | `rc=1` (`err=39, stage=index`: `no direct product dependency named cli_04_dep supplies mod.omg`) | **Both fail closed (`rc=1`)**; Stage-1 B surfaces failed dep registration as missing dep package at `stage=index`. |
| `cli_05_packages_audit_corrupt`: `packages audit --project` vs `--kind local` | `--project`: `rc=1`; `--kind local`: `rc=0` (`files: 3`) | `--project`: `rc=1` (`corrupt_extra.omg:7:9`); `--kind local`: `rc=0` | `--project`: `rc=1`; `--kind local`: `rc=1` (`directory audit, or security check failed`) | **`--project` agrees (`rc=1`)**; Stage-1 B also fails closed on `--kind local` (`rc=1`). |
| `cli_06_allow_network_and_keep`: `build --allow Network` & `run --keep` | `allow Network`: `rc=0`; `run --keep floor`: `rc=0` | `allow Network`: `rc=0`; `run --keep`: `rc=0` (`build dir kept`) | `allow Network`: `rc=2` (`unsupported by this host`); `run --keep`: `rc=2` (`unsupported by this driver`) | **DIVERGE cleanly**: Stage-1 B fails closed with `rc=2` for unimplemented containment/keep flags instead of silently ignoring them. |
| `cli_07_streaming_validator`: `build --every-validator` vs `--validator TargetOperationCorrespondence` | `--every-validator`: `rc=0` (`TargetOperationCorrespondence`, `FixedFrameCorrespondence` passed) | `--every-validator`: `rc=0` (`TOC` + `FFC` passed); `--validator TOC`: `rc=0` | `--every-validator`: `rc=1` (`validator_mask=63`, `backend validator failed`); `--validator TOC`: `rc=0` | **`--validator TOC` agrees (`rc=0`)**; **`--every-validator` diverges**: Stage-1 B sets `validator_mask=63` including bits `1..=3`, which fail closed when unprovided. |
| `cli_08_saved_psi_corrupt`: flipped bytes `12..13` of `PSIART` v4 | `inspect`: `rc=1` (`Envelope(UnexpectedEnd)`); `run`: `rc=200` | `inspect`: `rc=1`; `run`: `rc=200` | `inspect`: `rc=1` (`invalid saved Psi envelope`); `run`: `rc=1` (`invalid canonical .psi envelope`) | **All compilers fail closed** on corrupted `PSIART` v4. |
| `cli_09_uncalled_generic_false`: `omega --check main.omg` / `build.omg` | `rc=1` (`cannot prove ensures contract for exit from uncalled_bad_generic`) | `rc=1` | `rc=1` (`err=14, stage=check, pos=185`: `result == 1 && result == 2 [inst=4 op=50]`) | **EXACT AGREEMENT** across all 4 compilers. |

---

## 3. 2×2 Saved-Psi Interoperability Matrix

### 3.1 Linux (`Rust0_8c6` × `Rust0_branch`, `omega-linux`)

| Producer | Artifact (`B`) | Consumer: `Rust0_8c6` `psi inspect` / `run` | Consumer: `Rust0_branch` `psi inspect` / `run` |
| --- | --- | --- | --- |
| `Rust0_8c6` | `8c6_floor.psi` (`161,089 B`) | `rc=0` / `rc=0` | `rc=0` / `rc=0` |
| `Rust0_branch` | `br_floor.psi` (`161,089 B`) | `rc=0` / `rc=0` | `rc=0` / `rc=0` |
| `Rust0_8c6` | `8c6_gen.psi` (`1,185,434 B`) | `rc=0` / `rc=0` | `rc=0` / `rc=0` |
| `Rust0_branch` | `br_gen.psi` (`1,185,434 B`) | `rc=0` / `rc=0` | `rc=0` / `rc=0` |

### 3.2 Windows (`Rust0_w82` × `Stage1_B_win`, `windows_x86_64`)

| Producer | Artifact (`B`) | Consumer: `Rust0_w82` (`inspect` / `run`) | Consumer: `Stage1_B_win` (`inspect` / `run`) | First Divergent Stage / Diagnostic |
| --- | --- | --- | --- | --- |
| `Rust0_w82` | `r0_floor.psi` (`134,942 B`) | `rc=0` / `rc=0` | **`rc=1` / `rc=1`** | Stage-1 B rejects Rust's full multi-type `PSIART` v4 (`unsupported or invalid saved Psi module` / `unsupported canonical .psi module shape`). |
| `Stage1_B_win` | `s1_floor.psi` (`2,000 B`) | **`rc=0`** (`fp=5b5cc008...`) / **`rc=200`** | **`rc=0`** / **`rc=1`** | Rust `inspect` parses Stage-1 B `.psi`, but `run` fails (`no unique checked entry contract`); Stage-1 B `run` fails (`psi host service call rejected or failed`). |
| `Rust0_w82` | `r0_gen.psi` (`1,159,327 B`) | `rc=0` / `rc=0` | **`rc=1` / `rc=1`** | Stage-1 B rejects Rust `generics_heavy` `.psi` (`unsupported or invalid saved Psi module`). |
| `Stage1_B_win` | `generics_heavy` (`--emit-psi`) | — | **`rc=1` (emit failed)** | Stage-1 B refuses emit: `checked program exceeds the supported portable Psi profile`. |
| Corrupt (`cli_08`) | `corrupt_cli08.psi` (`1,981 B`) | `rc=1` / `rc=200` | `rc=1` / `rc=1` | **Both fail closed** (`Envelope(UnexpectedEnd)` vs `invalid saved/canonical .psi envelope`). |
