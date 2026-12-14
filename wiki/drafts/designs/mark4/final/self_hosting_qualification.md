# Mark IV Self-Hosting Qualification Report (Wave 3 `cfa113d07ad` & Wave 5 `bcfceb508470`)

**Scope:** Empirical Stage-0 -> Stage-1, Stage-1 -> Stage-2, and Stage-2 -> Stage-3 fixed-point qualification across all three target cohorts (`windows_x86_64` on `omega-win` + Wave 3 local desktop, `macos_arm64` on `omega-mac`, and `linux_x86_64` on `omega-linux`). Every command, exit code, Peak RSS/WS, artifact SHA-256, and **first divergent stage** was directly measured.

---

## 1. Stage-0 -> Stage-1 Matrix (`source/application/build.omg` & `product.omg`)

### 1.1 Wave 5 (`bcfceb508470`) Cross-VM Matrix

| Host / Target Cohort | Stage-0 Binary (`source-rust/`) | Source Commit (`OMEGA_LIBRARY_ROOT`) | Exit | Wall | Peak Mem | Emitted Binary (`B`) | Outcome & First Divergent Stage |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| **`omega-win` (`windows_x86_64`)** | `Rust0_ea3` (`ea3c39c1645`, `172,749,312 B`) | `bcfceb508470` `source/application/build.omg` | **0** | 675.058 s | 8.96 GiB (`9,623,662,592 B` WS) | **7,799,808** | **PASS** — emitted `omega_w4_stage1.exe` (`sha256: e0ea1ad87720036eb884385683fa3d543996500ca044c5bd21e9f726317806e2`). |
| **`omega-mac` (`macos_arm64`)** | `Rust0_ca1` (`ca145107200`, `139 MiB`) | `bcfceb508470` `source/application/build.omg` | **0** | 303.09 s (`2,100.05 s` user) | 5.78 GiB (`6,200,803,328 B` RSS) | **6,550,208** | **PASS** — emitted `omega_w4_stage1_mac` (`sha256: ad7634b0c6dfe2d07b46a61cc77142433bee1a074ff0b2c3f3aaa43452094d69`). |
| `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`, `165.8 MB`) | `bcfceb508470` `source/application/build.omg` | 101 | 5:36.39 | 9.89 GiB (`10,370,884 KiB` RSS) | 0 | **FAIL (pre-existing Rust panic)** at `03_check/06`: `guided.rs:2316:51: min > max. min = 4090, max = 4088`. |
| `omega-linux` (`--no-opt`) | `Rust0_8c6` (`8c6bed13ff4`) | `bcfceb508470` `source/application/build.omg` (`--no-opt`) | 101 | 3:43.89 | 9.80 GiB (`10,278,832 KiB` RSS) | 0 | **FAIL (pre-existing Rust panic)** — `--no-opt` still runs checker and panics identically at `guided.rs:2316:51` (`min = 4090, max = 4088`). |
| `omega-linux` (`orchestrator`) | `Rust0_orch` (`2de2fb0668b`) | `bcfceb508470` `source/application/build.omg` | 1 | 0:11.87 | 1.80 GiB (`1,886,288 KiB` RSS) | 0 | **FAIL (stale Rust Stage-0 parser)** at `00_ingest`: `program_ops.omg:4294:22: expected ',' between arms`. |

### 1.2 Wave 3 (`cfa113d07ad`) Baseline Cohort Matrix

| Host / Target Cohort | Stage-0 Binary | Source Under Build | Exit | Wall | Peak Mem | Outcome & First Divergent Stage |
| --- | --- | --- | ---: | ---: | ---: | --- |
| Local Windows (`windows_x86_64`) | `Rust0_w82` (`e44e1d16b6f`) | `cfa113d07ad` `source/application/build.omg` | **0** | 543.638 s | — | **PASS** — emitted `Stage1_B_win` (`7,653,376 B`). |
| `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `8c6bed13ff4` `source/application/build.omg` | 101 | 3:54.02 | 9.12 GiB (`9,561,400 KiB`) | **FAIL (pre-existing `origin/main` panic)** at `guided.rs:2316:51: min = 4090, max = 4088`. |
| `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `9d46a15a536` / `cfa113d07ad` `build.omg` | 101 | 3:46.38 / 3:54.36 | 9.53 / 9.26 GiB | **FAIL** at `guided.rs:2316:51` (`min = 4090, max = 4088`). |
| `omega-linux` (`linux_x86_64`) | `Rust0_branch` (`cfa113d07ad`) | `9d46a15a536` / `cfa113d07ad` `build.omg` | 101 | 4:14.49 / 3:59.66 | 9.34 / 9.41 GiB | **FAIL** at `guided.rs:1989:51` (`min = 4090, max = 4088`). |
| `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `source/application/product.omg` | 1 | 0:22.28..0:25.71 | 3.13..3.35 GiB | **FAIL** (`build.omg:1:5`: `installed Build files are available only in Build scope`). |

---

## 2. Stage-1 -> Stage-2 Self-Hosting Progress (Wave 3 `cfa113d07ad` vs Wave 5 `bcfceb508470`)

### 2.1 `windows_x86_64` Stage-1 -> Stage-2 (`omega-win` Wave 5 `Stage1_w4_win` vs Wave 3 `Stage1_B_win`)

Wave 4E streaming/eviction materially expanded Stage-2 reach across multi-file and multi-package builds on Windows:

| Workload | Wave 3 `Stage1_B_win` (`cfa113d07ad`) Blocker | Wave 5 `Stage1_w4_win` (`bcfceb508470`) Wall & Peak WS | Wave 5 Outcome & **New First Divergent Stage** |
| --- | --- | --- | --- |
| `floor` (`tools/bench/workloads/floor`) | **PASS** (`20.10 ms`, `66,560 B`) | `40.956 ms`, `1.85 MiB` Peak WS | **PASS** — emitted PE64 executes cleanly (`48.371 ms`, `2.01 MiB`). |
| `source/application/build.omg` (**Stage-2 self-host**) | `ProjectPool` cap at **114 files** (`2,103,993 B`, `0 indexed`, `live_runner_policy.omg`) | `1,058.701 ms`, `22.82 MiB` Peak WS | **Loaded 357 files (`17,943,667 B`, 36 packages)** — cleared `ProjectPool` file-count limit, then failed `error: io ... cannot read source file` on **`language/core/hardware/x86_64.omg`**. |
| `math-kernel` (build) | `ProjectPool` cap (`11 files, 10 indexed, 1,563 decls`, `math_kernel_test.omg`) | `1,732.798 ms`, `27.16 MiB` Peak WS | **Cleared `ProjectPool` & `index` (`11 files, 871,051 B, 11 indexed, 1,619 decls`, `sidx=764 decls, 288 fields, 3352 params, ovf=0`)**, progressed through `stream pass2=0/5, pass3=4, pass4=3` -> failed **`levels.omg:109:16` (`stage=emit, err=6, pos=1248383: malformed lowered IR`)**. |
| `math-kernel --tests` | `ProjectPool` cap at `math_kernel_test.omg` | `829.461 ms`, `23.13 MiB` Peak WS | Cleared `11/11` indexing (`1,619 decls`), failed cleanly at driver gate: `incomplete test plan: streaming mode cannot execute registered tests`. |
| `mark4_adversarial_tests --tests` | `ProjectPool` cap (`13 indexed, 3,177 decls`, `area1_identity_contracts_test.omg`) | `1,327.535 ms`, `23.07 MiB` Peak WS | Advanced **13 -> 121 indexed files (`11,731 decls`)** out of `167 files (9,692,428 B, 26 packages)` -> `ProjectPool` cap at `access_and_calling_catalog.omg`. |
| `mark4_phase0_repro --tests` | `85 indexed, 10,078 decls` (`jump_threading.omg` `stage=index err=6`) | `1,362.819 ms`, `23.05 MiB` Peak WS | `99 files (6,602,830 B, 25 packages, 89 indexed, 10,633 decls)` -> `stage=index, err=6, pos=1247337` at `jump_threading.omg`. |
| `mark4_bench --tests` | `76 indexed, 9,863 decls` (`jump_threading.omg` `stage=index err=6`) | `1,201.593 ms`, `23.04 MiB` Peak WS | `102 files (8,166,607 B, 25 packages, 81 indexed, 10,450 decls)` -> `stage=index, err=6, pos=1247337` at `jump_threading.omg`. |
| `generics_heavy` | `20.48 ms`, `stage=lex, err=6, pos=0` | `477.195 ms`, `24.95 MiB` WS (`1,910.605 ms` `--emit-psi`) | `build`: `stage=lex, err=6, pos=0`. **`--emit-psi` (Wave 4):** reaches `stage=check, err=7, pos=5918` (`main.omg:211:19`: `cannot prove requires contract for call fold_ring8 from main [inst=88 op=13]`). |
| `tools/bench/runtime/simd` | `stage=index, err=184` (`builtin type` at `simd/main.omg:16:32`) | `365.384 ms`, `22.74 MiB` Peak WS | `error: io .../tools/bench/runtime/simd/build.omg: cannot read source file`. |

*(Note: in Wave 5 Step 1 `summary.txt`, `Start-Process` lacked `$p.Handle` caching so exit codes were omitted for `Stage1_w4_win` jobs, while exact `.err` diagnostics and wall/Peak WS came directly from the executed child processes.)*

### 2.2 `macos_arm64` Stage-1 -> Stage-2 (`omega-mac` Wave 5 `Stage1_mac` on `bcfceb508470`)

| Workload / Command | Exit | Wall (`ms`) | Max RSS (`MiB`) | Outcome & First Divergent Stage |
| --- | ---: | ---: | ---: | --- |
| `omega_w4_stage1_mac --version` | `0` | `~3` (`0.00 real`) | 1.92 (`2,015,232 B`) | **PASS**. |
| `floor` (`build`) | **0** | **6.143** *(N=5 mean)* | 23.34 (`24,477,696 B`) | **PASS** — Mach-O (`66,168 B`) executes `5/5` (`rc=0`, mean `5.173 ms`). |
| `generics_heavy` (`build`) | **-11** (`245` / SIGSEGV) | 5.910 *(N=5 mean)* | 24.39 (`25,575,424 B`) | **CRASH (`SIGSEGV`)** during multi-module lowering/checking (`--emit-psi` exits `1` at `stage=check, err=7`: `fold_ring8` proof failure `main.omg:211:19`). |
| `math-kernel` (`build`) | `1` | 62.417 *(N=5 mean)* | 26.48 (`27,770,880 B`) | **Cleared `ProjectPool` & `index` (`11/11 indexed, 1,619 decls`, `sidx=764, ovf=0`)**, stream `pass2=0/4, pass3=3, pass4=2` -> failed **`levels.omg:74:13` (`stage=emit, err=6, pos=1247778: malformed lowered IR`)**. |
| `mark4_phase0_repro --tests` | `1` | `~10` (`0.01 real`) | 21.64 (`22,691,840 B`) | **FAIL at dep resolver:** `error: dep .../mark4_phase0_repro/build.omg: unresolved package dependency`. |
| `mark4_adversarial_tests --tests` | `1` | `~10` (`0.01 real`) | 21.64 (`22,691,840 B`) | **FAIL at dep resolver:** `unresolved package dependency`. |
| `mark4_bench --tests` | `1` | `~10` (`0.01 real`) | 21.64 (`22,691,840 B`) | **FAIL at dep resolver:** `unresolved package dependency`. |
| `source/application/build.omg` (**Stage-2**) | `1` | `~5` (`0.00 real`) | 21.63 (`22,675,456 B`) | **FAIL at dep resolver:** `error: dep .../source/application/build.omg: unresolved package dependency` (macOS Stage-1 dependency path resolution diverges from Windows `Stage1_w4_win` which loaded 357 files). |

---

## 3. Stage-2 -> Stage-3 Fixed-Point Status

**Status: BLOCKED at Stage-1 -> Stage-2 on all three target cohorts, with three distinct root blockers:**
1. **`linux_x86_64` (`omega-linux`):** Pre-existing `origin/main` Rust Stage-0 bug (`guided.rs:2316:51` `min = 4090, max = 4088`, even with `--no-opt`) prevents Stage-0 -> Stage-1 from producing a Linux ELF64 compiler.
2. **`windows_x86_64` (`omega-win`):** Stage-0 -> Stage-1 passes (`7,799,808 B`), and Wave 4E eviction tripled Stage-2 loading (`114 -> 357 files`, `17.94 MiB`, `36 packages`), advancing past `ProjectPool` onto two concrete Stage-2 blockers: (a) `io: cannot read source file` on `language/core/hardware/x86_64.omg` during `source/application/build.omg`, and (b) `err=6` (`malformed lowered IR`) at `stage=emit` (`levels.omg:109:16`) and `stage=index` (`jump_threading.omg`).
3. **`macos_arm64` (`omega-mac`):** Stage-0 -> Stage-1 passes (`6,550,208 B` Mach-O) and compiles/executes `floor` (`5/5 rc=0`), and `math-kernel` reaches `levels.omg:74:13` `stage=emit`, but multi-package builds fail at `dep ...: unresolved package dependency` and `generics_heavy` build hits `SIGSEGV` (`rc=-11`).

---

## 4. Exact Reproduction Commands

```powershell
# omega-win Stage-1 & Stage-2 (bcfceb508470)
$env:OMEGA_LIBRARY_ROOT = "C:\Users\jarod\omega-agent\worktrees\mark4-w4\source\library"
C:\Users\jarod\omega-agent\worktrees\orchestrator\target\release\omega.exe build --build-dir C:\Users\jarod\omega-agent\m5_tmp\stage1 C:\Users\jarod\omega-agent\worktrees\mark4-w4\source\application\build.omg
C:\Users\jarod\omega-agent\mark4-bins\omega_w4_stage1.exe build --build-dir C:\Users\jarod\omega-agent\m5_tmp\s2_full C:\Users\jarod\omega-agent\worktrees\mark4-w4\source\application\build.omg
```

```bash
# omega-mac Stage-1 & Stage-2 (bcfceb508470)
OMEGA_LIBRARY_ROOT=/Users/jarod/omega-agent/worktrees/mark4-w4/source/library \
  /Users/jarod/omega-agent/worktrees/orchestrator/target/release/omega build --build-dir /tmp/m5_mac_s1 \
  /Users/jarod/omega-agent/worktrees/mark4-w4/source/application/build.omg
OMEGA_LIBRARY_ROOT=/Users/jarod/omega-agent/worktrees/mark4-w4/source/library \
  /Users/jarod/omega-agent/mark4-bins/omega_w4_stage1_mac build --build-dir /tmp/m5_mac_s2 \
  /Users/jarod/omega-agent/worktrees/mark4-w4/source/application/build.omg

# omega-linux Stage-1 (--no-opt reproduction of pre-existing guided.rs panic)
OMEGA_LIBRARY_ROOT=$HOME/omega-agent/worktrees/mark4-w4/source/library \
  $HOME/omega-agent/worktrees/mark4-rust-8c6/target/release/omega build --no-opt --build-dir /tmp/m5_lin_s1_noopt \
  $HOME/omega-agent/worktrees/mark4-w4/source/application/build.omg
```
