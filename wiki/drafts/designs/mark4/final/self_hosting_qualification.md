# Mark IV Self-Hosting Qualification Report (`cfa113d07ad`)

**Scope:** Empirical qualification of Stage-0 -> Stage-1, Stage-1 -> Stage-2 (and Stage-2 -> Stage-3 reachability) on both Linux (`omega-linux`) and Windows (`windows_x86_64`), plus target/cross-target behavior. Every command, exit code, RSS, diagnostic excerpt, and **first divergent stage** was directly observed.

---

## 1. Stage-0 -> Stage-1 Matrix (`source/application/build.omg` and `product.omg`)

| Attempt | Host / Target | Stage-0 Binary (Commit) | Source Under Build (Commit) | Exit | Wall | Peak RSS | Outcome & First Divergent Stage |
| --- | --- | --- | --- | ---: | ---: | ---: | --- |
| `stage1_a_prod` | `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `source/application/product.omg` (`9d46a15a536`) | 1 | 0:25.71 | 3,282,300 KiB | **FAIL** at `build` scope: `error: installed Build files are available only in Build scope in package omega, .../source/application/build.omg:1:5` (`product.omg` cannot be built standalone in a dir containing `build.omg`). |
| `stage1_b_prod` | `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `source/application/product.omg` (`cfa113d07ad`) | 1 | 0:22.28 | 3,510,380 KiB | **FAIL** at `build` scope (identical `build.omg:1:5` error); `--check` and v4 `omega product.omg` fail identically (`0:06.29` / `0:17.19`). |
| `rust0_8c6_self_full` | `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `source/application/build.omg` (`8c6bed13ff4`) | 101 | 3:54.02 | 9,561,400 KiB | **FAIL (pre-existing `origin/main` Rust panic)** in Stage `03_check/06_lowered-program-to-checked-program`: `guided.rs:2316:51: min > max. min = 4090, max = 4088`. |
| `stage1_a_full` | `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `source/application/build.omg` (`9d46a15a536`) | 101 | 3:46.38 | 9,995,828 KiB | **FAIL** at Stage `03_check/06` (`guided.rs:2316:51: min = 4090, max = 4088`). |
| `stage1_b_full` | `omega-linux` (`linux_x86_64`) | `Rust0_8c6` (`8c6bed13ff4`) | `source/application/build.omg` (`cfa113d07ad`) | 101 | 3:54.36 | 9,713,088 KiB | **FAIL** at Stage `03_check/06` (`guided.rs:2316:51: min = 4090, max = 4088`). |
| `stage1_br_a_full` | `omega-linux` (`linux_x86_64`) | `Rust0_branch` (`cfa113d07ad`) | `source/application/build.omg` (`9d46a15a536`) | 101 | 4:14.49 | 9,795,744 KiB | **FAIL** at Stage `03_check/06` (`guided.rs:1989:51: min = 4090, max = 4088`). |
| `stage1_br_b_full` | `omega-linux` (`linux_x86_64`) | `Rust0_branch` (`cfa113d07ad`) | `source/application/build.omg` (`cfa113d07ad`) | 101 | 3:59.66 | 9,872,324 KiB | **FAIL** at Stage `03_check/06` (`guided.rs:1989:51: min = 4090, max = 4088`). |
| `orch_stage1_b_full` | `omega-linux` (`linux_x86_64`) | `orchestrator` (`2de2fb0668b`) | `source/application/build.omg` (`cfa113d07ad`) | 1 | 0:13.56 | 1,949,160 KiB | **FAIL** at `00_ingest` parse: `program_ops.omg:4126:22: expected ',' between arms` (predates `#15176`). |
| `isel_stage1_b_full` | `omega-linux` (`linux_x86_64`) | `omega-isel-full` (`linux_x86_64/omega`) | `source/application/build.omg` (`cfa113d07ad`) | 1 | 0:00.01 | 10,112 KiB | **FAIL** at `ProjectPool` loading: `project source pool capacity exceeded`. |
| **`WIN_STAGE1_B`** | **Windows (`windows_x86_64`)** | **`Rust0_w82` (`e44e1d16b6f`)** | **`source/application/build.omg` (`cfa113d07ad`)** | **0** | **543.638 s** | — | **PASS** — published `omega-program.exe` (`7,653,376 B`), `omega 0.1.0 (mark4)`. |

**Key Linux vs. Windows Stage-1 finding:** `guided.rs` (`JoinArithmeticKind::Add` calling `.clamp(*a_lo, *a_hi)` when `*a_lo > *a_hi`) panics on Linux (`target linux_x86_64`) in BOTH `origin/main` (`8c6bed13ff4`) and `work/docs-mark4-rfc` (`cfa113d07ad` / `9d46a15a536`), including when `8c6bed13ff4` compiles itself (`min = 4090, max = 4088`). On Windows (`windows_x86_64`), `Rust0_w82` (`e44e1d16b6f`) compiles `source/application/build.omg` cleanly to an executable Stage-1 B binary (`7,653,376 B`).

---

## 2. Stage-1 -> Stage-2 Self-Hosting Results (Windows `Stage1_B_win`, `cfa113d07ad`)

Because `WIN_STAGE1_B` succeeded on Windows, we executed `Stage1_B_win` (`omega-program.exe`, `omega 0.1.0 (mark4)`) against every required target and workload. Stage-2 -> Stage-3 fixed-point comparison was blocked because `Stage1_B_win` failed Stage-2 `source/application/build.omg` at `ProjectPool` loading.

| Workload / Target | Command | Exit | Wall (`s`) | Emitted Binary (`B`) | First Divergent Stage & Exact Diagnostic |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` (Build route) | `omega_stage1_b build .../floor/build.omg` | **0** | 0.020 | 66,560 (`omega-out.exe`) | **PASS** — runs `5/5` times (`rc=0`, mean `5.294 ms`). |
| `floor` (Direct v4 route) | `omega_stage1_b .../floor/main.omg` | **0** | <0.1 | `omega-out.exe` | **PASS**. |
| `floor` (`--target linux_x86_64`) | `omega_stage1_b build --target linux_x86_64 .../floor/build.omg` | **0** | <0.1 | 137 (`omega-out`) | **PASS** — emits cross-target ELF64 container. |
| `generics_heavy` | `omega_stage1_b build .../generics_heavy/build.omg` | **1** | 0.020 | 0 | **FAIL at `stage=lex, err=6, pos=0`**: `malformed lowered IR`. |
| `simd` (`tools/bench/runtime/simd`) | `omega_stage1_b build .../simd/build.omg` | **1** | 0.016 | 0 | **FAIL at `stage=index, err=184, pos=730`**: `file import alias names a builtin type at .../simd/main.omg:16:32`. |
| `mark4_phase0_repro --tests` | `omega_stage1_b build --tests .../mark4_phase0_repro/build.omg` | **1** | 0.219 | 0 | **FAIL at `stage=index, err=6, pos=1247337`**: `loaded 99 files (6402164 bytes, 25 packages, 85 indexed, 10078 decls) first blocker: jump_threading.omg: malformed lowered IR`. |
| `mark4_bench --tests` | `omega_stage1_b build --tests .../mark4_bench/build.omg` | **1** | 0.188 | 0 | **FAIL at `stage=index, err=6, pos=1247337`**: `loaded 101 files (7948290 bytes, 25 packages, 76 indexed, 9863 decls) first blocker: jump_threading.omg: malformed lowered IR`. |
| `mark4_bench/probe` | `omega_stage1_b build .../mark4_bench/probe/build.omg` | **1** | — | 0 | **FAIL at `ProjectPool` loading**: `loaded 103 files (7862688 bytes, 26 packages, 1 indexed, 4 decls) first blocker: console.omg: project source pool capacity exceeded`. |
| `mark4_adversarial_tests --tests` | `omega_stage1_b build --tests .../mark4_adversarial_tests/build.omg` | **1** | 0.081 | 0 | **FAIL at `ProjectPool` loading**: `loaded 167 files (9491762 bytes, 26 packages, 13 indexed, 3177 decls) first blocker: area1_identity_contracts_test.omg: project source pool capacity exceeded`. |
| `math-kernel --tests` | `omega_stage1_b build --tests .../math-kernel/build.omg` | **1** | 0.049 | 0 | **FAIL at `ProjectPool` loading**: `loaded 11 files (871051 bytes, 1 packages, 10 indexed, 1563 decls) first blocker: math_kernel_test.omg: project source pool capacity exceeded` (`STREAM_WIN_CAP` = `229,376 B` exceeded by `math_kernel_test.omg`). |
| `math-kernel` (non-test build) | `omega_stage1_b build .../math-kernel/build.omg` | **1** | <0.1 | 0 | **FAIL at `ProjectPool` loading**: `loaded 11 files (871051 bytes, 1 packages, 10 indexed, 1563 decls) first blocker: math_kernel_test.omg: project source pool capacity exceeded`. |
| `source/application/build.omg` (Stage-2) | `omega_stage1_b build .../source/application/build.omg` | **1** | 0.031 | 0 | **FAIL at `ProjectPool` loading**: `loaded 114 files (2103993 bytes, 36 packages, 0 indexed, 0 decls) first blocker: cli/live_runner_policy.omg: project source pool capacity exceeded`. |

---

## 3. Stage-2 -> Stage-3 Fixed-Point Status

**Status: BLOCKED at Stage-1 -> Stage-2.**
- On **Linux (`omega-linux`)**, Stage-0 -> Stage-1 fails in Rust Stage-0 (`8c6bed13ff4` and `cfa113d07ad` both panic at `guided.rs` `min = 4090, max = 4088`).
- On **Windows (`windows_x86_64`)**, `Rust0_w82` -> `Stage1_B_win` succeeds (`543.638 s`, `7,653,376 B`), and `Stage1_B_win` compiles and executes `floor` (`windows_x86_64` and cross-target `linux_x86_64`) plus small `--check` / CLI workloads, but fails Stage-2 self-compilation on `source/application/build.omg` during source pool loading (`114 files / 2,103,993 bytes` exceeds `ProjectPool` `1,474,560 B` / `STREAM_WIN_CAP` `229,376 B`). Multi-file lowering/indexing also blocks medium workloads (`generics_heavy` at `stage=lex, err=6`, `jump_threading.omg` at `stage=index, err=6`).

---

## 4. Exact Reproduction Commands

```powershell
# Windows Stage-1 B build (from worker-92)
$env:OMEGA_LIBRARY_ROOT = "C:\Development\Omega\.agents\worktree\worker-92\source\library"
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --build-dir "$env:TEMP\m4_win_stage1_b" source\application\build.omg

# Stage-2 self-host attempt
& "$env:TEMP\m4_win_stage1_b\omega-program.exe" build --build-dir "$env:TEMP\m4_s2_full" source\application\build.omg
```

```bash
# Linux Stage-1 reproduction (omega-linux)
OMEGA_LIBRARY_ROOT=$HOME/omega-agent/worktrees/mark4-exp-b/source/library \
  $HOME/omega-agent/worktrees/mark4-rust-8c6/target/release/omega build --build-dir /tmp/m4_s1_b \
  $HOME/omega-agent/worktrees/mark4-exp-b/source/application/build.omg
```
