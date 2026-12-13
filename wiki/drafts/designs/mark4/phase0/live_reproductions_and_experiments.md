# Mark IV Phase 0 — Live Reproductions & Integration Experiments

**Differential control:** Unchanged Rust release compiler built from clean `origin/main` commit `8c6bed13ff4` (`worker-82/target/release/omega.exe`, `x86_64-pc-windows-msvc`), invoked with `OMEGA_LIBRARY_ROOT=<worktree>/source/library`.
**Pinned research baseline:** `origin/work/docs-mark4-rfc` (`f9eac5c732d`).
**Current `origin/main` comparison:** `94a300d04ce` (`git diff f9eac5c732d..94a300d04ce` verified all 6 baseline compiler defects remain unrepaired on `origin/main`; only `StreamParameter.elem_type` and `OPT_X86_RELAX_CONDITIONAL_BRANCHES_TO_REL8` were added).

---

## 1. Checkpoint 1 — Live Baseline Reproductions (`952b63fd7c6`)

**Command:**
```powershell
$env:OMEGA_LIBRARY_ROOT = "<worktree>\source\library"
omega.exe build --tests "<worktree>\source\subsystems\compiler\mark4_phase0_repro\build.omg"
```

**Observed run summary:** `170` source files compiled, `EXIT=0`, wall time `123.68 s`, **6 / 6 test pairs passed on BOTH Psi interpreter and native Windows x86-64**.

| Test | Positive Control | Reproduced Defect | Psi | Native x86-64 | Still on `origin/main` (`94a300d04ce`)? |
| --- | --- | --- | --- | --- | --- |
| `repro1_backend_validator_false_pass` | `VAL_PUBLISHED_OBJECT` rejects 0-byte image (`!= CHK_OK`) | (A) `VAL_INSTALLATION_ADMISSION \| VAL_PROVIDER_ADMISSION \| VAL_PROVIDER_CORRESPONDENCE` returns `CHK_OK` on 0 bytes; (B) `VAL_TARGET_OP_CORRESPONDENCE \| VAL_FIXED_FRAME_CORRESPONDENCE` returns `CHK_OK` on raw minimal ELF64 | PASS | PASS | **Yes** (`obj_verify.omg` unchanged) |
| `repro2_native_opt_noop_false_applied` | `disable_opt = true` returns `opt_applied = false`; contrast `optimize_target_ir` rewrites `x * 8 -> x << 3` | Both `optimize_target_operations(sum, false)` and `optimize_machine_body(mb, false)` report `opt_applied = true` with zero IR input or modification | PASS | PASS | **Yes** (both `opt.omg` files unchanged) |
| `repro3_psi_opt_gvn_ffma_dangling_arg` | GVN eliminates duplicate `OP_ADD_WRAP` (`OP_NOP`) and rewrites `OP_ADD_WRAP.arg0` and `OP_FFMA.imm` | `OP_FFMA.arg0` remains pointing at the `OP_NOP`'d duplicate `ValId` (`psi_opt.omg:359-372` omits `OP_FFMA`) | PASS | PASS | **Yes** (`psi_opt.omg` unchanged) |
| `repro4_psi_opt_licm_field_borrows_desync` | LICM hoists loop-invariant `OP_ADD_WRAP` from slot 5 to preheader slot 3, shifting `OP_BORROW` from slot 4 to slot 5 | `ir.field_borrows[5].domains == 0` while `ir.field_borrows[4].domains == 7` (`restored_at == 7`) remains stranded on `OP_JUMP` | PASS | PASS | **Yes** (`psi_opt.omg` unchanged) |
| `repro5_check_forged_assume_silent_accept` | Unguarded `[u64; 4]` index by unconstrained param is rejected by `check_machine` | Injecting a single unauthenticated `OP_ASSUME (idx < 4)` with zero machine `requires` makes `check_machine` silently return `true` | PASS | PASS | **Yes** (`check.omg` unchanged) |
| `repro6_stream_decl_index_drops_data_contracts` | `stream_decl_record_batch` records public `DECL_DATA` `"NonZero"` with 1 `ContractSpan` | `sidx.entries[slot].contract_count == 0` and `sidx.contract_count == 0` (`program.omg:2753` skips `d.kind != DECL_MACHINE`) | PASS | PASS | **Yes** (`record_contracts` unchanged) |

---

## 2. Checkpoint 2 — Hands-On Integration Experiments (`1bc60458de2`)

**Command:**
```powershell
$env:OMEGA_LIBRARY_ROOT = "<worktree>\source\library"
omega.exe build --tests --group Mark4Phase0IntegrationTests::run "<worktree>\source\subsystems\compiler\mark4_phase0_repro\build.omg"
```

**Observed run summary:** `195` source files compiled, `EXIT=0`, wall time `64.43 s`, **3 / 3 integration tests passed on BOTH Psi interpreter and native Windows x86-64**.

| Experiment | Disconnected Module / Target | Actual Diff Size | Scratch / Memory Impact | Observed Friction & Semantic Findings | Psi | Native x86-64 |
| --- | --- | --- | --- | --- | --- | --- |
| **A (`int1`)** | `build/settings/optimization_requests.omg` -> `product.omg` & `cli/optimization_selection.omg` | **+28 / -5 lines** (2 files) | 0 B persistent (stack `OptimizationRollbackSettlement` ~40 B; caller-owned display buffer) | Clean because both sides already share `catalog.omg` 1..=60 `u64` bitmask; consolidates duplicated `authored & ~disabled` logic and unlocks `"requested=[...]; applied=[...]; effective=[...]"` display formatting | PASS | PASS |
| **B (`int2`)** | `admit_value_ranges` + `optimize_target_ir` (`aegraph_dp`) -> `psi-to-native/driver/driver.omg`, + honest `opt_applied` | **+62 / -33 lines** (3 files) | **+~30.6 KiB** caller-owned reusable scratch (`AeGraph` ~28 KiB + `MachineValueRanges` ~2.6 KiB) | Required 4 real seam changes: (1) `@mutable TerminalMachine` handoff, (2) running `01_select/02` **before** `01_select/01` so `plan.selected` stays valid, (3) caller-owned scratch arenas, (4) removing fake `opt_applied = true` from summary-only helpers. Confirmed end-to-end: `disable_opt = false` rewrote `x * 8 -> x << 3` and emitted **bytewise-different native x86-64 machine code** vs `disable_opt = true`. | PASS | PASS |
| **C (`int3`)** | Fail-closed `obj_verify.omg::run_backend_validators` | **+6 / -5 lines** (1 file) | 0 B | Immediately stopped false-PASS on bits 1..=3 (0 bytes) and bits 4..=5 (raw ELF64) while keeping `VAL_PUBLISHED_OBJECT` green on valid ELF64. Full correspondence validation (`verify_published_objects.omg`) remains a structural redesign because `psi-to-native` does not retain per-stage ABI/origin/encoding hashes. | PASS | PASS |

---

## 3. Separate Rust Control Anomaly Observed (Per Mark IV `README.md`)

During baseline testing, running a feature-branch Rust binary (`worker-83`, commit `e90c1c1ba7f`) against an intermediate draft of `phase0_repro_test.omg` triggered an internal Rust compiler panic inside counterexample-guided proof search:

```text
thread 'omega-worker-12' panicked at
source-rust\subsystems\compiler\source-to-psi\pipeline\03_check\06_lowered-program-to-checked-program\src\proofs\prove\counterexample\guided.rs:1989:51:
min > max. min = 128, max = 127
```

**Source inspection at `guided.rs:1988-1990`:** `JoinArithmeticKind::Add` calls `.clamp(*a_lo, *a_hi)` without guarding `*a_lo <= *a_hi` when an incoming domain interval is inverted (`min = 128, max = 127`). Per Mark IV rules, `source-rust/` was left untouched and all Phase 0 runs switched to clean `origin/main` `worker-82` (`8c6bed13ff4`). This confirms Mark IV's requirement never to treat the Rust reference compiler as infallible.
