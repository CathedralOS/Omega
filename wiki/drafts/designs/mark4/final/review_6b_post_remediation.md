# Independent Adversarial Review 6B (Areas 4–6, Post-Wave-4 Remediation)

- **Reviewer:** Fresh Independent Adversarial Challenger 6B (Areas 4–6)
- **Target Branch / Commit:** `work/docs-mark4-rfc` @ `bcfceb5084708538715ddde5db3b03934047e423`
- **Baseline Reference:** `review_6b_native_methodology.md` (`cfa113d07ad`)
- **Tooling Oracle:** `C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe` (`OMEGA_LIBRARY_ROOT=C:\Development\Omega\.agents\worktree\worker-92\source\library`)

---

## Executive Verdict

**REMEDIATION INCOMPLETE — NO-GO FOR CLAIMING AREAS 4–6 CLOSED.**

Wave 4 landed substantial code (`63 files, +12770/-1456`) and closed several Wave 3 baseline failures (notably `psi-to-native` `--no-opt` parameter plumbing in `driver.omg`, `aegraph_dp.omg`, `range_ext_elision.omg`, `scoped_ranges.omg`; Rust CLI `packages audit` checked analysis on `cli_05`; and `StreamDeclIndex` rollback on overflow in `program.omg`). However, fresh post-Wave-4 adversarial probing uncovered **15+ previously unseen counterexamples and unverified gaps** across Areas 4, 5, and 6:

1. **Area 4 (Native & Validator Integrity):**
   - `verify_body.omg` has an **unconditional ARM64 default-optimization bypass** (`blk_compacted` in `emit_arm64.omg:5654-5665` + `verify_body.omg:719-757, 830`): under default `!disable_opt`, every block is marked compacted, skipping `need_reg_check` completely and widening every instruction's search span to `[body_start..body_end]` where prologue `mov x29, sp` satisfies `a64_span_has_alu`.
   - `verify_body.omg` still has multiple x86-64 byte-scanning blind spots: `x64_span_has_alu` accepts `MOV` (`0x89`/`0x8B`/`0xB8`), `mov32_match` matches `0x4D 0x89 0xC0` (`mov r8, r8`) as `RAX` because it ignores preceding REX prefixes, `x64_const_encoded_in_span` lets sign-extending `48 C7 C0 00 00 00 80` (`-2147483648`) pass for `+2147483648`, `verify_inst_in_span` skips opcode/register checks for `OP_MUL_TRAP`/`DIV`/`SHL`/`CMP`/`CALL`/`LOAD`/`STORE`, frameless-leaf frame verification permits `sub rsp, 40` (`48 83 EC 28`), framed epilogue verification accepts a single `48 89 EC 5D C3` anywhere in the body (even inside an immediate), and multi-body `OutputBuffer` emission overwrites `corresp_active_decl` so earlier bodies fall back to `OP_CONST_INT`-only checks.
   - `obj_verify.omg::run_backend_validators_with_accumulated_bodies` still fails **open** for `mask == VAL_ALL_BACKEND` when `has_install`/`has_provider`/`has_corresp` are `false` (silently shifting bits `1..=3` to `inapplicable_mask` and returning `ok: true`), and `live_runner_stream.omg:970` still blocks correspondence validators in streaming mode.
2. **Area 5 (CLI Trust, Containment & Diagnostics):**
   - `worker-92\source\application\build\` has **no compiled Stage-1 `omega.exe` binary**, confirming Wave 4's Omega-side CLI edits in `source/application/cli/` have not been compiled or run live on `worker-92`.
   - By static audit of `source/application/cli/`: `live_runner_helpers.omg` (`check_omg_source` / `validate_body_tokens`) is still an incomplete token heuristic (skips `asm { ... }`, omits binary `+ - * < > & |`, caps token scans at `4096`, omits `RawMemoryRead`/`RawMemoryWrite`/`BorrowMutabilityUpgrade`/`NativeLibraryLoad` in `record_audit_ident`, and exits `0` with `"security: ok"` when `omega.lock` is missing or `--dangerously-accept-all` is passed); `live_runner_policy.omg:3493-3509` ignores `--trusted-artifact` in `psi inspect` and still accepts raw `PSITERM\0`; `saved_psi_run.omg:662-668` drops out-of-range `op.result.id >= 1024`; `live_registered_tests.omg` exits `0` on `0` `--tests` groups/matches (and empirically **Rust CLI `worker-82` also exits `0` on 0 tests for both `--tests` and `--compare-tests`**!).
3. **Area 6 (Methodology, Capability Conservation & 3-Way Proof Guarantees):**
   - Five Wave 3 final reports (`capability_conservation_matrix.md`, `performance_benchmarks.md`, `differential_coverage.md`, `self_hosting_qualification.md`, `reachability_matrix_before_after.md`) remain anchored to Wave 3 (`cfa113d07ad`) rather than `bcfceb50847`.
   - `evidence_preservation_and_proof_census.md` matches the on-disk `exact-roles/` and `mark_iv_corpus/` counts (`91` captures, `25` mutation files, `118` event keys, `21,980` missing exact ops, `433` output shapes, `44` same-computation, `12` ambiguous, `69` negative-differences, `81` unreachable), **but** `worker-92` still emits `0` seals in `PSIOEVD\0` (`canonical_publish.omg:1655-1685`), `NativeCorrespRecord` tracks post-`aegraph_dp` IR rather than Stage-06 `ProofId`s, and its proposed `PROOF_DISP_REWRITTEN_EQUIV` mixes **Reconstructed Provenance** (Guarantee 2) with **Behavioral Equivalence** (Guarantee 1) for the `968` live rewrites unless intermediate non-trap/non-overflow obligations are discharged.

---

## Root-Cause Taxonomy

Every finding below is classified strictly using:
- **(a)** Localized implementation defect
- **(b)** Incomplete stage contract
- **(c)** Representation deficiency
- **(d)** Missing architectural invariant

---

## Status of Wave 3 Baseline Findings (`review_6b_native_methodology.md`)

| Wave 3 ID | Topic | Post-Wave-4 Status | Observed Evidence |
| --- | --- | --- | --- |
| `CRITICAL-1` | `verify_body.omg` x64 / ARM64 correspondence & frame checks | **PARTIALLY FIXED / STILL BYPASSABLE** | Passes equal-cost `42` vs `43` (`a4_equal_cost_literal_swap`), but bypassed by `blk_compacted` on ARM64 and 6 new x64/multi-body blind spots (`A4-W4-1..6`). |
| `CRITICAL-2` | `aegraph_dp` / `range_ext_elision` / `scoped_ranges` `--no-opt` | **FIXED IN `emit_body_pipeline_opt`; RESIDUAL LEGACY GAPS** | `a4_no_opt_binary_diff_check` passed on Psi + native (`st_unopt.aegraph_rewrites == 0` vs `st_opt >= 1`, distinct machine bytes). Residual: `emit_body_with_plan`, `emit_body_with_ready_plan`, `emit_body_with_ready_plan_stats` in `driver.omg:62-71, 108-117, 139-149` still hardcode `disable_opt = false` and skip per-body correspondence calls. |
| `CRITICAL-3` | CLI `--trusted-artifact`, `psi inspect`, `packages audit` | **PARTIAL (RUST FIXED / STAGE-1 UNBUILT & GAPPED)** | Rust CLI (`worker-82`) rejects `cli_05` (`EXIT=1`), corrupted `.psi` (`EXIT=1`/`200`), and mismatched `--trusted-artifact` (`EXIT=200`). Omega Stage-1 CLI (`source/application/cli/`) is unbuilt in `worker-92` and still fails static audit (`A5-W4-1..6`). |
| `CRITICAL-4` | `--compare-tests` / `--tests` 0-test false success | **PARTIAL / BROKEN** | Stage-1 `--compare-tests` now unconditionally fails closed with `2` (`live_registered_tests.omg:1215`), breaking valid comparison too, while `--tests` on `0` groups/matches still exits `0`. **Rust CLI (`worker-82`) exits `0` for BOTH `--tests` and `--compare-tests` when 0 tests are registered.** |
| `HIGH-1` | `VAL_ALL_BACKEND` / `--every-validator` fail-open | **OPEN (`obj_verify.omg`) & STREAMING BLOCKED** | `obj_verify.omg:1768-1790` still moves unprovided bits `1..=3` to `inapplicable_mask` for `VAL_ALL_BACKEND` and returns `ok: true`; `live_runner_stream.omg:970` rejects correspondence validators (`bad_stream_validator`). |
| `HIGH-2` | `packages audit` nested-block / `Unsafe` / syntax evasion | **RUST FIXED / STAGE-1 OPEN** | `worker-82` (`cli_05`) rejects via checked compilation (`EXIT=1`). Stage-1 `live_runner_helpers.omg:3256-3716` still uses token heuristics, skips `asm {}`, truncates at `4096` tokens, ignores `RawMemory*`/`BorrowMutabilityUpgrade`/`NativeLibraryLoad`, and exits `0` without `omega.lock`. |
| `HIGH-3` | `program.omg` `StreamDeclIndex` overflow / `DECL_DATA` generics | **OVERFLOW ROLLBACK FIXED / `gparam_count = 3` STRIP OPEN** | `program.omg:3790-3805` rolls back sub-table counters on overflow (`a5_stream_decl_bounds` passed). Residual: `program.omg:3712` silently caps `d_gpc` at `<= 2` (`ret_valid = 0` while `gparam_count = 3`). |
| `MEDIUM-1` | `capability_conservation_matrix.md` & Wave 4 sync | **STALE AGAINST WAVE 4** | Wave 3 docs (`cfa113d07ad`) do not reflect Wave 4 retirements (`opt_pass_simd_fusion`, `opt_pass_inline_leaf_call` in `psi_opt.omg`) or Wave 4 CLI edits. |
| `MEDIUM-2` | `saved_psi_run.omg` / case-insensitive `.psi` / `1024` limit | **PARTIALLY OPEN** | `live_runner_policy.omg:2099-2106` `.psi` check is case-sensitive whereas `command_spec.omg:477-481` is case-insensitive; `saved_psi_run.omg:662-668` ignores `op.result.id >= 1024u64` instead of failing closed. |

---

## Area 4 — Native Execution, Target Optimization & Validator Integrity

### Baseline Execution (`task-148`, `worker-82\target\release\omega.exe`)
Command:
```powershell
$env:OMEGA_LIBRARY_ROOT = 'C:\Development\Omega\.agents\worktree\worker-92\source\library'
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --tests --group Area4NativeValidatorTests::run --group Area5MemoryLifetimeTests::run C:\Development\Omega\.agents\worktree\worker-92\source\subsystems\compiler\mark4_adversarial_tests\build.omg
```
Observed result (`task-148`, exit `0`):
- `a4_equal_cost_literal_swap`: passed on Psi interpreter, native (`windows_x86_64`)
- `a4_val_fail_closed_negative_bytes`: passed on Psi interpreter, native (`windows_x86_64`)
- `a4_no_opt_binary_diff_check`: passed on Psi interpreter, native (`windows_x86_64`)
- `a4_saved_psi_corrupt_and_custody`: passed on Psi interpreter, native (`windows_x86_64`)

### Previously Unseen Post-Wave-4 Counterexamples (Area 4)

#### `A4-W4-1` — Unconditional ARM64 `blk_compacted` bypasses correspondence register & span checks (`(b)` Incomplete stage contract + `(a)` Localized defect)
- **Code Locations:** `emit_arm64.omg:5654-5665`; `verify_body.omg:719-720, 728-757, 830`.
- **Mechanism:** Under default optimization (`!disable_opt`), `emit_arm64.omg:5656-5661` runs `optimize_a64_block_in_buffer` and sets `out.corresp_block_compacted[bi] = 1u8` for every block `bi < 512`. `verify_body.omg:719-720` computes `blk_compacted = hdr.arch == ARCH_AARCH64 && blk_id < 512 && out.corresp_block_compacted[blk_id] != 0u8`, which forces `use_inst_span = false` (widening the scan window from `[rec_start..rec_end]` to `[body_start..body_end]`) AND forces `need_reg_check = false` (`verify_body.omg:830`). Inside `[body_start..body_end]`, any prior ALU instruction or framed prologue `mov x29, sp` (`0x910003FD`, decoded group `17`) satisfies `a64_span_has_alu`.
- **Why Wave 1 missed it:** `wave1_honesty_corresp_test.omg:279-304` (`w1_corresp_arm64_positive_and_swap`) tested only `OP_CONST_INT` (handled via `check_const_corresp`, not `verify_inst_in_span`).
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_arm64_compacted_bypass` (replaces the second `OP_ADD_TRAP` on ARM64 with `NOP` `0xD503201F`, asserting `!verify_target_op_correspondence(...).ok`).

#### `A4-W4-2` — `x64_span_has_alu` accepts `MOV` (`0x89`/`0x8B`/`0xB8`) (`(a)` Localized implementation defect)
- **Code Location:** `verify_body.omg:866-868`.
- **Mechanism:** `x64_span_has_alu` treats `opcode == 137u8` (`MOV r/m64, r64`), `139u8` (`MOV r64, r/m64`), `15u8` (`0x0F` prefix), and `184u8` (`MOV r64, imm64`) as valid ALU opcodes. Replacing `OP_ADD_TRAP` with `48 89 C0` (`mov rax, rax`) satisfies both `x64_span_has_alu` and `x64_span_encodes_gpr`.
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_x64_mov_impersonates_alu`.

#### `A4-W4-3` — `mov32_match` ignores preceding REX prefix (`(a)` Localized implementation defect)
- **Code Location:** `verify_body.omg:990-996`.
- **Mechanism:** `scan_gpr` checks `mov32_match` (`reg_hi == 0u8 && (b0 == 137u8 || b0 == 139u8)`) at every byte position without checking whether `bytes[position - 1]` is a REX byte (`0x40..0x4F`). On `4D 89 C0` (`mov r8, r8`), `position + 1` reads `b0 = 0x89`, `modrm = 0xC0`, matching `reg_lo = 0` (`RAX`) even though the instruction writes `R8`.

#### `A4-W4-4` — `verify_inst_in_span` skips opcode and register verification for `MUL`/`DIV`/`SHL`/`CMP`/`CALL`/`LOAD`/`STORE` (`(c)` Representation deficiency + `(b)` Incomplete stage contract)
- **Code Locations:** `verify_body.omg:804-835`; `output_buffer.omg:68-77`.
- **Mechanism:** `NativeCorrespRecord` records only `inst_idx`, `op`, `dst_phys_reg`, `flags`, `blk_id`, `code_start`, `code_len` (no instruction class/operand witness), and `verify_inst_in_span` sets `op_ok = true` and `need_reg_check = false` for every instruction outside `{OP_ADD_TRAP, OP_SUB_TRAP, OP_ADD_WRAP, OP_SUB_WRAP, OP_BIT_AND, OP_BIT_OR, OP_BIT_XOR, OP_SELECT, OP_BRANCH}` and `OP_CONST_INT` (when `has_active_records == false`). Overwriting `OP_MUL_TRAP` bytes with `0x90` (`NOP`) passes `verify_target_op_correspondence`.
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_x64_mul_replaced_by_nop`.

#### `A4-W4-5` — `x64_const_encoded_in_span` accepts sign-extending 32-bit `mov` for `+2147483648` (`(a)` Localized implementation defect)
- **Code Locations:** `verify_body.omg:282-285, 1155-1162`.
- **Mechanism:** For `bits = 2147483648u64` (`0x00000000_80000000`), `bits <= 4294967295u64` is `true`, so `x64_const_encoded_in_span` searches only for the 32-bit LE word `00 00 00 80`. Replacing `movabs rax, 0x0000000080000000` (`48 B8 ...`) with `48 C7 C0 00 00 00 80` (`mov rax, -2147483648` = `0xFFFFFFFF_80000000`) passes `check_const_corresp`. (In addition, line `1157` still skips `bits == 0u64` and `is_folded_all`).
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_x64_const_u32_signext_evasion`.

#### `A4-W4-6` — Frame correspondence holes on x86-64 and ARM64 (`(a)` Localized defect + `(b)` Incomplete stage contract)
- **Code Locations:** `verify_body.omg:1275-1320` (x64), `1337-1438` (ARM64).
- **Mechanisms:**
  1. x64 frameless leaf (`1276-1284`): rejects only `55 48 89 E5` (`push rbp; mov rbp, rsp`), allowing `48 83 EC 28 ... C3` (`sub rsp, 40; ret`) to pass (`a4_w4_x64_frameless_sub_rsp`).
  2. x64 framed (`1297-1316`): `find_bytes5_in_span(..., 72, 137, 236, 93, 195)` matches `48 89 EC 5D C3` if those 5 bytes appear *once* anywhere inside `[body_start..body_end]` (even inside a 64-bit constant or single return block while another return block lacks epilogue), checks only `decoded_frame >= min_aligned` rather than exact frame bytes, and never verifies callee-saved register spills/restores.
  3. ARM64 framed (`1337-1438`): `epilogue_ok` checks `0x910003BF`, `0xA8C17BFD`, `0xD65F03C0` independently in any order anywhere in `[body_start..body_end]`; `expected_frame > 16777215` (`1420`) omits checking `Rd == X16`; `ir.frame_bytes > 24560` (`1338-1340`) silently sets `places_bytes = 0`.
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_x64_frameless_sub_rsp`.

#### `A4-W4-7` — Multi-body `OutputBuffer` overwrites `corresp_active_decl` (`(c)` Representation deficiency + `(d)` Missing architectural invariant)
- **Code Locations:** `output_buffer.omg:99-103`; `verify_body.omg:667-686`.
- **Mechanism:** `OutputBuffer` holds correspondence records for only one declaration (`corresp_active_decl`). Emitting declaration `2` overwrites `corresp_active_decl = 2`; calling `verify_target_op_correspondence` on declaration `1` evaluates `has_active_records = false`, falling back to `OP_CONST_INT`-only checks and returning `ok: true` even when declaration `1`'s machine code is overwritten with `NOP; RET`.
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_multi_body_stale_corresp_bypass`.

#### `A4-W4-8` — `VAL_ALL_BACKEND` fails open when bits `1..=3` tables are unprovided (`(a)` Localized implementation defect + `(b)` Incomplete stage contract)
- **Code Locations:** `obj_verify.omg:1768-1790`; `command_spec.omg:638`; `live_runner_stream.omg:970`.
- **Mechanism:** In `run_backend_validators_with_accumulated_bodies`, `every_mode = (mask == VAL_ALL_BACKEND)` clears `VAL_INSTALLATION_ADMISSION | VAL_PROVIDER_ADMISSION | VAL_PROVIDER_CORRESPONDENCE` into `inapplicable_mask` and returns `ok: true` even when `has_install == false`, `has_provider == false`, and `has_corresp == false`. Meanwhile, `live_runner_stream.omg:970` still rejects correspondence validators in streaming builds (`bad_stream_validator`) even though `stream_project.omg:412` routes through `emit_body_pipeline_opt`. Additionally, `driver.omg:62-71, 108-117, 139-149, 177-193` retain legacy entrypoints hardcoding `disable_opt = false` and skipping per-body correspondence validation.
- **Adversarial Test (`area4_native_validator_test.omg`):** `a4_w4_val_all_backend_fail_closed`.

### Post-Wave-4 Adversarial Suite Execution (`task-285`, `worker-82\target\release\omega.exe`)
Command:
```powershell
$env:OMEGA_LIBRARY_ROOT = 'C:\Development\Omega\.agents\worktree\worker-92\source\library'
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --tests --group Area4NativeValidatorTests::run --group Area5MemoryLifetimeTests::run C:\Development\Omega\.agents\worktree\worker-92\source\subsystems\compiler\mark4_adversarial_tests\build.omg
```
Observed result (`task-285`, Duration `1m17s`, Command exited with code `1` — all 15 tests compiled and executed on both Psi interpreter and native `windows_x86_64`):
- **Area 4 (`Area4NativeValidatorTests::run`, 4 passed / 7 failed):**
  - `a4_equal_cost_literal_swap`: **passed** on Psi interpreter, native
  - `a4_no_opt_binary_diff_check`: **passed** on Psi interpreter, native
  - `a4_saved_psi_corrupt_and_custody`: **passed** on Psi interpreter, native
  - `a4_val_fail_closed_negative_bytes`: **passed** on Psi interpreter, native
  - `a4_w4_arm64_compacted_bypass`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms ARM64 `!disable_opt` `blk_compacted` allows `NOP` (`0xD503201F`) to replace `OP_ADD_TRAP` undetected.
  - `a4_w4_x64_mov_impersonates_alu`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms `mov <reg>, <reg>` (`0x48/0x4D 0x89 ...`) passes `verify_target_op_correspondence` for `OP_ADD_TRAP`.
  - `a4_w4_x64_mul_replaced_by_nop`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms `OP_MUL_TRAP` overwritten with `0x90` (`NOP`) passes `verify_target_op_correspondence`.
  - `a4_w4_x64_const_u32_signext_evasion`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms sign-extending `48 C7 C0 00 00 00 80` (`-2147483648`) passes for `OP_CONST_INT(+2147483648)`.
  - `a4_w4_x64_frameless_sub_rsp`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms `sub rsp, 40; ret` passes `verify_fixed_frame_correspondence` on a frameless leaf.
  - `a4_w4_multi_body_stale_corresp_bypass`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms emitting decl 2 overwrites `corresp_active_decl`, letting decl 1 (`NOP; RET`) pass `verify_target_op_correspondence`.
  - `a4_w4_val_all_backend_fail_closed`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms `VAL_ALL_BACKEND` returns `ok: true` when `base_rep` passes and bits `1..=3` tables are absent (`has_* = false`).
- **Area 5 (`Area5MemoryLifetimeTests::run`, 3 passed / 1 failed):**
  - `a5_double_eviction_slot_reuse_stale_lookup`: **passed** on Psi interpreter, native
  - `a5_stream_decl_bounds`: **passed** on Psi interpreter, native
  - `a5_w4_overflow_rollback`: **passed** on Psi interpreter, native (confirms Wave 4 sub-table counter rollback in `program.omg:3790-3805` holds)
  - `a5_w4_data_gparam3_inconsistency`: **FAILED** (`Trap` on Psi interpreter, `-1073741795` on native) — confirms `DECL_DATA` with `gparam_count = 3` silently records `ret_valid = 0` instead of `3`.

---

## Area 5 — CLI Trust, Containment, Diagnostics & Audit

### Live Empirical Probes (`worker-82\target\release\omega.exe`, Rust Reference CLI)
1. **`cli_05_packages_audit_corrupt` (`omega.exe packages audit --project ...`):**
   - Observed: **`AUDIT_EXIT=1`**, outputting `fresh-analysis unavailable: "checked compilation failed for package cli_05_packages_audit_corrupt with 1 diagnostic(s) ... corrupt_extra.omg:7:9"`.
   - Conclusion: Rust CLI enforces full checked compilation during `packages audit`.
2. **`cli_08_saved_psi_corrupt` (`--emit-psi`, `psi inspect --artifact`, `run`):**
   - Observed: `--emit-psi` emitted `1981` bytes (`MAGIC=PSIART  `, manifest `70fde8c05dc3d3c4d19990313c15f83d46e024d95a39c2ef6be0a3b0670da1d3`).
   - `psi inspect --artifact valid.psi` -> `EXIT=0`; `psi inspect --artifact corrupt.psi` (flipped magic byte) -> `EXIT=1` (`cannot inspect Psi artifact: Envelope(InvalidMagic)`).
   - `run --trusted-artifact 0000... valid.psi` -> `EXIT=200` (`saved Psi manifest differs from the artifact authorized by this host`); `run corrupt.psi` -> `EXIT=200`.
3. **Zero-test false success (`--tests` and `--compare-tests` on a 0-group `build.omg` in scratch):**
   - Observed: `omega.exe build --tests zero_test_probe\build.omg` -> **`ZERO_BUILD_TESTS_EXIT=0`** (`compiled 31 source file(s)`).
   - Observed: `omega.exe build --compare-tests zero_test_probe\build.omg` -> **`test plan: 0 registered test comparisons (target windows_x86_64)` / `ZERO_COMPARE_TESTS_EXIT=0`**.
   - **Finding (`A5-W4-0`, `(d)` Missing architectural invariant):** Even the Rust control CLI exits `0` when zero test groups/comparisons are discovered under `--tests` or `--compare-tests`.

### Stage-1 Omega CLI Audit (`source/application/cli/`, Static — Unbuilt Binary on `worker-92`)
Inspection of `C:\Development\Omega\.agents\worktree\worker-92\source\application\build\` shows only `package-manager/` and `.omega-owner`: **no compiled Stage-1 `omega.exe` exists in `worker-92`**, confirming Wave 4's CLI changes in `source/application/cli/` have not been built or tested live. Static inspection identifies six unresolved Stage-1 defects:

1. **`A5-W4-1` — `packages audit` syntactic evasion & cap truncation (`(c)` Representation deficiency + `(a)` Localized defect):**
   - `live_runner_helpers.omg:3256-3412` (`check_omg_source` / `validate_body_tokens`) is not a parser: it skips `asm { ... }` bodies (`3374-3386`), omits `+`, `-`, `*`, `<`, `>`, `&`, `|` from `is_strict_binary_op` (`3324-3332`), and accepts malformed token sequences (`+ + + ;`, `let ;`, `1 + * 2;`, `-> ->`).
   - `check_delims_and_audit_tokens` (`3427`) stops scanning at `tok_idx < 4096`.
   - `record_audit_ident` (`3507`) ignores `RawMemoryRead`, `RawMemoryWrite`, `BorrowMutabilityUpgrade`, and `NativeLibraryLoad`.
   - `print_audit` (`3716`) prints `"security: ok"` and exits `0` when `omega.lock` is missing or `--dangerously-accept-all` suppresses `Unsafe`.
2. **`A5-W4-2` — `psi inspect --artifact` bypasses custody & accepts raw `PSITERM\0` (`(b)` Incomplete stage contract):**
   - `live_runner_policy.omg:3493-3509` (`os_handle_psi_inspect_artifact`) calls `read_with_arguments` rather than `read_with_custody` (ignoring `--trusted-artifact`) and still accepts `SavedInput::InterpreterModule` (`PSITERM\0`) at `:3503`, inconsistent with `saved_psi_run.omg:197`.
3. **`A5-W4-3` — `saved_psi_run.omg` silently drops out-of-range result value IDs (`(a)` Localized defect):**
   - `saved_psi_run.omg:662-668` (`emit_one_scalar_op`) skips updating `map.value_types[dst]` when `op.result.id >= 1024u64` yet still emits the instruction into `PsiModule` instead of failing closed.
4. **`A5-W4-4` — Case-sensitivity mismatch on `.psi` paths (`(a)` Localized defect):**
   - `live_runner_policy.omg:2099-2106` (`path_is_saved_psi`) requires lowercase `".psi"` whereas `command_spec.omg:477-481` (`arg_span_is_psi`) matches ASCII case-insensitively (`| 32`).
5. **`A5-W4-5` — Stage-1 `--compare-tests` breaks valid runs while `--tests` keeps 0-test exit `0` (`(a)` Localized defect + `(d)` Missing invariant):**
   - `live_registered_tests.omg:1215-1308`: `--compare-tests` now unconditionally fails closed with exit `2` (`:1215`), whereas `--tests` still exits `0` when `pool.test_group_count == 0`, groups are disabled (`:1271`), or `0` candidates match (`:1300`).
6. **`A5-W4-6` — `StreamDeclIndex` `DECL_DATA` generic arity truncation (`(a)` Localized defect + `(b)` Incomplete stage contract):**
   - While `program.omg:3790-3805` rolls back sub-table counters (`name_bytes_len`, `field_count`, `param_ty_count`, `contract_count`, `req_count`, `trait_sig_len`, `gparam_count`) on overflow (leaving `entries[slot]` dirty above `count` and making subsequent calls sticky when `overflow_count > 0`), `program.omg:3712` silently caps `d_gpc` (`ret_valid`) at `d.gparam_count <= 2` while recording `gparam_count = 3` (`3679`). Tested in `area5_memory_lifetime_test.omg` (`a5_w4_overflow_rollback` and `a5_w4_data_gparam3_inconsistency`).

---

## Area 6 — Methodology, Capability Conservation & 3-Way Proof Guarantees

### 1. Audit of `capability_conservation_matrix.md` and Companion Wave 3 Reports
- **Stale Wave Baseline (`(d)` Missing verification discipline):** `capability_conservation_matrix.md`, `performance_benchmarks.md`, `differential_coverage.md`, `self_hosting_qualification.md`, and `reachability_matrix_before_after.md` all cite commit `cfa113d07ad` (Wave 3) and were never re-synchronized against `bcfceb5084708538715ddde5db3b03934047e423` (Wave 4). For example, Wave 4 retired `opt_pass_simd_fusion` and `opt_pass_inline_leaf_call` in `psi_opt.omg`, which is not reflected in the Wave 3 matrices.
- **Unexecuted Stage-1 Verification (`stub_and_false_success_inventory.md`):** Wave 4 CLI edits are explicitly marked `"Static Inspection (Pending Wave 5 Live Probes)"`, matching our disk observation that `source/application/build\` has no compiled Stage-1 `omega.exe`. Claiming CLI capability parity between the 1,026 retired packages and Stage-1 without compiling/running Stage-1 is unsubstantiated.
- **Overclaimed Validator & `--compare-tests` Conservation:** As shown in `A4-W4-1..8` and `A5-W4-5`, backend `VAL_ALL_BACKEND`, ARM64 block-compacted correspondence, and Stage-1 `--compare-tests` remain broken/partial rather than conserved.

### 2. Audit of `evidence_preservation_and_proof_census.md` (3-Way Distinction)
- **Empirical Verification of Census Numbers:** Cross-checking `evidence_preservation_and_proof_census.md` against the on-disk external artifacts (`exact-roles/*.csv`, `exact-roles/region-checks.json`, `exact-roles/README.md`, and `mark_iv_corpus/`) confirms accurate arithmetic:
  - `mark_iv_corpus/`: `91` captures in `combined/`, `25` mutation logs in `mutations/`, `118` keys in `event-keys.txt`, `119` lines in `links.tsv`.
  - `exact-roles/`: `21,980` missing exact-role operations across `81` unreachable functions and `16,683` dead + `2,069` constant-folded + `2,248` identity-elided + `12` zero-elided + `968` other live rewrites; `433` output shapes (`output-shapes.csv`), `44` same-computation rows (`same-computation.csv`), `12` ambiguous rows (`ambiguous.csv`), `69` negative-difference rows (`negative-differences.csv`).
- **Critical 3-Way Proof Guarantee Conflations (`(c)` Representation deficiency + `(d)` Missing architectural invariant):**
  1. **Zero Proof-Seal Emission in `worker-92`:** `canonical_publish.omg:1655-1685` still emits `0` proof seals in `PSIOEVD\0` (`seal_count = 0`). Thus **Guarantee 3 (Original Proof Preservation)** is `0%` realized in live artifacts emitted by `worker-92`, regardless of Wave 4 claims elsewhere.
  2. **Post-Lowering Correspondence != Proof Preservation:** `NativeCorrespRecord` (`verify_body.omg`) operates on post-`aegraph_dp` target operations (attempting **Guarantee 2: Reconstructed Provenance** from Terminal Psi to machine bytes — and bypassed on ARM64 by `blk_compacted`). It does NOT track Stage-06 `ProofId`s or prove **Guarantee 3**.
  3. **Conflation in Proposed `PROOF_DISP_REWRITTEN_EQUIV` (§4.2):** `exact-roles/README.md:16, 40` explicitly flags live rewrites such as `ExactAdd -> WrappingAddI64Immediate` (`968` rows) whose semantic preservation depends on non-overflow/non-trap side conditions established at Stage-06. Recording a `rewrite_rule` tag (`PROOF_DISP_REWRITTEN_EQUIV`) establishes **Guarantee 2 (Reconstructed Provenance)**, *not* **Guarantee 1 (Behavioral Equivalence)** or **Guarantee 3 (Original Proof Preservation)**, unless the lowered verifier discharges the original trap/overflow obligation on the rewritten form. Treating provenance tags as behavioral-equivalence proofs is a category error.

---

## Inventory of Touched Test Files
- `C:\Development\Omega\.agents\worktree\worker-92\source\subsystems\compiler\mark4_adversarial_tests\area4_native_validator_test.omg` (added `a4_w4_arm64_compacted_bypass`, `a4_w4_x64_mov_impersonates_alu`, `a4_w4_x64_mul_replaced_by_nop`, `a4_w4_x64_const_u32_signext_evasion`, `a4_w4_x64_frameless_sub_rsp`, `a4_w4_multi_body_stale_corresp_bypass`, `a4_w4_val_all_backend_fail_closed`; formatted with `omega.exe source format`).
- `C:\Development\Omega\.agents\worktree\worker-92\source\subsystems\compiler\mark4_adversarial_tests\area5_memory_lifetime_test.omg` (added `a5_w4_overflow_rollback`, `a5_w4_data_gparam3_inconsistency`; formatted with `omega.exe source format`).
- `C:\Development\Omega\.agents\worktree\worker-92\wiki\drafts\designs\mark4\final\review_6b_post_remediation.md` (this report).
