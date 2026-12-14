# Mark IV Independent Adversarial Audit — Challenger 6A (Areas 1–3, Post-Wave-4 Remediation)

- **Reviewer:** Fresh Independent Adversarial Challenger 6A (Areas 1–3)
- **Target Checkout:** `C:\Development\Omega\.agents\worktree\worker-92` at commit `bcfceb5084708538715ddde5db3b03934047e423`
- **Pinned Compiler Binary:** `C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe` (`OMEGA_LIBRARY_ROOT=C:\Development\Omega\.agents\worktree\worker-92\source\library`)
- **Primary Verdict:** **FAIL (Areas 2 and 3 still exhibit reproducible soundness, contract, and representation/parity counterexamples; Area 1 remediation largely holds in `StreamDeclIndex`, with residual streaming-window & hash-only gaps in `project_loader*.omg`).**

---

## 1. Reproduction Command & Final Test Ledger

Batched command executed on `windows_x86_64` (duration `42s`, exit code `1`):

```powershell
$env:OMEGA_LIBRARY_ROOT = 'C:\Development\Omega\.agents\worktree\worker-92\source\library'
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --tests `
  --group Area1IdentityContractTests::run `
  --group Area2CheckerSoundnessTests::run `
  --group Area3TransformationLegalityTests::run `
  C:\Development\Omega\.agents\worktree\worker-92\source\subsystems\compiler\mark4_adversarial_tests\build.omg
```

| Group | Test Machine | Engine Result (Psi Interpreter & Native `windows_x86_64`) | Role |
| --- | --- | --- | --- |
| `Area1IdentityContractTests::run` | `a1_capacity_overflow_fail_closed` | **PASS** | Baseline Wave 3 (`F-05`/`F-06`) |
| `Area1IdentityContractTests::run` | `a1_gparam_eviction_and_child_machine_retention` | **PASS** | Wave 4 Strategy C1 (`F-05`) |
| `Area1IdentityContractTests::run` | `a1_resident_vs_evicted_contracts` | **PASS** | Baseline Wave 3 (`F-05`) |
| `Area1IdentityContractTests::run` | `a1_same_name_cross_package_isolation` | **PASS** | Baseline Wave 3 (`F-07`) |
| `Area1IdentityContractTests::run` | `a1_stream_lex_partial_window_and_named_lookup_controls` | **PASS** | Wave 4 `F-07` + `F-21` lex precondition |
| `Area2CheckerSoundnessTests::run` | `a2_admit_domain_tautology_bypass` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-16`** |
| `Area2CheckerSoundnessTests::run` | `a2_branch_join_partial_field_write_and_alias` | **PASS** | Baseline Wave 3 (`F-04`) |
| `Area2CheckerSoundnessTests::run` | `a2_compound_domain_assume_smuggling` | **PASS** | Boundary probe (`F-15`) |
| `Area2CheckerSoundnessTests::run` | `a2_domain_proof_assert_assume_bypass` | **PASS** | Baseline Wave 3 (`F-01`) |
| `Area2CheckerSoundnessTests::run` | `a2_floor_only_multi_term_control` | **PASS** | Wave 4 `--floor-only` (`F-11`) |
| `Area2CheckerSoundnessTests::run` | `a2_forged_assume_rejected` | **PASS** | Baseline Wave 3 (`F-01`) |
| `Area2CheckerSoundnessTests::run` | `a2_indirect_call_omitted_requires_bypass` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-18`** |
| `Area2CheckerSoundnessTests::run` | `a2_nested_deref_field_read_wrong_slot_bounds` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-20`** |
| `Area2CheckerSoundnessTests::run` | `a2_omitted_assert_req_ens_rejected` | **PASS** | Baseline Wave 3 (`F-02`) |
| `Area2CheckerSoundnessTests::run` | `a2_proof_step_budget_exhaustion` | **PASS** | Baseline Wave 3 (`F-11`) |
| `Area2CheckerSoundnessTests::run` | `a2_uncalled_generic_false_clause` | **PASS** | Baseline Wave 3 (`F-02`) |
| `Area2CheckerSoundnessTests::run` | `a2_uncontracted_alias_machine_assume_bypass` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-14`** |
| `Area2CheckerSoundnessTests::run` | `a2_untagged_tautology_and_indirect_call_contract_bypasses` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-17`** |
| `Area3TransformationLegalityTests::run` | `a3_gvn_dce_ffma_select_cast` | **PASS** | Baseline Wave 3 (`F-03`/`F-09`) |
| `Area3TransformationLegalityTests::run` | `a3_licm_field_borrows_and_guard` | **PASS** | Baseline Wave 3 (`F-10`) |
| `Area3TransformationLegalityTests::run` | `a3_loop_edge_progress_invalidation` | **PASS** | Baseline Wave 3 (`F-13`) |
| `Area3TransformationLegalityTests::run` | `a3_mid_edit_capacity_rollback` | **PASS** | Baseline Wave 3 (`F-13`) |
| `Area3TransformationLegalityTests::run` | `a3_proof_elision_and_sccp_overflow_controls` | **PASS** | Wave 4 `F-08`/`F-03` |
| `Area3TransformationLegalityTests::run` | `a3_recast_place_val_collision` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-24`** |
| `Area3TransformationLegalityTests::run` | `a3_simd_packed_pure_vs_exec_parity` | **FAIL** (`Trap` / `-1073741795`) | **New Counterexample `F-25`** |
| `Area3TransformationLegalityTests::run` | `a3_value_corrupting_rewrite_detection` | **PASS** | Baseline Wave 3 (`F-03`/`F-13`) |

Summary across the 26 tests executed: **19 passed**, **7 failed with runtime `Trap`** (each failure corresponds to a newly constructed, live counterexample in Areas 2 and 3).

---

## 2. Verification Status of Wave 3 Baseline Findings (`F-01..F-13`)

| ID | Wave 3 Summary | Post-Wave-4 Status | Verification Evidence |
| --- | --- | --- | --- |
| `F-01` | Unauthenticated `OP_ASSUME` / `OP_PROOF_ASSUME` provenance bypasses (`nearby_domain`, `thm_entry`, `preceded_by_lemma_call`) | **PARTIAL (Still Exploitable)** | `a2_forged_assume_rejected` and `a2_domain_proof_assert_assume_bypass` now **PASS**, but new provenance bypasses `F-14` (`inh_sig`), `F-16` (`counted_transfer_obligation`), and residual `val_tree_carries_domain` `OP_LOG_AND`/`OP_STRIP_DOMAIN` exposure remain. |
| `F-02` | Contract verification bypasses (`contract_count > 32`, `OP_PROOF_ASSERT` polluting `ens_slots`, missing `CfgStates` restore) | **PARTIAL (Still Exploitable)** | `a2_omitted_assert_req_ens_rejected` and `a2_uncalled_generic_false_clause` now **PASS**, and `CfgStates` saves/restores `req_*`/`ens_*` (`check.omg`), but untagged tautology fallback (`F-17`) and omitted indirect-call precondition check (`F-18`) remain live bypasses. |
| `F-03` | `psi_opt` copy-prop/GVN clobber & `OP_MUL_TRAP -> OP_SHL` unsafety | **FIXED (for tested patterns; note `OP_INDEX_WRITE` gap)** | `a3_gvn_dce_ffma_select_cast`, `a3_value_corrupting_rewrite_detection`, and `a3_proof_elision_and_sccp_overflow_controls` **PASS**. Code inspection also notes `psi_opt.omg:1906-1922` `is_local_agg_wr` only clears `pv[ins.dst]` for `OP_INDEX_WRITE`, though scalar `OP_READ` forwarding is gated by `!is_agg_store`. |
| `F-04` | `OP_DEREF_FIELD_WRITE` / `OP_INDEX_WRITE` loan-root leaf offset & alias invalidation | **PARTIAL (Regression in Read Path `F-20`)** | `a2_branch_join_partial_field_write_and_alias` **PASSES** and `check_deref_field_write_inst` uses `resolve_loan_root_leaf_base`, **but** `check_deref_field_read_inst -> read_dfr_bounds` (`check_domains_proofs.omg:430-432`) and `restoration_root_mask` (`check_domains_proofs.omg:1934`) still use raw `eff_rf + f_idx` (`F-20`). |
| `F-05` | `DECL_DATA` >2 generic params & `gp.kind` lost on `ProgramArena` eviction | **FIXED** | Strategy C1 `StreamGenericParam` (`program_tables.omg:2290-2301`), `did_to_slot` child machine recording (`program.omg:1981-2000`), and overflow guards verified by `a1_resident_vs_evicted_contracts` and `a1_gparam_eviction_and_child_machine_retention` (**PASS**). |
| `F-06` | `discover_uses` silent 64 KiB truncation & `ParsedUseList` cap | **PARTIAL (`F-21`)** | `stream_all_uses` added 128 KiB sliding-window scanning (`project_loader.omg:770-1009`) and `ParsedUseList.overflowed` (`project_loader_pool.omg`), **but** `scan_win` breaks when a block comment or string spans the 131,072-byte cut (`F-21`). |
| `F-07` | Hash-only `StreamDeclIndex` / `ProgramArena` lookups & cross-package leak | **PARTIAL (`F-22`)** | `stream_decl_lookup_named` / `stream_decl_lookup_exact` (`program_ops.omg:4331, 4395`), `sum_has_member`, and `TYK_QUAL` unwrapping fixed core paths (`a1_same_name_cross_package_isolation`, `a1_stream_lex_partial_window_and_named_lookup_controls` **PASS**), **but** `lookup_in_file` (`project_loader_deps.omg:2561`), `find_decl_by_hash_in_file` (`2249`), and `ensure_qual_bnd_op_stub` (`4272`) still use hash-only / unscoped lookup (`F-22`). |
| `F-08` | `opt_pass_proof_elision` causing `CHK_OPT_DEFECT` on contracted `OP_ASSERT_REQ` / `OP_ASSERT_ENS` | **FIXED** | Narrowed to uncontracted `OP_ASSERT_REQ` (`ir.decl_id == 0 && !has_call`); verified by `a3_proof_elision_and_sccp_overflow_controls` (**PASS**). |
| `F-09` | `OP_RECAST` / `OP_ATOMIC_*` / `OP_QUOTIENT_PROJECT` / `OP_SIMD_PACKED` metadata mismatches | **PARTIAL (`F-24`, `F-25`)** | Canonical `psi.omg` predicates fixed `OP_ATOMIC_*`, `OP_QUOTIENT_PROJECT`, and `inst_arg1_uses_val`, **but** `machine_inst_arg0_uses_val` on `OP_RECAST` still misfires on `PlaceId`/`ValId` index collisions (`F-24`), and `simd_packed_is_valid_pure` claims unimplemented kernels are non-trapping pure (`F-25`). |
| `F-10` | `opt_pass_licm_buf` exit blocks & `shift_mid_blocks` | **FIXED** | `compute_loop_body_mask` + bounded `shift_mid_blocks` verified by `a3_licm_field_borrows_and_guard` (**PASS**). |
| `F-11` | `--floor-only` mode missing enforcement on ops & multi-term identities | **PARTIAL (`F-23`)** | `check_add_inst`, `check_sub_inst`, and `check_floor_only_machine` (`is_multi_term_linear_identity`) enforce `--floor-only` (`a2_floor_only_multi_term_control` **PASS**), while `check_mul_inst` and `check_shift_inst` omit `floor_only_mode` gating (`F-23`). |
| `F-12` | Unsound `opt_pass_simd_fusion` & `opt_pass_inline_leaf_call` | **FIXED** | Retired from `psi_opt.omg`. |
| `F-13` | `find_slot_write`, `preopt_summary` on cap error, post-SCCP CFG cleanup | **FIXED** | Verified by `a3_mid_edit_capacity_rollback` and `a3_loop_edge_progress_invalidation` (**PASS**). |

---

## 3. Newly Constructed Post-Wave-4 Counterexamples (`F-14..F-25`)

Root-cause taxonomy used strictly below:
- **(a)** localized implementation defect
- **(b)** incomplete stage contract
- **(c)** representation deficiency
- **(d)** missing architectural invariant

### Area 1 Counterexamples (Code-Verified in `project_loader*.omg` + Lex Precondition Executed)

#### `F-21` — `stream_all_uses` (`scan_win`) fails valid >128 KiB files when a comment or string crosses the 131,072-byte boundary
- **Classification:** **(a) localized implementation defect** (paired with **(b) incomplete stage contract** on streaming lexer boundary)
- **Location:** `source/application/cli/project_loader.omg:770-836` (`scan_win`) and `962-1009` (`scan_use_chunks`); `source/subsystems/source/lexer.omg:1900-1909` (`lex_slice`)
- **Defect:** `stream_all_uses` slices raw 131,072-byte windows (`pool.buf[STREAM_BASE .. STREAM_BASE + 131072]`) and calls `|lex|::lex_slice`. If a multi-line comment `/* ... */` or string literal `"..."` starts before byte `131072` and closes after `131072`, `lex_slice` returns `ok = false` with `ts.count < TOK_LAST - 4`, so `hit_cap = false`, `toks_ok = false`, and `stream_win_loop` rejects a valid source file with `LOAD_ERR_POOL_CAP`. Additionally, `find_last_top_end` falling back to `lt.start` at `TOK_LAST - 4` without a preceding `;`/`}` can split multi-token `use` declarations across chunks.
- **Expected vs Observed:**
  - *Expected:* Streaming `use` discovery handles comments, strings, and token boundaries crossing the `131072`-byte window seamlessly.
  - *Observed (Executed Precondition):* `a1_stream_lex_partial_window_and_named_lookup_controls` (**PASS**) executes `|lex|::lex_slice` on a window slice ending mid-block-comment and confirms `!lex_ok && ts.count < |lex|::TOK_LAST - 4` (which triggers the `LOAD_ERR_POOL_CAP` exit in `scan_win`). *(Note: `project_loader.omg` itself lives in `application/cli`, outside `mark4_adversarial_tests/build.omg` dependencies, so the full `scan_win` driver path is code-verified rather than linked in `mark4_adversarial_tests`.)*

#### `F-22` — Residual hash-only and unscoped declaration lookups in `project_loader_deps.omg`
- **Classification:** **(b) incomplete stage contract**
- **Location:** `source/application/cli/project_loader_deps.omg:2241, 2249-2281, 2540, 2561, 4272`
- **Defect:** While `stream_decl_lookup_named` and `stream_decl_lookup_exact` now exist in `program_ops.omg`, callers in `project_loader_deps.omg` still bypass byte-exact/scoped contracts:
  - `lookup_in_file` (`2561`) still calls hash-only `stream_decl_lookup` (`program_ops.omg:4029`).
  - `find_decl_by_hash_in_file` (`2249-2281`) and `find_decl_by_hash` (`2241`, when `want_nl == 0` is passed from `try_mat_in_file` at `2540`) match solely on 64-bit FNV-1a hashes without verifying identifier bytes.
  - `ensure_qual_bnd_op_stub` (`4272`) calls `lookup_decl_scoped(..., 0, 0, DECL_BOUNDARY, false, ...)` (unscoped across packages/files).
- **Expected vs Observed:**
  - *Expected:* All cross-file and stub-materialization lookups pass exact `(pkg_id, file_hash, name_bytes, sig_hash)` identities (`stream_decl_lookup_named` / `_exact`).
  - *Observed (Code-Verified):* `program_ops.omg:4331` (`stream_decl_lookup_named`) rejects near-miss names in `a1_stream_lex_partial_window_and_named_lookup_controls` (**PASS**), whereas `project_loader_deps.omg:2561` still invokes hash-only `stream_decl_lookup`.

---

### Area 2 Counterexamples (All 5 Reproduced Live in `mark4_adversarial_tests`)

#### `F-14` — `inh_sig` authorizes forged `OP_ASSUME` on any uncontracted alias `DECL_MACHINE`
- **Classification:** **(b) incomplete stage contract**
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:3782-3785` (`slot_authorized_for_assume -> chk_slot`)
- **Defect:** `chk_slot` defines `inh_sig = own_machine && prog.decls[ir.decl_id].kind == DECL_MACHINE && prog.decls[ir.decl_id].contract_count == 0 && prog.decls[ir.decl_id].alias_type_len > 0` and treats `c.kind == CONTRACT_REQUIRES` as authorized whenever `inh_sig` is true — without verifying that `slot` belongs to the inherited callable alias's contract range! Any machine with `contract_count == 0 && alias_type_len > 0` can attach `ir.inst_contract[idx] = slot` to an arbitrary `OP_ASSUME` and hijack any `CONTRACT_REQUIRES` slot in `ProgramArena`. (Sibling `callee_uses_inh_sig` in `slot_in_preceding_call` has the analogous `CONTRACT_ENSURES` bypass.)
- **Reproducer:** `area2_checker_soundness_test.omg::a2_uncontracted_alias_machine_assume_bypass`
- **Expected vs Observed:**
  - *Expected:* `check_machine` MUST reject (`!check_machine(...)`), since the machine has no declared contract and `OP_ASSUME(0 < x)` has no legitimate provenance; `OP_DIV_TRAP(10, x)` divides by unconstrained `x: u64`.
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `check_machine` **ACCEPTED** the forged assumption and proved `OP_DIV_TRAP(10, x)` safe.

#### `F-15` (Code-Verified / Non-Reproducing Under Current `check_cmp_inst`) — `val_tree_carries_domain` propagates across `OP_LOG_AND` and `OP_STRIP_DOMAIN`
- **Classification:** **(d) missing architectural invariant**
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:3640-3695` (`val_tree_carries_domain`)
- **Observation:** `val_tree_carries_domain` returns `true` for `OP_STRIP_DOMAIN` (`3641`) and recurses across `OP_LOG_AND` (`3662-3685`) returning `true` if *any* leaf anywhere in the boolean AST carries domain bit `ins.imm`. However, `a2_compound_domain_assume_smuggling` **PASSED** (`check_machine` returned `false` on `OP_ASSUME((0 < OP_CAST(idx)) && (x == x))` followed by `OP_DIV_TRAP(10, idx_cast)`), because `narrow_comparison` / `check_cmp_inst` did not complete the `OP_DIV_TRAP` proof on `idx_cast` in that synthetic setup. Thus `F-15` is flagged as a code-verified design weakness rather than a runtime-reproduced failure.

#### `F-16` — `counted_transfer_obligation` accepts `0 == 0` (`OP_CMP_EQ`) as authorization for arbitrary `OP_ADMIT_DOMAIN`
- **Classification:** **(a) localized implementation defect**
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:144-156` (`counted_transfer_obligation`)
- **Defect:** `counted_transfer_obligation(ir, index, predicate)` checks only that `ir.block_count == 1`, `predicate` is defined after `index` by *any* `OP_CMP_EQ`, followed immediately by `OP_ASSERT_ENS(predicate)` and `OP_RETURN` at `ir.inst_count`. It never inspects the operands of `OP_CMP_EQ` or verifies domain-count/value conservation. Consequently, emitting `0 == 0` + `OP_ASSERT_ENS` authorizes admitting an arbitrary domain bit (`1 << 4`) onto an unconstrained parameter `u64` via `OP_ADMIT_DOMAIN`.
- **Reproducer:** `area2_checker_soundness_test.omg::a2_admit_domain_tautology_bypass`
- **Expected vs Observed:**
  - *Expected:* `check_machine` MUST reject unauthorized `OP_ADMIT_DOMAIN` with `CHK_ACCESS_POLICY_DENIED`.
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `check_machine` **ACCEPTED** `OP_ADMIT_DOMAIN` on unconstrained `raw_v: u64` backed solely by `OP_CMP_EQ(0, 0)`.

#### `F-17` — Untagged contract fallback accepts algebraic tautologies (`0 <= ret`) for any `ensures` / `requires` clause
- **Classification:** **(c) representation deficiency** (untagged assertions lack semantic correspondence to contract ASTs, enabling heuristic fallback bypasses)
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_arith.omg:2269-2276` (`check_ens_clauses_satisfied -> find_matching_untagged_ens`); sibling `check_calls.omg:2167-2440` (`check_req_clauses_satisfied`)
- **Defect:** When a `CONTRACT_ENSURES` (or `CONTRACT_REQUIRES`) slot has no matching tagged `OP_ASSERT_ENS` (`has_ens_slot == false`), `verify_clause` falls back to `find_matching_untagged_ens`. That fallback only filters out `OP_CONST_INT` and direct `x == x` / `x <= x`, accepting *any* untagged comparison referencing `ret_vid` (such as `0 <= ret_vid` on `u64`) as proof of *any* arbitrary `ensures` contract (e.g., `result < 10`).
- **Reproducer:** `area2_checker_soundness_test.omg::a2_untagged_tautology_and_indirect_call_contract_bypasses`
- **Expected vs Observed:**
  - *Expected:* `check_machine` MUST reject (`CHK_POSTCOND`), because `0 <= x` does not match or satisfy `CONTRACT_ENSURES` (`result < 10`).
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `check_machine` **ACCEPTED** the machine returning unconstrained `x: u64` with untagged `OP_ASSERT_ENS(0 <= x, imm=0)`.

#### `F-18` — `check_call_indirect_inst` omits `check_req_clauses_satisfied` completely
- **Classification:** **(b) incomplete stage contract**
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_runtime_ops.omg:251-459` (`check_call_indirect_inst -> finish_ci`)
- **Defect:** Unlike direct `check_call_inst`, `check_call_indirect_inst` verifies effects and witness openings, then resets `cs.req_slot_count = 0` and `cs.req_untagged_count = 0` in `finish_ci` (`437-441`) **without** ever calling `check_req_clauses_satisfied` against `known_tgt` (from `OP_SELECT_MACHINE`) or callable alias `al`. Indirect calls to contracted targets bypass caller precondition enforcement altogether.
- **Reproducer:** `area2_checker_soundness_test.omg::a2_indirect_call_omitted_requires_bypass`
- **Expected vs Observed:**
  - *Expected:* `check_machine` MUST reject an `OP_CALL_INDIRECT` invoking contracted `decl 1` (`CONTRACT_REQUIRES`) with zero `OP_ASSERT_REQ` instructions.
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `check_machine` **ACCEPTED** the unasserted indirect call.

#### `F-20` — `check_deref_field_read_inst` (`read_dfr_bounds`) reads wrong sibling leaf slot on nested structs (`F-04` read-side gap)
- **Classification:** **(a) localized implementation defect**
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:407-446` (`read_dfr_bounds`), and `1934` (`restoration_root_mask`)
- **Defect:** Wave 4 added `resolve_loan_root_leaf_base` to `check_deref_field_write_inst` (`2206+`), but `read_dfr_bounds` (`430-432`) still computes `rslot = rbase + eff_rf + f_idx` using raw top-level field index `eff_rf` (`cs.loan_root_fidx[lid]`) instead of calling `resolve_loan_root_leaf_base`. For `Outer { hdr: Pair { p: u64, q: u64 }, inner: Inner { x: u64, y: u64 } }` (`4` leaf slots), borrowing `&outer.inner` sets `eff_rf = 1`; reading `*rinn.x` (`f_idx = 0`) reads `rbase + 1 + 0 = rbase + 1` (`outer.hdr.q`), **not** `rbase + 2` (`outer.inner.x`). (Similarly `restoration_root_mask` at line `1934` passes `base + f_idx` without `resolve_loan_root_leaf_base`.)
- **Reproducer:** `area2_checker_soundness_test.omg::a2_nested_deref_field_read_wrong_slot_bounds`
- **Expected vs Observed:**
  - *Expected:* Writing `outer.hdr.q = 1` through `&mut outer.hdr` leaves `outer.inner.x` unconstrained (`[0..u64::MAX]`), so `OP_DIV_TRAP(1, *rinn.x)` MUST be rejected (`CHK_DIV_ZERO`).
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `read_dfr_bounds` read `outer.hdr.q == 1` into `*rinn.x` and **ACCEPTED** division by a potentially zero field.

#### `F-23` (Code-Verified) — `--floor-only` bypass gaps in `check_mul_inst` and `check_shift_inst`
- **Classification:** **(a) localized implementation defect**
- **Location:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_arith.omg:3777-3829` (`check_mul_inst`), `5366-5474` (`check_shift_inst`)
- **Defect:** `check_add_inst` (`188-196`) and `check_sub_inst` (`813-821`) enforce `needs_beyond_floor && cs.floor_only_mode != 0 -> CHK_PROOF_FLOOR_ONLY`, and `a2_floor_only_multi_term_control` confirms `check_floor_only_machine` blocks multi-term linear identities (**PASS**). Neither `check_mul_inst` nor `check_shift_inst` checks `cs.floor_only_mode`.

---

### Area 3 Counterexamples (Both Reproduced Live in `mark4_adversarial_tests`)

#### `F-24` — `machine_inst_arg0_uses_val` misclassifies `OP_RECAST(PlaceId)` as a `ValId` on numeric index collision
- **Classification:** **(c) representation deficiency** (`Inst.arg0` untagged index space shared by `PlaceId` and `ValId`)
- **Location:** `source/subsystems/compiler/psi/psi.omg:4298-4309` (`machine_inst_arg0_uses_val`)
- **Defect:** `OP_RECAST` can take either a `PlaceId` or a `ValId` in `arg0`. `machine_inst_arg0_uses_val` checks `arg0 <= body.val_count` and `arg0 <= body.place_count`, then returns `true` (treating `arg0` as a `ValId`!) whenever `body.vals[arg0].type_id` happens to be a borrow/slice/ptr/qual type (`is_borrow_type(val_type) || ...`). Because `PlaceId` and `ValId` are independent 1-based arenas, `PlaceId 1` (`places[1]`) and `ValId 1` (`vals[1]`) routinely coexist in the same machine while referring to completely unrelated entities. When `vals[1]` is a borrow value and `OP_RECAST` operates on `places[1]`, `psi_opt.omg` (`rewrite_inst_uses`, `GVN`, `DCE`) treats `OP_RECAST.arg0` as `ValId 1` and can rewrite or over-count it.
- **Reproducer:** `area3_transformation_legality_test.omg::a3_recast_place_val_collision`
- **Expected vs Observed:**
  - *Expected:* `OP_RECAST(arg0 = p1)` where `p1 == 1` is a `PLACE_LOCAL` non-borrow place MUST NOT be classified as a `ValId` use solely because unrelated `vals[1]` holds a borrow `TypeId`.
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `machine_inst_arg0_uses_val` returned `true`.

#### `F-25` — `simd_packed_is_valid_pure` (`psi.omg`) disagrees with `do_simd_packed` (`psi_wire_exec.omg`) on unimplemented packed sub-opcodes (e.g., `pk = 16`)
- **Classification:** **(d) missing architectural invariant** (canonical Psi opcode table and interpreter dispatch lack a single source of truth for supported packed sub-ops)
- **Location:** `source/subsystems/compiler/psi/psi.omg:2269-2295, 4245-4255, 4426, 4440, 4449` vs `source/subsystems/interpreter/psi_wire_exec.omg:3192-3234` (`do_simd_packed`)
- **Defect:** `simd_packed_is_valid_pure` classifies `OP_SIMD_PACKED` as total, pure, and non-trapping (`inst_can_trap == false`, `op_is_pure_value_op == true`, `op_is_dce_eliminable_inst == true`, `op_is_gvn_eligible_inst == true`) for every `packed_kind <= 183` where `simd_pk_shape(packed_kind) > 0 && !simd_pk_is_mem(packed_kind)` (dozens of sub-ops, e.g., `pk = 16`). Meanwhile, the interpreter `do_simd_packed` only implements 19 sub-ops (`1..8, 10, 12, 13, 21, 33, 53, 54, 55, 59, 131, 132`) and returns `false` (runtime trap!) for `pk = 16` and all other unimplemented sub-ops. Thus `psi_opt` treats trapping interpreter operations as pure/DCE-eliminable/GVN-hoistable.
- **Reproducer:** `area3_transformation_legality_test.omg::a3_simd_packed_pure_vs_exec_parity`
- **Expected vs Observed:**
  - *Expected:* Any `OP_SIMD_PACKED` sub-op rejected by `psi_wire_exec.omg` (`pk = 16`) MUST NOT be classified by `psi.omg` as `simd_packed_is_valid_pure == true` and `inst_can_trap == false`.
  - *Observed:* **FAIL** (`crashed with Trap` on Psi interpreter; `-1073741795` on native `windows_x86_64`) because `simd_packed_is_valid_pure` returned `true` and `inst_can_trap` returned `false` for `pk = 16`.

---

## 4. Modified Test Files (Challenger 6A Scope Only)

No product compiler files were edited. Permanent adversarial & regression tests were added and formatted (`omega.exe source format`) solely in:
- `source/subsystems/compiler/mark4_adversarial_tests/area1_identity_contracts_test.omg`
- `source/subsystems/compiler/mark4_adversarial_tests/area2_checker_soundness_test.omg`
- `source/subsystems/compiler/mark4_adversarial_tests/area3_transformation_legality_test.omg`
