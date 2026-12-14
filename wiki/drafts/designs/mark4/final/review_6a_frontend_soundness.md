# Mark IV Independent Adversarial Review — Agent 6A (Areas 1, 2, 3)

- **Target worktree:** `C:\Development\Omega\.agents\worktree\worker-92`
- **Audited commit:** `cfa113d07ad` (`omega: converge compiler pipeline and land Mark IV Wave 1-2 repairs`)
- **Scope:** Static adversarial code audit of Challenge Areas 1 (Source Identity & Contract Completeness), 2 (Checker Soundness & Omitted Obligations), and 3 (Transformation Legality & Behavioral Equivalence) against `wiki/spec/`, `wiki/drafts/designs/mark4/`, and `wiki/drafts/designs/mark4/final/independent_review_expectations.md`.
- **Methodology constraint:** Per reviewer protocol, no edits were made to `source/` and no shared-workspace builds or test executables were run. All findings, line references, and counterexamples below were derived directly from the source files at `cfa113d07ad`.

---

## Executive Verdict

Across Areas 1–3 at `cfa113d07ad`, **13 substantive defects** remain open (**4 CRITICAL**, **7 HIGH**, **2 MEDIUM**):

- **Area 1 (Identity & Contracts):** While `StreamDeclIndex` (`S-10..S-12`) resolves basic same-name lookup in small projects, generic `DECL_DATA` with `gparam_count > 2` is stripped on eviction (`d_gpc = 0`) and `pack_data_gparams` truncates `gp.kind` (`& 3`), `discover_uses` still truncates streaming files at **64 KiB** (`STREAM_READ_CHUNK = 65536`) and silently drops the 65th+ `use`, `ensure_qual_stub` ignores `kind`/`sig_hash`, multiple hash lookups trust unverified 64-bit FNV-1a hashes, `field_target_scope` (`elem_file_hash == 0`) drops `FLAG_IS_SUM` and bypasses `FLAG_PUBLIC`, `stream_decl_refresh_data` misses `TYK_QUAL`, and `lower_pratt.omg` calls unscoped `lookup_decl_scoped(..., 0, 0, ..., false, ...)`.
- **Area 2 (Checker Soundness):** `check_assume_inst` and `check_proof_assume_inst` still have wide-open provenance bypasses (`nearby_domain`, `ir.has_m18_ops != 0`, `thm_entry`, `preceded_by_lemma_call`). `OP_ASSERT_REQ`/`OP_ASSERT_ENS`/`OP_PROOF_ASSERT` enforcement is **count-only** (`OP_ASSERT_REQ(1 == 1)` / `OP_PROOF_ASSERT(1 == 1)` satisfy any clause count), silently returns `0` required assertions when `contract_count > 32`, leaks `req_assert_since_call` across failed `check_contract_group` conjuncts, and zeroes `req_assert_since_call` across branches (`load_cfg_state`). Nested-field writes through borrows (`OP_DEREF_FIELD_WRITE`) and local-borrow `OP_INDEX_WRITE` leave aliased root slots stale, and `--floor-only` skips `OP_PROOF_ASSERT`, multi-term/nonlinear proofs, and leaves `bp_verify_floor_only_overflow` dead.
- **Area 3 (Transformations):** `opt_pass_copy_prop_buf` fails to invalidate places across `OP_CALL_INDIRECT`, `OP_SIMD_STORE`, `OP_SIMD_PACKED_MEM`, `OP_BITS_INSERT`, `OP_CARRIER_GROW`, and `OP_READ_LINE` — corrupting values while passing Stage-06 `recheck_opt_ir_prov` (which checks safety, not semantic equivalence). `opt_pass_sccp_buf` unsafely rewrites trapping `OP_MUL_TRAP(x, 2^k)` to `OP_SHL(x, k)`. `opt_pass_proof_elision` deletes literal-`true` `OP_ASSERT_REQ`/`OP_ASSERT_ENS` needed by `recheck_opt_ir_prov`, rejecting valid contracted machines with `CHK_OPT_DEFECT`. `inst_arg0_is_val` treats `OP_RECAST.arg0` as always a `ValId` (corrupting `PlaceId`s when aliased), `opt_pass_licm_buf` can hoist out of interior exit blocks and corrupts dead-block offsets in `shift_mid_blocks`, and unwired `opt_pass_simd_fusion`/`opt_pass_inline_leaf_call` remain unsound.

---

## Summary Table

| ID | Sev | Area | Location (`file:line`) | Defect |
| --- | --- | --- | --- | --- |
| F-01 | CRITICAL | 2 | `check_domains_proofs.omg:3106-3126, 8057-8134` | Unauthenticated `OP_ASSUME` & `OP_PROOF_ASSUME` bypasses (`nearby_domain`, `preceded_by_lemma_call`, `thm_entry`, `has_m18_ops`) |
| F-02 | CRITICAL | 2 | `check_domains_proofs.omg:4128, 4436-4445`; `check_calls.omg:2157-2174`; `check_arith.omg:2192-2218`; `check.omg:581-624`; `check_cfg.omg:356` | Count-only `ASSERT_REQ`/`ASSERT_ENS` (`1 == 1` satisfies any contract), `contract_count > 32` silent `0`, speculative leak & CFG zeroing |
| F-03 | CRITICAL | 3 | `psi_opt.omg:1807, 1835, 1879-1884, 2021-2024`; `driver.omg:625` | `opt_pass_copy_prop_buf` omits `OP_CALL_INDIRECT`/`OP_SIMD_STORE` clobbers & `OP_MUL_TRAP -> OP_SHL` drop of overflow trap pass `recheck_opt_ir_prov` |
| F-04 | CRITICAL | 2 | `check_domains_proofs.omg:1923-1962, 2059-2114`; `check_places.omg:3907, 3915-3918`; `check_ownership.omg:1178-1227` | Nested-field `OP_DEREF_FIELD_WRITE` slot-index mismatch & local-borrow `OP_INDEX_WRITE` failing to invalidate root value bounds |
| F-05 | HIGH | 1 | `program.omg:2377-2403, 3510-3513`; `project_loader_deps.omg:2979, 3174-3189`; `project_loader_stream.omg:1737, 1933-1940` | `DECL_DATA` with `gparam_count > 2` stripped on eviction; `pack_data_gparams` truncates `gp.kind & 3` and drops `const_ty_id` |
| F-06 | HIGH | 1 | `project_loader_pool.omg:39, 804, 874-960, 1719-1723`; `project_loader.omg:587-594, 720` | `discover_uses` silently capped at 64 KiB (`STREAM_READ_CHUNK = 65536`) in streaming mode and drops 65th+ `use` |
| F-07 | HIGH | 1 | `project_loader_deps.omg:2200-2329, 2542, 2669-2731, 3483`; `index_core.omg:1704-1706`; `lower_pratt.omg:3909, 3992`; `program_ops.omg:4638` | `ensure_qual_stub` ignores `kind`/`sig_hash`; hash-only FNV-1a lookups; `elem_file_hash == 0` skips `FLAG_IS_SUM` & `FLAG_PUBLIC`; unscoped `lookup_decl_scoped` |
| F-08 | HIGH | 3 | `psi_opt.omg:2894-2908, 3861`; `psi.omg:1753, 3725`; `driver.omg:625` | `opt_pass_proof_elision` deletes literal-`true` `OP_ASSERT_REQ`/`OP_ASSERT_ENS`, causing `recheck_opt_ir_prov` to reject valid programs (`CHK_OPT_DEFECT`) |
| F-09 | HIGH | 3 | `psi_opt.omg:178-248, 401, 414, 512-534`; `psi.omg:1781-1870`; `psi_wire_exec.omg:3215-3232` | `inst_arg0_is_val` treats `OP_RECAST.arg0` (`PlaceId`) as `ValId`, misses `OP_ATOMIC_*`/`OP_QUOTIENT_PROJECT`; trapping `OP_SIMD_PACKED` marked pure |
| F-10 | HIGH | 3 | `psi_opt.omg:3445-3482, 3518-3627, 3709-3724` | `opt_pass_licm_buf` hoists from non-loop exit blocks numbered `< max_tail` and corrupts dead-block ranges in `shift_mid_blocks` |
| F-11 | HIGH | 2 | `bounded_proof.omg:67-109, 1268-1305`; `check.omg:2867` | `--floor-only` checks only 2-term `(a+b)-b==a` on `OP_ASSERT_REQ`/`ENS` (ignores `OP_PROOF_ASSERT` & nonlinear/multi-term); `bp_verify_floor_only_overflow` is dead |
| F-12 | MEDIUM | 3 | `psi_opt.omg:2923-3287, 3809-3894` | Unwired `opt_pass_simd_fusion` & `opt_pass_inline_leaf_call` remain dead and contain unsound single-instruction call replacement / cross-block fusion bugs |
| F-13 | MEDIUM | 2/3 | `check_domains_proofs.omg:5119`; `psi_opt.omg:1617, 3774-3781, 3817-3827` | Cross-block `find_slot_write` returns `0` at branch/jump; `preopt_summary` mutates arena on `cap_ok` failure; SCCP branch folds leave uncleaned blocks |

---

## Detailed Findings

### [F-01] CRITICAL — Area 2: Unauthenticated `OP_ASSUME` and `OP_PROOF_ASSUME` Provenance Bypasses

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:3106-3126` (`assume_has_provenance`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:8057-8134` (`proof_assume_has_provenance`, `preceded_by_lemma_call`)
- **Mechanism:**
  1. `assume_has_provenance` (`check_domains_proofs.omg:3125`) accepts an `OP_ASSUME` if **any** of six disjuncts holds:
     `in_formation || has_contract || has_domain || nearby_domain || thm_entry || ir.has_m18_ops != 0`
     - `nearby_domain` (`3123`) is true whenever `prog.domain_count > 3` and either ANY predicated domain (`pred_len > 0`) appears on an instruction within 32 preceding instructions (`has_nearby_pred_domain`), OR `INST_FIELD_ASSUMPTION` is set while ANY domain anywhere in `ProgramArena` (`4..prog.domain_count`) has `pred_len > 0` (`any_domain_has_pred(prog, 4)`).
     - `has_domain` (`3122`) trusts any `OP_ASSUME` whose `imm >= 4` points to a predicated domain in `prog.domains`, without checking that the assumed value matches that domain's predicate or target place.
     - `thm_entry` (`3124`) trusts any `OP_ASSUME` anywhere in a theorem body whenever self or parent has a `requires` contract, regardless of `inst_contract[idx]`.
     - `ir.has_m18_ops != 0` trusts any `OP_ASSUME` anywhere in a machine containing any M18 instruction.
  2. `proof_assume_has_provenance` (`check_domains_proofs.omg:8070`) accepts an `OP_PROOF_ASSUME` if `has_slot || thm_entry || preceded_by_lemma_call(prog, ir, idx)`.
     - `preceded_by_lemma_call` (`8080-8092`) scans backwards across all non-control instructions and returns `true` as soon as ANY `OP_LEMMA_CALL` (or theorem `OP_CALL`) with ANY `CONTRACT_ENSURES` is encountered — never verifying that the `OP_PROOF_ASSUME`'s proposition (`ins.arg0`) matches that lemma's `ensures` clause or arguments.
- **Derived Counterexample:**
  Take `a2_forged_assume_rejected` (`mark4_adversarial_tests/area2_checker_soundness_test.omg:115-132`), where an unconstrained `idx: u64` is used to index `[u64; 4]` after a forged `OP_ASSUME(idx < 4)` with `inst_contract = 0`.
  - Add a single benign predicated domain `prog.domains[4].pred_len = 1` and touch any typed local with domain bit `4` within 32 instructions before `OP_ASSUME` (or set `ir.has_m18_ops = 1`, or set `OP_ASSUME.imm = 4`).
  - Similarly, in `a2_domain_proof_assert_assume_bypass` (`area2_checker_soundness_test.omg:184-197`), precede the forged `OP_PROOF_ASSUME(idx < 4)` with a dummy `OP_LEMMA_CALL` to a trivial lemma `lemma ok() ensures 0 == 0`.
- **Expected vs Observed Verdict:**
  - **Expected:** `check_machine` MUST reject (`CHK_BAD_IR`) because neither `OP_ASSUME` nor `OP_PROOF_ASSUME` binds to an authorized contract/lemma clause.
  - **Observed:** `check_machine` returns `true` (`VERDICT_OK`) and proves out-of-bounds indexing / false theorems.
- **Minimal Reproduction Test Idea:**
  Extend `a2_forged_assume_rejected` and `a2_domain_proof_assert_assume_bypass` with: (a) a benign domain-4 variable in scope + forged `OP_ASSUME(idx < 4, contract=0)`, and (b) a trivial `ensures 0 == 0` `OP_LEMMA_CALL` followed by forged `OP_PROOF_ASSUME(idx < 4, contract=0)`. Assert `!check_machine(...)`.

---

### [F-02] CRITICAL — Area 2: Count-Only Contract Assertions, `contract_count > 32` Silent Bypass, Speculative Leak, and Branch Zeroing

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:4128` (`check_proof_assert_inst`), `4436-4445` (`check_assert_inst`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_calls.omg:2157-2174` (`check_eff_and_reqs`, `count_decl_contract_nonempty`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_arith.omg:2192-2218` (`check_return_inst`, `count_decl_ens_nonempty`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check.omg:581-624` (`check_contract_group`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_cfg.omg:356` (`load_cfg_state`)
- **Mechanism:**
  1. **Clause-blind scalar counters:** `check_assert_inst` (`4436-4445`) increments `cs.req_assert_since_call` on any `OP_ASSERT_REQ(true)` (`imm == 0` or `ASSERT_KIND_PRECOND`) and increments `cs.ens_assert_count` on any `OP_ASSERT_ENS(true)` (`imm == 0`). Worse, `check_proof_assert_inst` (`4128`) ALSO increments `cs.ens_assert_count` whenever `OP_PROOF_ASSERT` has `imm == 0` (`ASSERT_KIND_ENSURES`). `check_eff_and_reqs` (`check_calls.omg:2158`) and `check_return_inst` (`check_arith.omg:2195`) only compare `(count as u64) >= n_contracts` — never checking clause identity, contract span slot (`inst_contract`), or return-value correspondence.
  2. **Silent zero above 32 contracts:** `count_decl_contract_nonempty` (`check_calls.omg:2174`) and `count_decl_ens_nonempty` (`check_arith.omg:2218`) check `cc <= 32`; if `decl.contract_count > 32`, both return **`0`**, completely disabling required `OP_ASSERT_REQ` / `OP_ASSERT_ENS` enforcement on that declaration!
  3. **Speculative `req_assert_since_call` leak & CFG branch loss:** `check_contract_group` (`check.omg:581-624`) snapshots/restores `CfgStates` around speculative conjuncts, and `CfgStates` (`check_cfg.omg:50, 356, 832`) stores `ens_assert_count` but **not** `req_assert_since_call`. Thus:
     - A failed speculative conjunct in `check_contract_group` that emits `OP_ASSERT_REQ(true)` before failing later leaks `req_assert_since_call += 1` into subsequent checks.
     - Conversely, `load_cfg_state` (`check_cfg.omg:356`) sets `cs.req_assert_since_call = 0`, discarding valid `OP_ASSERT_REQ` assertions emitted before a branch when the `OP_CALL` occurs after a branch/join.
- **Derived Counterexample:**
  Callee `decl 2` declares `requires x < 100` (`contract_count = 1`). Caller emits `OP_ASSERT_REQ(1 == 1)` followed by `OP_CALL(decl 2, 999)` (`req_assert_since_call == 1 >= 1`). Or caller machine declares `ensures result < 10`, emits `OP_PROOF_ASSERT(0 == 0, imm=0)` (or `OP_ASSERT_ENS(1 == 1)`), and returns unconstrained `x = 1000`. Or `decl 2` declares `33` `CONTRACT_REQUIRES` clauses and caller omits `OP_ASSERT_REQ` altogether (`count_decl_contract_nonempty` returns `0`).
- **Expected vs Observed Verdict:**
  - **Expected:** Unrelated tautology `OP_ASSERT_REQ(1 == 1)` / `OP_ASSERT_ENS(1 == 1)` / `OP_PROOF_ASSERT` and `contract_count > 32` MUST NOT satisfy callee `requires` / machine `ensures` (`CHK_CALL_PRECOND` / `CHK_POSTCOND` / `CHK_BAD_IR`).
  - **Observed:** `check_machine` returns `true` (`VERDICT_OK`).
- **Minimal Reproduction Test Idea:**
  In `a2_omitted_assert_req_ens_rejected`, add: (a) caller emitting `OP_ASSERT_REQ(1 == 1)` then calling `decl 2` with `arg = 100`; (b) callee declaring `ensures` + `OP_PROOF_ASSERT(0 == 0, imm=0)` + `return x` with no `OP_ASSERT_ENS`; (c) `decl 2.contract_count = 33` with zero `OP_ASSERT_REQ` before `OP_CALL`.

---

### [F-03] CRITICAL — Area 3: Unsound Value Corruptions in `opt_pass_copy_prop_buf` & `opt_pass_sccp_buf` Bypass `recheck_opt_ir_prov`

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:2021-2024` (`opt_pass_copy_prop_buf -> handle_cp`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:1807, 1835, 1879-1884` (`opt_pass_sccp_buf -> try_pow2_strength_reduce`)
  - `source/subsystems/compiler/source-to-psi/driver/driver.omg:622-625` (`optimize_and_publish_checked_ir -> recheck_opt_ir_prov`)
- **Mechanism:**
  1. `opt_pass_copy_prop_buf` (`2021-2024`) tracks `pv[place_id]` in each block and clears `pv` on `is_local_agg_wr` or `clobbers_mem`. Both predicates **omit**:
     - `OP_CALL_INDIRECT` (`111`) — indirect machine calls can execute any mutation through borrowed arguments;
     - `OP_SIMD_STORE` (`100`) and `OP_SIMD_PACKED_MEM` (`106`) — vector/kernel stores to `dst` `PlaceId`;
     - `OP_BITS_INSERT` (`86`), `OP_CARRIER_GROW` (`135`), `OP_READ_LINE` (`136`), `OP_RUN_INIT`/`SPLIT`/`MERGE`/`RELOCATE` (`127, 129-131`), `OP_DMA_LOAN`/`BARRIER` (`132, 133`), `OP_EXTENT_SPLIT`/`MERGE` (`79, 80`), `OP_PACK_SOME` (`112`), `OP_TASK_START`/`CONTROL` (`122, 123`), `OP_ACT_OP`/`CLAIM` (`124, 125`).
     Therefore, `v1 = OP_READ(p); <any omitted write/call>; v2 = OP_READ(p)` aliases `v2 -> v1` and deletes the second load!
  2. `opt_pass_sccp_buf` (`1807, 1835, 1879-1884`) strength-reduces trapping `OP_MUL_TRAP(x, 2^k)` (`imm == 0`) to `OP_SHL(x, k)` (`imm = 0`).
     - In `psi_wire_exec.omg` / native codegen, `OP_SHL` shifts and wraps/masks instead of trapping on overflow, breaking behavioral equivalence when `OP_MUL_TRAP` was permitted via `crashes? Trap`.
     - Worse, during `recheck_opt_ir_prov`, `check_shift_inst` (`check_arith.omg:5149-5150`) rejects `OP_SHL(imm=0)` whenever `!exact_ok` with `CHK_SHIFT_RESULT_RANGE` without honoring `check_trap_effect`, rejecting a valid `crashes? Trap` machine with `CHK_OPT_DEFECT`!
  3. Because `recheck_opt_ir_prov` (`driver.omg:625`) only re-runs Stage-06 (`check_machine_prov`), which checks type/ownership/contract safety rather than semantic value equivalence (confirmed by `area3_transformation_legality_test.omg:272-273`), the stale `OP_READ` forwarding bug in (1) passes all compiler checks silently.
- **Derived Counterexample:**
  ```text
  // In a single basic block:
  x_mut: u64 = 10;
  v1 = OP_READ(x_mut);                    // pv[x_mut] = v1
  _ = OP_CALL_INDIRECT(fn_mut_x, &mut x); // mutates x_mut to 99; NOT in clobbers_mem!
  v2 = OP_READ(x_mut);                    // forwarded to v1 (10) instead of 99!
  return v2;                              // returns 10 instead of 99
  ```
  (Equivalently with `OP_SIMD_STORE(buf, 0, vec)` or `OP_BITS_INSERT(x, field, ...)`.)
- **Expected vs Observed Verdict:**
  - **Expected:** `v2` must read the post-mutation value `99` (or `opt_pass_copy_prop_buf` must clear `pv`), and `OP_MUL_TRAP` with `crashes? Trap` must preserve trap semantics or stay untouched.
  - **Observed:** `opt_pass_copy_prop_buf` aliases `v2` to `v1` (`10`), `recheck_opt_ir_prov` returns `CHK_OK`, and execution produces `10 != 99`.
- **Minimal Reproduction Test Idea:**
  Build a single-block `TerminalMachine` with `OP_READ(x)`, `OP_CALL_INDIRECT` (or `OP_SIMD_STORE` on `x`), and a second `OP_READ(x)` returned; run `opt_pass_copy_prop_buf` and verify the second `OP_READ` is NOT aliased to the first. Separately test `OP_MUL_TRAP(x, 4)` in a `crashes? Trap` machine under `optimize_and_publish_checked_ir`.

---

### [F-04] CRITICAL — Area 2: Nested-Field `OP_DEREF_FIELD_WRITE` Slot Mismatch and Local-Borrow `OP_INDEX_WRITE` Stale Bounds

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:1840-1866, 1923-1962, 2059-2114` (`check_deref_field_write_inst`, `update_local_root_slot`, `inv_root`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_places.omg:3900-3921` (`check_index_write_inst`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_ownership.omg:1178-1227` (`invalidate_place_keys`)
- **Mechanism:**
  1. **Nested-field borrow slot mismatch (`OP_DEREF_FIELD_WRITE`):**
     - `inv_root -> walk_chain` (`check_domains_proofs.omg:2088-2101`) computes `eff_f = match rfidx < 65535 { true -> rfidx, _ -> cur_fidx }`, discarding `cur_fidx` whenever `rfidx < 65535`! For `r = &mutable a.inner` (`rfidx = 0`), writing `*r.y = 99` (`f_idx = 1`) only calls `invalidate_root_field_facts_p(..., a, 0, cs)`, failing to invalidate `a.inner.y` (slot 1).
     - `update_local_root_slot` (`1935`) computes `eff_f = rfidx + f_idx`, mixing a parent **member index** (`loan_root_fidx`) with a flattened **leaf slot** offset (`tbase + eff_f`): if `Outer { hdr: Pair { p: u64, q: u64 }, inner: Inner { x: u64, y: u64 } }` has `r = &mutable a.inner` (`rfidx = 1`), writing `*r.y = 99` (`f_idx = 1`) updates slot `1 + 1 = 2` (`a.inner.x`!) instead of flattened slot `3` (`a.inner.y`), leaving `a.inner.y`'s old value/bounds intact on `a`!
     - When `is_agg == true` or `loan_root_is_recast != 0`, `update_local_root_slot` is skipped altogether while `inv_root` only clears 1 scalar slot.
  2. **Local-borrow array write (`OP_INDEX_WRITE`):**
     - In `check_places.omg:3881, 3902-3918`, when writing through a local borrow `b = &mutable arr; b[0] = 99` (`pb == TY_BORROW_MUT`, `ir.borrowed_array_params[pid] == false`), `direct_array` is `false`.
     - Line `3900` only calls `invalidate_elem_cache_place(pid, cs)` (never `lr`), and line `3916` calls `invalidate_place_keys(ir, lr, cs)`, which (`check_ownership.omg:1194-1226`) ONLY bumps `place_key`/`place_agg_key`/`place_ver` — leaving `place_val`/`place_lo`/`place_hi` on `lr` (`arr`) intact, and never walking `loan_parent` for chained borrows.
- **Derived Counterexample:**
  ```omega
  data Pair { p: u64; q: u64; }
  data Inner { x: u64; y: u64; }
  data Outer { hdr: Pair; inner: Inner; }
  // Initialize a.inner.y = 5. Borrow r = &mutable a.inner (loan_root = a, loan_root_fidx = 1).
  // Write *r.y = 99 (OP_DEREF_FIELD_WRITE(r, 99, f_idx=1)).
  // Read a.inner.y (slot 3): Stage 06 still holds stale bound == 5 instead of invalidated/99!
  ```
- **Expected vs Observed Verdict:**
  - **Expected:** `a.inner.y == 5` after `*r.y = 99` MUST fail (`CHK_POSTCOND`), and `b[0] = 99` must invalidate `arr`'s element cache and bounds.
  - **Observed:** `inv_root` invalidates slot `1` (`a.hdr.q`), `update_local_root_slot` overwrites slot `2` (`a.inner.x`), and `a.inner.y == 5` falsely passes!
- **Minimal Reproduction Test Idea:**
  Extend `a2_branch_join_partial_field_write_and_alias` (`area2_checker_soundness_test.omg:429-460`) with `Outer { hdr: Pair, inner: Inner }` (`r = OP_BORROW_FIELD(a, 1)` -> `*r.y = 99` -> assert stale `a.inner.y == 5`), and a local array borrow `b = OP_BORROW(arr)` -> `OP_INDEX_WRITE(b, 0, 99)` -> assert stale `arr[0] == 5`.

---

### [F-05] HIGH — Area 1: `DECL_DATA` Generics (`gparam_count > 2`) Stripped Across `StreamDeclIndex` & `gp.kind` Corrupted

- **Locations:**
  - `source/subsystems/compiler/foundation/program.omg:2377-2403` (`pack_data_gparams`), `3510-3513` (`record_one`)
  - `source/application/cli/project_loader_deps.omg:2979` (`push_stub_gparams`), `3174-3189` (`push_stub_decl`)
  - `source/application/cli/project_loader_stream.omg:1737, 1933-1940` (`synth_generic_stub_spans`)
- **Mechanism:**
  1. `program.omg:3510-3513` only preserves `d_gpc` when `d.gparam_count > 0 && d.gparam_count <= 2`; any `DECL_DATA` with `gparam_count >= 3` records `ret_valid = 0` (`d_gpc = 0`) in `StreamDeclIndex`.
  2. When evicted and re-materialized as a stub by `push_stub_decl` (`project_loader_deps.omg:3174-3189`), `gp_cnt` becomes `0`, leaving `gparam_count = 0, first_gparam = 0` while `clean_flags` STILL retains `FLAG_GENERIC_TEMPLATE`.
  3. Even for `1..=2` gparams, `pack_data_gparams` (`program.omg:2403`) masks `((gp.kind as u64) & 3)`, truncating `GPARAM_TRAIT_IMPL (4)` to `0` (`GPARAM_NONE`), `GPARAM_BOUNDARY (5)` to `1`, `GPARAM_CALLABLE (6)` to `2`, `GPARAM_SOME (7)` to `3`, and `GPARAM_RUNTIME_VAL (8)` to `0`, while `push_stub_gparams` (`project_loader_deps.omg:2979`) hardcodes `const_ty_id: 0`.
  4. `synth_generic_stub_spans` (`project_loader_stream.omg:1737, 1933-1940`) enforces `d.gparam_count <= 2` and only handles synthetic `tid == 60000` / `60001` (`_G0` / `_G1`), silently dropping `60002+`.
- **Derived Counterexample:**
  Declare `public data Triple<A, B, C> { first: A; second: B; third: C; }` in module `lib.omg` under streaming eviction (`arena_limit` forces eviction before `main.omg` uses `Triple<u64, u32, bool>`), or `data Bounded<const N: u64, const M: u64, const K: u64>`.
- **Expected vs Observed Verdict:**
  - **Expected:** Cross-file lookup materializes `Triple` with `gparam_count == 3` and full `GenericParam` metadata (`kind`, `const_ty_id`, `prop_bound`) and resolves all 3 generic field types.
  - **Observed:** Materialized stub has `FLAG_GENERIC_TEMPLATE` with `gparam_count == 0`, breaking monomorphization/type resolution.
- **Minimal Reproduction Test Idea:**
  Extend `area1_identity_contracts_test.omg` with a `DECL_DATA` carrying 3 generic parameters (`gparam_count = 3`) and one `const` gparam (`GPARAM_RUNTIME_VAL = 8`), run `stream_decl_record_batch` -> arena reset -> `find_or_mat_data_by_hash`, and assert `gparam_count == 3` and `kind`/`const_ty_id` preservation.

---

### [F-06] HIGH — Area 1: Streaming `discover_uses` Silently Caps Files at 64 KiB and Drops 65th+ `use`

- **Locations:**
  - `source/application/cli/project_loader_pool.omg:39` (`STREAM_READ_CHUNK = 65536`), `804, 874-960` (`pool_read_file_streaming`), `1719-1723` (`append_uses_from_tokens`)
  - `source/application/cli/project_loader.omg:587-594` (`discover_uses`), `720` (`enqueue_uses`)
- **Mechanism:**
  `S-15` fixed an 8 KiB prefix cutoff (tested by `cli_01_use_past_8kib`), but when `pool.streaming_mode` is active (large or multi-file projects), `pool_read_file_streaming` (`project_loader_pool.omg:804-960`) retains only the first `STREAM_READ_CHUNK` (`65536` bytes) in `pool.buf` and calls `drain_rest`, discarding all subsequent source bytes and setting `$out_avail_len = kept <= 65536`. `discover_uses` (`project_loader.omg:587-594`) only scans `src_s .. src_s + avail_l`. Additionally, `append_uses_from_tokens -> emit_u` (`project_loader_pool.omg:1719-1723`) silently ignores any `use` once `out.count >= 64` (and `enqueue_uses` stops at `i < 64`) without emitting an error.
- **Derived Counterexample:**
  A valid source file >64 KiB (e.g., 70 KiB of leading comments/definitions) with `use helper.omg;` at byte 66,000, OR a file with 65 `use` declarations.
- **Expected vs Observed Verdict:**
  - **Expected:** Either every `use` across the entire file is discovered and enqueued, or an explicit capacity/syntax error fails closed.
  - **Observed:** The `use` past 64 KiB (or 65th `use`) is silently ignored during dependency discovery, leading to missing-symbol errors or stale/partial program arenas.
- **Minimal Reproduction Test Idea:**
  Replicate `tests/cli_01_use_past_8kib` with 66 KiB of padding before `use dep.omg;`, and a second fixture with 65 `use` statements, checking `discover_uses` / `load_project_from_disk`.

---

### [F-07] HIGH — Area 1: Cross-Package Overload Blindness, Hash-Only Lookup Collisions, and `elem_file_hash == 0` Sum/Visibility Bypass

- **Locations:**
  - `source/application/cli/project_loader_deps.omg:3483` (`ensure_qual_stub`), `2200-2245` (`find_decl_by_hash`), `2282-2329` (`find_sidx_data_by_hash`), `2542` (`lookup_in_file`), `2669-2731` (`field_target_scope`)
  - `source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_token-stream-to-parsed-program/index_core.omg:1704-1706`
  - `source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-program-to-lowered-psi/lower_pratt.omg:3909, 3992`
  - `source/subsystems/compiler/foundation/program_ops.omg:4638` (`stream_decl_refresh_data -> finish_arr_rf`)
- **Mechanism:**
  1. `ensure_qual_stub` (`project_loader_deps.omg:3483`) queries `stream_decl_lookup_named(sidx, tgt_pkg, fhash, nh, 0, tgt_pkg != cur_pkg, src, ns, nl)` with `kind = 0` and no `sig_hash` — returning only the most recently inserted bucket entry when multiple kinds or overloads share a name in one file.
  2. `find_sidx_data_by_hash` (`2282-2329`), `find_decl_by_hash` callers passing `want_ns = 0, want_nl = 0` (`2420, 2749, 2851`), `lookup_in_file` (`2542` -> `stream_decl_lookup`), and `index_core.omg:1704-1706` (when `d.name_len == 0`) compare 64-bit FNV-1a hashes without verifying raw name bytes.
  3. `field_target_scope` (`project_loader_deps.omg:2669-2731`), when `sf.elem_file_hash == 0`:
     - `find_member_owner_fid` (`2721`) rejects sum declarations via `(d.flags & FLAG_IS_SUM) == 0`, causing variant fields to fall back to `cur_fid` (caller's file) rather than the sum type's owning file;
     - Line `2707` hardcodes `$out_req_pub = false`, dropping cross-package `FLAG_PUBLIC` enforcement.
  4. `stream_decl_refresh_data -> finish_arr_rf` (`program_ops.omg:4638`) omits `TYK_QUAL` unwrapping (unlike `program.omg:2693`), dropping `elem_name_hash`/`elem_pkg_id`/`elem_file_hash` for array fields of qualified data types (`[|pkg|::Item; N]`).
  5. `lower_pratt.omg:3909, 3992` resolves boundaries and qualified machines via `lookup_decl_scoped(src, prog, 0, 0, ..., false, ...)`, ignoring `file_id` and `require_pub`.
- **Expected vs Observed Verdict:**
  - **Expected:** Deterministic qualified/overload lookup with byte-verified names, strict cross-package `FLAG_PUBLIC` enforcement, and sum/qualified-array field scope tracking.
  - **Observed:** Private cross-package data/sum fields and wrong-file/wrong-kind symbols can be resolved silently.
- **Minimal Reproduction Test Idea:**
  Test a cross-package reference to a private sum type's field with `elem_file_hash == 0` and verify `CHK_PRIVATE_ACCESS` / failed lookup; also test two same-named machines across files resolved via `lower_pratt.omg:3992` with `require_pub = false`.

---

### [F-08] HIGH — Area 3: `opt_pass_proof_elision` Deletes Required `OP_ASSERT_REQ` / `OP_ASSERT_ENS`, Causing `CHK_OPT_DEFECT` on Valid Programs

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:2894-2908, 3861` (`opt_pass_proof_elision`)
  - `source/subsystems/compiler/psi/psi.omg:1753, 3725` (`ASSERT_REQ_FATAL = 0`, `has_proof_elide_op = 1`)
  - `source/subsystems/compiler/source-to-psi/driver/driver.omg:625` (`recheck_opt_ir_prov`)
- **Mechanism:**
  Whenever a machine contains `OP_ASSERT_REQ` or `OP_ASSERT_ENS` (`imm == ASSERT_REQ_FATAL == 0`), `psi.omg:3725` sets `body.has_proof_elide_op = 1`. Inside `optimize_checked_ir`, `OPT_SCCP` (`3827`) can fold constant comparisons like `1 == 1` or `x == x` to `OP_CONST_INT(1)` (`TY_BOOL`), and then `OPT_PROOF_ELISION` (`3861`) replaces any `OP_ASSERT_REQ`/`OP_ASSERT_ENS` whose predicate is `OP_CONST_INT(1)` (`2905-2908`) with `OP_NOP`. Immediately afterward, `driver.omg:625` invokes `recheck_opt_ir_prov`, which re-runs `check_machine_prov`: `check_calls.omg:2158` / `check_arith.omg:2195` see `req_assert_since_call == 0` / `ens_assert_count == 0` against `n_req_contracts > 0` / `n_ens_contracts > 0`, fail Stage 06, and fail the build with `CHK_OPT_DEFECT`!
- **Derived Counterexample:**
  A valid machine `f(x: u64) -> u64 ensures result == result { x }` (or caller calling a machine with `requires 1 == 1`), compiled with `OPT_SCCP | OPT_PROOF_ELISION` (`OPT_ALL_MASK`).
- **Expected vs Observed Verdict:**
  - **Expected:** Either `opt_pass_proof_elision` preserves required contract assertions (only eliding `OP_CRASH`), or Stage-06 recheck accounts for elided proofs; valid programs must optimize and publish cleanly.
  - **Observed:** `optimize_and_publish_checked_ir` (`driver.omg:625`) fails valid contracted programs with `CHK_OPT_DEFECT`.
- **Minimal Reproduction Test Idea:**
  Pass a machine declaring `CONTRACT_ENSURES` with `OP_ASSERT_ENS(OP_CMP_EQ(x, x), imm=0)` into `optimize_and_publish_checked_ir(..., OPT_ALL_MASK, 0)` and observe `CHK_OPT_DEFECT`.

---

### [F-09] HIGH — Area 3: `inst_arg0_is_val` / `inst_arg1_is_val` Operand Misclassification & Trapping `OP_SIMD_PACKED` Purity

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:178-248, 401, 414, 512-534`
  - `source/subsystems/compiler/psi/psi.omg:1781-1791, 1869, 2410-2429`
  - `source/subsystems/interpreter/psi_wire_exec.omg:3215-3233` (`do_simd_packed`)
- **Mechanism:**
  1. **`OP_RECAST` (`81`) `PlaceId`/`ValId` confusion:** `psi.omg:1791` defines `OP_RECAST.arg0 = src Place/Val`, yet `inst_arg0_is_val` (`psi_opt.omg:183`) unconditionally returns `true` for `OP_RECAST`. When `OP_RECAST.arg0` holds a `PlaceId` `k`, `count_all_uses` increments `uses[ValId(k)]` (blocking DCE of an unrelated `ValId == k`), and if `alias[k] != 0` in `opt_pass_copy_prop_buf` or `opt_pass_gvn_buf`, `rewrite_inst_uses` (`504-505`) **overwrites `OP_RECAST.arg0` (`PlaceId`) with an aliased `ValId`**!
  2. **Missing value operands:** `OP_ATOMIC_LOAD` (`71`), `OP_ATOMIC_STORE` (`72`), `OP_ATOMIC_SWAP` (`73`), `OP_ATOMIC_CAS` (`74`), and `OP_ATOMIC_RMW` (`75`) can hold a `ValId` pointer in `arg0` (`psi.omg:1781-1785`), and `OP_QUOTIENT_PROJECT` (`160`) holds `rep_val` in `arg1` (`psi.omg:1869`), yet none are listed in `inst_arg0_is_val` / `inst_arg1_is_val` — leaving dangling `OP_NOP` references under GVN/copy-prop and allowing DCE to delete their defining instructions!
  3. **Trapping `OP_SIMD_PACKED` marked pure:** `is_pure_dce_op` (`401`) and `is_gvn_pure_op` (`414`) treat `OP_SIMD_PACKED` as unconditionally pure, whereas `do_simd_packed` (`psi_wire_exec.omg:3215-3233`) returns `false` (traps/aborts) if `pk == 55` with `aux > 16`, `pk == 131`/`132` with `aux == 0 || aux > 8`, or any unsupported `pk`.
- **Expected vs Observed Verdict:**
  - **Expected:** `rewrite_inst_uses`/`is_single_use_val` distinguish `PlaceId` vs `ValId` on `OP_RECAST`/`OP_ATOMIC_*`, include `OP_QUOTIENT_PROJECT.arg1`, and refuse DCE on invalid/trapping `OP_SIMD_PACKED`.
  - **Observed:** `OP_RECAST.arg0` (`PlaceId`) gets rewritten when `alias[PlaceId] != 0`; `OP_QUOTIENT_PROJECT.arg1` is deleted as dead by DCE.
- **Minimal Reproduction Test Idea:**
  Construct a block with `ValId 1` aliased to `ValId 2` by GVN and an `OP_RECAST` using `PlaceId 1` in `arg0`; run `opt_pass_gvn_buf` and observe `OP_RECAST.arg0` corrupted to `2`.

---

### [F-10] HIGH — Area 3: `opt_pass_licm_buf` Hoisting from Interior Exit Blocks and Corrupting Dead-Block Ranges

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:3445-3482` (`body_has_no_outside_entry`), `3506-3627` (`hoist_loop_blocks`, `hoist_inst_to_preheader`), `3709-3724` (`shift_mid_blocks`)
- **Mechanism:**
  1. `body_has_no_outside_entry(ir, header, max_tail, header + 1)` (`3445-3482`) only checks that no block `< header || > max_tail` branches into `header + 1 .. max_tail`. Any loop-exit or cold error block `b` numbered between `header` and `max_tail` whose only predecessor is `header` passes this check, and `hoist_loop_blocks` (`3518-3529`) scans all `block_id = header .. max_tail`, hoisting instructions out of non-loop exit blocks into `preheader`.
  2. When `opt_pass_cfg_cleanup_buf` (`3817`) runs first, unreachable blocks are retired (`OP_NOP`/`OP_UNREACHABLE`), or blocks may have non-monotonic instruction offsets. Yet `shift_mid_blocks` (`3709-3724`) blindly executes `first_inst +% 1` and `term_inst +% 1` on EVERY block index `b` in `preheader + 1 .. src_block - 1`, even empty/zeroed or out-of-range blocks (`first_inst == 0` becomes `1`, corrupting block bounds for later passes/Stage-06 recheck).
- **Expected vs Observed Verdict:**
  - **Expected:** LICM hoists only from blocks dominated by/belonging to the loop body (capable of reaching the backedge), and only shifts blocks whose `first_inst` lies inside `[dst_idx, src_idx)`.
  - **Observed:** Exit blocks numbered `< max_tail` are hoisted; dead blocks with `first_inst == 0` between `preheader` and `src_block` get `first_inst = 1, term_inst = 1`.
- **Minimal Reproduction Test Idea:**
  Construct a 4-block loop: `B1` (preheader) -> `B2` (header branching to `B3` exit or `B4` latch -> `B2`), with pure invariant op in `B3` (exit) or `B3` dead (`OP_UNREACHABLE`); run `opt_pass_licm_buf` and inspect hoisted instructions and `ir.blocks[3]`.

---

### [F-11] HIGH — Area 2: `--floor-only` Enforcement Covers Only 2-Term Linear Cancellation and Leaves `bp_verify_floor_only_overflow` Unwired

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/bounded_proof.omg:67-109` (`check_floor_only_machine`), `1268-1305` (`bp_verify_floor_only_overflow`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check.omg:2867` (`check_machine_body`)
- **Mechanism:**
  A repository-wide search confirms `bp_verify_floor_only_overflow` (`bounded_proof.omg:1268`) has **zero callers** anywhere in `source/`; the sole `--floor-only` gate in `check_machine_body` (`check.omg:2867`) is `check_floor_only_machine`. That pass (`bounded_proof.omg:96-97`) ONLY inspects `OP_ASSERT_REQ` and `OP_ASSERT_ENS` — completely skipping `OP_PROOF_ASSERT`, overflow checks, and IEEE float exactness — and ONLY rejects `assert_uses_linear_cancel` (2-term `(a + b) - b == a` / `(a - b) + b == a` under `OP_CMP_EQ`). Thus `OP_PROOF_ASSERT`, 3-term cancellation `(a + b + c) - c - b == a`, polynomial identities, and affine/overflow proofs pass `--floor-only` with `VERDICT_OK` instead of `VERDICT_INCOMPLETE` (`CHK_PROOF_FLOOR_ONLY`).
- **Expected vs Observed Verdict:**
  - **Expected:** Any proof exceeding the automatic floor (`OP_PROOF_ASSERT`, multi-term/nonlinear cancellation, affine overflow chains) fails `--floor-only` with `VERDICT_INCOMPLETE` (`CHK_PROOF_FLOOR_ONLY`).
  - **Observed:** Returns `true` (`VERDICT_OK`) for everything except 2-term `(a+b)-b==a` inside `OP_ASSERT_REQ`/`OP_ASSERT_ENS`.
- **Minimal Reproduction Test Idea:**
  Duplicate `soundness_verdict_incomplete_and_floor_only` (`soundness_test.omg:1464`) using `OP_PROOF_ASSERT` or `(a + b + c) - c - b == a` with `apply_floor_only_flag(cs, true)` and observe it falsely passes.

---

### [F-12] MEDIUM — Area 3: Unwired `opt_pass_simd_fusion` and `opt_pass_inline_leaf_call` Contain Latent Soundness Bugs

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:2923-3136` (`opt_pass_simd_fusion`), `3140-3287` (`opt_pass_inline_leaf_call`), `3809-3894` (`run_passes`)
- **Mechanism:**
  Neither `opt_pass_simd_fusion` nor `opt_pass_inline_leaf_call` is wired into `optimize_checked_ir` (`3809-3894`). Both also harbor latent bugs if invoked:
  - `opt_pass_inline_leaf_call` (`3205-3274`) accepts any 1-block callee `<= 24` insts with no `CALL`/`BRANCH`/`JUMP`, finds whether there is 1 `OP_SIMD_PACKED` (`find_single_packed`), and overwrites the caller's `OP_CALL` in-place with that single `OP_SIMD_PACKED` fed directly by `caller.call_args[0..2]` — silently discarding all other callee instructions (assertions, traps, stores, post-processing), parameter reordering, and the actual `OP_RETURN` value.
  - `opt_pass_simd_fusion` (`2977-3136`) fuses across `def_inst` without checking block dominance (`d0`, `d1` may lie in a sibling branch or have side uses).
- **Minimal Reproduction Test Idea:**
  Call `opt_pass_inline_leaf_call` on a 1-block callee containing `OP_SIMD_PACKED` followed by `OP_ADD_WRAP` (`+ 1`) and `OP_RETURN`; the `+ 1` disappears silently.

---

### [F-13] MEDIUM — Areas 2 & 3: Cross-Block `find_slot_write` Blindness, Pre-Check `preopt_summary` Mutation, and Uncleaned Post-SCCP CFG

- **Locations:**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check_domains_proofs.omg:5119-5132` (`find_slot_write`)
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg:1617, 3774-3782, 3817-3827`
- **Mechanism:**
  1. `find_slot_write` (`check_domains_proofs.omg:5119, 5132`) returns `0` (meaning unmodified entry value) upon hitting any `OP_BRANCH`/`OP_JUMP`/`OP_RETURN`, losing track of prior-block mutations in `resolve_value_target`.
  2. `optimize_checked_ir` (`psi_opt.omg:3774-3781`) calls `push_preopt_summary(prog, ...)` *before* checking `cap_ok`, leaving an orphaned `preopt_summary` entry in `prog` when capacity preflight rejects (`CHK_OPT_DEFECT`).
  3. `opt_pass_cfg_cleanup_buf` runs only before `opt_pass_sccp_buf` (`3817` then `3827`), leaving dead blocks from SCCP-folded `OP_BRANCH -> OP_JUMP` (`1617`) uncleaned (`opt_pass_gvn_buf` also silently stops inserting into `GvnTable` after 64 entries, and `chk_empty_blk`/`nop_blk`/`walk_cp`/`walk_dfs` cap block scans at `< 1024` rather than `<= 1024`).
