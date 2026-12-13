# Mark IV Independent Adversarial Expectations Manifest (Pre-Wave 1 Baseline)

**Authored at pinned baseline:** `9d46a15a536` (`work/docs-mark4-rfc`, including Phase 0 Checkpoint 2 experiments A/B/C).  
**Differential Rust control:** Unchanged `worker-82` release binary (`worker-82/target/release/omega.exe`, clean `origin/main` `8c6bed13ff4`), invoked with `OMEGA_LIBRARY_ROOT=C:\Development\Omega\.agents\worktree\worker-92\source\library`.  
**Adversarial test package:** [`source/subsystems/compiler/mark4_adversarial_tests/`](../../../../source/subsystems/compiler/mark4_adversarial_tests/build.omg)  
**Boundary check:** `xtask.exe check-boundary` introduces **0** violations for `source/subsystems/compiler/mark4_adversarial_tests/`.

---

## Independence & Methodology Contract (Area 6)

1. **No implementation peeking for expectations:** Every expected outcome below was derived *before* Wave 1–2 patches from:
   - `wiki/spec/` (governing language, proof, Terminal Psi, package, and build specifications),
   - `wiki/drafts/designs/mark4/{independent_review,facts_and_obligations,transformation_semantics,identity_and_correspondence,representation_lifetimes}.md`, and
   - `wiki/drafts/designs/mark4/phase0/` ground-truth audit.
2. **Fail-closed test assertions:** Unlike `mark4_phase0_repro/` (which asserted the *presence* of baseline bugs so Checkpoint 1 would pass), `mark4_adversarial_tests/` asserts **spec-required behavior**. Therefore:
   - **Positive controls** MUST PASS both at baseline and after Wave 1–2 patches.
   - **Counterexamples / negative controls** targeting unrepaired baseline defects MUST **FAIL** at the `9d46a15a536` baseline (proving the probe is sensitive) and **PASS** after the corresponding Wave 1–2 fix lands without weakening any assertion.
3. **Differential control discipline:** `worker-82` (`source-rust/`) is recorded separately as an independent control, never as an infallible oracle.

---

## 1. Area 1 — Source Identity & Contract Completeness

| Test / Probe | Spec Basis | Positive Control | Adversarial Counterexample | Expected (`source/` Fixed) | Expected (`worker-82` Rust Control) | Baseline `9d46a15a536` Result |
| --- | --- | --- | --- | --- | --- | --- |
| `a1_same_name_cross_package_isolation` | `wiki/spec/packages/review.md#semantic-identity`, `identity_and_correspondence.md` | Same-named `DECL_MACHINE` (`"shared_name"`) and `DECL_DATA` (`"SharedData"`) in pkg 1 vs pkg 2 resolve to distinct slots & contracts | Identical `file_path_hash` across pkg 1 & pkg 2, plus private `DECL_DATA` (`FLAG_PUBLIC == 0`) queried with `require_pub = true`, plus wrong `file_path_hash` | **PASS** | **PASS** (Rust `RetainedDeclaration` / `NominalDeclarationIdentity` preserves full owner + span) | **PASS** (Psi + native `windows_x86_64`) |
| `a1_resident_vs_evicted_contracts` | `wiki/spec/proofs/contracts.md`, `facts_and_obligations.md` | `DECL_MACHINE` `"next"` retains 2 `ContractSpan`s (`requires` + `ensures`) after `reset_program` | `DECL_DATA` `"BoundedVal"` with 1 `CONTRACT_REQUIRES` invariant recorded and `ProgramArena` evicted | **PASS** (currently **FAIL** at baseline: `program.omg:2753` skips `d.kind != DECL_MACHINE`) | **PASS** (Rust retains full `DECL_DATA` invariants without eviction) | **FAIL** (Psi `Trap` / native `-1073741795` — real `DECL_DATA` contract omission bug) |
| `a1_capacity_overflow_fail_closed` | `identity_and_correspondence.md`, `wiki/spec/resources/bounded_input.md` | Valid decl within capacity leaves `overflow_count == 0` | (A) `sidx.count == MAX_STREAM_DECLS - 1`; (B) boundary trait op at `field_count == 16382` needing 3 slots; (C) `param_ty_count == 32769` (`> 32768`) | **PASS** (currently **FAIL** at baseline: `record_trait_ops` omits `note_overflow` and wraps `> 32768` to `0`) | **PASS** (Rust uses growable tables / explicit budgets) | **FAIL** (Psi `Trap` / native `-1073741795` — real capacity overflow wrap bug) |

---

## 2. Area 2 — Checker Soundness & Omitted Obligations

| Test / Probe | Spec Basis | Positive Control | Adversarial Counterexample | Expected (`source/` Fixed) | Expected (`worker-82` Rust Control) | Baseline `9d46a15a536` Result |
| --- | --- | --- | --- | --- | --- | --- |
| `a2_forged_assume_rejected` | `wiki/spec/terminal-psi/fact_validity.md`, `wiki/spec/proofs/contracts.md` | `OP_INDEX_READ` on `[u64; 4]` guarded by real `OP_BRANCH` (`idx < 4`) passes | Unconstrained `idx` + forged `OP_ASSUME(idx < 4)` with 0 machine `requires` | **PASS** (rejects forged `OP_ASSUME`; currently **FAIL** at baseline `repro5`) | **PASS** (Rust `follow_the_lowered_form` rejects unauthenticated assumptions) | **FAIL** (Psi `Trap` / native `-1073741795` — baseline `OP_ASSUME` trust hole) |
| `a2_domain_proof_assert_assume_bypass` | `wiki/spec/proofs/contracts.md`, `fact_validity.md` | Unproven `OP_DOMAIN_ASSERT` -> `CHK_DOMAIN_PREDICATE`; unproven `OP_PROOF_ASSERT` -> `CHK_THEOREM_UNPROVED` | (A) Forged `OP_PROOF_ASSUME` before `OP_PROOF_ASSERT`; (B) forged `OP_ASSUME` before `OP_DOMAIN_ASSERT` | **PASS** (rejects both bypasses; currently **FAIL** at baseline) | **PASS** (Rust rejects unproven assertions/forged assumes) | **FAIL** (Psi `Trap` / native `-1073741795` — baseline proof/domain assume bypass) |
| `a2_omitted_assert_req_ens_rejected` | `wiki/spec/proofs/contracts.md`, `facts_and_obligations.md` | `OP_ASSERT_REQ(99 < 100)` + `OP_CALL` passes; `OP_ASSERT_REQ(100 < 100)` -> `CHK_CALL_PRECOND` | (A) `OP_CALL` to callee with `contract_count == 1` (`req_count == 0`) with `OP_ASSERT_REQ` omitted; (B) machine with `contract_count == 1` (`CONTRACT_ENSURES`) returning with `OP_ASSERT_ENS` omitted | **PASS** (rejects omitted obligations; currently **FAIL** at baseline) | **PASS** (Rust `follow_the_lowered_form` reconstructs caller/callee obligations independently; note 5 residual gaps in `phase0/rust_vs_omega_coverage.md` Concern X) | **FAIL** (Psi `Trap` / native `-1073741795` — baseline omitted `OP_ASSERT_REQ`/`OP_ASSERT_ENS` bug) |
| `a2_uncalled_generic_false_clause` | `wiki/spec/build/validation_subjects.md`, `independent_review.md` Concern X | — | `DECL_MACHINE` with `FLAG_GENERIC_TEMPLATE` (`gparam_count = 1`) and `OP_ASSERT_ENS(0 == 1)` -> must fail `CHK_POSTCOND` | **PASS** | **PASS** (verified via `cli_09`: `worker-82` rejects uncalled generic with `EXIT=1`) | **PASS** (Psi + native `windows_x86_64`) |
| `a2_branch_join_partial_field_write_and_alias` | `fact_validity.md#mutation-and-current-storage-facts`, `facts_and_obligations.md` | Writing `a.x` in both arms of `OP_BRANCH` preserves disjoint sibling `a.y == 7` at join | (A) Asserting stale `a.x < 10` at join fails (`a.x` is `[20, 30]`); (B) writing `r.x = 99` via `@mutable a` (`OP_DEREF_FIELD_WRITE`) invalidates `a.x == 5` | **PASS** | **PASS** | **FAIL** (Psi `Trap` / native `-1073741795` — Pos control & Neg A pass, **Neg B fails**: `check_machine` accepts stale `a.x == 5` and rejects `a.x == 99` after `OP_DEREF_FIELD_WRITE`) |
| `a2_proof_step_budget_exhaustion` | `fact_validity.md`, `independent_review.md` Concern J | `OP_KERNEL_CONVERT` with 10 steps in 100 budget passes | `OP_KERNEL_CONVERT` with 2000 steps in 1024 budget rejects with `CHK_KERNEL_STEP_CEILING` (distinct from `CHK_THEOREM_UNPROVED`), never accepts | **PASS** | **PASS** (`Incomplete` / `GoalStepsExhausted` distinct from `Rejected`) | **PASS** (Psi + native `windows_x86_64`) |

---

## 3. Area 3 — Transformation Legality & Behavioral Equivalence

| Test / Probe | Spec Basis | Positive Control | Adversarial Counterexample | Expected (`source/` Fixed) | Expected (`worker-82` Rust Control) | Baseline `9d46a15a536` Result |
| --- | --- | --- | --- | --- | --- | --- |
| `a3_gvn_dce_ffma_select_cast` | `wiki/spec/build/optimizations.md`, `transformation_semantics.md` | GVN eliminates duplicate `OP_ADD_WRAP` | (A) `OP_FFMA(dup, dup, dup)` must relocate `arg0`, `arg1`, and `imm`; (B) `OP_SELECT(dup_c, dup_t, dup_f)` relocates all 3; (C) dead `OP_CAST` with `arg1 == live_val_id` under `opt_pass_dead_pure_buf` must NOT decrement `uses[live_val]` | **PASS** (currently **FAIL** at baseline: `psi_opt.omg` omits `OP_FFMA.arg0/arg1` and decrements `OP_CAST.arg1`) | **PASS** (Rust `map_scalar_uses` covers all operand roles) | **FAIL** (Psi `Trap` / native `-1073741795` — baseline `psi_opt.omg` GVN/DCE operand bugs) |
| `a3_licm_field_borrows_and_guard` | `transformation_semantics.md`, `independent_review.md` Concern T | Pure `OP_ADD_WRAP` in loop header hoists cleanly | (A) Hoisting past `OP_BORROW` shifts `ir.field_borrows[4]` to slot `5`; (B) `OP_DIV_TRAP` in guarded loop body MUST NOT hoist into preheader before guard | **PASS** (currently **FAIL** at baseline: `psi_opt.omg` desyncs `field_borrows[]`) | **PASS** (Rust uses `hoist_protections` and explicit parallel tables) | **FAIL** (Psi `Trap` / native `-1073741795` — baseline `psi_opt.omg` LICM `field_borrows` / guard bug) |
| `a3_value_corrupting_rewrite_detection` | `optimizations.md`, `independent_review.md` IV-E | Stage-06 `check_machine` accepts `10 +% 1` | Corrupted rewrite `10 +% 2` ALSO passes Stage-06 `check_machine`; independent `opt_pass_sccp_buf` equivalence check detects `11 != 12` | **PASS** (demonstrates Stage-06 alone is insufficient without behavioral equivalence) | **PASS** (same principle; Rust `aegraph/byte_replay` is `#[cfg(test)]`-only for Stages 05–06) | **PASS** (Psi + native `windows_x86_64`) |
| `a3_mid_edit_capacity_rollback` | `transformation_semantics.md` | — | Unsupported edit (`contract_group_count = 1`) leaves all block indices, insts, and `vals[].def_inst` untouched with 0 partial mutation | **PASS** | **PASS** | **PASS** (Psi + native `windows_x86_64`) |
| `a3_loop_edge_progress_invalidation` | `independent_review.md` Concern G | 2-node SCC (`1 -> 2` `EDGE_STRICT`, `2 -> 1` `EDGE_PRESERVE`) passes `verify_program_termination` | Mutating edge `1 -> 2` to `EDGE_PRESERVE` invalidates prior verdict and rejects with `CHK_TERM_NO_DECREASE` | **PASS** | **PASS** | **PASS** (Psi + native `windows_x86_64`) |

---

## 4. Area 4 — Native Execution, Validator Integrity & CLI Surfaces

### 4A. In-Process Native & Saved Psi Tests (`area4_native_validator_test.omg`)

| Test / Probe | Spec Basis | Positive Control | Adversarial Counterexample | Expected (`source/` Fixed) | Expected (`worker-82` Rust Control) | Baseline `9d46a15a536` Result |
| --- | --- | --- | --- | --- | --- | --- |
| `a4_equal_cost_literal_swap` | `independent_review.md` Concern V | Const `42` and `43` emit equal-length native x86-64 sequences | Independent byte scan catches `0x2A` vs `0x2B` immediate difference despite identical code size | **PASS** | **PASS** (native codegen emits `42` vs `43` deterministically) | **PASS** (Psi + native `windows_x86_64`) |
| `a4_val_fail_closed_negative_bytes` | `optimizations.md`, `machine_state_evidence.md` | Valid ELF64 passes `VAL_PUBLISHED_OBJECT` | 0-byte, 16-byte truncated, corrupt magic, wrong-arch (`ARM64` vs `x86_64`), and unprovided/unimplemented `VAL_*` bits `1..=5` all fail closed (`!= CHK_OK`) | **PASS** (already passes at `9d46a15a536` via Experiment C `1bc60458de2`) | **PASS** (Rust `TargetOperationCorrespondence` & `FixedFrameCorrespondence` are real; Stages 05–06 `aegraph` remains `#[cfg(test)]`-only) | **PASS** (Psi + native `windows_x86_64`) |
| `a4_no_opt_binary_diff_check` | `optimizations.md`, `phase0/stub_and_false_success_inventory.md` (`S-08`) | `disable_opt = false` rewrites `x * 8 -> x << 3` | `disable_opt = true` leaves `OP_MUL_TRAP` and emits bytewise-different native x86-64 code | **PASS** (Experiment B `1bc60458de2`; note `emit_body_with_plan` in `driver.omg:69` still hardcodes `false`) | **PASS** | **PASS** (Psi + native `windows_x86_64`) |
| `a4_saved_psi_corrupt_and_custody` | `wiki/spec/terminal-psi/product.md`, `independent_review.md` Concern R | Valid `PSIART` v4 encodes, decodes (`ENV_OK`), and passes `scalar_inspection::read` | (A) Trailing byte -> `ENV_TRAILING_BYTES` + `RecordRefusal`; (B) corrupted magic -> `ENV_INVALID_MAGIC`; (C) dangling `CallableEntry` (`id = 999`) rejected at publish or `scalar_inspection::read`, and corrupted semantic payload rejected by `scalar_inspection::read`; (D) missing/zero custody grant -> `TRUST_ERR_PRODUCER_REQUIRED`, swapped digest -> `TRUST_ERR_ARTIFACT_MISMATCH` | **PASS** | **PASS** (note 2 residual Rust gaps in `phase0/rust_vs_omega_coverage.md` Concern R) | **PASS** (Psi + native `windows_x86_64`; note `publish_canonical_psiart_v4` permits emitting `id = 999` and receiver `scalar_inspection::read` rejects it) |

### 4B. CLI Adversarial Fixtures (`fixtures/cli/`)

| Fixture & Invocation | Phase 0 Ref | Spec Expected Outcome | Observed `worker-82` Rust Control (`9d46a15a536` run) | Expected Hosted `source/` CLI (Pre-Fix vs Post-Fix) |
| --- | --- | --- | --- | --- |
| `cli_01_use_past_8kib`: `omega run main_pos.omg` vs `omega run main.omg` | `S-15` | Both compile and exit `0` (`use` after 8 KiB still discovered) | **PASS** (`main_pos.omg` `EXIT=0`; `main.omg` `EXIT=0`) | Pre-fix: **FAIL** (`discover_uses` caps lexing at 8,192 B); Post-fix: **PASS** |
| `cli_02_excl_targets_over_16`: `omega build build.omg` | `S-17` | Reject (`EXIT != 0`, service #18 `Svc18` excluded) | **PASS** (`EXIT=1`: `behavior exclusion violated: service Svc18 is reachable`) | Pre-fix: **FAIL** (`merge_excl_targets` drops targets >= 16); Post-fix: **PASS** |
| `cli_03_batch_manifest_513b`: `omega batch-check manifest_513b.txt` | `S-18` | Handle full >512 B path (`ok=1 fail=0`) or fail closed (`EXIT != 0`), never silent truncation | **N/A (`EXIT=64`)** — `batch-check` is a hosted-CLI-only subcommand (`SCMD_BATCH_CHECK`), not in Rust CLI | Pre-fix: **FAIL** (silently drops/truncates >512 B lines); Post-fix: **PASS** |
| `cli_04_malformed_dep_build`: `omega --check build.omg` | `S-13` | Reject (`EXIT != 0`, malformed `dep/build.omg`) | **PASS** (`EXIT=1`: `expected identifier, found punctuation {` at `dep/build.omg:2:16`) | Pre-fix: **FAIL** (`apply_dep_cfg` ignores parse failure & discards `_rc`); Post-fix: **PASS** |
| `cli_05_packages_audit_corrupt`: `omega packages audit --project .` | `S-25` | Reject (`EXIT != 0`, reports `corrupt_extra.omg`) | **PASS** (`EXIT=1`: `checked compilation failed ... corrupt_extra.omg:7:9`) | Pre-fix: **FAIL** (fabricates 1-entry `"build.omg"` `SnapTree`); Post-fix: **PASS** |
| `cli_06_allow_network_and_keep`: `omega run --keep main_pure.omg`; `omega build --allow Network build.omg` | `S-28` | `--keep` retains build dir (`EXIT=0`); `--allow Network` honored | **PASS** (`EXIT=0`, `build dir kept: ...`; `EXIT=0` with `build --allow Network`) | Pre-fix: **FAIL** (flags parsed then discarded); Post-fix: **PASS** |
| `cli_07_streaming_validator`: `omega --validator TargetOperationCorrespondence build.omg` | `S-03` | Runs validator & reports result (or fails closed if unprovided) | **PASS** (`EXIT=0`, prints `stage validator TargetOperationCorrespondence ... passed`) | Pre-fix: **FAIL** (streaming `link_build` ignores `plan.validator_mask`); Post-fix: **PASS** |
| `cli_08_saved_psi_corrupt`: `--emit-psi`, `psi inspect --artifact`, `omega run` | `R`, `W` | Valid `.psi` inspects & runs (`EXIT=0`); corrupt `PSIART` rejects (`EXIT != 0`) | **PASS** (`EMIT=0`, `INSPECT_OK=0`, `RUN_OK=0`, `INSPECT_BAD=1 Envelope(InvalidMagic)`, `RUN_BAD=200`) | Pre-fix: `omega run <file.psi>` bypasses `PSIART` v4 custody; Post-fix: **PASS** |
| `cli_09_uncalled_generic_false`: `omega --check build.omg` | `X` | Reject (`EXIT != 0`, checks uncalled generic `ensures`) | **PASS** (`EXIT=1`: `cannot prove ensures contract for exit from uncalled_bad_generic`) | Post-fix: **PASS** |

---

## 5. Area 5 — Memory Lifetime & Capacity Bounds

| Test / Probe | Spec Basis | Positive Control | Adversarial Counterexample | Expected (`source/` Fixed) | Expected (`worker-82` Rust Control) | Baseline `9d46a15a536` Result |
| --- | --- | --- | --- | --- | --- | --- |
| `a5_double_eviction_slot_reuse_stale_lookup` | `representation_lifetimes.md#adversarial-release-test` | Evict A & B, reuse slot 1 for C; A still resolves with 2 contracts & 1 param | Stale lookup `(3, 33, hash("helper"))` and `(1, 11, hash("third_fn"))` return `0`; capacity exhaustion preserves A and increments `overflow_count` | **PASS** | **PASS** | **PASS** (Psi + native `windows_x86_64`) |
| `a5_stream_decl_bounds` | `representation_lifetimes.md`, `wiki/spec/resources/bounded_input.md` | Filling `MAX_STREAM_CONTRACTS` exactly succeeds with `overflow_count == 0` | Exceeding `MAX_STREAM_CONTRACTS`, `MAX_STREAM_PARAMS`, or `MAX_STREAM_FIELDS` sets `overflow_count > 0` without wrap or panic | **PASS** | **PASS** | **PASS** (Psi + native `windows_x86_64`) |

---

## 6. Baseline Execution Record (`9d46a15a536`)

- **Boundary Check:**
  ```powershell
  C:\Development\Omega\target\debug\xtask.exe check-boundary | Select-String "mark4"
  ```
  - Result: **0 violations** (`Select-String` returned empty match, exit `1` from filter; `xtask.exe check-boundary` introduces no violations for `source/subsystems/compiler/mark4_adversarial_tests/`).
- **Test Suite Command:**
  ```powershell
  $env:OMEGA_LIBRARY_ROOT = "C:\Development\Omega\.agents\worktree\worker-92\source\library"
  C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --tests C:\Development\Omega\.agents\worktree\worker-92\source\subsystems\compiler\mark4_adversarial_tests\build.omg
  ```
- **Suite Outcome (`task-487`):** `EXIT=1`, duration `2m9s`, `20/20` tests scheduled and executed on both **Psi interpreter** and **native `windows_x86_64`** (100% agreement between Psi and native across all 20 tests):
  - **12 PASSED (Psi interpreter + native `windows_x86_64`):**
    - `a1_same_name_cross_package_isolation`
    - `a2_proof_step_budget_exhaustion`, `a2_uncalled_generic_false_clause`
    - `a3_loop_edge_progress_invalidation`, `a3_mid_edit_capacity_rollback`, `a3_value_corrupting_rewrite_detection`
    - `a4_equal_cost_literal_swap`, `a4_no_opt_binary_diff_check`, `a4_saved_psi_corrupt_and_custody`, `a4_val_fail_closed_negative_bytes`
    - `a5_double_eviction_slot_reuse_stale_lookup`, `a5_stream_decl_bounds`
  - **8 FAILED (Psi `Trap` + native `-1073741795`) — all 8 expose real unrepaired defects on baseline `9d46a15a536`:**
    1. `a1_resident_vs_evicted_contracts` (`program.omg:2753` skips `DECL_DATA` contracts)
    2. `a1_capacity_overflow_fail_closed` (`program.omg:2522,2721,2725` omits `note_overflow` on trait-op capacity boundary and wraps `> 32768`)
    3. `a2_forged_assume_rejected` (unauthenticated `OP_ASSUME` trust bypass)
    4. `a2_domain_proof_assert_assume_bypass` (forged `OP_PROOF_ASSUME` / `OP_ASSUME` bypasses `OP_PROOF_ASSERT` / `OP_DOMAIN_ASSERT`)
    5. `a2_omitted_assert_req_ens_rejected` (omitted `OP_ASSERT_REQ` / `OP_ASSERT_ENS` silently accepted when `contract_count == 1`)
    6. `a2_branch_join_partial_field_write_and_alias` (Positive control & Neg A pass in isolated checks, while Neg B fails: `check_machine` accepts stale `a.x == 5` and rejects `a.x == 99` after `OP_DEREF_FIELD_WRITE` through `@mutable a`)
    7. `a3_gvn_dce_ffma_select_cast` (`psi_opt.omg` omits `OP_FFMA` `arg0`/`arg1` relocation in GVN and decrements `uses[arg1]` on dead `OP_CAST`)
    8. `a3_licm_field_borrows_and_guard` (`psi_opt.omg` LICM shifts `OP_BORROW` without updating `field_borrows[]` and/or hoists `OP_DIV_TRAP` before guard)
