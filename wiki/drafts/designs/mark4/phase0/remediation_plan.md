# Mark IV Phase 0 — Ranked Remediation Plan (P0–P3)

Ordered strictly by epistemic risk first (**stop false measurements and silent failures**), then architectural convergence, then semantic hardening, and only then evaluating whether any cross-stage Mark IV mechanism is still needed.

---

## P0 — Establish Trustworthy Measurements & Eliminate Silent Lies (Immediate)

| Priority | Action | Target Files | Effort Class | Verification Gate |
| --- | --- | --- | --- | --- |
| **P0.1** | Land fail-closed `run_backend_validators` (from Experiment C) and wire `plan.validator_mask` refusal in streaming `link_build` (`S-01`..`S-03`) | `psi-to-native/.../obj_verify.omg`, `cli/live_runner_stream.omg` | Direct fix | `repro1` / `int3` + streaming `--validator` negative test |
| **P0.2** | Land honest `opt_applied = false` on summary-only helpers (from Experiment B) and stop advertising unimplemented native tags 57–58 in `optimization_selection.omg:78` (`S-05`..`S-07`) | `01_select/02/opt.omg`, `02_allocate/04/opt.omg`, `cli/optimization_selection.omg` | Direct fix | `repro2` / `int2` + `--disable-optimization` / Build selection tests |
| **P0.3** | Delete unconditional `prog.ok = true; prog.err_kind = 0;` resets in `prepare_stream_batch_stubs` and `index_batch`, and audit bundled-file error suppression (`S-10`..`S-12`) | `cli/project_loader_stream.omg:2060`, `cli/project_loader.omg:1166,985,1469` | Direct fix | Negative test: cyclic layout / contract overflow must fail closed |
| **P0.4** | Fix `omega packages audit` (`S-25`) — either walk actual directory entries or fail closed as unsupported instead of fabricating a 1-entry `"build.omg"` snapshot | `cli/live_runner_helpers.omg:2578-2624` | Direct fix | Negative test: corrupt extra file in package dir must fail audit |
| **P0.5** | Respect `disable_opt` in streaming `emit_body_with_plan` and `emit_arm64.omg:5636` (`S-08`, `S-09`) | `psi-to-native/driver/driver.omg:67`, `emit_arm64.omg:5636` | Direct fix | Paired `--no-opt` binary diff check on x86-64 and ARM64 |

---

## P1 — Complete Compatible Integrations & Resolve the Two-Codebase Fork

| Priority | Action | Target Files | Effort Class | Verification Gate |
| --- | --- | --- | --- | --- |
| **P1.1** | Fix the 4 verified bugs in `psi_opt.omg`: centralize operand-role iteration (`visit_inst_val_operands` covering `OP_FFMA` + ~30 missing opcodes + `ProofArena` + `old_snap_val`), shift `ir.field_borrows[]` + remap `restored_at` + `ir.formation.entry_end` + `pred > max_tail` in LICM, fix DCE `OP_CAST` decrement | `03_check/07/psi_opt.omg` | Owner-local repair | `repro3` / `repro4` inverted to pass + re-test `TASKS.md` Stage-2 `LoopInvariantScalarMotion` `err=189` |
| **P1.2** | Land Experiment A (`build/settings/optimization_requests.omg` into `product.omg` & `cli/optimization_selection.omg`) and print `OptimizationRollbackReceipt` in `live_runner.omg` | `product.omg`, `cli/optimization_selection.omg`, `cli/live_runner.omg` | Minor interface adaptation (verified in `int1`) | `int1` + CLI rollback receipt output test matching Rust format |
| **P1.3** | Land Experiment B (`emit_body_pipeline_opt_with_stats` wiring `admit_value_ranges` + `optimize_target_ir`) gated by actual Build optimization selections | `psi-to-native/driver/driver.omg`, `cli/standalone.omg`, `cli/stream_project.omg` | Minor interface adaptation (verified in `int2`) | `int2` + `--compare-tests` Psi/native parity |
| **P1.4** | Fix acute `StreamDeclIndex` & loader defects: add `note_overflow` + fix `pstart_op <= 32768` wrap & `16382` off-by-one in `record_trait_ops`; remove unscoped `find_sidx_data_by_hash` / `find_sidx_boundary`; fix `discover_uses` 8 KiB silent cap (`S-15`); retain `DECL_DATA` invariants (`repro6`) | `foundation/program.omg`, `cli/project_loader*.omg` | Owner-local repair | `repro6` inverted + cross-package private collision negative test |
| **P1.5** | Explicit architectural decision on the **1,128 unreachable Rust-mirror packages**: retire the duplicate `06_lowered-program-to-checked-program/` mirror (conflicting discriminants) and dead `ProgramView`/`TokenStreamView` prototypes in `arena_slab.omg`, and adopt a strict no-unreachable-porting rule (every new stage replaces the live path on the same PR) | `source/subsystems/compiler/`, `compiler_pipeline_architecture.md §8` | Governance / cleanup | Package reachability ratchet in `xtask` |
| **P1.6** | Finish `TASKS.md` canonical `PSIART` v4 structural/service emission + wire `authorization.omg` custody into `omega run <file.psi>` (and plan `ModuleCatalogTables -> PsiModule` bridge) | `08_checked-psi-to-published-psi/`, `cli/live_runner_stream.omg` | Representation conversion | Cross-compiler 2×2 saved-Psi gate (`#15195`) |

---

## P2 — Semantic Completeness, Rust Control Repairs & Translation Validation

| Priority | Action | Target Files | Effort Class | Verification Gate |
| --- | --- | --- | --- | --- |
| **P2.1** | Close Stage-06 independent obligation gaps in `source/`: tag `OP_ASSUME` provenance (rejecting forged assumptions like `repro5`) and cross-check lowered `OP_ASSERT_REQ`/`OP_ASSERT_ENS` against declared contract counts | `03_check/06/check*.omg` | Owner-local hardening | `repro5` inverted to fail closed + obligation-omission mutation tests |
| **P2.2** | Close the 5 verified `source-rust/` Stage-06 trust holes (`RecordIndexCompatibility`, `cpu_obligations`, `WholeCollection`, `ExecutableMembership`/`IrrefutableCase`, quotient law completeness), the 2 Rust saved-Psi receiver holes (`operation_validation.rs:727`, cross-catalog calls), and the `guided.rs:1989` clamp panic | `source-rust/.../minted.rs`, `laws.rs`, `operation_validation.rs`, `guided.rs` | Targeted Rust fixes (separate PRs) | Systematic `ObligationKind` fault-injection tests + `saved_psi_calls.py` |
| **P2.3** | Promote Rust's already-written `#[cfg(test)]` `aegraph/byte_replay/correspondence` (`facts.rs` + `literal_transfers.rs`) into `--validator SelectedInstructionCorrespondence` to close the unchecked Stages 05–06 native gap and add real translation validation | `source-rust/.../02_selected-instructions-to-selected-instructions/` | Feature promotion | Same-cost literal swap & exact-arithmetic token mutation tests |
| **P2.4** | Address `source-rust/` cold publication memory/wall-time costs (`P`): remove `elaboration.module.clone()` (`checked_program.rs:224`), stop double-hashing `ObligationEvidenceSeal`, and diagnose 30.5x `scale_joins` publication scaling | `source-rust/.../checked_program.rs`, `obligation_evidence.rs` | Targeted perf work | `mbx xtask bench gate` on `scale_joins` & `source/application` |

---

## P3 — Re-Evaluate Mark IV Only Against Post-P1/P2 Measurements

Only after P0–P2 eliminate false-success stubs, wire compatible modules, and close single-stage obligation/translation-validation holes should the team test whether any **multi-boundary** soundness or invalidation defect remains that genuinely justifies a shared cross-stage framework.
