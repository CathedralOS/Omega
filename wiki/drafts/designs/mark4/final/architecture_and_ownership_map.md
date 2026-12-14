# Mark IV Final Architecture and Ownership Map

**Worktree:** `C:\Development\Omega\.agents\worktree\worker-92` (`work/docs-mark4-rfc`)  
**Audited Baselines & Checkpoints:**
- **Phase 0 Baseline:** `9d46a15a536` (`f9eac5c732d` + Phase 0 repro/docs)
- **Wave 1–2 Convergence Commit:** `cfa113d07ad` (`omega: converge compiler pipeline and land Mark IV Wave 1-2 repairs`)
- **Wave 3 Independent Reviews & Strategy Evaluation:** `review_6a_frontend_soundness.md`, `review_6b_native_methodology.md`, `STRATEGY_BC_EVALUATION.md`
- **Wave 4 Live Tree:** uncommitted Wave 4 fixes in `worker-92` across `foundation/`, `psi/`, `source-to-psi/`, `psi-to-native/`, and `source/application/cli/` (verified by static file inspection; pending Wave 5 rebuild and live CLI probes)
- **Reference Differential Oracle:** `source-rust/subsystems/compiler/` (`158` Cargo crates) and `wiki/spec/`

---

## 1. Executive Summary: Convergence, Conservation & Strategy B vs. C

### 1.1 Pipeline Convergence & Capability Conservation
Across the Mark IV convergence campaign (`capability_conservation_matrix.md`), the Omega compiler tree under `source/subsystems/compiler/` shrank from **`1,174` `build.omg` packages (`5,176` `.omg` files)** on the Phase 1 live tree (`1,163` tracked at `9d46a15a536` + `11` adversarial test packages) to **`148` tracked `build.omg` packages (`983` `.omg` files)** at `cfa113d07ad` (verified in `worker-92` via `git ls-files source/subsystems/compiler`; `2` additional untracked `mark4_bench/` manifests exist on disk).

- **Retired packages:** **`1,026`** disconnected Rust-mirror `build.omg` packages (`4,204` deleted `.omg` files, `4,193` net `.omg` reduction).
- **Capabilities lost by retirement:** **`0`** active production or test capabilities lost (`0` callers in `product.omg`, `main.omg`, all `18` `self_tests/*.omg`, all `24` imported compiler `build.omg --tests`, and all `20` `source/application/tests/*.py` harnesses).
- **Remaining `148` tracked compiler packages (`PHASE2_REACHABILITY_AFTER.txt`):** `24` imported by `source/application/product.omg` (`+11` external roots = `35` transitive `build.omg` roots), `12` reached via relative `use` from `main.omg`, `2` reached only via subsystem `--tests`, `12` Mark IV research/adversarial packages (`1 mark4_phase0_repro`, `11 mark4_adversarial_tests`), and **`98` non-Mark IV unreachable packages** (`70` classified `Retire`, `24` classified `Integrate`, `4` classified `Research-only`).

### 1.2 Strategy B vs. Strategy C Empirical Verdicts
Strategy A (`9d46a15a536`), Strategy B (owner-local repairs + mandatory full Stage-06 replay at `cfa113d07ad`), and Strategy C (`C1` / `C2` / `C3` + shared `psi.omg` opcode metadata) were evaluated empirically (`STRATEGY_BC_EVALUATION.md`):

| Mechanism | Verdict | Empirical Basis & Wave 4 Disposition |
| --- | --- | --- |
| **C1: Shared Scoped Declaration Identity & Complete Eviction Header** | **GO (Targeted C1)** | Strategy B (`StreamDeclSummary`) passed single-file `generics_heavy`, but failed `100%` of live evicted (`>294,913 B`) probes with `>2` `DECL_DATA` type params (`Triple<A,B,C>`) and *every* evicted generic `DECL_MACHINE` (`err=25: generic argument arity mismatch`). **Wave 4 implemented Targeted C1** in `foundation/program.omg`, `program_tables.omg`, `program_ops.omg`, `cli/project_loader_deps.omg`, and `cli/project_loader_stream.omg` (`StreamGenericParam`, `record_stream_gparams`, `push_stub_gparams_from_sidx`, retained `tpl_body_start`/`tpl_body_len` + `tpl_ret_*`, `synth_generic_stub_spans` up to `16` gparams, and `insert_one` overflow rollback). |
| **C2: Typed Edit-Map (`PsiEditMap`) & Selective Invalidation** | **NO-GO** | Full Stage-06 replay (`recheck_opt_ir_prov`) + `7` `psi_opt` passes + native `admit_value_ranges`/`optimize_target_ir` measured **`+0.64 ms` median (`+9.8%`, `6.50 ms -> 7.14 ms`)** on 13-machine `c2_bench` and **`~1–2 ms`** on 315 KiB streaming while shrinking code **`-53.5%`** (`2,028 B -> 943 B`). Selective invalidation adds soundness risk across `psi_opt.omg` for `<2 ms` gain. **Strategy B's mandatory full Stage-06 replay is retained.** |
| **C3: Cross-Stage Native Correspondence Witness** | **GO (Targeted C3 + CLI Wiring Fix)** | Strategy B's `validate_hosted_with_body` (`live_runner_policy.omg`) previously reconstructed a throwaway `RegAllocPlan` on only the last declaration, skipping `optimize_target_ir`, while `verify_body.omg` had tautological frame alignment and skipped x86-64 frames / ARM64 upper-48-bit constants. **Wave 4 implemented Targeted C3**: `NativeCorrespRecord` (`output_buffer.omg:68-109`) populated in `emit.omg`/`emit_arm64.omg`, per-body validation in `driver.omg:272-283`, accumulated verification in `obj_verify.omg:1675-1805` & `live_runner_policy.omg:3343-3381`, and real x86-64/ARM64 frame + 64-bit constant + GPR/opcode verification in `verify_body.omg:332-1443`. |
| **Shared `psi.omg` Opcode Metadata** | **GO** | `review_6a` (`F-03`, `F-09`) showed duplicated opcode tables in `psi_opt.omg` missed `OP_CALL_INDIRECT`, `OP_SIMD_STORE`, `OP_QUOTIENT_PROJECT`, and polymorphic `PlaceId`/`ValId` slots (`OP_RECAST`, `OP_ATOMIC_*`). **Wave 4 centralized opcode metadata (`0..=180`) in `psi/psi.omg:4236-4468`** (`simd_packed_is_valid_pure`, `pure_value_op_arity`, `inst_arg0_uses_val`, `machine_inst_arg0_uses_val`, `inst_arg1_uses_val`, `inst_imm_val0/1`, `op_clobbers_memory_or_aliases`, `inst_can_trap`, `op_is_pure_value_op`, `op_is_dce_eliminable_inst`, `op_is_gvn_eligible_inst`, `op_is_commutative`). |

---

## 2. Authoritative Representation & Owner Module Map (7 R2 Priority Areas)

### Priority Area 1 — Checker Consolidation (3 Competing Checkers -> 1)
- **Authoritative Owner:** `source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/check.omg` (and sibling modules `check_arith.omg`, `check_branch.omg`, `check_calls.omg`, `check_cfg.omg`, `check_crash_guards.omg`, `check_domains_proofs.omg`, `check_intervals.omg`, `check_memory_ops.omg`, `check_ownership.omg`, `check_places.omg`, `check_relations.omg`, `check_runtime_ops.omg`, `bounded_proof.omg`, `private_progress.omg`, `sync_extract.omg`).
- **Authoritative Shared State (`compiler_foundation`):** `source/subsystems/compiler/foundation/check_state.omg` (`CheckState`, `AssemblyProgress`, `LocalProgress`, `OrderEvidence`, and canonical `CHK_*` verdict codes `0..=246`).
- **CLI Floor & Build Contract Bridge:** `source/application/cli/build_checks.omg` (`check_floor_only_machine` delegating to `bounded_proof.omg:check_floor_only_machine`, `check_hosted_program_entry_params`, `check_build_source_borrow_mutability`).
- **Classification & Status:**
  - **`Retain`:** `06_lowered-psi-to-checked-psi/check*.omg` + `foundation/check_state.omg` + `math-kernel/` (`whnf.omg`, `typing.omg`, etc.).
  - **`Consolidate`:** `bounded_proof.omg` (retained inside `source-to-psi` for `cli/build_checks.omg` and `self_tests/pkg_exact_math_txn_test.omg`) + Wave 4 hardening in `check_domains_proofs.omg` (`assume_has_provenance:3711`, `proof_assume_has_provenance:8905`, `check_assert_inst:4692`, `check_deref_field_write_inst:1719`), `check_arith.omg`, `check_calls.omg`, `check_cfg.omg`, `check_places.omg`, `check_runtime_ops.omg`, `check_intervals.omg`.
  - **`Retire` (Done in `cfa113d07ad`):** Competing `06_lowered-program-to-checked-program/` (`6` pkgs, conflicting `REASON_UNSUPPORTED=1u8` vs `0u8`), `07_checked-program-to-psi/` (`11` pkgs), and `31` nested `06_lowered-psi-to-checked-psi/*` mirror subpackages.

### Priority Area 2 — `ProgramArena` & Streamed Declarations
- **Authoritative Owner:** `source/subsystems/compiler/foundation/` — specifically:
  - `program.omg` (`ProgramArena`, `StreamDeclIndex`, `insert_one` with Wave 4 C1 `record_stream_gparams` and full sub-table rollback at `:3555-3576`).
  - `program_ops.omg` (`fail_program`, `stream_decl_refresh_data`, `fnv1a_span32`, `resolve_pkg_dep`, `foreign_binding_requirement`, `ProgressHeader`/`ProgressImage`).
  - `program_tables.omg` (`Decl`, `GenericParam`, `Member`, `Variant`, `ProviderTable`, `StreamDeclSummary`, `StreamGenericParam`, `StreamFieldSummary`, `TermTable`, `CHK_*` import/M19/M20 codes).
  - `arena_slab.omg` (`ExtentLedger`, `OutputView`, `ImageView`).
- **Classification & Status:**
  - **`Retain`:** `foundation/program*.omg`, `foundation/arena_slab.omg` (`OutputView`/`ImageView`/`ExtentLedger`), and all `13` tested foundation sub-libraries (`check-site`, `compiler-identity`, `declaration-identity`, `declaration-scope`, `graphs`, `language-core`, `measurements`, `numeric-literals`, `numerics`, `optimization-selections`, `semantic-records`, `source-provenance`, `worker-budget`).
  - **`Retire` (Done in `cfa113d07ad`):** Dead `ProgramView` and `TokenStreamView` hash-only prototypes removed from `arena_slab.omg` (`self_tests/scaling_slabs_test.omg` migrated in the same checkpoint).

### Priority Area 3 — Source Identity, Streaming Ingestion & Generic Specialization
- **Authoritative Frontend Owners (`source-to-psi`):**
  - `00_ingest/00_source-bytes-to-token-stream/` (`cursor.omg`, `simd_scan.omg`, `fast_tables.omg`, `parallel_lex.omg`, `literals/`).
  - `00_ingest/01_token-stream-to-parsed-program/` (`index.omg`, `index_core.omg`, `index_types.omg`, `index_layouts.omg`, `index_decls.omg`, `index_contracts.omg`, `integer_constants.omg`).
  - `02_lower/05_prepared-program-to-lowered-psi/` (`34` flat modules: `lower.omg`, `lower_core.omg`, `lower_pratt.omg`, `lower_contracts.omg`, `lower_calls.omg`, `lower_resources.omg`, `lower_quotient.omg`, `lower_rank.omg`, `lower_asm.omg`, `plan_eval.omg`, `projected_writes.omg`, etc.).
  - `representations/` (`custody/` imported, `prepared-source/` relative-`use`, root `mono*.omg`, `ingest.omg`, `layout.omg`, `content_projection.omg`, `finite_family_prepare.omg`).
- **Authoritative CLI Loader Owners (`source/application/cli/`):**
  - `project_loader.omg` (`discover_uses`, Wave 4 `stream_all_uses:623-911` fixing the `64 KiB` streaming read cap, `topo_scan_loop`, `scan_one`, `scan_one_stream`).
  - `project_loader_pool.omg` (`ProjectPool`, `STREAM_BASE`, `append_uses_from_tokens:1709-1760` supporting `256` uses with `overflowed` fail-closed).
  - `project_loader_deps.omg` (`materialize_stream_stubs_for_file_ex`, Wave 4 C1 `push_stub_gparams_from_sidx:3028-3062` + `push_single_stub_decl:3236-3420` preserving `tpl_body_start`/`tpl_body_len` and `gparam_count <= 16`).
  - `project_loader_stream.omg` (`retain_stream_declarations`, `synth_generic_stub_spans:1876-2286`, `prepare_stream_batch_stubs:2288-2321` propagating `sidx.overflow_count != 0` via `pool_fail`).
- **Classification & Status:**
  - **`Retain` + Targeted C1 `Integrate`:** Active 2-pass direct frontend (`00_ingest/00..01`, `02_lower/05` flat files, `representations/mono*`) + CLI `project_loader*.omg` + Wave 4 Targeted C1 generics across eviction.
  - **`Retire`:**
    - *Retired in `cfa113d07ad`:* `00_ingest/02_parsed-program-to-resolved-program/` (`30` pkgs), `01_analyze/03..04/` (`38` pkgs), `02_lower/05/*` nested subpkgs (`82` pkgs), `source-to-psi/driver/*` subpkgs (`28` pkgs), `compile_time_invocations/*` (`23` pkgs), `110` `HandleKey` `symbol-resolved-trees`/`typed-trees` mirror subpkgs, plus `evaluation-receipts/accounting.omg` (`0`-caller mirror; git restore coordinate recorded in `capability_conservation_matrix.md`).
    - *Remaining in `worker-92` classified `Retire` (`44` pkgs):* `27` unreachable subpackages under `00_ingest/` (`3` in `00/`, `24` nested parser subpkgs under `01_token-stream-to-parsed-program/`) and `17` unreachable `HandleKey` / AST / HIR / TIR mirror subpackages under `source-to-psi/representations/`.

### Priority Area 4 — Build Planning, Optimization Policy & Receipts
- **Authoritative Owners:**
  - `source/subsystems/compiler/build/settings/` (`normalized_settings.omg`, `optimization_requests.omg`, `settings_extract.omg`) — wired via `product.omg:71`.
  - `source/subsystems/compiler/build/planning/` (`authority_and_demand.omg`, `observations.omg`, `registered_tests.omg`) and `build/inputs/{anonymous-owner,build-declarations-and-library,trees}` — wired via `product.omg:44,67-70`.
  - `source/application/cli/optimization_selection.omg` (`settle_rollback`, `format_rollback_receipt`, `named_rule`, `psi_passes`, `remainder_mask`, `thread_direct_branches`, `elide_fallthrough_jumps`, `unsupported_arm64_rule`, `supported`, `native_opt_disabled`).
  - `source/application/cli/command_spec.omg` (`SpecCliPlan`, `parse_spec_cli`, `route_command`, `validate_plan_constraints`, `cli_verify_saved_psi`, `cli_run_psi_batch`).
  - `source/application/cli/live_runner.omg`, `live_runner_policy.omg`, `live_runner_stream.omg`, `live_runner_helpers.omg`, `standalone.omg`.
- **Classification & Status:**
  - **`Retain` & `Integrate`:** `build/settings` + `cli/optimization_selection.omg` (`supported()` retains bit 55 `OPT_UNSIGNED_POWER_OF_TWO_REMAINDER_MASK`, bits 52–53 x86 branch rules, and Psi bits `1..=6` + `LICM`; tags 57–58 removed atomically with `product.omg`). Wave 4 (`live_runner.omg:829`, `live_runner_policy.omg:2810`, `optimization_selection.omg:105-111`) separates `native_opt_disabled(requested_disabled)` from `disable_opt_mask` (Psi bits), fixing `--stats` and single-rule native rollback conflation.
  - **`Retire`:** `5` build subpackages (`build-time`, `model`, `project-build`, `publication`, `build` root) retired in `cfa113d07ad`; `22` remaining duplicate `build/inputs/*` (`17`) + `build/planning/*` (`5`) subpackages in `worker-92` classified `Retire`.

### Priority Area 5 — Provider Admission, Authority & Coroutine Build Runtime
- **Current Live Owners:** `cli/live_runner_policy.omg` + `cli/live_runner_helpers.omg` + `cli/build_checks.omg` + `cli/standalone_build.omg` + `cli/command_spec.omg`.
- **Unwired Canonical Owners (`22` `Integrate` packages remaining in `worker-92`):**
  - `build/providers/` (`4` pkgs: `acceptance.omg` with `AcceptedSemanticBinding` & 32-byte schema digests, `closure_recovery.omg`, `settled_roster.omg`).
  - `build/evaluation/` (`11` pkgs: coroutine `activation`, `admission`, `authority/{consent,filesystem,program}`, `host/{bindings/*,requests,results}`, `result`).
  - `build/inputs/` (`7` runtime custody/launch pkgs: `build/inputs`, `build-execution-inputs`, `completed-outputs`, `output_custody_and_obligations`, `package-compilation-inputs`, `program-launch`, `provider_and_native_bindings`).
- **Classification & Status:** **`Unresolved` (Structural Redesign) / `Integrate`**: Full coroutine `ActivationStepTransition` and 32-byte cryptographic provider schema digests are not yet wired into `product.omg`. In the interim, the live CLI (`live_runner_helpers.omg:1734-1759` `check_unsupported_runtime_flags`, `live_runner_policy.omg:3357-3372`) fails closed on unsupported runtime containment flags (`--allow Network`, `--program*`, `--keep`) and missing provider/install tables (`bits 1..=3`) rather than silently dropping them.

### Priority Area 6 — Canonical Psi Publication, Custody & Contained Execution
- **Authoritative Owners (Producer & Codec):**
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-psi-to-checked-psi/psi_opt.omg` (`optimize_checked_ir`, using shared `psi.omg` opcode metadata in Wave 4).
  - `source/subsystems/compiler/source-to-psi/pipeline/03_check/08_checked-psi-to-published-psi/` (`publish.omg`, `canonical_module.omg`, `canonical_publish.omg`).
  - `source/subsystems/compiler/psi/psi.omg` (`TerminalMachine`, `Inst`, `Block`, canonical opcode metadata `:4236-4468`).
  - `source/subsystems/compiler/psi/artifact/` (`authorization/authorization.omg`, `codec/{closed_module.omg,inspection_records.omg,scalar_inspection.omg}`, `publication/`, `wire/*`, `callable-encoding/`, `declaration-encoding/`, `optimization-selections/`).
- **Authoritative CLI Bridge (Psi/Omega Firewall Compliant):**
  - `source/application/cli/saved_psi_inspection.omg` (`read_with_custody:77-167`, calling `cli_verify_saved_psi` *before* `classify`).
  - `source/application/cli/saved_psi_run.omg` (`admit_canonical_custody:50-134`, `load_and_prepare_saved_psi_with_custody:154-306`, `lower_scalar_program_to_psi_module:308+`).
  - `source/application/cli/live_runner_policy.omg` (`os_exec_psi_module_with_host:2075-2119`, `psi_host_caps_for_input` enforcing `HOST_CAP_CONTAINED_PSI` on untrusted `.psi`, `os_publish_loaded_psi:2453+`).
- **Classification & Status:**
  - **`Retain` & `Integrate`:** `psi/artifact/authorization` wired into `product.omg:79` in `cfa113d07ad`. Wave 4 closes `CRITICAL-3` by verifying `--trusted-artifact` and real `byte_count` in `read_with_custody`, refusing legacy raw `PSITERM\0` in `load_and_prepare_saved_psi_with_custody:197-200`, validating real `artifact_digest` in `admit_canonical_custody`, and restricting host capabilities to `HOST_CAP_CONTAINED_PSI` when untrusted.
  - **`Unresolved` / Partial Coverage:** `03_check/08/canonical_module.omg` emits `PSIART` v4 only for the scalar subset (`generics_heavy` fails closed with `"checked program exceeds the supported portable Psi profile"`). `3` `03_check/08/{build_companions,provider_supply,selection_questions}` packages remain `Research-only` (and `psi/semantics/proofs/bounded` `1` pkg remains `Integrate` for Stage 06 rules).
  - **`Retire`:** `294` `psi/*` mirror packages (`42` `psi/artifact/*`, `252` `psi/semantics/*`, `30` `psi/types..scalars/*`, `6` `psi/identities/*`, `4` `psi/machines/*`, `2` `psi/layouts/*`) retired in `cfa113d07ad`; `4` `03_check/08/` duplicate mirrors remain classified `Retire`.

### Priority Area 7 — Native Optimization, Correspondence Verification & Wasm/Image Emission
- **Authoritative Owners (`psi-to-native`):**
  - `psi-to-native/driver/driver.omg` (`emit_body_pipeline_opt_with_stats:238-287`, `emit_body_opt:305-315`, `finish_program:349-364`, `patch_calls:366-378`, `wasm_*` `:406-616`).
  - `00_admit/00_published-psi-to-target-program/` (`admit.omg`, `value_ranges_extract.omg`, `loop_fusion*.omg`).
  - `01_select/01_target-program-to-target-operations/` (`select.omg`, `auto_vectorize.omg`) and `01_select/02_target-operations-to-target-operations/` (`opt.omg` `optimize_target_ir:49-84`, `aegraph_dp.omg`, `aegraph_*.omg`, `range_*.omg`, `scoped_ranges.omg`; `optimize_target_operations:21-41` honest `opt_applied = false`).
  - `02_allocate/03_target-operations-to-machine-program/` (`frame.omg`, `ipra.omg`) and `02_allocate/04_machine-program-to-machine-program/opt.omg` (`optimize_machine_body:9-28` honest `opt_applied = false`).
  - `03_emit/05_machine-program-to-verified-image/` (`emit.omg`, `emit_arm64.omg`, `elf64*.omg`, `pe64*.omg`, `macho64*.omg`, `obj_verify.omg`, `post_alloc_sched.omg`, `post_alloc_ldpstp.omg`, `pgo_layout.omg`, `wasm/{codec,component_wit,cfg_relooper,lower_wasm,lower_wasm_ops,validate_wasm}.omg`).
  - `representations/` (`target_program.omg`, `output_buffer.omg` with `NativeCorrespRecord`, `regalloc_plan.omg`, `verify_body.omg`, `verify_plan.omg`, `ir_introspect.omg`, `jump_threading/`, `selected-instructions/operations/`, `operation-evidence/`).
  - `targets/target/` (`15` `.omg` files, imported `product.omg:72`).
- **Classification & Status:**
  - **`Retain` & `Integrate`:** Wave 4 wires `NativeCorrespRecord` emission in `emit.omg`/`emit_arm64.omg`, per-body validation inside `driver.omg:272-283` using the post-`optimize_target_ir` `ir`/`post_hdr`/`plan`, accumulated reporting via `obj_verify.omg:run_backend_validators_with_accumulated_bodies` + `live_runner_policy.omg:validate_hosted_with_body:3343-3381`, and real x86-64/ARM64 frame + 64-bit constant + opcode/GPR checks in `verify_body.omg`.
  - **`Consolidate` / `Retire`:** `201` `00_admitted..04_bound-framed` mirror pkgs, `38` `verification/*` mirror pkgs, `11` `targets/*` subpkgs, `10` `driver/*` subpkgs, `57` `representations/*` subpkgs, and `5` duplicate `psi-to-native/wasm/*` pkgs retired in `cfa113d07ad` (all live Wasm emission lives in `03_emit/05/.../wasm/` + `cli/wasm_emit.omg`).
  - **`Unresolved` / `Research-only`:** `psi-to-native/verification/published-objects/verify_published_objects.omg` (`1` pkg) remains `Research-only`. Live-tree unwired backend optimizations (`admit_fuse_counted_loops`, `auto_vectorize_counted_loops`, `allocate_machine_body_with_ipra`, x86-64 `post_alloc_sched`/`pgo_layout`) remain intact inside `psi-to-native` with unit-test coverage awaiting `driver.omg`/`emit.omg` wiring; `VAL_INSTALLATION_ADMISSION`/`VAL_PROVIDER_ADMISSION`/`VAL_PROVIDER_CORRESPONDENCE` (`bits 1..=3`) remain library/linked-mode-only (`inapplicable_mask` in `--every-validator`).

---

## 3. Cross-Boundary & Trust-Firewall Constraints (`check-boundary`)

All architecture and Wave 4 changes adhere to `tools/xtask/src/boundary/source_pipeline.rs`:
1. **Interpreter Isolation:** `source/subsystems/interpreter/` cannot import `psi_artifact_authorization`, `psi_artifact_codec`, or `psi_artifact_wire`; `source/subsystems/compiler/psi/` cannot import `psi/artifact/*`. Therefore, the `PSIART` v4 custody admission (`authorization.omg` + `closed_module.omg`) and `ScalarProgram -> PsiModule` bridge live strictly in `source/application/cli/` (`saved_psi_inspection.omg`, `saved_psi_run.omg`).
2. **Half-Pipeline Separation:** `foundation/check_state.omg` and `foundation/program*.omg` stay independent of `omega_source` and `TerminalMachine`; `psi/psi.omg` owns `TerminalMachine` and its canonical opcode metadata (`:4236-4468`) shared by `source-to-psi` and `psi-to-native`; `03_check/06` and `03_check/07` never import each other directly (orchestrated only in `source-to-psi/driver/driver.omg`).
3. **No Relative `../` Imports Inside `source/subsystems/`:** All cross-package dependencies use `Build::dependency` in `build.omg`.

---

## 4. Complete R2 Classification Summary Across All 25 Compiler Families

*(Per `PHASE1_REACHABILITY_AUDIT.md §5`, `PHASE2_REACHABILITY_AFTER.txt:302-326`, and `capability_conservation_matrix.md §1–2`.)*

| Compiler Family | Pre -> Post (`Del`) | R2 Classification | Authoritative Owner & Notes |
| --- | ---: | --- | --- |
| `foundation` | `1 -> 1` (`0`) | **Retain** | `foundation/program*.omg`, `check_state.omg`, `pipeline_ir.omg`, `arena_slab.omg` (`ProgramView`/`TokenStreamView` retired), `13` sub-libraries |
| `math-kernel` | `1 -> 1` (`0`) | **Retain** | `math-kernel/whnf.omg`, `typing.omg`, `inductive.omg`, etc. (`100%` conserved) |
| `source-to-psi` (root) | `1 -> 1` (`0`) | **Retain** | Live 2-pass direct frontend (`driver/driver.omg`, `00/lexer`, `01/index*`, `02_lower/05/lower*`, `03_check/06/check*`, `07/psi_opt`, `08/publish`) |
| `source-to-psi/driver` | `28 -> 0` (`28`) | **Retire** | Root `driver/driver.omg` retained; `28` mirror subpkgs retired |
| `source-to-psi/compile_time_invocations` | `23 -> 0` (`23`) | **Retire** *(Partial `Replace`)* | `plan_eval.omg` + `integer_constants.omg` retained; arbitrary `const fn` mirror retired (`0` callers) |
| `source-to-psi/pipeline/00_ingest` | `58 -> 28` (`30`) | **Retain** (`1` `rel_main`) / **Retire** (`27` rem + `30` del) | `00/literals` (`rel_main`) + flat `01/index*.omg` retained; `02/` (`30`) retired; `27` nested parser/lex subpkgs remain `Retire` |
| `source-to-psi/pipeline/01_analyze` | `38 -> 0` (`38`) | **Retire** | Fused into `01/index*.omg` + `05/lower*.omg` |
| `source-to-psi/pipeline/02_lower` | `82 -> 0` (`82`) | **Retire** | All `34` flat `.omg` files kept in `source-to-psi`; `82` mirror subpkgs retired |
| `source-to-psi/pipeline/03_check` | `55 -> 7` (`48`) | **Consolidate** / **Retire** (`4` rem + `48` del) / **Research-only** (`3`) | Active `06/check*.omg`, `07/psi_opt.omg`, `08/publish.omg` retained; `48` mirrors retired; `08/{build_companions,provider_supply,selection_questions}` `Research-only`, `4` `08/` mirrors `Retire` |
| `source-to-psi/representations` | `130 -> 19` (`111`) | **Retain** (`2`) / **Retire** (`17` rem + `111` del) | `custody` (imp) + `prepared-source` (`rel_main`) + `mono*.omg` retained; `111` `HandleKey` mirrors retired; `17` remaining `HandleKey` mirrors `Retire` |
| `psi` | `356 -> 23` (`333`) | **Retain** (`11` imp + `9` `rel_main` + `2` `--tests`) / **Integrate** (`1` rem + `authorization`) / **Retire** (`333` del) | `psi.omg` + `artifact/authorization` + `artifact/{codec,wire,publication,...}` + `semantics/integer_bounds_and_open_terms` retained; `psi/semantics/proofs/bounded` (`1` rem) `Integrate`; `333` mirrors retired |
| `build` | `54 -> 49` (`5`) | **Retain** (`5` imp) / **Integrate** (`22` rem) / **Retire** (`22` rem + `5` del) | `trees`, `anonymous-owner`, `build-declarations-and-library`, `planning`, `settings` retained; `build/{evaluation,providers,inputs(custody)}` (`22`) `Integrate` (structural redesign); `build/{inputs(dup),planning(dup)}` (`22`) `Retire` |
| `psi-to-native` (root) | `1 -> 1` (`0`) | **Retain** | Unified native + Wasm backend root package |
| `psi-to-native/driver` | `10 -> 0` (`10`) | **Retire** | Root `driver.omg` + `x64/arm64_test_fixture.omg` kept; `10` mirror subpkgs retired |
| `psi-to-native/targets` | `12 -> 1` (`11`) | **Retain** (`1`) / **Retire** (`11`) | `targets/target` retained; `11` subpkgs retired |
| `psi-to-native/pipeline/00_admit` | `16 -> 0` (`16`) | **Retire** | Flat `00/admit.omg` + `loop_fusion*.omg` + `value_ranges_extract.omg` kept; `16` mirrors retired |
| `psi-to-native/pipeline/01_select` | `100 -> 0` (`100`) | **Integrate** (Exp B) / **Retire** (`100`) | `01/select.omg`, `02/opt.omg::optimize_target_ir`, `aegraph_dp.omg` wired in `driver.omg`; `100` mirrors retired |
| `psi-to-native/pipeline/02_allocate` | `30 -> 0` (`30`) | **Replace** (`04/opt.omg`) / **Retire** (`30`) | `03/frame.omg` + `03/ipra.omg` kept; `04/opt.omg` honest `opt_applied=false`; `30` mirrors retired |
| `psi-to-native/pipeline/03_emit` | `60 -> 0` (`60`) | **Retain** / **Retire** (`60`) | Flat `05/*.omg` + `05/wasm/*.omg` kept; `60` mirrors retired |
| `psi-to-native/representations` | `61 -> 4` (`57`) | **Retain** (`3`) / **Integrate** (`1` rem) / **Retire** (`57`) | `jump_threading`, `selected-instructions/operations`, `operation-evidence`, `verify_body.omg`, `output_buffer.omg` retained; `boundary-applications` (`1`) `Integrate`; `57` mirrors retired |
| `psi-to-native/verification` | `39 -> 1` (`38`) | **Replace** (`obj_verify` + `verify_body`) / **Research-only** (`1` rem) / **Retire** (`38`) | `38` mirrors retired; `published-objects` (`1`) `Research-only`; live validation uses `obj_verify.omg` + `verify_body.omg` |
| `psi-to-native/wasm` | `5 -> 0` (`5`) | **Consolidate** / **Retire** (`5`) | Consolidated onto `03_emit/05/.../wasm/` + `cli/wasm_emit.omg`; `5` duplicate pkgs retired |
| `facade` | `1 -> 0` (`1`) | **Retire** | Unused Rust `compiler.rs` port retired; CLI orchestrates `source-to-psi` + `psi-to-native` directly |
| `mark4_phase0_repro` | `1 -> 1` (`0`) | **Research-only** | Permanent Phase 0->Wave 4 regression suite (`9/9` tests) |
| `mark4_adversarial_tests` | `11 -> 11` (`0`) | **Research-only** | Independent adversarial test suite (`20/20` tests + `cli_01..09` fixtures) |
| **TOTAL (Tracked)** | **`1,174 -> 148`** (`-1,026`) | **`24` imp + `12` rel + `2` tests + `12` M4 + `98` rem** | **`98` rem = `70 Retire` + `24 Integrate` + `4 Research-only`** *(+ `2` untracked `mark4_bench` pkgs on disk)* |
