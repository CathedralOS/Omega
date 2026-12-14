# Mark IV Recommended Incremental Production Migration Plan

**Scope:** Staged migration from clean `origin/main` (`8c6bed13ff4` / `daebd322008`) to the recommended **Mark IV Architectural Revision** demonstrated on experimental branch `work/docs-mark4-rfc` (`9d46a15a536` $\to$ `cfa113d07ad` $\to$ `bcfceb508470` + Wave 5 Lanes 5A–5D).  
**Architectural Verdict Basis:** *Mark IV Architectural Revision* — retaining `source-rust/` **completely untouched** as the 1:1 differential oracle across Phases A–D (except for an isolated Rust-side `A5-W4-0` fix if scheduled separately on `main`), cutting over only verified, boundary-compliant subsystems under `source/` with per-phase rollback triggers.

---

## 0. Migration Principles & Non-Negotiable Invariants

1. **Oracle Preservation:** Every phase compiles and tests against the pinned unchanged `source-rust/` `omega` binary as differential control. Experimental commits on `work/docs-mark4-rfc` are never bulk-merged; changes land on `main` via focused PRs passing `mbx xtask check-boundary`, `mbx xtask fmt --check --base origin/main`, `mbx xtask check-rules`, and LAN VM qualification (`omega-win`, `omega-mac`, `omega-linux`).
2. **No Speculative Selective Replay (Strategy C2 NO-GO):** Full Stage-06 re-verification (`recheck_opt_ir_prov`) after `psi_opt` costs only `+0.64 ms` median (`+9.8%` on `c2_bench`, `~1–2 ms` in streaming while shrinking emitted code `-53.5%`) and remains mandatory across all phases (**Firewall A**).
3. **Three-Way Guarantee Separation:** Never conflate **Guarantee 1** (Behavioral Equivalence), **Guarantee 2** (Reconstructed Provenance), and **Guarantee 3** (Original `ProofId` / `N:1` Multiplicity Preservation).
4. **Gate Before Retirement:** Before retiring any remaining `source/subsystems/compiler/` package, re-run the `.omg` reachability auditor (`reachability_audit.omg`) and confirm zero broken imports across `source/application/product.omg`, `self_tests/**`, all subsystem `build.omg --tests`, and `source/application/tests/*.py`.

---

## 1. Dependency-Ordered Rollout Phases

```text
Phase A (Zero-TCB / Standalone Wins & Dead-Mirror Cleanup)
   ├──► Phase B (Frontend Checker Contract & 03_check/06 Hardening)
   │       └──► Phase C (Native Correspondence C3 + PSIOEVD\0 / NativeProofLedger + Build Providers)
   └──────────────► Phase D (Stage-2 Self-Hosting Unblocks & Rust/Stage-1 .psi Convergence)
```

---

## 2. Phase A — Zero-TCB-Risk & Standalone Wins

**Risk Level:** Low (hardens fail-closed boundaries, fixes data-table truncation, and unifies opcode metadata without weakening any proof obligation).

### Scope & Exact Modules
1. **Canonical `psi.omg` Single-Source-of-Truth Opcode & SIMD Table (`F-09`, `F-24`, `F-25`):**
   - Land `psi/psi.omg:4236-4468` (`simd_packed_is_valid_pure` matching the exact 19 kernels implemented in `psi_wire_exec.omg::do_simd_packed`, `machine_inst_arg0_uses_val` `OP_RECAST` `PlaceId`/`ValId` disambiguation via `arg1 > 0` + `ACCESS_*`, `op_clobbers_memory_or_aliases`, `inst_can_trap`, `op_is_pure_value_op`).
2. **Targeted Strategy C1 (`StreamGenericParam` + `ProgramArena` Overflow Rollback, `F-05`, `A5-W4-6`, `MEDIUM-1`):**
   - Land `foundation/program.omg` (`insert_one` atomic sub-table rollback, `record_contracts` for `DECL_DATA`, `record_trait_ops` overflow guards, `d_gpc <= 255`), `program_tables.omg` (`StreamDeclSummary` `104 B`, `StreamGenericParam`), `program_ops.omg` (`stream_decl_refresh_data` + `TYK_QUAL` unwrap), and `cli/project_loader_stream.omg` (`sidx.overflow_count != 0` fail-closed).
   - *Memory trade-off:* Increases `StreamDeclIndex` from `5.98 MiB` to `9.52 MiB` (`+59.18%`, heap-allocated inside `ProjectWorkspace`), while keeping `ProjectPool` at `1.47 MiB` and preserving `100%` of generic `DECL_DATA` (`>2` params) and `DECL_MACHINE` contracts across eviction.
3. **Backend Validator `VAL_ALL_BACKEND` Fail-Closed (`S-01`, `A4-W4-8`):**
   - Land `psi-to-native/pipeline/03_emit/.../obj_verify.omg:1765-1805` so `VAL_ALL_BACKEND` (`--every-validator`) never shifts absent `bits 1..=3` tables into `inapplicable_mask` with `ok: true`; keep `01_select/02/opt.omg` and `02_allocate/04/opt.omg` returning honest `opt_applied = false` (`S-05`, `S-06`).
4. **CLI Custody, Policy, Audit & 0-Test Refusal (`S-03..S-31`, `CRITICAL-3`, `CRITICAL-4`, `HIGH-1`, `A5-W4-1..5`):**
   - Land `cli/saved_psi_inspection.omg` (`read_with_custody` running `--trusted-artifact` + byte-size validation before `classify`), `cli/saved_psi_run.omg` (rejecting raw `PSITERM\0`, enforcing real `artifact_digest` + `byte_count`, failing closed on `dst >= 1024`), `cli/live_runner_policy.omg` (`HOST_CAP_CONTAINED_PSI` for untrusted `.psi`, case-insensitive `.psi`, `psi inspect` routed via `read_with_custody`), `cli/live_runner_helpers.omg` (`packages audit` running `index::scan_file` + `validate_program_bodies`, 4,096-token fail-closed cap, `RawMemory*`/`BorrowMutabilityUpgrade`/`NativeLibraryLoad`/`TOK_ASM` tracking, missing `omega.lock` rejection), `cli/live_runner_stream.omg` (VM-backed `validate_staged_image` removing 128 KiB stack cap), `cli/live_registered_tests.omg` (`pool.test_group_count == 0` / `roster.count == 0` exit `2`, valid `--compare-tests` unblocked), `cli/optimization_selection.omg` (retaining bit 55, dropping tags 57–58 atomically with `product.omg`, separating `native_opt_disabled`).
   - *(Optional sibling PR on `main`)*: Fix `A5-W4-0` in `source-rust/` CLI so `--tests` and `--compare-tests` exit non-zero on `0` registered tests, matching Omega CLI behavior.
5. **Retire Remaining `70` Dead Rust-Mirror Packages (`capability_conservation_matrix.md §2`):**
   - Delete `17` duplicate `build/inputs/*`, `5` duplicate `build/planning/*`, `27` nested `00_ingest/{00,01}/*` parser/lexer mirrors, `4` duplicate `03_check/08/*` mirrors, and `17` `HandleKey` `source-to-psi/representations/*` mirrors (`148 -> 78` compiler packages).

### Phase A Validation Gate, Promotion Criteria & Rollback Triggers
- **Validation Gate:**
  - `mbx xtask check-boundary` = `0` new violations; `mbx xtask fmt --check --base origin/main` = `0` diffs (verified in Gate 1 Part A).
  - Unit suites PASS (`100%`): `foundation` (`73/73`), `psi` (`19/19`), `interpreter` (`45/45`), `mark4_bench` (`4/4`), `mark4_bench/probe` (`resolve_layouts_match=1`), `Area1` + `Area5` `mark4_adversarial_tests` (all `41/41` `mark4_adversarial_tests` verified PASS in Gate 1 Part A).
  - Gate 1 Part B (`omega.exe --check source/application/build.omg`) **PASSED (`rc=0`, `1,479.821 s`, `610` files)**; rebuild Stage-1 `source/application/build.omg` on `omega-win` and `omega-mac` and run live `cli_01..cli_09` probes plus `--trusted-artifact` mismatch (`EXIT != 0`), `cli_05` (`EXIT=1`), `omega build --tests` on `0`-group fixture (`EXIT=2`), and `>128 KiB` `--verify` streaming build.
- **Rollback Trigger:** Any broken import in `product.omg` / `self_tests/**` / `--tests`, any `check-boundary` regression, or any `cli_01..cli_09` false-success (`rc=0` on corrupt/untrusted input).

---

## 3. Phase B — Frontend Checker Contract Hardening & `03_check/06` Consolidation

**Risk Level:** Medium (tightens soundness rejections in Stage 06 and streaming ingestion; risk of surfacing previously masked invalid code in `source/` or `samples/`).

### Scope & Exact Modules
1. **Stage-06 Provenance, Contract, Alias & Floor-Only Hardening (`F-01..F-04`, `F-11`, `F-14..F-20`, `F-23`):**
   - Land `03_check/06_lowered-psi-to-checked-psi/{check,check_arith,check_calls,check_cfg,check_domains_proofs,check_places,check_runtime_ops,bounded_proof}.omg` and `02_lower/05/lower_contracts.omg`:
     - Strict `inst_contract[idx]` provenance (`assume_has_provenance` / `proof_assume_has_provenance`, removing `nearby_domain`, `thm_entry`, `preceded_by_lemma_call`, and blanket `inh_sig` via `resolve_machine_satisfies_sig_chk`).
     - Bounded `counted_transfer_obligation` (`verify_transfer` blocking `0 == 0` tautologies on `OP_ADMIT_DOMAIN`).
     - Unlimited (`>32`) slot-bound `CONTRACT_REQUIRES`/`CONTRACT_ENSURES` checking with `CfgStates` save/restore/intersection, tightened untagged fallback (`is_pure_const_expr`, `is_carrier_tautology`), and `check_call_indirect_inst` precondition enforcement (`F-18`).
     - Uniform `resolve_loan_root_leaf_base` across both `check_deref_field_write_inst` and `read_dfr_bounds`/`restoration_root_mask` (`F-04`/`F-20`), plus `inv_iw_loan_chain` on local-borrow `OP_INDEX_WRITE`.
     - Complete `--floor-only` gating across `check_add_inst`, `check_sub_inst`, `check_mul_inst`, `check_shift_inst`, `check_floor_only_machine`, and `bp_verify_floor_only_overflow` (`F-11`/`F-23`).
2. **Stage-07 `psi_opt.omg` Repairs & Firewall A Retention (`F-03`, `F-08`, `F-10`, `F-12`, `F-13`):**
   - Land `03_check/07/psi_opt.omg` consuming canonical `psi.omg` opcode predicates, preserving contracted `OP_ASSERT_REQ`/`ENS` in `opt_pass_proof_elision`, restricting LICM to `from_header && reaches_latch`, checking `cap_ok` before `push_preopt_summary`, retiring `opt_pass_simd_fusion`/`opt_pass_inline_leaf_call`, and keeping `driver.omg:625` `recheck_opt_ir_prov` intact.
3. **Streaming `use` Discovery & Scoped Lookups (`F-06`, `F-07`, `F-21`, `F-22`):**
   - Land `cli/project_loader.omg` (`stream_all_uses` with `split_comment_or_str` boundary handling at `131,072 B`) and `cli/project_loader_deps.omg` (`lookup_unique_data_slot`, `find_unique_dhf`, scoped `ensure_qual_bnd_op_stub`).
4. **Integrate `psi/semantics/proofs/bounded` (`1` Package) & Harden `F-15` AST-Domain Lattice:**
   - Wire `psi/semantics/proofs/bounded` rules into `psi/build.omg` / `03_check/06`, and replace `val_tree_carries_domain` `OP_STRIP_DOMAIN` / `OP_LOG_AND` leaf-scanning with conjunction-complete domain tracking.

### Phase B Validation Gate, Promotion Criteria & Rollback Triggers
- **Validation Gate:**
  - `mark4_phase0_repro --tests` (`9/9` PASS), `mark4_adversarial_tests --tests` (`41/41` PASS across `Area1..Area5` on Psi + native `windows_x86_64`), `SignedNonzeroTests` (`13/13` PASS), `SoundnessTests` (`19/20` PASS with `case35` isolated to pre-existing `9279d6ec507`, plus `lower_indexing.omg:1760,2657` `arena_tid_to_ir_tid` fix), `omega --check source/application/build.omg` (**PASSED**, Gate 1 Part B `rc=0`, `1,479.821 s`, `610` files), and `math-kernel --tests` (`22/22` via `Rust0` + `OMEGA_LIBRARY_ROOT`).
  - Zero unexpected valid-program regressions across `samples/` (`mbx xtask sample-gate`) and `floor` / `generics_heavy` / `math-kernel` under `Rust0`.
- **Rollback Trigger:** Any false acceptance (`0` tolerance) on `Area1..Area3` adversarial probes, or any false rejection of a valid contracted sample/stdlib machine under `Stage1`.

---

## 4. Phase C — Native Correspondence (`C3`), `PSIOEVD\0` / `NativeProofLedger` & Build Providers

**Risk Level:** Medium-High (modifies backend emission/verification invariants, binary `.psi` evidence layout, and Build host-authority contracts).

### Scope & Exact Modules
1. **Targeted Strategy C3 Native Correspondence (`CRITICAL-1`, `CRITICAL-2`, `A4-W4-1..8`):**
   - Land `psi-to-native/representations/{output_buffer,verify_body}.omg`, `03_emit/05/emit_arm64.omg` (`record_a64_block_shift` preserving per-block correspondence under compaction), `driver/driver.omg` (`validate_and_record_emitted_body` inside `emit_body_with_ready_plan_opt` + `disable_opt = true` default on legacy wrappers), and `cli/live_runner_policy.omg` (`validate_hosted_with_body` consuming `run_backend_validators_with_accumulated_bodies`).
   - *Note:* `verify_body.omg` validates **Guarantee 2** (reconstructed/emitted structural correspondence `[body_start..body_start+clen]` between post-`aegraph_dp` IR, `RegAllocPlan`, and machine bytes). It does **not** prove Guarantee 1 semantic equivalence or Guarantee 3 Stage-06 `ProofId` conservation.
2. **Stage-06 $\to$ Stage-08 $\to$ Native Proof-Identity Bridge (`PSIOEVD\0` + `NativeProofLedger`, `evidence_preservation_and_proof_census.md §4.2`):**
   - Replace the hardcoded `0`-seal `PSIOEVD\0` stub (`canonical_publish.omg:1655-1685`) with canonical `ProofSeal` records (`inst_idx`, `obligation_kind`, `arith_mode`, `conjunct_id`, `digest_lo`, `subject_val0`, `subject_val1`).
   - Add ZII `NativeProofLedger` (`ProofLink` + intrusive `inst_proof_head[1024]` for `N:1` multiplicity) in `psi-to-native/representations/` and `AeOriginNode` chaining in `01_select/02/aegraph_dp.omg` (`materialize_scalar_best`).
   - **Mandatory Guarantee 1/2/3 Guardrail:** `PROOF_DISP_REWRITTEN_EQUIV` (`ExactMul -> SHL`, `ExactAdd -> AddShiftedLeftI64` / `WrappingAddI64Immediate`) must record *both* the surviving `ProofId` chain (**Guarantee 3**) AND the discharged range/non-overflow side-condition witness (**Guarantee 1**); `verify_body.omg` must fail closed on `PROOF_DISP_UNACCOUNTED == 0` (`absent`/`hidden` rejection).
3. **Wire `22` `build/{evaluation,providers,inputs}` & `1` `boundary-applications` Packages (`S-28`, `HIGH-3`):**
   - Integrate `build/providers/acceptance.omg` (`AcceptedSemanticBinding`, 32-byte schema digests) and `build/evaluation/*` coroutine contracts to replace static `Build::*` token-scraping in `cli/standalone_build.omg`, eliminating unsupported runtime-flag refusals where host adapters supply real bindings; wire `operation-evidence/boundary-applications` into `psi-to-native`.
4. **Optional Backend Optimizations Behind `Build` Flags (`capability_conservation_matrix.md §3.2`):**
   - Wire `admit_fuse_counted_loops` (`00_admit`), `auto_vectorize_counted_loops` (`01_select`), `allocate_machine_body_with_ipra` (`02_allocate`), and x86-64 `post_alloc_sched`/`pgo_layout` (`03_emit`) behind explicit `Build` selections once `NativeProofLedger` covers fused/vectorized operations.

### Phase C Validation Gate, Promotion Criteria & Rollback Triggers
- **Validation Gate:**
  - `psi-to-native --tests` (`46/46` on Windows & Linux; `46/46` on `omega-mac` after fixing `product_combine_arm64_emit` in Phase D), `Area4` `mark4_adversarial_tests` (verified in Gate 1 Part A `41/41` PASS on Psi + native `windows_x86_64`), `wave1_honesty_corresp_test.omg` (`100%` PASS).
  - Independent `PSIOEVD\0` seal audit against `exact-roles/` criteria: `0` `UNACCOUNTED` proof IDs, `100%` `N:1` multiplicity retention on CSE (`44` same-computation pattern) and duplicate-operand (`12` ambiguous pattern) controls, and `100%` rejection of injected `mark-iv.tgz`-style `absent`/`hidden`/`substitute`/`constant` trace mutations.
- **Rollback Trigger:** Any `verify_body.omg` bypass (`Area4` failure), any `PSIOEVD\0` `seal_count == 0` on a contracted machine, or any conflation of unverified rewrites with Guarantee 1 equivalence.

---

## 5. Phase D — Stage-2 Self-Hosting Unblocks & Rust/Stage-1 `.psi` Convergence

**Risk Level:** High (required to reach `Stage-2 == Stage-3` fixed-point self-hosting across `windows_x86_64`, `macos_arm64`, and `linux_x86_64`, and full `2×2` `.psi` interoperability).

### Root Blockers & Ordered Action Items
*(Ground-truth measurements from `self_hosting_qualification.md`, `performance_benchmarks.md`, and `differential_coverage.md` at `bcfceb508470`.)*

1. **Dynamic / Arena-Paged `ProjectPool` Beyond `357` Files (`windows_x86_64` & `mark4_adversarial_tests`):**
   - **Observed Failure:** `Stage1_w4_win` reached `121/167` indexed files (`mark4_adversarial_tests` hitting `ProjectPool` cap at `access_and_calling_catalog.omg`) and `357` files (`source/application/build.omg`).
   - **Action:** Replace fixed `1,474,560 B` `ProjectPool` / `RETAINED_CAP` ceiling with `VirtualMemoryHost` paged slabs (`ExtentLedger`) so multi-package test suites (`167+` files) and full `source/application/build.omg` (`357+` files) never hit `LOAD_ERR_POOL_CAP`.
2. **File IO & Package Dependency Path Resolution Parity (`windows_x86_64` & `macos_arm64`):**
   - **Observed Failures:** `Stage1_w4_win` hits `error: io ... cannot read source file` on `language/core/hardware/x86_64.omg` (`source/application/build.omg` at file #357) and `tools/bench/runtime/simd/build.omg`; `Stage1_mac` fails `source/application/build.omg`, `mark4_*`, and `cli_02` with `error: dep ...: unresolved package dependency`.
   - **Action:** Debug `project_loader.omg` / `standalone_core.omg` path canonicalization, relative dependency root resolution on POSIX/macOS, and handle exhaustion / path-buffer limits at `357` open/indexed files.
3. **Lowering & Indexing `err=6` Divergences (`levels.omg`, `jump_threading.omg`, `generics_heavy`):**
   - **Observed Failures:** `Stage1_w4_win` & `Stage1_mac` clear `math-kernel` indexing (`11/11`, `1,619` decls) then fail `levels.omg:109:16` / `74:13` (`stage=emit, err=6: malformed lowered IR`); `Stage1_w4_win` fails `jump_threading.omg` at `stage=index, err=6, pos=1247337`; `generics_heavy` fails `stage=lex, err=6` (Windows), `SIGSEGV` (`rc=-11`, macOS), and `stage=check, err=7` (`fold_ring8`, `--emit-psi`).
   - **Action:** Isolate minimal 1-file reproducers for `levels.omg`, `jump_threading.omg`, and `generics_heavy` (`fold_ring8` + macOS `SIGSEGV`), comparing `Rust0` vs `Stage1` AST/lowered IR at the first divergent stage.
4. **`macos_arm64` Stack-Frame Ceiling & `product_combine_arm64_emit` (`omega-mac`):**
   - **Observed Failures:** `mark4_bench/probe` failed Mach-O build (`16,163,264 B` stack path > `8,388,608 B` `macos_arm64` loader stack); `psi-to-native --tests` failed `45/46` (`product_combine_arm64_emit` `SIGSEGV` on native while passing Psi).
   - **Action:** Move `StreamDeclIndex` / `CheckState` / `CfgStates` / `emit_pe64_linked` (`147 KiB`) off leaf call stacks into `VirtualMemoryHost` / `ArenaSlab` allocations (`MEDIUM-1` recommendation), and debug `product_combine_arm64_emit` ARM64 machine-code mismatch with `otool -tV`.
5. **Linux Stage-0 `guided.rs:2316:51` Unblock (`omega-linux`):**
   - **Observed Failure:** Clean `origin/main` `Rust0_8c6` panics (`min = 4090, max = 4088`, even with `--no-opt`) on `source/application/build.omg` and `mark4_*` / `source-to-psi` suites.
   - **Action:** Land the upstream `source-rust/` `guided.rs` range-intersection fix on `main` (or cross-bootstrap Linux Stage-1 from verified `Stage1_w4_win` / `Stage1_mac` once Phase D #1–#4 clear) so `omega-linux` produces `Stage1` -> `Stage2` -> `Stage3`.
6. **Canonical `.psi` `2×2` Interchange Convergence (`UnsupportedFormatMarker(323)`):**
   - **Observed Failure:** `Rust0` rejects `Stage1` `s1_floor.psi` (`2,000 B`) with `Semantic(UnsupportedFormatMarker(323))`; `Stage1` rejects `Rust0` `r0_floor.psi` (`155,823 B`) with `invalid semantic module header or identities` (`differential_coverage.md §3.1`); `canonical_module.omg` only emits scalar subset.
   - **Action:** Align `03_check/08/canonical_module.omg` + `psi/artifact/wire/` vocabulary markers (`323`) and structural declarations (`build_companions`, `provider_supply`, `selection_questions`) against `source-rust/subsystems/compiler/psi/artifact/wire/encoding.md` (`mbx test -p terminal-wire --lib spec_tag_tables`), then verify `4/4` `2×2` cross-execution (`Rust0` $\times$ `Stage1`).

### Phase D Promotion Criteria (Final Self-Hosting Exit Gate)
- **Fixed-Point Qualification:** On `omega-win`, `omega-mac`, and `omega-linux`, `Stage-0 -> Stage-1 -> Stage-2 -> Stage-3` completes `source/application/build.omg` with **byte-exact `sha256(Stage-2) == sha256(Stage-3)`** (or documented deterministic build timestamp normalization).
- **Full Suite & `2×2` Parity:** `Stage-2` passes `foundation`, `psi`, `interpreter`, `source-to-psi`, `psi-to-native` (`46/46`), `math-kernel` (`22/22`), `mark4_phase0_repro` (`9/9`), `mark4_adversarial_tests` (`41/41`), `cli_01..cli_09`, `generics_heavy`, and `4/4` `Rust0 × Stage2` `PSIART` v4 `psi inspect` + `run` checks.
- **Performance Regression Guard:** `Stage-2` preserves `>= 10×` compile-time wall and `>= 8×` Peak RSS advantage over `Rust0` on `floor`-class workloads (`17.36×` / `9.36×` on `omega-mac`, `12.62×` / `10.13×` on Windows baseline) and zero runtime regression on emitted binaries (`N >= 5` counterbalanced pairs per host cohort).
