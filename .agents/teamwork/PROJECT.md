# Project: Zero Silent Fact Loss — Compiler-Wide Semantic Evidence Preservation

- **Goal Owner:** Project Orchestrator (`orchestrator_main_gen3`)
- **Primary Request:** `/home/antigravity/CathedralOS/Omega/.agents/teamwork/ORIGINAL_REQUEST.md`
- **Repository:** `/home/antigravity/CathedralOS/Omega` (baseline surveyed at `f765939e`; workers must fetch/rebase onto latest `origin/main`)
- **Last Updated:** `2026-12-13T20:19:00Z`

---

## Architecture

### Core Invariant
Establish an independently verifiable invariant across both the Rust (`source-rust/`) and Omega-written (`source/subsystems/compiler/`) compilers that every established semantic fact remains available to downstream consumers wherever valid and relevant. Every relevant fact crossing a stage/representation boundary must have an explicit, machine-checkable disposition:
- `Preserved` (identical subject, scope, and supporting judgment retained)
- `Translated` (mapped cleanly across representation identities with explicit transformation history)
- `LegitimatelyInvalidated(reason)` (invalidated by aliasing write, runtime-indexed store, mutating call, loop cut without invariant, loan/lifetime end, or topology mutation — machine-checkable justification, never an escape hatch)
- `Discharged(reason)` (obligation satisfied or identity-folded with verifiable discharge witness — never an escape hatch)
- `RetainedAsProvenance` (preserved in provenance/audit tables across many-to-one physical realization)
- `UnexplainedLoss` (forbidden — causes boundary gate failure)

### Five Ratified Architectural Firewalls (Non-Negotiable)
1. **Firewall A — No Verdict Carry Across Psi Optimization:** Stage 06 (`06_lowered-program-to-checked-program`) MUST re-verify optimized Psi from scratch (`wiki/spec/terminal-psi/product.md#optimization-ordering`, `wiki/spec/build/optimizations.md#phase-and-product-boundaries`). Fact transport applies to within-stage reuse (specialization/carry) and post-publication consumption (`06 -> 07/08 -> Native 00..15` and `Native X->X` under independent validation), NEVER across `06 -> psi_opt -> 06`.
2. **Firewall B — Host Trust Boundary on Standalone `.psi`:** `PSITERM\0` (marker 323 / vocab 143) and `PSIOEVD\0` seals grant zero execution or native-lowering trust without explicit receiving-host `AuthorizedTerminalArtifact`. Untrusted native lowering refuses; untrusted interpretation remains contained; Psi interpreter always enforces concrete runtime checks (`product.md#publication-and-separate-consumption`).
3. **Firewall C — Target Neutrality & TCB Minimality:** Keep target geometry, ABI classes, register domains, schedule-priced work, and advisory `omega-source` derivations (`source-rust/subsystems/source/fact_rediscovery.md`, PR #15179) strictly outside portable `PSITERM\0`. Separate target-independent semantic evidence from genuinely new target-specific derivations.
4. **Firewall D — Data-Oriented Substrate & Mechanical Ratchets (`mbx xtask check-rules` / `check-boundary`):**
   - Reuse frozen representations, dense `u32`/sentinel flat arenas, `Arc<EvidenceSeals>` (`ObligationEvidence::RetainedSharedScoped`), `AcceptedObligationFactIdentity`, and additive zero-copy side tables. Do **NOT** introduce a universal heavyweight fact database.
   - `workspace_crate_count.txt`: **<= 175** Rust crates under `source-rust/` (DO NOT add new Cargo crates; add modules inside existing crates).
   - `dense_id_maps.txt`: **0** `HashMap`/`BTreeMap`/`IndexMap`/`*Set` keyed by dense semantic IDs/handles in product Rust.
   - `cache_state.txt`: **0** `*cache*`/`*memo*` identifiers/fields or `OwnedIndex`/`KeyedRows` in product Rust.
   - `place_transport.txt`: **0** duplicate `*Place*`/`*Path*`/`*Projection*` types or `*overlap*`/`*rebase*` functions in `source-to-psi`, `foundation/*`, or `psi/`.
   - No `RefCell` or `thread_local!` in Stages 04–06.
   - Strict one-way stage DAG in both Rust and Omega (`mbx xtask check-boundary`).
   - Zero default-build overhead: all expensive boundary accounting, provenance validation, and dashboard collection stay strictly opt-in behind `--validator <ExactName>` / `RetainedStageInputs` or feature/test flags.
   - Write all new repository scripts/dashboard tools in Omega (`.omg`), never Python/shell/PowerShell/standalone Rust.
   - **Batch Compile & Batch Edit (User Steering `2026-12-13T18:50:22Z`):** Always batch related file edits together before compiling/testing, and batch multi-crate builds, tests, and Clippy checks into combined invocations (`mbx test -p <c1> -p <c2> ...`, `mbx clippy -p <c1> -p <c2> ... --all-targets -- -D warnings`, batched `omega source format` / test passes) rather than one-file or one-crate-at-a-time loops.
5. **Firewall E — Boundary-Local Discipline, No Dumping Grounds & No Multi-Layer Reach-Back (Owner Guardrail from Zac `2026-12-13T22:50:45Z`):**
   - Treat "zero silent fact loss" as a **per-boundary engineering discipline**, NEVER as a pass-through dumping ground of raw prior-stage facts.
   - Each stage boundary translates **only** the facts relevant to its immediate next representation into that representation's native vocabulary and identities (e.g., Stage 04 `ScopedValueRanges` -> Stage 05 `SelectedValueRanges` on `VirtualRegister`/`SelectedBlockId`), and explicitly **discharges** or **legitimately invalidates** everything else at that boundary.
   - Downstream stages MUST NOT reach across multiple representation layers (e.g., Stage 06 `aegraph` MUST NOT reach back into Stage 00 `MachineContract` or Stage 06 source-checker internals; native lowering MUST NOT read `CheckedSemanticFacts`). Multi-boundary lineage/accounting lives strictly in opt-in independent verification (`StageValidator::FactTransportAccounting` / `published-object-verification`), never as pass-through spaghetti in production IRs.
   - Every Reviewer, Challenger, Auditor, and the Final Victory Audit MUST explicitly check for pass-through dumping grounds and multi-layer reach-back.

### Reconciled Baseline of Historical Investigation Inputs (from Survey against `main`)
1. **PRs #13927, #15126, #15131, #15179, #15205:** All 5 are **MERGED** on `main` (providing `SealedIndexOrder`, Omega Stage 06 proof reuse port, streaming `PSIOEVD\0` seal verification, `fact_rediscovery.md` 18-fact advisory boundary, and `ObligationEvidence::RetainedSharedScoped`).
2. **Native Fact Transport Inventory:** Exists at `wiki/development/native_fact_transport.md` (11 Rust integer-selection families + Omega `driver.omg` gap). Needs expansion to full compiler-wide boundaries and update for `#15205`.
3. **60 unmatched scalar observations & original same-cost operand-substitution reproducer (`#14762`):** **CLOSED** in `aegraph/byte_replay` through PR `#15196` (`2,017,396` checked, `0` rejected, `0` missing on 298-trace corpus; pinned by `correspondence/tests.rs:577-606`). Must be retained as baseline mutation tests and generalized across all compiler boundaries.
4. **23 entry-bound dependencies:** **OPEN** as **1,810 entry-range-dependent regions** (`of_unsupported_need_entry_range`, `byte_replay.rs:792`) failing `OMEGA_DAG_REQUIRE_IDENTITY=1` due to missing independently verifiable `MachineContract::requires -> ProvedValueRanges -> VirtualRegister` provenance.
5. **93 unmatched exact-operation tokens & 3 duplicate-definition counterexamples (`#14987`, `#15187`):** **OPEN** in production `aegraph` (`21,980` absent exact tokens out of `308,168`; machines 1138/1219/1685 pinned in `correspondence/tests.rs:458-543`) due to missing many-to-one proof identity retention on e-classes/extracted instructions and silent `ExactSubtract -> WrappingAdd` substitution.
6. **PSISYNC synchronization-effect publication limitations:** **OPEN / UNMERGED** in DRAFT PR `#14625` (`work/verified-psi-slice`: 7 structured sync effects vs 4 in ordinary `PSITERM\0`, vocab 144 vs 143 tag-188 collision, 5/6 execution families open; Omega `CheckState` erases sync records at publication).
7. **Omega Self-Host Two-Layer Split:** Live production Omega driver drops `CheckState` in `publish.omg:22-32`, hardcodes a 0-seal `PSIOEVD\0` header in `canonical_publish.omg:1658-1676`, stops received seal validation at `PendingModuleValidation` (`#15131`), bypasses `admit_value_ranges`/`optimize_target_ir` via stub `optimize_target_operations` (`psi-to-native/driver/driver.omg:179`), does not wire `specialization_and_transport.omg` (`#15126`), and leaks `OPT_ALL_CORE` on empty Build selections (`live_runner.omg:1138`, `standalone.omg:2761`).

---

## Feature Inventory

Every Survey-discovered feature and goal requirement is assigned to an explicit milestone (none unassigned).

| # | Feature | Description | Milestone | Source |
|---|---------|-------------|-----------|--------|
| F1 | Shared Fact Identity & Disposition Contract | Additive dense-ID contract (`FactOriginStage`, `FactSubjectIdentity` with value/place+version/field-path + many-to-one identity sets, `FactValidityScope`, `SupportingEvidenceKind`, `FactTransformStep`, `BoundaryDisposition`) with anti-escape-hatch justification rules. | M1 | ORIGINAL_REQUEST §1, §5; Survey 1/2/3 |
| F2 | Opt-In Stage-Boundary Fact Accounting Hook | Deterministic, zero-default-overhead `StageValidator` (`FactTransportAccounting`) & Stage 06/07 boundary accounting emitter preserving `supported`/`unsupported`/`unresolved`/`inapplicable` denominators. | M1 | ORIGINAL_REQUEST §4, §5; Survey 1/3 |
| F3 | Compiler-Wide Fact & Rediscovery Inventory | Complete audited stage-by-stage inventory (21 `ObligationKind`s, 11 `Justification`s, 16 `Discharged`s, `ProvedValueRanges`, `ScopedValueRanges`, `aegraph`, `selected_rewrites`, `terminal-semantics`, `PSISYNC`, Omega self-host) + inventory completeness audit. | M2 | ORIGINAL_REQUEST §2, §5; Survey 1/2 |
| F4 | Live Evidence Dashboard & Telemetry Reporter | Omega-written (`.omg`) deterministic dashboard & report generator displaying all 8 metrics (`M1`–`M8`) independently per stage boundary, plus compile time, peak RSS, artifact size, and duplicated proof-work measurements. | M2 | ORIGINAL_REQUEST §4, §5; AGENTS.md; Survey 2/3 |
| F5 | Source Checker Semantic Fact Preservation | Stop silently discarding proved arithmetic, relational, ownership/field-disjointness, loan/window, `ImpossibleArm`, and `ClauseOperand::Construction` evidence in Stage 06 (`discharge.rs:308-398`, `checked_program.rs:247`) while keeping `verdict.rs` intact and respecting Firewall A. | M3 | ORIGINAL_REQUEST §2; Survey 1/3 |
| F6 | Psi Publication & `PSIOEVD\0` Companion Transport | Carry relevant semantic evidence seals/summaries across `07_checked-program-to-psi`, `PSIOEVD\0` / `PublicationSection`, serialization, and loading (`encoding.md` + `spec_tag_tables` updated in lockstep), preserving Firewall B (untrusted refusal) and Firewall C (target neutrality). | M3 | ORIGINAL_REQUEST §2; Survey 1/2/3 |
| F7 | PSISYNC Synchronization-Effect Alignment | Align effect-preservation disposition contracts with open PR `#14625` / `unified_synchronization_verifier.md` (7-vs-4 sync effects, strict May/Must separation, `may_overlap`); escalate genuine public `PSITERM` admission spec questions to Jarod & Zac in `OWNER_QUESTIONS.md` only if needed. | M3 | ORIGINAL_REQUEST §3, §5; Survey 1/2/3 |
| F8 | Native Lowering General Seal Projection & Rediscovery Removal | Generalize `abstract_input.rs:667-706` beyond `u64 < u64` (`SealedIndexOrder`) to project all validated sealed facts via zero-copy `RetainedSharedScoped`; eliminate redundant `terminal_semantics` reconstruction and avoidable `ScopedValueRanges` rediscovery. | M4 | ORIGINAL_REQUEST §2; Survey 1/2 |
| F9 | Verifiable Entry-Bound Provenance (`1,810` regions) | Carry independently verifiable `MachineContract::requires -> ProvedValueRanges -> VirtualRegister` provenance across Native 00–05 so all 1,810 `of_unsupported_need_entry_range` regions validate under `OMEGA_DAG_REQUIRE_IDENTITY=1`. | M4 | ORIGINAL_REQUEST §5; Survey 2 |
| F10 | Many-to-One Physical Realization & Proof Identity Sets | Extend `VirtualRegister` / `SelectedInstructionProvenance` / `aegraph` e-classes to preserve independent semantic proof identities across CSE, copy folding, specialization, and extraction — resolving the 3 duplicate-definition counterexamples (`#14987`). | M5 | ORIGINAL_REQUEST §5; Survey 1/2 |
| F11 | Proof-Preserving Optimization & Exact-Token Dispositions (`21,980` tokens) | Feed full translated evidence into `aegraph` & `selected_rewrites`; separate exact vs wrapping arithmetic (`egraph.rs:64`); attach verifiable dispositions to all `21,980` absent exact tokens (`#15187`); enforce stale-fact invalidation (`INV-3`) and eliminate local constant/bit-width/overlap rediscovery. | M5 | ORIGINAL_REQUEST §2, §5; Survey 1/2 |
| F12 | Omega Self-Hosting Parity & Production Driver Wiring | Emit real `PSIOEVD\0` seals (`canonical_publish.omg`), complete seal site attachment (`operation_evidence.omg`), retain `CheckState` across `publish.omg`, wire `specialization_and_transport.omg` + `admit_value_ranges` + `optimize_target_ir` into live drivers, fix `OPT_ALL_CORE` (`live_runner.omg:1138`), and match Rust transport 100% on qualified cases. | M6 | ORIGINAL_REQUEST §2, §4; Survey 2/3 |
| F13 | Independent Stage-Boundary Validators & 6-Category Mutation Suite | Independent opaque-box E2E suite (`TEST_INFRA.md` Tiers 1–4) + all 6 mutation categories (`MUT-1`..`MUT-6`: dropped facts, silent/same-cost substitutions `#14762`, stale post-write/window facts, invalid scope widening, wrong field/prefix invalidation, lost obligations/tampered `PSIOEVD\0` seals) with positive & negative twins. | E2E-Track | ORIGINAL_REQUEST §2, §4, §5; Survey 1/2/3 |
| F14 | Final Qualification, Overhead Benchmarking & Tier-5 Adversarial Hardening | Pass 100% of E2E Tiers 1–4, verify zero default-build overhead + compile-time/RSS/artifact/proof-work budgets (`M8`), and execute Tier-5 white-box adversarial coverage hardening until Challengers report zero remaining gaps. | M7 | ORIGINAL_REQUEST §4, §5; Project Pattern |

---

## Milestones

| # | Name | Scope | Dependencies | Status | Sub-Orchestrator / Conv ID |
|---|------|-------|-------------|--------|----------------------------|
| M1 | Common Evidence Infrastructure & Accounting Contract | F1, F2: Shared dense-ID fact identity/disposition schema, anti-escape-hatch validation, opt-in `StageValidator` boundary accounting contract, `zero_silent_fact_loss_contract.md` | none | DONE (PR `#15698`, `cdf245f9`) | `sub_orch_m1_architecture_gen3` (`8b9aff8bc65e0338a3522d15289714a6`) |
| M2 | Compiler-Wide Fact Inventory & Live Evidence Dashboard | F3, F4: Complete stage-by-stage inventory (`fact_transport_inventory.md`, updated `native_fact_transport.md`), inventory completeness audit, Omega (`.omg`) live evidence dashboard | none | DONE (PR `#15410`, `0808d5cd`) | `sub_orch_m2_inventory_gen2` (`d6c794b50acc3469af6e925c7d337cfe`) |
| E2E | Independent Verification & 4-Tier Mutation Test Suite | F13: `TEST_INFRA.md`, independent correspondence validators, Tiers 1–4 positive/negative & 6-category mutation suites (`MUT-1`..`MUT-6`), standalone `.psi` tamper tests, `TEST_READY.md` | none | DONE (PR `#15546`, `75d82a66`) | `sub_orch_e2e_verification_gen2` (`fa9aa386a2566fafa202e2001b192b62`) |
| M3 | Source Checker & Psi Publication Preservation + PSISYNC Alignment | F5, F6, F7: Stage 06 fact retention (`discharge.rs`, `checked_program.rs`), `PSIOEVD\0` companion extension (`encoding.md` + `spec_tag_tables`), Stage 06/07 boundary accounting, `PSISYNC` alignment | M1 | IN_PROGRESS | `sub_orch_m3_source_psi_gen2` (`886b92da154ec3dc32e8248401131f6f`) |
| M4 | Native Lowering Translation, Entry-Bound Provenance & Rediscovery Removal | F8, F9: General validated seal projection in `abstract_input.rs`, verifiable entry-bound provenance closing 1,810 regions, multi-origin `VirtualRegister`, `ScopedValueRanges` cleanup, Native 00–05 accounting | M1, M3 | IN_PROGRESS | `sub_orch_m4_native_lowering_gen2` (`1ebf90e1e9cd1352d4628506029d2dee`) |
| M5 | Proof-Preserving Optimization & Many-to-One Graph Rebuilding | F10, F11: Many-to-one proof identity sets in `aegraph`/`selected_rewrites`, exact-vs-wrapping separation, 3 duplicate-def counterexamples + 21,980 absent exact-token dispositions, strict stale-fact invalidation, Native 05–15 accounting | M1, M4 | PLANNED (queued behind M4) | [TBD] |
| M6 | Omega Self-Hosting Parity & Production Driver Wiring | F12: Real `PSIOEVD\0` emission & attachment, `CheckState` retention, live Stage 06/native driver wiring (`driver.omg`, `admit_value_ranges`, `optimize_target_ir`), `OPT_ALL_CORE` fix, 100% qualified Rust/Omega agreement | M1, M3, M4 | IN_PROGRESS | `sub_orch_m6_omega_selfhost_gen2` (`9d89079b6b01a50790c27120dd0e399e`) |
| M7 | Final Milestone: E2E Tiers 1–4 Pass, Benchmarks & Tier-5 Adversarial Hardening | F14: Phase 1 sequential E2E Tiers 1→2→3→4 pass + `M1`–`M8` dashboard verification; Phase 2 white-box Tier-5 Challenger hardening loop | M1–M6, E2E (`TEST_READY.md`) | PLANNED | [TBD] |

---

## Interface Contracts

### 1. Shared Fact Identity, Evidence & Disposition Schema (`M1` ↔ `M2`, `M3`, `M4`, `M5`, `M6`, `E2E`)
- **Host crates (no new crates under `source-rust/`):**
  - Target-neutral schema: `source-rust/subsystems/compiler/foundation/semantic-records/src/fact_transport.rs` (dense `u32` IDs, zero `HashMap<DenseId, _>`, zero `*Cache`/`*Memo`).
  - Native lowering/optimization transport records: `source-rust/subsystems/compiler/psi-to-native/representations/operation-evidence/src/fact_transport.rs` (extending `ProvedValueRanges` & `AcceptedObligationFactIdentity` via `Arc` slices).
  - Opt-in accounting validator: `source-rust/subsystems/compiler/psi-to-native/verification/stage_validators.rs` (`StageValidator::FactTransportAccounting`) + frontend accounting trait/emitter.
- **Required fields per `TrackedSemanticFact`:**
  - `origin_stage: FactOriginStage` (exact producing stage enum: `SourceCheck06`, `PsiPublish07`, `NativeAdmit00`, `NativeTargetLower04`, `NativeSelect05`, `NativeOptimize06`, `NativeAllocate07`, `NativeEmit11`)
  - `fact_family: FactFamily` (exhaustive enum matching `M2` inventory: `ArithmeticRange`, `RelationalOrderEquality`, `OwnershipCleanup`, `BorrowLoanDisjointness`, `FieldPathStorageVersion`, `DataDomainInvariantWindow`, `ControlFlowReachabilityRanking`, `SynchronizationEffect`, `OperationSafetyObligation`)
  - `subject: FactSubjectIdentity` (`SsaValue(u32)` | `ExactPlaceVersion { place_id: u32, storage_version: u32 }` | `OperationSite { block_id: u32, op_id: u32 }` | `EdgeSite(u32)` | `TerminatorSite(u32)` | `MultiSubjectSet { offset: u32, len: u32 }` into flat arena for many-to-one physical realization)
  - `validity_scope: FactValidityScope` (`MachineEntry` | `BlockDominated(u32)` | `BranchEdge(u32)` | `PostOperation(u32)` | `LoopInvariant(u32)` | `LoanLifetime(u32)` | `InvariantWindow(u32)`)
  - `evidence_kind: SupportingEvidenceKind` (`SealedObligation([u8; 32])` | `CheckedContractClause(u32)` | `CheckedBranchGuard(u32)` | `CheckedStorageVersion(u32)` | `TargetSpecificDerivation(u32)`) — strictly separating target-independent semantic evidence from target-specific derivations (`Firewall C`).
  - `transform_history: SliceSpan` (flat-arena indices of `FactTransformStep { boundary, rule_name_id, prior_subject }`)
  - `disposition: BoundaryDisposition`:
    - `Preserved`
    - `Translated { new_subject: FactSubjectIdentity, proof_rule: TranslationBasis }`
    - `LegitimatelyInvalidated { reason: InvalidationReason, barrier_site: u32 }` (requires verifiable barrier: overlapping write, runtime-indexed store prefix, aliasing call, loop cut, loan close, or CFG mutation)
    - `Discharged { reason: DischargeReason, witness_site: u32 }` (requires verifiable witness: checked consumer satisfaction, identity-fold witness, or proven dead-site elimination)
    - `RetainedAsProvenance { physical_carrier: u32 }` (for many-to-one realization)
    - `UnexplainedLoss` (always fails boundary accounting!)

### 2. Stage-Boundary Accounting Report Format (`M1`, `M3`, `M4`, `M5`, `M6` → `M2` Dashboard & `E2E` Validators)
- Deterministic line-oriented / canonical structured record per `(compiler_impl: Rust|Omega, stage_boundary, machine_id)`:
  - `inventoried_families_total`, `inventoried_families_accounted`
  - `facts_in`, `preserved`, `translated`, `legitimately_invalidated`, `discharged`, `retained_as_provenance`, `unexplained_loss`
  - `avoidable_rediscovery_count`, `invalidated_reused_count`, `silent_substitution_count`
  - `supported_cases`, `unsupported_cases`, `unresolved_cases`, `inapplicable_cases` (explicit denominators — never hidden!)
  - `wall_ms`, `peak_rss_kib`, `artifact_bytes`, `proof_searches`, `proof_verifications`

### 3. `Source 06/07` ↔ `Psi Wire/Codec` (`M3` ↔ `M4`, `M6`)
- **`PSIOEVD\0` v1 (`marker = 1`, `vocab = 143`) stays unchanged** (no marker bump, no trailing footer bytes); Track 1 expands seal coverage for `TerminalModule` operation obligations already collected/attached by `optimization-unit` + `abstract_input.rs`.
- **Track 2 (`PublishedEntryMetadata` trailing extension tag `2` = `SEMANTIC_EVIDENCE_SUMMARY_EXTENSION_TAG`):** Compact, target-independent Stage 06 non-operation semantic evidence summaries travel in `PublishedEntryMetadata` (omitted when empty, canonical ascending tag order after tag `1`, committed into `TerminalArtifactManifest` `psi-publication-section\0`, readable via `artifact.publication_metadata()`, decoded in Omega `published_entry.omg:1560`).
- Any wire tag or schema change MUST update `source-rust/subsystems/compiler/psi/artifact/wire/encoding.md` and pass `mbx test -p terminal-wire --lib spec_tag_tables` in the same PR.
- Untrusted/standalone `.psi` artifacts remain strictly subject to `AuthorizedTerminalArtifact` (`Firewall B`).

### 4. `Native 04/05` ↔ `Native 06+` (`M4` ↔ `M5`, `E2E`)
- `ProvedValueRanges` + `FactTransportTable` (dense `Arc` slices in `operation-evidence`) carry validated sealed propositions, entry-contract parameter bounds with `MachineContract::requires` provenance, and field/storage-version disjointness into `SelectedProgramContracts`.
- `VirtualRegister` / `SelectedInstructionProvenance` support many-to-one semantic identity sets (flat `extra` table, zero `HashMap<DenseId, _>`).
- `aegraph` preserves exact-vs-wrapping semantics and emits explicit `BoundaryDisposition` records for every folded/merged/extracted exact operation.

### 5. Rust ↔ Omega Self-Host Parity (`M1`, `M3`, `M4`, `M5` ↔ `M6`, `E2E`)
- Omega self-host (`source/subsystems/compiler/`) mirrors the exact `FactFamily`, `BoundaryDisposition`, `PSIOEVD\0` seal emission/attachment, and native range/fact transport contracts using Omega's flat POD arenas (`ProgramArena`, `TerminalMachine`, `CheckState`), validated via differential agreement tests (`100%` of qualified cases).

---

## Code Layout & Exclusive File Ownership

All implementation changes occur in isolated worktrees (`.agents/worktree/worker-N` via `mbx xtask worktree acquire`), never in `/home/antigravity/CathedralOS/Omega`.

| Milestone | Exclusive Owned Paths (No Concurrent Cross-Milestone Edits) |
|---|---|
| **M1** | `source-rust/subsystems/compiler/foundation/{semantic-records,semantic-vocabulary}/**`, `source-rust/subsystems/compiler/psi-to-native/representations/operation-evidence/**`, `source-rust/subsystems/compiler/psi-to-native/verification/stage_validators.rs`, `source-rust/subsystems/compiler/psi-to-native/verification/published-objects/src/verify_published_objects.rs` (post-E2E 1-file clearance for additive StageValidator helpers), `source-rust/application/tests/commands/checks/stage_validator_requests.rs`, `wiki/development/zero_silent_fact_loss_contract.md` |
| **M2** | `wiki/development/native_fact_transport.md`, `wiki/development/fact_transport_inventory.md`, `wiki/drafts/measurements/fact_transport_dashboard.md`, `tools/fact_dashboard/**` (Omega `.omg` scripts only) |
| **E2E** | `.agents/teamwork/TEST_INFRA.md`, `.agents/teamwork/TEST_READY.md`, `source-rust/subsystems/compiler/tests/fact_transport/**`, `source-rust/subsystems/compiler/tests/fixtures/fact_transport/**`, `source-rust/subsystems/compiler/psi-to-native/verification/published-objects/**` |
| **M3** | `source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/**`, `source-rust/subsystems/compiler/source-to-psi/representations/checked-program/**`, `source-rust/subsystems/compiler/psi/artifact/**`, `source-rust/subsystems/compiler/psi/machines/effect-contracts/**` |
| **M4** | `source-rust/subsystems/compiler/psi-to-native/pipeline/00_admit/**`, `source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/**`, `source-rust/subsystems/compiler/psi-to-native/representations/{abstract-operations,target-operations,selected-instructions}/**` |
| **M5** | `source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/**`, `source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/**`, `source-rust/subsystems/compiler/psi-to-native/pipeline/03_emit/**` |
| **M6** | `source/subsystems/compiler/**`, `source/application/**` |

---

## Dashboard Targets (Reported Independently Per Stage Boundary)

| Metric | Target |
|---|---:|
| Inventoried relevant fact families accounted for | **100%** |
| Unexplained fact loss | **0** |
| Avoidable semantic rediscovery | **0** |
| Invalidated facts incorrectly reused | **0** |
| Silent evidence substitution | **0** |
| Undetected supported mutation cases | **0** |
| Rust/Omega transport agreement | **100% of qualified cases** |
| Compile time / peak RSS / artifact size / duplicated proof work | Measured vs baseline; 0 overhead in default builds |
