# Zero Silent Fact Loss — Compiler-Wide Semantic Evidence Preservation Contract

## 1. Purpose and Core Invariant

This document defines the shared architectural contract for compiler-wide semantic fact preservation across both the Rust compiler (`source-rust/`) and the Omega-written compiler (`source/subsystems/compiler/`).

**Core Invariant:** Every relevant semantic fact established by an upstream stage remains available to downstream consumers wherever valid and relevant. Whenever a tracked fact crosses a stage or representation boundary, the boundary accounts for that fact with one explicit, machine-checkable disposition:

- `Preserved`: identical subject, validity scope, and supporting judgment remain intact.
- `Translated`: the subject maps cleanly across representation identities with an explicit transformation history and verified translation basis.
- `LegitimatelyInvalidated`: a verifiable invalidation barrier (such as an aliasing write, runtime-indexed store prefix, mutating call, loop cut without invariant, loan or lifetime close, invariant window open, or control-flow topology mutation) expires the fact.
- `Discharged`: a verifiable witness (checked consumer satisfaction, identity-fold witness, proven dead-site elimination, or closed constant evaluation) closes the obligation.
- `RetainedAsProvenance`: the semantic identity and proof digest stay attached in a flat provenance table across many-to-one physical realization (CSE, copy folding, specialization, or e-graph extraction).
- `UnexplainedLoss`: forbidden; fails boundary accounting unconditionally.

### Lost Knowledge vs. Incorrectly Retained Knowledge

Boundary accounting enforces two asymmetric failure classes:

1. **Lost knowledge** (`UnexplainedLoss`, avoidable rediscovery): degrades optimization quality and forces downstream stages to reconstruct facts already proven upstream.
2. **Incorrectly retained knowledge** (stale reuse across an invalidation barrier, reuse of a dead discharged site, silent subject or evidence substitution, invalid scope widening): causes unsound rewrites and miscompilations. Accounting rejects every soundness violation fail-closed.

### Reuse, Derivation, and Reconstruction

Following [Native Fact Transport](native_fact_transport.md), downstream stages classify every semantic fact access into three categories:

- **Reuse:** consuming an established fact directly from an upstream representation or validated seal without re-proving it.
- **Derivation:** computing genuinely new target-specific facts (such as register class, ABI alignment, or target instruction geometry) that cannot exist in target-independent Psi.
- **Reconstruction (Rediscovery):** re-deriving a target-independent semantic fact already proven upstream. Avoidable reconstruction is tracked explicitly via `avoidable_rediscovery_count`.

---

## 2. Four Non-Negotiable Architectural Firewalls

### Firewall A — No Verdict Carry Across Psi Optimization

Per [Terminal Psi Product Contract (`#optimization-ordering`)](../spec/terminal-psi/product.md#optimization-ordering) and [Optimizations (`#phase-and-product-boundaries`)](../spec/build/optimizations.md#phase-and-product-boundaries), Stage 06 (`06_lowered-program-to-checked-program`) always verifies optimized Psi from scratch. Fact transport applies to within-stage specialization/carry and post-publication consumption (`06 -> 07 -> Native 00..11`), never into, across, or out of `PsiOptimize`. `StageBoundary::violates_firewall_a()` rejects every boundary where `from_stage == PsiOptimize` or `to_stage == PsiOptimize`, and `validate_boundary_ledger` rejects every fact with `origin_stage == PsiOptimize`.

### Firewall B — Host Trust Boundary on Standalone `.psi` and `PSIOEVD\0`

Per [Terminal Psi Product Contract (`#publication-and-separate-consumption`)](../spec/terminal-psi/product.md#publication-and-separate-consumption) and [Stage Trust (`#evidence-seals-and-validation`)](../drafts/designs/stage_trust.md#evidence-seals-and-validation), serialized `PSITERM\0` artifacts and `PSIOEVD\0` evidence seals grant zero native-lowering or execution authority without receiving-host `AuthorizedTerminalArtifact` admission. Contained Psi interpretation keeps concrete runtime checks, and untrusted native lowering refuses.

### Firewall C — Target Neutrality and TCB Minimality

Per [Terminal Psi Product Contract (`#semantic-boundary`)](../spec/terminal-psi/product.md#semantic-boundary), [Build-Owned Companion](../spec/terminal-psi/product.md#build-owned-companion), and [Advisory Source Fact Rediscovery (`fact_rediscovery.md`)](../../source-rust/subsystems/source/fact_rediscovery.md), portable `PSITERM\0` excludes target layout geometry, ABI classes, register domains, schedule-priced work, and advisory `omega-source` analyses (`A1`–`A11`, `C1`–`C7`). `SupportingEvidenceKind::TargetSpecificDerivation` is rejected on every target-independent origin stage (`SourceCheck06`, `PsiOptimize`, `PsiPublish07`, `NativeAdmit00`), every target-independent boundary destination, and `BoundaryDisposition::Preserved` when `boundary.from_stage` is target-independent.

### Firewall D — Data-Oriented Substrate and Mechanical Ratchets

All fact transport structures adhere to Omega's data-oriented substrate and mechanical ratchets (`./target/release/xtask check-rules` and `./target/release/xtask check-boundary`):

- Reuse frozen representations, dense IDs, `Arc` zero-copy slices, and flat CSR arenas; never introduce a heavyweight universal fact database.
- Zero new Rust crates under `source-rust/` (`workspace_crate_count.txt` ceiling `<= 175`).
- Zero `HashMap`/`BTreeMap`/`IndexMap`/`HashSet`/`BTreeSet`/`IndexSet` keyed by dense semantic or backend IDs (`dense_id_maps.txt = 0`).
- Zero `*cache*`/`*memo*`/`OwnedIndex`/`KeyedRows` identifiers in product Rust (`cache_state.txt = 0`).
- Zero duplicate `*Place*`/`*Path*`/`*Projection*` type declarations or `*overlap*`/`*rebase*` function declarations in `foundation/*`, `source-to-psi/`, or `psi/` (`place_transport.txt`).
- Zero default-build overhead: boundary accounting and provenance validation run strictly opt-in behind `StageValidatorRequest` / `RetainedStageInputs` (`--validator FactTransportAccounting` / `--every-validator`), leaving default compilations with `None` side-tables and zero heap allocation.

---

## 3. Shared Target-Neutral Schema (`semantic-records/src/fact_transport.rs`)

Cargo package: `semantic-vocabulary` (`source-rust/subsystems/compiler/foundation/semantic-records/src/fact_transport.rs`, re-exported from `semantic_vocabulary::*`).

### Coordinate Width Discipline

- Semantic and program-site coordinates use `u64` (`UNASSIGNED_SITE_ID = u64::MAX`) so `NonZeroU64`-backed semantic IDs (`MachineId`, `ValueId`, `PlaceId`, `OperationId`, `EdgeId`, `BlockId`, `ObligationId`, `ContractId`) never truncate.
- Dense arena indices, slice lengths, clause ordinals, and physical carrier handles use `u32` (`UNASSIGNED_CARRIER_ID = u32::MAX`).

### Core Types

| Type | Role |
|---|---|
| `FactOriginStage` | Exhaustive monotonic stage vocabulary: `SourceCheck06`, `PsiOptimize`, `PsiPublish07`, `NativeAdmit00`, `NativeTargetLower04`, `NativeSelect05`, `NativeOptimize06`, `NativeAllocate07`, `NativeEmit11`. |
| `StageBoundary` | Directed `(from_stage, to_stage)` transition enforcing Firewall A and forward monotonic ordering. |
| `CompilerImplementation` | Producer tag: `Rust` (`"rust"`) or `Omega` (`"omega"`). |
| `FactFamily` | Exhaustive 9-family bitmask taxonomy (`ALL_MASK = 0x01FF`): `ArithmeticRange`, `RelationalOrderEquality`, `OwnershipCleanup`, `BorrowLoanDisjointness`, `FieldPathStorageVersion`, `DataDomainInvariantWindow`, `ControlFlowReachabilityRanking`, `SynchronizationEffect`, `OperationSafetyObligation`. |
| `FactSubjectIdentity` | Exact subject coordinate: `SsaValue(u64)`, `ExactStorageVersion { storage_target_id: u64, storage_version: u64 }`, `OperationSite { block_id: u64, operation_id: u64 }`, `EdgeSite(u64)`, `TerminatorSite(u64)`, or `MultiSubject(MultiSubjectSet)` for many-to-one realization. |
| `FactValidityScope` | Region ordering (`MachineEntry`, `BlockDominated(u64)`, `BranchEdge(u64)`, `PostOperation(u64)`, `LoopInvariant(u64)`, `LoanLifetime(u64)`, `InvariantWindow(u64)`) with `widens_to(target)` enforcing fail-closed scope containment. |
| `SupportingEvidenceKind` | Target-independent witnesses (`SealedObligation([u8; 32])` for `PSIOEVD\0` seals, `KernelProofDigest([u8; 32])` for accepted but unsealed kernel proofs, `CheckedObligationVerdict(u64)` for structural checker verdicts, `CheckedContractClause(u32)`, `CheckedBranchGuard(u64)`, `CheckedStorageVersion(u64)`) strictly separated from `TargetSpecificDerivation(u32)`. |
| `FactTransformStep` & `TranslationBasis` | Flat-arena transformation history (`IdentityRemap`, `FormalToActualSubstitution`, `ManyToOneCarrierMerge`, `ExactOperationPreservation`, `ContractProvenanceProjection`, `EffectOrderProjection`, `TargetLoweringLegalization`). |
| `BoundaryDisposition` | Exhaustive boundary outcome (`Preserved`, `Translated`, `LegitimatelyInvalidated`, `Discharged`, `RetainedAsProvenance`, `UnexplainedLoss`) with closed `InvalidationReason` and `DischargeReason` enums. |
| `TrackedSemanticFact` & `FactConsumerUse` | Dense fact row (`fact_id == fact_index`) and downstream consumer receipt checked against barriers, subjects, scopes, and evidence. |
| `FactBoundaryLedger` | Flat dense-ID arena (`facts`, `subject_members`, `transform_steps`, `rule_names`, `consumer_uses`, `avoidable_rediscovery_count`, `denominators`, `telemetry`). |
| `AccountingDenominators` & `AccountingTelemetry` | Explicit denominators (`supported_cases`, `unsupported_cases`, `unresolved_cases`, `inapplicable_cases`) and resource/proof-work telemetry (`wall_ms`, `peak_rss_kib`, `artifact_bytes`, `proof_searches`, `proof_verifications`). |

---

## 4. Anti-Escape-Hatch Validation Rules

`validate_boundary_ledger(ledger: &FactBoundaryLedger) -> Result<FactBoundaryAccountingReport, Vec<FactTransportValidationError>>` enforces every rule below deterministically:

1. **Boundary, Origin & Mask Validity:** Reject Firewall A violations (any boundary touching `PsiOptimize`, or any fact with `origin_stage == PsiOptimize`), backward stage transitions (`to_stage.stage_order() < from_stage.stage_order()`), future fact origins (`fact.origin_stage.stage_order() > ledger.boundary.to_stage.stage_order()`), and out-of-range `inventoried_families_mask` bits.
2. **Dense Identity & Witness Integrity:** Every row satisfies `fact.fact_id == fact_index as u32`, valid non-sentinel subject/scope coordinates (including checked `offset + count` on `MultiSubjectSet`), and `evidence_kind.has_valid_witness()` (non-zero 32-byte seal or kernel-proof digest, non-sentinel obligation/clause/guard/version/derivation handles).
3. **Firewall C Separation:** Reject `SupportingEvidenceKind::TargetSpecificDerivation` whenever `fact.origin_stage.is_target_independent()`, `ledger.boundary.to_stage.is_target_independent()`, or `BoundaryDisposition::Preserved` crosses a target-independent `ledger.boundary.from_stage`. Reject `TranslationBasis::TargetLoweringLegalization` on any target-independent step or ledger destination and under `BoundaryDisposition::Preserved`.
4. **Many-to-One `MultiSubjectSet` Integrity:** Bounds-checked `offset..offset + count`, `count >= 1`, zero nested `MultiSubject` members, valid leaf coordinates, and pairwise-distinct leaf members.
5. **Transformation History & Scope Containment:** Every `FactTransformStep` references a valid non-empty rule name, obeys Firewall A and monotonic stage ordering across adjacent steps (`prev.boundary.to_stage <= next.boundary.from_stage <= ledger.boundary.to_stage`), never widens scope across adjacent steps or into `fact.validity_scope` (`BlockDominated(_) -> LoopInvariant(_)` is prohibited widening), never silently substitutes evidence (evidence may transition only under `TranslationBasis::TargetLoweringLegalization` from target-independent prior evidence to valid `TargetSpecificDerivation` into a native stage, and on the final step only under `Translated { proof_rule: TargetLoweringLegalization, .. }`), and never drops leaf subjects from any `ManyToOneCarrierMerge` step or prior `MultiSubject` under `Preserved`, `Translated`, or `RetainedAsProvenance`.
6. **Anti-Escape-Hatch Dispositions:**
   - `UnexplainedLoss` always fails with `UnexplainedFactLoss`.
   - `LegitimatelyInvalidated` rejects `barrier_site == UNASSIGNED_SITE_ID` (`MissingInvalidationBarrier`).
   - `Discharged` rejects `witness_site == UNASSIGNED_SITE_ID` (`MissingDischargeWitness`).
   - `RetainedAsProvenance` rejects `physical_carrier == UNASSIGNED_CARRIER_ID` (`MissingPhysicalCarrier`) and any history step whose `prior_subject` is not covered by `fact.subject`.
   - `Preserved` forbids any subject change in `transform_history` (`SilentSubjectSubstitution`).
   - `Translated` requires a non-empty `transform_history` whose final step matches `ledger.boundary`, `proof_rule`, and `prior_subject == fact.subject`; under `ManyToOneCarrierMerge`, `new_subject` must be a `MultiSubject` covering every leaf of `fact.subject` and every merge step.
7. **Consumer Receipt Verification:** Every `FactConsumerUse` must reference a valid `fact_id`, carry a non-sentinel `use_site != UNASSIGNED_SITE_ID`, have `crossed_barrier_site == UNASSIGNED_SITE_ID`, occur strictly before any valid `LegitimatelyInvalidated` `barrier_site` (with missing `barrier_site == UNASSIGNED_SITE_ID` treated fail-closed as `StaleFactReusedAcrossBarrier`, incrementing `invalidated_reused_count`), never reuse a `ProvenDeadSiteEliminated` fact (`DeadDischargedFactReused`, also incrementing `invalidated_reused_count`), match the active subject (or a leaf of an active `MultiSubject`), match `fact.evidence_kind` (else `SilentSubjectSubstitution`/`SilentEvidenceSubstitution`, incrementing `silent_substitution_count`), and never widen `fact.validity_scope`.
8. **Conservation & Explicit Denominators:** Verify exact `u128` conservation (`u128::from(report.facts_in) == exact_disposition_sum`, never laundering overflow through saturating addition) and checked counter/mask merging in `merge_same_boundary`. Unsupported, unresolved, and inapplicable case counts always remain explicit in `AccountingDenominators`.

---

## 5. Opt-In Stage-Boundary Accounting and Canonical Report Format

### `StageValidator::FactTransportAccounting`

Per [Command Line Contract (`#independent-stage-validators`)](../spec/build/command_line.md#independent-stage-validators), `StageValidator::FactTransportAccounting` is registered at index 2 of `StageValidator::ROSTER` (`source-rust/subsystems/compiler/psi-to-code/verification/stage_validators.rs`):

- **Name:** `FactTransportAccounting`
- **Reported stage:** `semantic fact transport`
- **Invocation:** `--validator FactTransportAccounting` or `--every-validator`
- **Default compilation cost:** Zero (`!validators.is_empty()` gates `RetainedStageInputs` retention; default compiles retain nothing and execute zero accounting passes).
- **Applicability:** Runs across root native objects, every retained private function body, and every component product (including any private bodies a component carries) for `Direct` and `DynamicElf` outputs. Returns `Inapplicable` for WebAssembly (`RequestedNativeArtifact::Wasm`), `--check`, `Psi`, and `Runtime` compilations under `--every-validator`, and returns `Unavailable` when explicitly requested by name on an inapplicable compilation.
- **Fail-Closed Retained Input & Object Binding Requirement:** Delegates through `published_object_verification::{verify_archive_fact_transport_accounting, verify_component_fact_transport_accounting, verify_object_fact_transport_accounting}`. Missing root, component, or private-body retained originals fail closed with `ReplayUnavailable`; mismatched physical/encoding, target-operation, or allocation originals belonging to another object fail closed (`PublishedObjectInvalid`).
- **Verified Native Boundaries:** Performs cross-stage `ProvedValueRanges::verify_transport_boundary` accounting across distinct retained stage representations: `NativeAdmit00 -> NativeTargetLower04` (`AbstractOperationPlan` -> `TargetOperationPlan`), `NativeTargetLower04 -> NativeSelect05` (`TargetOperationPlan` -> `LegalizedOperationPlan`), `NativeSelect05 -> NativeAllocate07` (`LegalizedOperationPlan` -> any distinct live intermediate selected/pre-allocation plans -> allocated `SelectedInstructionPlan`), and `NativeAllocate07 -> NativeEmit11` whenever current or register-homed selected plans differ from the allocated plan.

### Canonical Machine-Parseable Report Line (`fact_accounting_v1`)

`FactBoundaryAccountingReport::render_canonical_line()` and `parse_canonical_line()` define a lossless, single-line ASCII `key=value` format parseable in pure Omega (`.omg`) without JSON or regular-expression libraries:

```text
fact_accounting_v1 compiler=<rust|omega> from_stage=<stage> to_stage=<stage> machine_id=<u64> inventoried_families_mask=<u16> accounted_families_mask=<u16> inventoried_families_total=<u64> inventoried_families_accounted=<u64> facts_in=<u64> preserved=<u64> translated=<u64> legitimately_invalidated=<u64> discharged=<u64> retained_as_provenance=<u64> unexplained_loss=<u64> avoidable_rediscovery_count=<u64> invalidated_reused_count=<u64> silent_substitution_count=<u64> supported_cases=<u64> unsupported_cases=<u64> unresolved_cases=<u64> inapplicable_cases=<u64> wall_ms=<u64> peak_rss_kib=<u64> artifact_bytes=<u64> proof_searches=<u64> proof_verifications=<u64>
```

Parser invariants:

- Strict single-line single-space (`' '`) tokenization: rejects embedded `\n`, `\r`, `\t`, leading or trailing spaces, and consecutive spaces.
- Exact prefix `fact_accounting_v1` and exact 28-token field order.
- Pure ASCII decimal unsigned integers (`0..=9` only; rejects signed `+` or `-` prefixes).
- Valid `StageBoundary`: rejects Firewall A boundaries (any boundary touching `psi_optimize`) and backward stage transitions.
- Both bitmasks satisfy `(mask & !FactFamily::ALL_MASK) == 0` and `(accounted_families_mask & !inventoried_families_mask) == 0`.
- `inventoried_families_total == inventoried_families_mask.count_ones()` and `inventoried_families_accounted == accounted_families_mask.count_ones()`.
- Exact `u128` disposition conservation: `facts_in == preserved + translated + legitimately_invalidated + discharged + retained_as_provenance + unexplained_loss`.
- All four denominator fields (`supported_cases`, `unsupported_cases`, `unresolved_cases`, `inapplicable_cases`) are emitted verbatim on every line.

### Dashboard TSV Mapping (`# omega-fact-accounting/1`)

The Omega-written dashboard (`tools/fact_dashboard/`) consumes 28-column tab-separated records prefixed by `# omega-fact-accounting/1`. Every `FactBoundaryAccountingReport` maps deterministically onto those 28 columns:

- `compiler_impl`: `Rust` (`CompilerImplementation::Rust`) or `Omega` (`CompilerImplementation::Omega`).
- `stage_boundary`: `<from_stage>-><to_stage>` derived from `StageBoundary`.
- `machine_id`: decimal `machine_id` (or corpus rollup identifier when aggregated).
- `coverage_scope`: explicit harness tag (`corpus` or `architectural`), separating demonstrated corpus coverage from universal architectural guarantees.
- `inventoried_families_total`, `inventoried_families_accounted`, `facts_in`, `preserved`, `translated`, `legitimately_invalidated`, `discharged`, `retained_as_provenance`, `unexplained_loss`, `avoidable_rediscovery_count`, `invalidated_reused_count`, `silent_substitution_count`: copied verbatim from `FactBoundaryAccountingReport`.
- `undetected_mutations_count`, `rust_omega_qualified_total`, `rust_omega_qualified_agreed`: populated by the mutation harness and Rust/Omega differential runner (`0` for single-compiler runs).
- `supported_cases`, `unsupported_cases`, `unresolved_cases`, `inapplicable_cases`, `wall_ms`, `peak_rss_kib`, `artifact_bytes`, `proof_searches`, `proof_verifications`: copied verbatim from `AccountingDenominators` and `AccountingTelemetry`.

---

## 6. Native Operation-Evidence Extensions (`operation-evidence/src/fact_transport.rs`)

`source-rust/subsystems/compiler/psi-to-code/representations/operation-evidence/src/fact_transport.rs` extends `ProvedValueRanges` with an optional zero-copy `Option<Arc<NativeFactTransportTable>>` side-table without adding fields to `MachineValueRanges`, `SealedIndexOrder`, or `ValueRange`:

- **Entry-Contract Provenance (`EntryContractRangeProvenance`, `EntryContractOrderProvenance`, `EntryContractClauseOrigin`):** Binds `(machine, contract, value(s), clause_origin, clause_digest, proved_range/proved_order)` under domain-separated BLAKE3 digests (`omega.entry-contract-range-provenance.v1\0`, `omega.entry-contract-order-provenance.v1\0`, and `omega.declared-carrier-range-clause.v1\0` for `DeclaredCarrierType`) with independent `has_canonical_identity()` verification, strict `left < right` order canonicalization, and full-field deterministic sorting.
- **General Validated Sealed Site Facts (`SealedSiteFact`, `SealedSiteOwner`):** Carries validated `PSIOEVD\0` obligation facts (`Operation`, `Edge`, `Terminator`) with exact `FactFamily`, `FactSubjectIdentity`, `FactValidityScope`, and `[u8; 32]` `accepted_fact` preservation beyond `u64 < u64` index orders.
- **Many-to-One Physical Carrier Provenance (`PhysicalCarrier`, `RetainedProofIdentity`, `PhysicalCarrierEntry`, `PhysicalCarrierOrigins<'_>`):** Flat CSR `Arc` slices preserving canonically sorted leaf subjects and multiple independent `(ObligationId, accepted_fact, operation, disposition)` proof identities per `VirtualRegister`, `SelectedInstruction`, or `EClass`, with checked `carrier_origins_for_entry(&self, entry: &PhysicalCarrierEntry) -> Option<PhysicalCarrierOrigins<'_>>` and deterministic builder merging (`NativeFactTransportBuilder::build()` ignores empty carrier pushes and returns `None` when empty).
- **Boundary Accounting API (`ProvedValueRanges::account_transport_boundary`, `verify_transport_boundary`, `verify_transport_integrity`):** Verifies core range/seal integrity (rejecting inverted `ValueRange` and zero `SealedIndexOrder` digests) plus upstream-to-downstream conservation of parameter ranges, return ranges, parameter orders, `SealedIndexOrder` rows, `EntryContractRangeProvenance`, `EntryContractOrderProvenance`, `SealedSiteFact`, `PhysicalCarrierEntry` subjects and proof identities (including zero-proof carriers), and embedded `FactBoundaryLedger`s with reflexivity across multi-row tables. Invoked across retained native stage representations by `published_object_verification::{verify_archive_fact_transport_accounting, verify_component_fact_transport_accounting, verify_object_fact_transport_accounting}`.

---

## 7. Downstream Integration Contracts

| Consumer | Owned Boundary / Path | Exact Integration Surface |
|---|---|---|
| **M2 (Inventory & Dashboard)** | `wiki/development/fact_transport_inventory.md`, `tools/fact_dashboard/**` (`.omg`) | Map every compiler fact family to `FactFamily::ALL`; parse `fact_accounting_v1` lines from `FactBoundaryAccountingReport::render_canonical_line()` and preserve all 4 `AccountingDenominators` buckets per boundary. |
| **M3 (Source Checker, Publication & PSISYNC)** | `source-to-psi/pipeline/03_check/**`, `psi/artifact/**`, `psi/machines/effect-contracts/**` | Emit `FactBoundaryLedger` across `SourceCheck06 -> PsiPublish07`; keep wire updates synchronized with [encoding.md](../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md) and `mbx test -p terminal-wire --lib spec_tag_tables`; respect Firewall A, B, and C. |
| **M4 (Native Lowering & Entry Provenance)** | `psi-to-code/pipeline/00_admit/**`, `01_select/01_abstract-operations-to-selected-instructions/**` | Populate `EntryContractRangeProvenance`, `EntryContractOrderProvenance`, and `SealedSiteFact` via `NativeFactTransportBuilder` on `ProvedValueRanges` so entry-bound regions validate independently under `OMEGA_DAG_REQUIRE_IDENTITY=1`. |
| **M5 (Proof-Preserving Optimization)** | `01_select/02_selected-instructions-to-selected-instructions/**`, `02_allocate/**`, `03_emit/**` | Populate `PhysicalCarrierOrigins` / `RetainedProofIdentity` for many-to-one CSE, copy folding, and e-graph extraction (`TranslationBasis::ManyToOneCarrierMerge`), keep exact vs. wrapping arithmetic distinct, and attach explicit `BoundaryDisposition` witnesses to every exact-operation rewrite. |
| **M6 (Omega Self-Host Parity)** | `source/subsystems/compiler/**` | Mirror `FactOriginStage`, `FactFamily`, `BoundaryDisposition`, `fact_accounting_v1` line rendering, and register `FactTransportAccounting` as the 3rd validator (`VALIDATOR_ROSTER_COUNT = 3u64`) in `source/subsystems/compiler/psi-to-code/verification/stage-validators/stage_validators.omg`. |
| **E2E (Independent Verification & Mutations)** | `source-rust/subsystems/compiler/tests/fact_transport/**`, `psi-to-code/verification/published-objects/**` | Drive `validate_boundary_ledger`, `ProvedValueRanges::verify_transport_boundary`, `verify_retained_fact_transport`, `verify_archive_fact_transport_accounting`, and `--validator FactTransportAccounting` across positive/negative twins and all 6 mutation classes (`MUT-1`..`MUT-6`). |
