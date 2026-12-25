// Finished prelude storage ledger, reusable machine snapshots, and frozen-tail
// splice validation for Stage 05 elaboration.
//
// Directory map (`prelude_storage/`):
// - `prelude_storage.rs`: ledger, session/snapshot/normalization structs, prefix checks, and unit tests.
// - `session.rs`: `FinishedPreludeSession` preparation, frozen-tail capture, and eligibility masks.
// - `snapshots.rs`: `NormalizedPreludeModuleEnv`, `MachineSourcesSnapshot`, `NormalizedNominalCall`, and `MachineTablesSnapshot`.
// - `normalization.rs`: structural type, field, domain, and boundary normalization and live matching.
// - `key.rs`: referenced ID closure collection, live fingerprinting, and `FinishedPreludeKey` capture/matching.

// Cross-activation Stage 05 finished-storage reuse for closed, immutable Build
// prelude machines (`FinishedPreludeStorageLedger`).
//
// Scope boundary: this module owns fail-closed eligibility detection, zero-clone
// by-reference pre-storage structural key matching, thread-safe ledger lookup
// and recording, and post-storage per-machine reuse payloads for
// `finish_side_table_storage`. Ordinary compilations never construct a ledger;
// only Build activations sharing one immutable `BuildPrelude` supply one.
//
// Soundness invariant: a closed prelude machine `M` is reused if and only if
// every machine in `M`'s transitive call closure (including `InvokeOwned`
// cleanup callees), every transitively referenced `StructuralTypeDeclaration`,
// `StructuralDomainDeclaration`, `BoundaryMachineDeclaration`,
// `ServiceDeclaration`, `TerminalOpaqueRepresentation`, resolved identity
// string, module environment table, `nominal_calls` for `M`'s closure,
// `data_type_requires_origins` for referenced types, and every field of `M`'s
// pre-storage `MachineTables` and `MachineSources` match a previously finished
// closure bit-for-bit by exact structural equality (never hash equality alone).
// Entry machines (`slot == 0`), machines with dynamic calls, static reach
// bindings, `OwnedActivation`, or any non-prelude callee are always excluded.
// Hits are spliced only when every machine in the hit's closed sub-DAG also
// hits, and misses are recorded only after `finish_side_table_storage` returns
// `Ok(())` with zero suspension crossings on the recorded machine.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, RwLock};

use semantic_vocabulary::{
    BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId, Proposition, StructuralTypeId,
};
use source_symbol_table::source_inputs::SourceMap;
use terminal_check_tables::bindings::PlaceRow;
use terminal_check_tables::contracts::CollectionOperationContract;
use terminal_check_tables::edges::{EdgeRow, InvocationRow};
use terminal_check_tables::obligations::ObligationRow;
use terminal_check_tables::program::{
    Branch, Elaboration, EstablishedCondition, MachineSources, SourceOrigin, Unreachable,
};
use terminal_check_tables::values::{KnowledgeRow, ValueRow};
use terminal_check_tables::{
    AppliedOperation, ErasedFieldTerm, ExactPlaceId, MachineTables, QuotientSoundness,
    RealizedGuarantee,
};
use terminal_psi::generic_calls::{CallTypePosition, NominalCallType};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, CallSite, CrashRouteBucket,
    NominalDeclarationIdentity, ServiceDeclaration, StructuralDomainDeclaration,
    StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
    StructuralReferentIdentity, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalIdentityIndex, TerminalIdentityTable, TerminalMachine, TerminalModule,
    TerminalOpaqueRepresentation,
};

const BUCKET_COUNT: usize = 64;
const MAX_ENTRIES_PER_BUCKET: usize = 16;

/// Thread-safe ledger of Stage 05 finished closed prelude machines shared across
/// Build activations that reuse the same immutable `BuildPrelude`.
#[derive(Debug)]
pub struct FinishedPreludeStorageLedger {
    buckets: Vec<RwLock<Vec<StoredFinishedPreludeMachine>>>,
    module_envs: RwLock<Vec<Arc<NormalizedPreludeModuleEnv>>>,
    published_boundaries: RwLock<Vec<StoredPublishedBoundaries>>,
}

impl Default for FinishedPreludeStorageLedger {
    fn default() -> Self {
        Self::new()
    }
}

impl FinishedPreludeStorageLedger {
    pub fn new() -> Self {
        let mut buckets = Vec::with_capacity(BUCKET_COUNT);
        for _ in 0..BUCKET_COUNT {
            buckets.push(RwLock::new(Vec::new()));
        }
        Self {
            buckets,
            module_envs: RwLock::new(Vec::new()),
            published_boundaries: RwLock::new(Vec::new()),
        }
    }

    fn intern_module_env(
        &self,
        env: NormalizedPreludeModuleEnv,
    ) -> Arc<NormalizedPreludeModuleEnv> {
        if let Ok(guard) = self.module_envs.read()
            && let Some(existing) = guard.iter().find(|stored| ***stored == env)
        {
            return Arc::clone(existing);
        }
        let arc = Arc::new(env);
        if let Ok(mut guard) = self.module_envs.write() {
            if let Some(existing) = guard.iter().find(|stored| ***stored == *arc) {
                return Arc::clone(existing);
            }
            if guard.len() < 32 {
                guard.push(Arc::clone(&arc));
            }
        }
        arc
    }

    fn bucket_index(fingerprint: u64) -> usize {
        (fingerprint as usize) & (BUCKET_COUNT - 1)
    }

    #[allow(clippy::too_many_arguments)]
    fn lookup_live(
        &self,
        fingerprint: u64,
        machine_id: MachineId,
        elaboration: &Elaboration,
        tables: &MachineTables,
        sources: &MachineSources,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
        verified_envs: &mut Vec<usize>,
    ) -> Option<Arc<FinishedPreludeEntry>> {
        let bucket = self.buckets[Self::bucket_index(fingerprint)].read().ok()?;
        for stored in bucket.iter() {
            if stored.key.fingerprint == fingerprint
                && stored.key.machine_id == machine_id
                && stored.key.matches_live(
                    elaboration,
                    tables,
                    sources,
                    sub_slots,
                    sub_machine_ids,
                    referenced_boundary_ids,
                    referenced_type_ids,
                    verified_envs,
                )
            {
                return Some(Arc::clone(&stored.entry));
            }
        }
        None
    }

    fn insert(&self, key: FinishedPreludeKey, entry: FinishedPreludeEntry) {
        let Ok(mut bucket) = self.buckets[Self::bucket_index(key.fingerprint)].write() else {
            return;
        };
        if bucket.len() >= MAX_ENTRIES_PER_BUCKET {
            return;
        }
        for stored in bucket.iter() {
            if stored.key.fingerprint == key.fingerprint && stored.key == key {
                return;
            }
        }
        bucket.push(StoredFinishedPreludeMachine {
            key,
            entry: Arc::new(entry),
        });
    }

    pub(crate) fn lookup_published_boundaries(
        &self,
        rows: &arena::IdTable<BoundaryMachineId, crate::declare::boundaries::BoundarySource>,
        structural_types: &[StructuralTypeDeclaration],
        domain_sources: &arena::IdTable<
            semantic_vocabulary::DomainSemanticId,
            terminal_check_tables::program::DomainSource,
        >,
        services: &[ServiceDeclaration],
        pre_identities: &TerminalIdentityTable,
    ) -> Option<(Vec<Arc<str>>, Vec<BoundaryMachineDeclaration>)> {
        let guard = self.published_boundaries.read().ok()?;
        let row_count = rows.len();
        for stored in guard.iter() {
            if stored.sources.len() != row_count
                || stored.structural_types != structural_types
                || stored.services != services
                || !domain_sources_eq(&stored.domain_sources, domain_sources)
                || !stored
                    .sources
                    .iter()
                    .zip(rows.iter().map(|(_, row)| row))
                    .all(|(stored_source, live_source)| stored_source == live_source)
                || !identity_prefix_compatible(
                    pre_identities,
                    stored.pre_identities_len,
                    &stored.added_identities,
                    &stored.pre_identities,
                )
                || !stored.declarations.iter().all(|decl| {
                    boundary_prefix_identities_match(
                        decl,
                        stored.pre_identities_len,
                        &stored.pre_identities,
                        pre_identities,
                    )
                })
            {
                continue;
            }
            return Some((stored.added_identities.clone(), stored.declarations.clone()));
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_published_boundaries(
        &self,
        rows: &arena::IdTable<BoundaryMachineId, crate::declare::boundaries::BoundarySource>,
        structural_types: &[StructuralTypeDeclaration],
        domain_sources: &arena::IdTable<
            semantic_vocabulary::DomainSemanticId,
            terminal_check_tables::program::DomainSource,
        >,
        services: &[ServiceDeclaration],
        pre_identities: TerminalIdentityTable,
        added_identities: Vec<Arc<str>>,
        declarations: &[BoundaryMachineDeclaration],
    ) {
        let Ok(mut guard) = self.published_boundaries.write() else {
            return;
        };
        if guard.len() >= MAX_ENTRIES_PER_BUCKET {
            return;
        }
        let sources: Vec<crate::declare::boundaries::BoundarySource> =
            rows.iter().map(|(_, row)| row.clone()).collect();
        let domain_sources_vec: Vec<terminal_check_tables::program::DomainSource> =
            domain_sources.iter().map(|(_, row)| row.clone()).collect();
        if guard.iter().any(|stored| {
            stored.pre_identities == pre_identities
                && stored.sources == sources
                && stored.structural_types == structural_types
                && stored.services == services
                && stored.domain_sources.len() == domain_sources_vec.len()
                && stored.domain_sources.iter().zip(&domain_sources_vec).all(
                    |(stored_source, live_source)| {
                        stored_source.application == live_source.application
                            && stored_source.label == live_source.label
                    },
                )
        }) {
            return;
        }
        let mut pre_identities_len = 1u32;
        while pre_identities
            .text(TerminalIdentityIndex(pre_identities_len))
            .is_some()
        {
            pre_identities_len += 1;
        }
        guard.push(StoredPublishedBoundaries {
            sources,
            structural_types: structural_types.to_vec(),
            domain_sources: domain_sources_vec,
            services: services.to_vec(),
            pre_identities_len,
            pre_identities,
            added_identities,
            declarations: declarations.to_vec(),
        });
    }

    #[cfg(test)]
    fn entry_count(&self) -> usize {
        self.buckets
            .iter()
            .map(|bucket| bucket.read().map(|guard| guard.len()).unwrap_or(0))
            .sum()
    }
}

#[derive(Debug)]
struct StoredPublishedBoundaries {
    sources: Vec<crate::declare::boundaries::BoundarySource>,
    structural_types: Vec<StructuralTypeDeclaration>,
    domain_sources: Vec<terminal_check_tables::program::DomainSource>,
    services: Vec<ServiceDeclaration>,
    pre_identities_len: u32,
    pre_identities: TerminalIdentityTable,
    added_identities: Vec<Arc<str>>,
    declarations: Vec<BoundaryMachineDeclaration>,
}

/// Checks whether a live `TerminalIdentityTable` has the exact same length as a
/// recorded prelude snapshot, keeps every shared identity string that is NOT
/// solely `M1`'s unique package/machine name at the same slot, and has no
/// collision with `added_identities`.
fn identity_prefix_compatible(
    live: &TerminalIdentityTable,
    stored_len: u32,
    added_identities: &[Arc<str>],
    stored: &TerminalIdentityTable,
) -> bool {
    if live.text(TerminalIdentityIndex(stored_len)).is_some()
        || (stored_len > 1 && live.text(TerminalIdentityIndex(stored_len - 1)).is_none())
    {
        return false;
    }
    let _ = stored;
    for (offset, text) in added_identities.iter().enumerate() {
        if let Some(existing) = live.index_of(text)
            && existing.0 != stored_len + offset as u32
        {
            return false;
        }
    }
    true
}

fn check_prefix_id(
    id: TerminalIdentityIndex,
    stored_len: u32,
    stored: &TerminalIdentityTable,
    live: &TerminalIdentityTable,
) -> bool {
    if id.is_absent() || id.0 >= stored_len {
        return true;
    }
    stored.text(id) == live.text(id)
}

fn boundary_prefix_identities_match(
    decl: &BoundaryMachineDeclaration,
    stored_len: u32,
    stored: &TerminalIdentityTable,
    live: &TerminalIdentityTable,
) -> bool {
    if !check_prefix_id(decl.identity, stored_len, stored, live)
        || !check_prefix_id(decl.owner.identity(), stored_len, stored, live)
    {
        return false;
    }
    if let Some(checked) = &decl.declaration {
        let source_ref = &checked.source;
        if !check_prefix_id(source_ref.machine.identity(), stored_len, stored, live)
            || !check_prefix_id(source_ref.state.identity(), stored_len, stored, live)
            || !check_prefix_id(source_ref.semantic_declaration, stored_len, stored, live)
            || !check_prefix_id(source_ref.callable, stored_len, stored, live)
            || !check_prefix_id(source_ref.result_type, stored_len, stored, live)
            || !source_ref
                .parameter_types
                .iter()
                .all(|&id| check_prefix_id(id, stored_len, stored, live))
        {
            return false;
        }
    }
    true
}

fn domain_sources_eq(
    stored: &[terminal_check_tables::program::DomainSource],
    live: &arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
) -> bool {
    stored.len() == live.len()
        && stored
            .iter()
            .zip(live.iter().map(|(_, row)| row))
            .all(|(stored_source, live_source)| {
                stored_source.application == live_source.application
                    && stored_source.label == live_source.label
            })
}

#[derive(Debug)]
struct StoredFinishedPreludeMachine {
    key: FinishedPreludeKey,
    entry: Arc<FinishedPreludeEntry>,
}

/// Frozen Stage 05 elaboration + finished-storage payload for a closed immutable
/// prelude tail range (`first_machine_id..=last_machine_id`).
#[derive(Debug)]
pub(crate) struct FrozenTailElaboration {
    pub(crate) first_machine_id: MachineId,
    pub(crate) last_machine_id: MachineId,
    pub(crate) pre_identities: TerminalIdentityTable,
    pub(crate) added_identities: Vec<Arc<str>>,
    pub(crate) entries: Vec<FinishedPreludeEntry>,
}

impl FrozenTailElaboration {
    pub(crate) fn prefix_identities_compatible(&self, live: &TerminalIdentityTable) -> bool {
        let mut stored_len = 1u32;
        while self
            .pre_identities
            .text(TerminalIdentityIndex(stored_len))
            .is_some()
        {
            stored_len += 1;
        }
        if !identity_prefix_compatible(
            live,
            stored_len,
            &self.added_identities,
            &self.pre_identities,
        ) {
            return false;
        }
        for entry in &self.entries {
            if let Some(decl) = &entry.machine.declaration
                && (!check_prefix_id(
                    decl.machine.identity(),
                    stored_len,
                    &self.pre_identities,
                    live,
                ) || !check_prefix_id(
                    decl.state.identity(),
                    stored_len,
                    &self.pre_identities,
                    live,
                ) || !check_prefix_id(
                    decl.semantic_declaration,
                    stored_len,
                    &self.pre_identities,
                    live,
                ) || !check_prefix_id(decl.callable, stored_len, &self.pre_identities, live)
                    || !check_prefix_id(decl.result_type, stored_len, &self.pre_identities, live)
                    || !decl
                        .parameter_types
                        .iter()
                        .all(|&id| check_prefix_id(id, stored_len, &self.pre_identities, live)))
            {
                return false;
            }
        }
        true
    }
}

/// Completed Stage 05 `finish_side_table_storage` outputs for one closed prelude machine.
#[derive(Debug)]
pub(crate) struct FinishedPreludeEntry {
    pub(crate) machine: TerminalMachine,
    pub(crate) tables: MachineTables,
    pub(crate) sources: MachineSources,
    pub(crate) data_requires_origins: Vec<(MachineId, OperationId, u32, u32)>,
    pub(crate) semantics: Option<terminal_semantics::BorrowedStorageMachineSemantics>,
}

/// Per-activation Stage 05 finished-storage reuse state carried across
/// `finish_side_table_storage`.
pub(crate) struct FinishedPreludeSession {
    pub(crate) finished_slots: Vec<bool>,
    pub(crate) spliced_data_requires_origins: Vec<(MachineId, OperationId, u32, u32)>,
    pub(crate) spliced_contract_updates: Vec<((TerminalIdentityIndex, [u8; 32]), [u8; 32])>,
    pub(crate) seeded_semantics: Vec<(usize, terminal_semantics::BorrowedStorageMachineSemantics)>,
    pending_records: Vec<PendingFinishedRecord>,
}

struct PendingFinishedRecord {
    slot: usize,
    machine_id: MachineId,
    key: FinishedPreludeKey,
}

mod key;
mod normalization;
mod session;
mod snapshots;

use key::{collect_referenced_ids, compute_live_fingerprint};
use normalization::{
    identity_text_at, normalize_boundary, normalize_domain, normalize_structural_type,
    take_identity,
};

#[derive(Debug, PartialEq, Eq)]
struct NormalizedPreludeModuleEnv {
    vocabulary_marker: terminal_psi::VocabularyMarker,
    root_service_reach: terminal_psi::TerminalRootServiceReach,
    referenced_services: Vec<NormalizedService>,
    scalar_qualifications: NormalizedScalarQualifications,
    scalars: terminal_psi::ScalarDeclarations,
    access: terminal_psi::AccessDeclarations,
    proofs: terminal_psi::ProgramProofs,
    layouts: terminal_psi::LayoutDeclarations,
}

#[derive(Debug, PartialEq, Eq)]
struct FinishedPreludeKey {
    fingerprint: u64,
    machine_id: MachineId,
    module_env: Arc<NormalizedPreludeModuleEnv>,
    sub_machines: Vec<TerminalMachine>,
    machine_envelopes: Vec<Option<terminal_psi::TerminalMachineEnvelope>>,
    boundary_envelopes: Vec<Option<terminal_psi::TerminalBoundaryEnvelope>>,
    referenced_types: Vec<NormalizedStructuralType>,
    referenced_referents: Vec<NormalizedReferent>,
    referenced_domains: Vec<NormalizedStructuralDomain>,
    referenced_boundaries: Vec<NormalizedBoundaryMachine>,
    referenced_opaque_representations: Vec<NormalizedOpaqueRepresentation>,
    structural_qualification_changes: Vec<terminal_psi::StructuralQualificationChange>,
    machine_tables: MachineTablesSnapshot,
    machine_sources: MachineSourcesSnapshot,
    nominal_calls: Vec<NormalizedNominalCall>,
    data_type_requires_origins: Vec<(StructuralTypeId, Vec<Option<usize>>)>,
}

/// Exhaustive structural snapshot of `MachineSources` for one machine.
#[derive(Debug, PartialEq, Eq)]
struct MachineSourcesSnapshot {
    blocks: Vec<SourceOrigin>,
    operations: Vec<SourceOrigin>,
    edges: Vec<SourceOrigin>,
    obligations: Vec<SourceOrigin>,
    call_targets: Vec<(CallSite, source_text::SourceSpan)>,
    heads: Vec<(BlockId, MachineId)>,
    predicate_establishments: Vec<(BlockId, EstablishedCondition)>,
    unreachable: Vec<Unreachable>,
    branches: Vec<Branch>,
    dead_wildcards: Vec<SourceOrigin>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedNominalCall {
    caller: MachineId,
    site: CallSite,
    callee: MachineId,
    position: CallTypePosition,
    actual: StructuralTypeId,
    expected: StructuralTypeId,
    actual_constructor: StructuralTypeId,
    expected_constructor: StructuralTypeId,
    declaration_text: Option<std::sync::Arc<str>>,
    actual_application_text: Option<std::sync::Arc<str>>,
    expected_application_text: Option<std::sync::Arc<str>>,
    const_arguments: Vec<(u32, semantic_vocabulary::ScalarTerm)>,
    same_family_transport: bool,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedStructuralType {
    declaration: StructuralTypeDeclaration,
    identity_texts: Vec<Option<std::sync::Arc<str>>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedReferent {
    referent: StructuralReferentIdentity,
    identity_text: Option<std::sync::Arc<str>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedStructuralDomain {
    declaration: StructuralDomainDeclaration,
    identity_texts: Vec<Option<std::sync::Arc<str>>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedBoundaryMachine {
    declaration: BoundaryMachineDeclaration,
    identity_texts: Vec<Option<std::sync::Arc<str>>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedService {
    declaration: ServiceDeclaration,
    identity_text: Option<std::sync::Arc<str>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedScalarQualifications {
    catalog: terminal_psi::ScalarQualificationCatalog,
    domain_identity_texts: Vec<Option<std::sync::Arc<str>>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedOpaqueRepresentation {
    representation: TerminalOpaqueRepresentation,
    identity_texts: Vec<Option<std::sync::Arc<str>>>,
}

/// Exhaustive structural snapshot of `MachineTables` for one machine.
#[derive(Debug, PartialEq, Eq)]
struct MachineTablesSnapshot {
    cpu_obligations: Vec<(
        semantic_vocabulary::OperationId,
        language_core::cpu_features::CpuFeature,
        language_core::cpu_features::CpuFeaturePolicy,
    )>,
    has_body_law_contract: bool,
    values: Vec<ValueRow>,
    knowledge: Vec<(KnowledgeRow, Option<Proposition>)>,
    places: Vec<PlaceRow>,
    roots: Vec<ExactPlaceId>,
    obligations: Vec<ObligationRow>,
    edges: Vec<EdgeRow>,
    invocations: Vec<InvocationRow>,
    collection_contracts: Vec<CollectionOperationContract>,
    erased_field_terms: Vec<ErasedFieldTerm>,
    mutable_omission_constructions: Vec<semantic_vocabulary::OperationId>,
    mutable_omission_stores: Vec<(
        semantic_vocabulary::OperationId,
        semantic_vocabulary::OperationId,
    )>,
    omitted_field_initializations: Vec<(
        semantic_vocabulary::OperationId,
        semantic_vocabulary::OperationId,
        semantic_vocabulary::StructuralFieldId,
    )>,
    omission_scope_exits: Vec<(semantic_vocabulary::BlockId, PlaceId)>,
    quotient_soundness: Vec<QuotientSoundness>,
    applied_operations: Vec<AppliedOperation>,
    restated_ensures: Vec<(u32, u32)>,
    realized_guarantees: Vec<RealizedGuarantee>,
    record_index_equalities: Vec<Proposition>,
    index_arguments_scalars: Vec<(symbols::SymbolHandle, semantic_vocabulary::ScalarTerm)>,
    index_arguments_operations: Vec<(
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::ClauseDeclaration,
    )>,
    has_index_arguments: bool,
    crash_summaries: Vec<(MachineId, Vec<CrashRouteBucket>)>,
    forwarded_suppliers: Vec<(semantic_vocabulary::InvocationSite, (u32, u32), (u32, u32))>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::side_table_lowering::{
        BuildPreludeLoweringReuse, SideTableLoweringInput, SideTableLoweringRequest,
        lower_side_table_compilation,
    };
    use arena::HandleSpan;
    use numeric_literals::IntegerLiteral;
    use prepared_source::side_table::{PreparedSideTable, SpecId};
    use source_admission::SourceOrigin as FileOrigin;
    use source_text::{SourceId, SourceSpan, Span};
    use std::path::PathBuf;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{Item, Machine, State};
    use syntax_trees::statement::{
        StatementNode, TableTransition, TransitionExit, TransitionGuardNode, TransitionTargetNode,
    };
    use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
    use terminal_check_tables::program::SourceOrigin;
    use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

    fn lower_two_machine_program(
        helper_origin: FileOrigin,
        helper_const: u64,
        ledger: Option<&FinishedPreludeStorageLedger>,
    ) -> (Elaboration, SourceMap) {
        let mut files = SourceMap::default();
        let user_pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]);
        let user_sid = files
            .add_with_metadata(
                PathBuf::from("user/build.omg"),
                String::from("machine build() -> u64 { helper() }"),
                PathBuf::from("user"),
                user_pkg,
                FileOrigin::User,
            )
            .source_id;
        let prelude_sid = files
            .add_with_metadata(
                PathBuf::from("toolchain/helper.omg"),
                String::from("machine helper() -> u64 { 42u64 }"),
                PathBuf::from("toolchain"),
                None,
                helper_origin,
            )
            .source_id;

        let span =
            |sid: SourceId, start: usize, end: usize| SourceSpan::new(sid, Span::new(start, end));
        let ident = |name: &str, sid: SourceId, start: usize| {
            Identifier::new(name, span(sid, start, start + name.len()))
        };

        let mut syntax = SyntaxTrees::new(user_sid);
        let u64_ty_user = syntax
            .type_references
            .insert_named(ident("u64", user_sid, 19));
        let u64_ty_prelude = syntax
            .type_references
            .insert_named(ident("u64", prelude_sid, 20));

        let helper_lit =
            syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(
                    helper_const as i64,
                )));
        let helper_target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(helper_lit));
        let helper_transition = syntax.statements.insert_transition(TableTransition {
            target: helper_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: span(prelude_sid, 26, 31),
            ..Default::default()
        });
        let helper_ret = syntax
            .statements
            .insert(StatementNode::Transition(helper_transition));
        let helper_stmts_slot = syntax.items.append_statement_handle(helper_ret);
        let helper_state = syntax.items.insert_state(&State {
            name: ident("entry", prelude_sid, 8),
            parameters: HandleSpan::empty(),
            return_type: u64_ty_prelude,
            statements: HandleSpan::from_parts(helper_stmts_slot, 1),
            ..Default::default()
        });
        let helper_states_slot = syntax.items.append_state_handle(helper_state);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("helper", prelude_sid, 8),
            is_public: true,
            terminates_guarantee: true,
            states: HandleSpan::from_parts(helper_states_slot, 1),
            ..Machine::default()
        }));

        let callee_member = syntax
            .expressions
            .append_identifier_path_member(ident("helper", user_sid, 25));
        let callee_expr = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(callee_member, 1),
            application: None,
        });
        let call_expr =
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: callee_expr,
                    receiver: ExpressionHandle::invalid(),
                    target: ident("helper", user_sid, 25),
                    target_is_static: false,
                    is_runtime_invoke: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: HandleSpan::empty(),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })));
        let build_target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(call_expr));
        let build_transition = syntax.statements.insert_transition(TableTransition {
            target: build_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: span(user_sid, 25, 33),
            ..Default::default()
        });
        let build_ret = syntax
            .statements
            .insert(StatementNode::Transition(build_transition));
        let build_stmts_slot = syntax.items.append_statement_handle(build_ret);
        let build_state = syntax.items.insert_state(&State {
            name: ident("entry", user_sid, 8),
            parameters: HandleSpan::empty(),
            return_type: u64_ty_user,
            statements: HandleSpan::from_parts(build_stmts_slot, 1),
            ..Default::default()
        });
        let build_states_slot = syntax.items.append_state_handle(build_state);
        let build_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("build", user_sid, 8),
            is_public: true,
            terminates_guarantee: true,
            states: HandleSpan::from_parts(build_states_slot, 1),
            ..Machine::default()
        }));

        let dense = DenseSyntaxIndex::from_trees(&syntax);
        let counts = dense.table_counts();
        let mut resolved = ResolvedSideTable::from_counts(counts);
        let helper_sym = SymbolId::new(1).unwrap();
        let build_sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense, helper_item, helper_sym);
        resolved.bind_item_symbol(&dense, build_item, build_sym);
        resolved.bind_expression_symbol(&dense, callee_expr, helper_sym);
        resolved.bind_expression_symbol(&dense, call_expr, helper_sym);

        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: counts.item_count,
            expression_count: counts.expression_count,
            statement_count: counts.statement_count,
            type_reference_count: counts.type_reference_count,
            symbol_count: 4,
        });
        typed
            .bind_type_reference_type(dense.type_reference_slot(u64_ty_user).unwrap(), TypeId::U64);
        typed.bind_type_reference_type(
            dense.type_reference_slot(u64_ty_prelude).unwrap(),
            TypeId::U64,
        );
        typed.bind_expression_type(dense.expression_slot(helper_lit).unwrap(), TypeId::U64);
        typed.bind_expression_type(dense.expression_slot(call_expr).unwrap(), TypeId::U64);

        let mut prepared = PreparedSideTable::new();
        prepared.register_monomorphic_specialization(
            build_sym.raw(),
            0,
            false,
            0,
            dense.expressions.len() as u32,
        );
        prepared.register_monomorphic_specialization(
            helper_sym.raw(),
            0,
            false,
            0,
            dense.expressions.len() as u32,
        );

        let elab = lower_side_table_compilation(
            SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: Some(SpecId::from_zero_based(0)),
            },
            SideTableLoweringRequest {
                sources: Some(&files),
                publication: terminal_codec::TerminalPublication::Invocation,
                prelude_reuse: BuildPreludeLoweringReuse {
                    declarations: None,
                    finished_storage: ledger,
                },
                ..Default::default()
            },
        )
        .expect("two-machine lowering must succeed")
        .elaboration;
        assert_eq!(elab.module.machines.len(), 2);
        (elab, files)
    }

    #[test]
    fn identity_prefix_compatible_allows_user_slot_drift_and_refuses_collisions() {
        use terminal_psi::TerminalIdentityTableBuilder;

        let mut stored_builder = TerminalIdentityTableBuilder::default();
        let user_slot = stored_builder.intern("pkg_a::build::entry");
        let shared_slot = stored_builder.intern("BuildBindingOperations::describe_service");
        let stored = stored_builder.build();
        let added = vec![Arc::from("prelude::helper::entry")];

        // Positive: user M1 slot changed, length unchanged, referenced prelude slot unchanged.
        let mut live_ok = TerminalIdentityTableBuilder::default();
        let _ = live_ok.intern("pkg_b::build::entry");
        let live_shared = live_ok.intern("BuildBindingOperations::describe_service");
        let live_ok = live_ok.build();
        assert_eq!(live_shared, shared_slot);
        assert!(super::identity_prefix_compatible(
            &live_ok, 3, &added, &stored
        ));
        assert!(super::check_prefix_id(shared_slot, 3, &stored, &live_ok));
        assert!(!super::check_prefix_id(user_slot, 3, &stored, &live_ok));

        // Negative: live table length differs.
        let mut live_short = TerminalIdentityTableBuilder::default();
        let _ = live_short.intern("pkg_b::build::entry");
        let live_short = live_short.build();
        assert!(!super::identity_prefix_compatible(
            &live_short,
            3,
            &added,
            &stored
        ));

        // Negative: an added identity already exists at a prefix slot (collision).
        let mut live_collide = TerminalIdentityTableBuilder::default();
        let _ = live_collide.intern("prelude::helper::entry");
        let _ = live_collide.intern("BuildBindingOperations::describe_service");
        let live_collide = live_collide.build();
        assert!(!super::identity_prefix_compatible(
            &live_collide,
            3,
            &added,
            &stored
        ));
    }

    #[test]
    fn finished_prelude_storage_reuses_closed_toolchain_helper_and_fails_closed() {
        let ledger = FinishedPreludeStorageLedger::new();

        // 1. Baseline reference lowering with no ledger.
        let (elab_ref, _) = lower_two_machine_program(FileOrigin::Toolchain, 42, None);
        assert_eq!(ledger.entry_count(), 0);

        // 2. First lowering with ledger: misses slot 1, runs storage, records slot 1 (never slot 0).
        let (elab_first, _) = lower_two_machine_program(FileOrigin::Toolchain, 42, Some(&ledger));
        assert_eq!(ledger.entry_count(), 1);
        assert_eq!(elab_first.module.machines, elab_ref.module.machines);
        assert_eq!(elab_first.module.execution, elab_ref.module.execution);
        assert_eq!(
            elab_first.data_requires_origins,
            elab_ref.data_requires_origins
        );

        // 3. Second identical lowering with ledger: hits slot 1, keeps entry_count == 1,
        //    and produces bit-for-bit identical TerminalModule + data_requires_origins.
        let (elab_second, _) = lower_two_machine_program(FileOrigin::Toolchain, 42, Some(&ledger));
        assert_eq!(ledger.entry_count(), 1);
        assert_eq!(elab_second.module.machines, elab_ref.module.machines);
        assert_eq!(elab_second.module.execution, elab_ref.module.execution);
        assert_eq!(
            elab_second.data_requires_origins,
            elab_ref.data_requires_origins
        );

        // 4. Negative: modified helper IR must fail closed (miss and record distinct entry).
        let (elab_diff_ref, _) = lower_two_machine_program(FileOrigin::Toolchain, 99, None);
        let (elab_diff, _) = lower_two_machine_program(FileOrigin::Toolchain, 99, Some(&ledger));
        assert_eq!(ledger.entry_count(), 2);
        assert_eq!(elab_diff.module.machines, elab_diff_ref.module.machines);
        assert_ne!(elab_diff.module.machines, elab_ref.module.machines);

        // 5. Negative: non-toolchain helper (FileOrigin::User) must be excluded entirely.
        let (mut elab_user, files_user) =
            lower_two_machine_program(FileOrigin::User, 42, Some(&ledger));
        assert_eq!(ledger.entry_count(), 2);
        assert!(
            FinishedPreludeSession::prepare(&mut elab_user, Some(&files_user), &ledger).is_none()
        );

        // 6. Direct fail-closed verification of MachineTables and MachineSources mutations.
        let probe_ledger = FinishedPreludeStorageLedger::new();
        let (mut elab_probe, files_probe) =
            lower_two_machine_program(FileOrigin::Toolchain, 42, None);
        let first_session =
            FinishedPreludeSession::prepare(&mut elab_probe, Some(&files_probe), &probe_ledger)
                .expect("probe must plan");
        assert_eq!(first_session.finished_slots, vec![false, false]);
        assert_eq!(first_session.pending_records.len(), 1);
        first_session.finish_and_record(&elab_probe, None, &probe_ledger);

        let (mut elab_hit, files_hit) = lower_two_machine_program(FileOrigin::Toolchain, 42, None);
        let hit_session =
            FinishedPreludeSession::prepare(&mut elab_hit, Some(&files_hit), &probe_ledger)
                .expect("identical probe must hit");
        assert_eq!(hit_session.finished_slots, vec![false, true]);
        assert!(hit_session.pending_records.is_empty());

        let (mut elab_bad_tables, files_bad_tables) =
            lower_two_machine_program(FileOrigin::Toolchain, 42, None);
        elab_bad_tables
            .tables
            .machines
            .get_mut(MachineId::new(2).unwrap())
            .unwrap()
            .has_body_law_contract = true;
        let miss_tables = FinishedPreludeSession::prepare(
            &mut elab_bad_tables,
            Some(&files_bad_tables),
            &probe_ledger,
        )
        .expect("mutated tables must plan as miss");
        assert_eq!(miss_tables.finished_slots, vec![false, false]);
        assert_eq!(miss_tables.pending_records.len(), 1);

        let (mut elab_bad_sources, files_bad_sources) =
            lower_two_machine_program(FileOrigin::Toolchain, 42, None);
        elab_bad_sources
            .sources
            .get_mut(MachineId::new(2).unwrap())
            .unwrap()
            .dead_wildcards
            .push(SourceOrigin::of(SourceSpan::new(
                SourceId(1),
                Span::new(0, 1),
            )));
        let miss_sources = FinishedPreludeSession::prepare(
            &mut elab_bad_sources,
            Some(&files_bad_sources),
            &probe_ledger,
        )
        .expect("mutated sources must plan as miss");
        assert_eq!(miss_sources.finished_slots, vec![false, false]);
        assert_eq!(miss_sources.pending_records.len(), 1);
    }
}
