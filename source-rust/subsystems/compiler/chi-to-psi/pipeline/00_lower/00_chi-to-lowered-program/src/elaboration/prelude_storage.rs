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

use crate::handoff::{FinishedPreludeEntry, FrozenTailElaboration, SourceOriginMap};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, StructuralTypeId};
use terminal_check_tables::MachineTables;
use terminal_check_tables::program::{Elaboration, MachineSources};
use terminal_psi::generic_calls::{CallTypePosition, NominalCallType};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, CallSite, NominalDeclarationIdentity,
    ServiceDeclaration, StructuralDomainDeclaration, StructuralEstablishmentRoute,
    StructuralFieldDeclaration, StructuralFieldType, StructuralReferentIdentity,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex, TerminalIdentityTable,
    TerminalMachine, TerminalModule, TerminalOpaqueRepresentation,
};

const BUCKET_COUNT: usize = 64;
const MAX_ENTRIES_PER_BUCKET: usize = 16;

#[derive(Clone, Copy)]
pub(super) struct LivePreludeMachine<'a> {
    pub elaboration: &'a Elaboration,
    pub tables: &'a MachineTables,
    pub sources: &'a MachineSources,
    pub sub_slots: &'a [usize],
    pub sub_machine_ids: &'a [MachineId],
    pub referenced_boundary_ids: &'a [BoundaryMachineId],
    pub referenced_type_ids: &'a [StructuralTypeId],
}

#[derive(Clone, Copy)]
pub(crate) struct PublishedBoundaryContext<'a> {
    pub rows: &'a arena::IdTable<BoundaryMachineId, crate::declare::boundaries::BoundarySource>,
    pub structural_types: &'a [StructuralTypeDeclaration],
    pub domain_sources: &'a arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
    pub services: &'a [ServiceDeclaration],
}

/// Thread-safe ledger of Stage 05 finished closed prelude machines shared across
/// Build activations that reuse the same immutable `BuildPrelude`.
#[derive(Debug)]
pub struct FinishedPreludeStorageLedger {
    buckets: [RwLock<Vec<StoredFinishedPreludeMachine>>; BUCKET_COUNT],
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
        Self {
            buckets: std::array::from_fn(|_| RwLock::new(Vec::new())),
            module_envs: RwLock::new(Vec::new()),
            published_boundaries: RwLock::new(Vec::new()),
        }
    }

    pub fn clear(&self) {
        for bucket in &self.buckets {
            if let Ok(mut guard) = bucket.write() {
                guard.clear();
                guard.shrink_to_fit();
            }
        }
        if let Ok(mut guard) = self.module_envs.write() {
            guard.clear();
            guard.shrink_to_fit();
        }
        if let Ok(mut guard) = self.published_boundaries.write() {
            guard.clear();
            guard.shrink_to_fit();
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

    fn lookup_live(
        &self,
        fingerprint: u64,
        machine_id: MachineId,
        live: LivePreludeMachine<'_>,
        verified_envs: &mut Vec<usize>,
    ) -> Option<Arc<FinishedPreludeEntry>> {
        let bucket = self.buckets[Self::bucket_index(fingerprint)].read().ok()?;
        for stored in bucket.iter() {
            if stored.key.fingerprint == fingerprint
                && stored.key.machine_id == machine_id
                && stored.key.matches_live(live, verified_envs)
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
    ) -> Option<(Arc<[Arc<str>]>, Arc<[BoundaryMachineDeclaration]>)> {
        let guard = self.published_boundaries.read().ok()?;
        let row_count = rows.len();
        for stored in guard.iter() {
            if stored.sources.len() != row_count
                || stored.structural_types.as_ref() != structural_types
                || stored.services.as_ref() != services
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
            return Some((
                Arc::clone(&stored.added_identities),
                Arc::clone(&stored.declarations),
            ));
        }
        None
    }

    pub(crate) fn record_published_boundaries(
        &self,
        context: PublishedBoundaryContext<'_>,
        pre_identities: TerminalIdentityTable,
        added_identities: Vec<Arc<str>>,
        declarations: &[BoundaryMachineDeclaration],
    ) {
        let PublishedBoundaryContext {
            rows,
            structural_types,
            domain_sources,
            services,
        } = context;
        let Ok(mut guard) = self.published_boundaries.write() else {
            return;
        };
        if guard.len() >= MAX_ENTRIES_PER_BUCKET {
            return;
        }
        let sources: Arc<[crate::declare::boundaries::BoundarySource]> =
            rows.iter().map(|(_, row)| row.clone()).collect();
        let domain_sources_slice: Arc<[terminal_check_tables::program::DomainSource]> =
            domain_sources.iter().map(|(_, row)| row.clone()).collect();
        if guard.iter().any(|stored| {
            stored.pre_identities == pre_identities
                && stored.sources == sources
                && stored.structural_types.as_ref() == structural_types
                && stored.services.as_ref() == services
                && stored.domain_sources.len() == domain_sources_slice.len()
                && stored
                    .domain_sources
                    .iter()
                    .zip(domain_sources_slice.iter())
                    .all(|(stored_source, live_source)| {
                        stored_source.application == live_source.application
                            && stored_source.label == live_source.label
                    })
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
            structural_types: Arc::from(structural_types),
            domain_sources: domain_sources_slice,
            services: Arc::from(services),
            pre_identities_len,
            pre_identities,
            added_identities: added_identities.into(),
            declarations: Arc::from(declarations),
        });
    }

    #[cfg(test)]
    pub fn entry_count(&self) -> usize {
        self.buckets
            .iter()
            .map(|bucket| bucket.read().map(|guard| guard.len()).unwrap_or(0))
            .sum()
    }
}

#[derive(Debug)]
struct StoredPublishedBoundaries {
    sources: Arc<[crate::declare::boundaries::BoundarySource]>,
    structural_types: Arc<[StructuralTypeDeclaration]>,
    domain_sources: Arc<[terminal_check_tables::program::DomainSource]>,
    services: Arc<[ServiceDeclaration]>,
    pre_identities_len: u32,
    pre_identities: TerminalIdentityTable,
    added_identities: Arc<[Arc<str>]>,
    declarations: Arc<[BoundaryMachineDeclaration]>,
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
    declaration: &BoundaryMachineDeclaration,
    stored_len: u32,
    stored: &TerminalIdentityTable,
    live: &TerminalIdentityTable,
) -> bool {
    if !check_prefix_id(declaration.identity, stored_len, stored, live)
        || !check_prefix_id(declaration.owner.identity(), stored_len, stored, live)
    {
        return false;
    }
    if let Some(checked) = &declaration.declaration {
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

pub(crate) fn frozen_tail_prefix_identities_compatible(
    tail: &FrozenTailElaboration,
    live: &TerminalIdentityTable,
) -> bool {
    let mut stored_len = 1u32;
    while tail
        .pre_identities
        .text(TerminalIdentityIndex(stored_len))
        .is_some()
    {
        stored_len += 1;
    }
    if !identity_prefix_compatible(
        live,
        stored_len,
        &tail.added_identities,
        &tail.pre_identities,
    ) {
        return false;
    }
    for entry in tail.entries.iter() {
        if let Some(decl) = &entry.machine.declaration
            && (!check_prefix_id(
                decl.machine.identity(),
                stored_len,
                &tail.pre_identities,
                live,
            ) || !check_prefix_id(
                decl.state.identity(),
                stored_len,
                &tail.pre_identities,
                live,
            ) || !check_prefix_id(
                decl.semantic_declaration,
                stored_len,
                &tail.pre_identities,
                live,
            ) || !check_prefix_id(decl.callable, stored_len, &tail.pre_identities, live)
                || !check_prefix_id(decl.result_type, stored_len, &tail.pre_identities, live)
                || !decl
                    .parameter_types
                    .iter()
                    .all(|&id| check_prefix_id(id, stored_len, &tail.pre_identities, live)))
        {
            return false;
        }
    }
    true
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
};

#[derive(Debug, PartialEq, Eq)]
struct NormalizedPreludeModuleEnv {
    vocabulary_marker: terminal_psi::VocabularyMarker,
    root_service_reach: terminal_psi::TerminalRootServiceReach,
    referenced_services: Arc<[NormalizedService]>,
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
    sub_machines: Arc<[TerminalMachine]>,
    machine_envelopes: Arc<[Option<terminal_psi::TerminalMachineEnvelope>]>,
    boundary_envelopes: Arc<[Option<terminal_psi::TerminalBoundaryEnvelope>]>,
    referenced_types: Arc<[NormalizedStructuralType]>,
    referenced_referents: Arc<[NormalizedReferent]>,
    referenced_domains: Arc<[NormalizedStructuralDomain]>,
    referenced_boundaries: Arc<[NormalizedBoundaryMachine]>,
    referenced_opaque_representations: Arc<[NormalizedOpaqueRepresentation]>,
    structural_qualification_changes: Arc<[terminal_psi::StructuralQualificationChange]>,
    machine_tables: MachineTablesSnapshot,
    machine_sources: MachineSourcesSnapshot,
    nominal_calls: Arc<[NormalizedNominalCall]>,
    data_type_requires_origins: Arc<[(StructuralTypeId, Arc<[Option<usize>]>)]>,
}

/// Exhaustive structural snapshot of `MachineSources` for one machine.
#[derive(Debug)]
struct MachineSourcesSnapshot(MachineSources);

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
    const_arguments: Arc<[(u32, semantic_vocabulary::ScalarTerm)]>,
    same_family_transport: bool,
}

#[derive(Debug, PartialEq, Eq)]
struct WithIdentityTexts<T> {
    item: T,
    identity_texts: Arc<[Option<std::sync::Arc<str>>]>,
}

type NormalizedStructuralType = WithIdentityTexts<StructuralTypeDeclaration>;
type NormalizedStructuralDomain = WithIdentityTexts<StructuralDomainDeclaration>;
type NormalizedBoundaryMachine = WithIdentityTexts<BoundaryMachineDeclaration>;
type NormalizedScalarQualifications = WithIdentityTexts<terminal_psi::ScalarQualificationCatalog>;

#[derive(Debug, PartialEq, Eq)]
struct NormalizedReferent {
    referent: StructuralReferentIdentity,
    identity_text: Option<std::sync::Arc<str>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedService {
    declaration: ServiceDeclaration,
    identity_text: Option<std::sync::Arc<str>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedOpaqueRepresentation {
    representation: TerminalOpaqueRepresentation,
    identity_texts: [Option<std::sync::Arc<str>>; 2],
}

/// Exhaustive structural snapshot of `MachineTables` for one machine.
#[derive(Debug)]
struct MachineTablesSnapshot {
    tables: MachineTables,
    crash_summary_ids: Arc<[MachineId]>,
}
