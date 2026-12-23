// Cross-activation Stage 06 proof reuse for closed, immutable Build prelude
// machines (`VerifiedPreludeLedger`).
//
// Scope boundary: this module owns fail-closed eligibility detection,
// zero-clone by-reference structural key matching, thread-safe ledger
// lookup/recording, and verified per-machine reuse payloads for `check_affine`
// and `finish_discharge`. Ordinary compilations never construct a ledger; only
// Build activations sharing one immutable `BuildPrelude` supply one.
//
// Soundness invariant: a closed prelude machine `M` is reused if and only if
// every machine in `M`'s transitive call closure (including `InvokeOwned`
// cleanup callees), every transitively referenced `StructuralTypeDeclaration`,
// `StructuralDomainDeclaration`, `BoundaryMachineDeclaration`, `ServiceDeclaration`,
// `TerminalOpaqueRepresentation`, resolved identity string, module environment
// table, and every field of `M`'s post-prepare `MachineTables` match a
// previously accepted closure bit-for-bit by exact structural equality (never
// hash equality alone). Entry machines (`slot == 0`), machines with dynamic
// calls, and machines calling any non-prelude callee are always excluded.
// Entries are recorded only after the entire closure passes `conclude(...)`
// with `RouteVerdict::Accepted`.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, RwLock};

use arena::IdTable;
use semantic_vocabulary::{
    BoundaryMachineId, EdgeId, MachineId, ObligationId, PlaceId, Proposition, StructuralTypeId,
};
use terminal_check_tables::bindings::PlaceRow;
use terminal_check_tables::contracts::CollectionOperationContract;
use terminal_check_tables::edges::{EdgeRow, InvocationRow};
use terminal_check_tables::obligations::ObligationRow;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::{KnowledgeRow, ValueRow};
use terminal_check_tables::{
    AppliedOperation, ErasedFieldTerm, ExactPlaceId, MachineTables, QuotientSoundness,
    RealizedGuarantee,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, CrashRouteBucket,
    NominalDeclarationIdentity, ServiceDeclaration, StructuralDomainDeclaration,
    StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
    StructuralReferentIdentity, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalIdentityIndex, TerminalIdentityTable, TerminalMachine, TerminalModule,
    TerminalOpaqueRepresentation, UnoptimizedMachineBehavior,
};

use crate::discharge::{MachineDischarge, StorageUse, WindowUse};
use crate::{Checked, Discharged, ProofWorkPolicy, minted};

const BUCKET_COUNT: usize = 64;
const MAX_ENTRIES_PER_BUCKET: usize = 16;

/// Thread-safe ledger of Stage 06 verified closed prelude machines shared across
/// Build activations that reuse the same immutable `BuildPrelude`.
#[derive(Debug)]
pub struct VerifiedPreludeLedger {
    buckets: Vec<RwLock<Vec<StoredPreludeMachine>>>,
}

impl Default for VerifiedPreludeLedger {
    fn default() -> Self {
        Self::new()
    }
}

impl VerifiedPreludeLedger {
    pub fn new() -> Self {
        let mut buckets = Vec::with_capacity(BUCKET_COUNT);
        for _ in 0..BUCKET_COUNT {
            buckets.push(RwLock::new(Vec::new()));
        }
        Self { buckets }
    }

    fn bucket_index(fingerprint: u64) -> usize {
        (fingerprint as usize) & (BUCKET_COUNT - 1)
    }

    #[allow(clippy::too_many_arguments)]
    fn lookup_live(
        &self,
        fingerprint: u64,
        machine_id: MachineId,
        module: &TerminalModule,
        tables: &MachineTables,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
    ) -> Option<Arc<VerifiedPreludeEntry>> {
        let bucket = self.buckets[Self::bucket_index(fingerprint)].read().ok()?;
        for stored in bucket.iter() {
            if stored.key.fingerprint == fingerprint
                && stored.key.machine_id == machine_id
                && stored.key.matches_live(
                    module,
                    tables,
                    sub_slots,
                    sub_machine_ids,
                    referenced_boundary_ids,
                    referenced_type_ids,
                )
            {
                return Some(Arc::clone(&stored.entry));
            }
        }
        None
    }

    fn insert(&self, key: VerifiedPreludeKey, entry: VerifiedPreludeEntry) {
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
        bucket.push(StoredPreludeMachine {
            key,
            entry: Arc::new(entry),
        });
    }
}

#[derive(Debug)]
struct StoredPreludeMachine {
    key: VerifiedPreludeKey,
    entry: Arc<VerifiedPreludeEntry>,
}

/// Verified Stage 06 outputs for one closed prelude machine.
#[derive(Debug)]
pub(crate) struct VerifiedPreludeEntry {
    pub(crate) borrowed_header_ends: Vec<(EdgeId, PlaceId)>,
    pub(crate) claims: minted::ReceivedClaims,
    pub(crate) verdicts: IdTable<ObligationId, Checked<Discharged>>,
    pub(crate) uses: Vec<StorageUse>,
    pub(crate) windows: Vec<WindowUse>,
    pub(crate) seals: Vec<ObligationEvidenceSeal>,
}

impl VerifiedPreludeEntry {
    pub(crate) fn clone_discharge(&self) -> MachineDischarge {
        MachineDischarge {
            verdicts: self.verdicts.clone(),
            uses: self.uses.clone(),
            windows: self.windows.clone(),
            #[cfg(any(test, feature = "test-support"))]
            weakened_joins: Vec::new(),
            conflicts: Vec::new(),
            counterexamples: Vec::new(),
            branch_warnings: crate::discharge::empty_branch_warnings(),
            reused_seals: Vec::new(),
        }
    }
}

/// Caller-supplied handle pairing the shared prelude ledger with the boolean
/// mask identifying which lowered machines originated solely in `BuildPrelude`
/// toolchain files.
#[derive(Clone, Copy)]
pub(crate) struct VerifiedPreludeContext<'a> {
    pub(crate) ledger: &'a VerifiedPreludeLedger,
    pub(crate) prelude_source_mask: &'a [bool],
}

/// Per-closure lookup result produced right after `prepare_discharge_collecting`
/// and before `check_affine` / `finish_discharge`.
pub(crate) struct PreludeClosurePlan {
    /// Indexed by dense machine slot (`machine_id.get() - 1`).
    pub(crate) hits: Vec<Option<Arc<VerifiedPreludeEntry>>>,
    /// Missed closed prelude machines captured before `finish_discharge`
    /// releases their checking tables.
    pub(crate) pending_captures: Vec<PendingPreludeCapture>,
}

impl PreludeClosurePlan {
    pub(crate) fn has_any_hits(&self) -> bool {
        self.hits.iter().any(Option::is_some)
    }

    pub(crate) fn hit_for_slot(&self, slot: usize) -> Option<&Arc<VerifiedPreludeEntry>> {
        self.hits.get(slot).and_then(Option::as_ref)
    }
}

pub(crate) struct PendingPreludeCapture {
    pub(crate) machine_id: MachineId,
    key: VerifiedPreludeKey,
    pub(crate) affine: Option<(Vec<(EdgeId, PlaceId)>, minted::ReceivedClaims)>,
}

#[derive(Debug, PartialEq, Eq)]
struct VerifiedPreludeKey {
    fingerprint: u64,
    machine_id: MachineId,
    vocabulary_marker: terminal_psi::VocabularyMarker,
    root_service_reach: terminal_psi::TerminalRootServiceReach,
    sub_machines: Vec<TerminalMachine>,
    unoptimized_behavior: Vec<UnoptimizedMachineBehavior>,
    machine_envelopes: Vec<Option<terminal_psi::TerminalMachineEnvelope>>,
    boundary_envelopes: Vec<Option<terminal_psi::TerminalBoundaryEnvelope>>,
    referenced_types: Vec<NormalizedStructuralType>,
    referenced_referents: Vec<NormalizedReferent>,
    referenced_domains: Vec<NormalizedStructuralDomain>,
    referenced_boundaries: Vec<NormalizedBoundaryMachine>,
    referenced_services: Vec<NormalizedService>,
    referenced_opaque_representations: Vec<NormalizedOpaqueRepresentation>,
    scalar_qualifications: NormalizedScalarQualifications,
    structural_qualification_changes: Vec<terminal_psi::StructuralQualificationChange>,
    scalars: terminal_psi::ScalarDeclarations,
    access: terminal_psi::AccessDeclarations,
    proofs: terminal_psi::ProgramProofs,
    layouts: terminal_psi::LayoutDeclarations,
    machine_tables: MachineTablesSnapshot,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedStructuralType {
    declaration: StructuralTypeDeclaration,
    identity_texts: Vec<Option<String>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedReferent {
    referent: StructuralReferentIdentity,
    identity_text: Option<String>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedStructuralDomain {
    declaration: StructuralDomainDeclaration,
    identity_texts: Vec<Option<String>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedBoundaryMachine {
    declaration: BoundaryMachineDeclaration,
    identity_texts: Vec<Option<String>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedService {
    declaration: ServiceDeclaration,
    identity_text: Option<String>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedScalarQualifications {
    catalog: terminal_psi::ScalarQualificationCatalog,
    domain_identity_texts: Vec<Option<String>>,
}

#[derive(Debug, PartialEq, Eq)]
struct NormalizedOpaqueRepresentation {
    representation: TerminalOpaqueRepresentation,
    identity_texts: Vec<Option<String>>,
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

impl MachineTablesSnapshot {
    /// Captures every field of `tables` via exhaustive destructuring so adding
    /// any new field to `MachineTables` fails to compile until covered here.
    fn capture(tables: &MachineTables, sub_machine_ids: &[MachineId]) -> Option<Self> {
        let MachineTables {
            cpu_obligations,
            has_body_law_contract,
            values,
            knowledge,
            propositions,
            places,
            roots,
            obligations,
            edges,
            invocations,
            collection_contracts,
            erased_field_terms,
            mutable_omission_constructions,
            mutable_omission_stores,
            omitted_field_initializations,
            omission_scope_exits,
            quotient_soundness,
            applied_operations,
            restated_ensures,
            realized_guarantees,
            record_index_equalities,
            index_arguments,
            crash_summaries,
            forwarded_suppliers,
        } = tables;

        let mut captured_crash_summaries = Vec::new();
        for &sub_id in sub_machine_ids {
            if let Some(routes) = crash_summaries.get(sub_id) {
                captured_crash_summaries.push((sub_id, routes.to_vec()));
            }
        }
        if captured_crash_summaries.len() != crash_summaries.len() {
            return None;
        }

        let captured_values: Vec<ValueRow> = values.iter().map(|(_, row)| *row).collect();
        let captured_knowledge: Vec<(KnowledgeRow, Option<Proposition>)> = knowledge
            .iter()
            .map(|(_, row)| (row.clone(), propositions.get(row.proposition)))
            .collect();
        let captured_places: Vec<PlaceRow> = places.iter().map(|(_, row)| row.clone()).collect();
        let captured_roots: Vec<ExactPlaceId> = roots.iter().map(|(_, &exact)| exact).collect();
        let captured_obligations: Vec<ObligationRow> =
            obligations.iter().map(|(_, &row)| row).collect();
        let captured_edges: Vec<EdgeRow> = edges.iter().map(|(_, row)| row.clone()).collect();
        let captured_invocations: Vec<InvocationRow> =
            invocations.iter().map(|(_, row)| row.clone()).collect();
        let captured_collection_contracts: Vec<CollectionOperationContract> = collection_contracts
            .iter()
            .map(|(_, row)| row.clone())
            .collect();
        let (has_index_arguments, index_arguments_scalars, index_arguments_operations) =
            match index_arguments.as_deref() {
                Some(arguments) => (
                    true,
                    arguments.scalars.clone(),
                    arguments.operations.clone(),
                ),
                None => (false, Vec::new(), Vec::new()),
            };

        Some(Self {
            cpu_obligations: cpu_obligations.clone(),
            has_body_law_contract: *has_body_law_contract,
            values: captured_values,
            knowledge: captured_knowledge,
            places: captured_places,
            roots: captured_roots,
            obligations: captured_obligations,
            edges: captured_edges,
            invocations: captured_invocations,
            collection_contracts: captured_collection_contracts,
            erased_field_terms: erased_field_terms.clone(),
            mutable_omission_constructions: mutable_omission_constructions.clone(),
            mutable_omission_stores: mutable_omission_stores.clone(),
            omitted_field_initializations: omitted_field_initializations.clone(),
            omission_scope_exits: omission_scope_exits.clone(),
            quotient_soundness: quotient_soundness.clone(),
            applied_operations: applied_operations.clone(),
            restated_ensures: restated_ensures.clone(),
            realized_guarantees: realized_guarantees.clone(),
            record_index_equalities: record_index_equalities.clone(),
            index_arguments_scalars,
            index_arguments_operations,
            has_index_arguments,
            crash_summaries: captured_crash_summaries,
            forwarded_suppliers: forwarded_suppliers.clone(),
        })
    }

    /// Zero-clone, compile-time exhaustive equality check against live `MachineTables`.
    fn matches_live(&self, tables: &MachineTables, sub_machine_ids: &[MachineId]) -> bool {
        let MachineTables {
            cpu_obligations,
            has_body_law_contract,
            values,
            knowledge,
            propositions,
            places,
            roots,
            obligations,
            edges,
            invocations,
            collection_contracts,
            erased_field_terms,
            mutable_omission_constructions,
            mutable_omission_stores,
            omitted_field_initializations,
            omission_scope_exits,
            quotient_soundness,
            applied_operations,
            restated_ensures,
            realized_guarantees,
            record_index_equalities,
            index_arguments,
            crash_summaries,
            forwarded_suppliers,
        } = tables;

        if self.has_body_law_contract != *has_body_law_contract
            || self.values.len() != values.len()
            || self.knowledge.len() != knowledge.len()
            || self.places.len() != places.len()
            || self.roots.len() != roots.len()
            || self.obligations.len() != obligations.len()
            || self.edges.len() != edges.len()
            || self.invocations.len() != invocations.len()
            || self.collection_contracts.len() != collection_contracts.len()
            || self.crash_summaries.len() != crash_summaries.len()
            || self.cpu_obligations != *cpu_obligations
            || self.erased_field_terms != *erased_field_terms
            || self.mutable_omission_constructions != *mutable_omission_constructions
            || self.mutable_omission_stores != *mutable_omission_stores
            || self.omitted_field_initializations != *omitted_field_initializations
            || self.omission_scope_exits != *omission_scope_exits
            || self.quotient_soundness != *quotient_soundness
            || self.applied_operations != *applied_operations
            || self.restated_ensures != *restated_ensures
            || self.realized_guarantees != *realized_guarantees
            || self.record_index_equalities != *record_index_equalities
            || self.forwarded_suppliers != *forwarded_suppliers
        {
            return false;
        }

        match index_arguments.as_deref() {
            Some(arguments) => {
                if !self.has_index_arguments
                    || self.index_arguments_scalars != arguments.scalars
                    || self.index_arguments_operations != arguments.operations
                {
                    return false;
                }
            }
            None => {
                if self.has_index_arguments {
                    return false;
                }
            }
        }

        let mut summary_cursor = 0;
        for &sub_id in sub_machine_ids {
            if let Some(routes) = crash_summaries.get(sub_id) {
                let Some((stored_id, stored_routes)) = self.crash_summaries.get(summary_cursor)
                else {
                    return false;
                };
                if *stored_id != sub_id || stored_routes.as_slice() != routes {
                    return false;
                }
                summary_cursor += 1;
            }
        }
        if summary_cursor != self.crash_summaries.len() {
            return false;
        }

        if !self
            .values
            .iter()
            .zip(values.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .places
            .iter()
            .zip(places.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .roots
            .iter()
            .zip(roots.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .obligations
            .iter()
            .zip(obligations.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .edges
            .iter()
            .zip(edges.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .invocations
            .iter()
            .zip(invocations.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .collection_contracts
            .iter()
            .zip(collection_contracts.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        self.knowledge
            .iter()
            .zip(knowledge.iter().map(|(_, row)| row))
            .all(|((stored_row, stored_prop), live_row)| {
                stored_row == live_row
                    && propositions.get(live_row.proposition).as_ref() == stored_prop.as_ref()
            })
    }
}

fn identity_text_at(
    identities: &TerminalIdentityTable,
    index: TerminalIdentityIndex,
) -> Option<&str> {
    if index == TerminalIdentityIndex::ABSENT {
        None
    } else {
        identities.text(index)
    }
}

fn take_identity(
    identities: &TerminalIdentityTable,
    index: &mut TerminalIdentityIndex,
    texts: &mut Vec<Option<String>>,
) {
    texts.push(identity_text_at(identities, *index).map(str::to_owned));
    *index = TerminalIdentityIndex::ABSENT;
}

fn check_identity(
    identities: &TerminalIdentityTable,
    index: TerminalIdentityIndex,
    texts: &[Option<String>],
    cursor: &mut usize,
) -> bool {
    let Some(expected) = texts.get(*cursor) else {
        return false;
    };
    *cursor += 1;
    identity_text_at(identities, index) == expected.as_deref()
}

fn normalize_nominal_identity(
    identities: &TerminalIdentityTable,
    nominal: &mut NominalDeclarationIdentity,
    texts: &mut Vec<Option<String>>,
) {
    let mut index = nominal.identity();
    take_identity(identities, &mut index, texts);
    *nominal = NominalDeclarationIdentity::new(index);
}

fn normalize_field_type(
    identities: &TerminalIdentityTable,
    field_type: &mut StructuralFieldType,
    texts: &mut Vec<Option<String>>,
) {
    match field_type {
        StructuralFieldType::Erased { type_identity, .. } => {
            take_identity(identities, type_identity, texts);
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_) => {}
    }
}

fn field_type_matches(
    identities: &TerminalIdentityTable,
    stored: &StructuralFieldType,
    live: &StructuralFieldType,
    texts: &[Option<String>],
    cursor: &mut usize,
) -> bool {
    match (stored, live) {
        (
            StructuralFieldType::Erased {
                scalar: stored_scalar,
                ..
            },
            StructuralFieldType::Erased {
                type_identity,
                scalar: live_scalar,
            },
        ) => {
            stored_scalar == live_scalar
                && check_identity(identities, *type_identity, texts, cursor)
        }
        _ => stored == live,
    }
}

fn field_decl_matches(
    identities: &TerminalIdentityTable,
    stored: &StructuralFieldDeclaration,
    live: &StructuralFieldDeclaration,
    texts: &[Option<String>],
    cursor: &mut usize,
) -> bool {
    let StructuralFieldDeclaration {
        declaration_identity: _,
        inline_carrier: stored_inline,
        id: stored_id,
        identity: _,
        relevance: stored_rel,
        field_type: stored_type,
        storage: stored_storage,
    } = stored;
    let StructuralFieldDeclaration {
        declaration_identity: live_decl_ident,
        inline_carrier: live_inline,
        id: live_id,
        identity: live_ident,
        relevance: live_rel,
        field_type: live_type,
        storage: live_storage,
    } = live;
    stored_id == live_id
        && stored_inline == live_inline
        && stored_rel == live_rel
        && stored_storage == live_storage
        && check_identity(identities, *live_decl_ident, texts, cursor)
        && check_identity(identities, *live_ident, texts, cursor)
        && field_type_matches(identities, stored_type, live_type, texts, cursor)
}

fn normalize_field_decl(
    identities: &TerminalIdentityTable,
    field: &mut StructuralFieldDeclaration,
    texts: &mut Vec<Option<String>>,
) {
    take_identity(identities, &mut field.declaration_identity, texts);
    take_identity(identities, &mut field.identity, texts);
    normalize_field_type(identities, &mut field.field_type, texts);
}

fn normalize_structural_type(
    identities: &TerminalIdentityTable,
    declaration: &StructuralTypeDeclaration,
) -> NormalizedStructuralType {
    let mut cloned = declaration.clone();
    let mut identity_texts = Vec::new();
    take_identity(
        identities,
        &mut cloned.declaration_identity,
        &mut identity_texts,
    );
    take_identity(identities, &mut cloned.identity, &mut identity_texts);
    if let Some(restriction) = &mut cloned.scalar_restriction {
        normalize_field_type(identities, restriction, &mut identity_texts);
    }
    match &mut cloned.shape {
        StructuralTypeShape::Record { fields, .. } => {
            for field in fields {
                normalize_field_decl(identities, field, &mut identity_texts);
            }
        }
        StructuralTypeShape::Sum { cases } => {
            for case_row in cases {
                take_identity(
                    identities,
                    &mut case_row.declaration_identity,
                    &mut identity_texts,
                );
                take_identity(identities, &mut case_row.identity, &mut identity_texts);
                for field in &mut case_row.fields {
                    normalize_field_decl(identities, field, &mut identity_texts);
                }
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            for field in fields {
                normalize_field_decl(identities, field, &mut identity_texts);
            }
            for case_row in cases {
                take_identity(
                    identities,
                    &mut case_row.declaration_identity,
                    &mut identity_texts,
                );
                take_identity(identities, &mut case_row.identity, &mut identity_texts);
                for field in &mut case_row.fields {
                    normalize_field_decl(identities, field, &mut identity_texts);
                }
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {}
    }
    NormalizedStructuralType {
        declaration: cloned,
        identity_texts,
    }
}

impl NormalizedStructuralType {
    #[allow(clippy::too_many_arguments)]
    fn matches_live(
        &self,
        identities: &TerminalIdentityTable,
        live: &StructuralTypeDeclaration,
    ) -> bool {
        let StructuralTypeDeclaration {
            declaration_identity: _,
            quotient_carrier: s_qc,
            id: s_id,
            identity: _,
            owns_linear_claim: s_olc,
            multiplicity: s_mult,
            no_code_affine_cleanup: s_ncac,
            descriptor_cleanup: s_dc,
            has_erased_lifetimes: s_hel,
            nominal_cleanup: s_nc,
            shape: s_shape,
            scalar_restriction: s_sr,
            requires: s_req,
        } = &self.declaration;
        let StructuralTypeDeclaration {
            declaration_identity: l_di,
            quotient_carrier: l_qc,
            id: l_id,
            identity: l_ident,
            owns_linear_claim: l_olc,
            multiplicity: l_mult,
            no_code_affine_cleanup: l_ncac,
            descriptor_cleanup: l_dc,
            has_erased_lifetimes: l_hel,
            nominal_cleanup: l_nc,
            shape: l_shape,
            scalar_restriction: l_sr,
            requires: l_req,
        } = live;

        if s_id != l_id
            || s_qc != l_qc
            || s_olc != l_olc
            || s_mult != l_mult
            || s_ncac != l_ncac
            || s_dc != l_dc
            || s_hel != l_hel
            || s_nc != l_nc
            || s_req != l_req
        {
            return false;
        }
        let mut cursor = 0;
        if !check_identity(identities, *l_di, &self.identity_texts, &mut cursor)
            || !check_identity(identities, *l_ident, &self.identity_texts, &mut cursor)
        {
            return false;
        }
        match (s_sr, l_sr) {
            (Some(s_rest), Some(l_rest)) => {
                if !field_type_matches(
                    identities,
                    s_rest,
                    l_rest,
                    &self.identity_texts,
                    &mut cursor,
                ) {
                    return false;
                }
            }
            (None, None) => {}
            _ => return false,
        }
        let shape_ok = match (s_shape, l_shape) {
            (
                StructuralTypeShape::Record {
                    fields: sf,
                    storage: ss,
                },
                StructuralTypeShape::Record {
                    fields: lf,
                    storage: ls,
                },
            ) => {
                ss == ls
                    && sf.len() == lf.len()
                    && sf.iter().zip(lf).all(|(a, b)| {
                        field_decl_matches(identities, a, b, &self.identity_texts, &mut cursor)
                    })
            }
            (StructuralTypeShape::Sum { cases: sc }, StructuralTypeShape::Sum { cases: lc }) => {
                sc.len() == lc.len()
                    && sc.iter().zip(lc).all(|(a, b)| {
                        a.id == b.id
                            && a.fields.len() == b.fields.len()
                            && check_identity(
                                identities,
                                b.declaration_identity,
                                &self.identity_texts,
                                &mut cursor,
                            )
                            && check_identity(
                                identities,
                                b.identity,
                                &self.identity_texts,
                                &mut cursor,
                            )
                            && a.fields.iter().zip(&b.fields).all(|(fa, fb)| {
                                field_decl_matches(
                                    identities,
                                    fa,
                                    fb,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                            })
                    })
            }
            (
                StructuralTypeShape::Mixed {
                    fields: sf,
                    cases: sc,
                },
                StructuralTypeShape::Mixed {
                    fields: lf,
                    cases: lc,
                },
            ) => {
                sf.len() == lf.len()
                    && sc.len() == lc.len()
                    && sf.iter().zip(lf).all(|(a, b)| {
                        field_decl_matches(identities, a, b, &self.identity_texts, &mut cursor)
                    })
                    && sc.iter().zip(lc).all(|(a, b)| {
                        a.id == b.id
                            && a.fields.len() == b.fields.len()
                            && check_identity(
                                identities,
                                b.declaration_identity,
                                &self.identity_texts,
                                &mut cursor,
                            )
                            && check_identity(
                                identities,
                                b.identity,
                                &self.identity_texts,
                                &mut cursor,
                            )
                            && a.fields.iter().zip(&b.fields).all(|(fa, fb)| {
                                field_decl_matches(
                                    identities,
                                    fa,
                                    fb,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                            })
                    })
            }
            (
                StructuralTypeShape::TargetSum {
                    storage: ss,
                    fields: sf,
                    cases: sc,
                },
                StructuralTypeShape::TargetSum {
                    storage: ls,
                    fields: lf,
                    cases: lc,
                },
            ) => {
                ss == ls
                    && sf.len() == lf.len()
                    && sc.len() == lc.len()
                    && sf.iter().zip(lf).all(|(a, b)| {
                        field_decl_matches(identities, a, b, &self.identity_texts, &mut cursor)
                    })
                    && sc.iter().zip(lc).all(|(a, b)| {
                        a.id == b.id
                            && a.fields.len() == b.fields.len()
                            && check_identity(
                                identities,
                                b.declaration_identity,
                                &self.identity_texts,
                                &mut cursor,
                            )
                            && check_identity(
                                identities,
                                b.identity,
                                &self.identity_texts,
                                &mut cursor,
                            )
                            && a.fields.iter().zip(&b.fields).all(|(fa, fb)| {
                                field_decl_matches(
                                    identities,
                                    fa,
                                    fb,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                            })
                    })
            }
            _ => s_shape == l_shape,
        };
        shape_ok && cursor == self.identity_texts.len()
    }
}

fn normalize_domain(
    identities: &TerminalIdentityTable,
    declaration: &StructuralDomainDeclaration,
) -> NormalizedStructuralDomain {
    let mut cloned = declaration.clone();
    let mut identity_texts = Vec::new();
    take_identity(identities, &mut cloned.identity, &mut identity_texts);
    take_identity(
        identities,
        &mut cloned.subject_identity,
        &mut identity_texts,
    );
    if let Some(routes) = &mut cloned.establishment_routes {
        for route in routes {
            match route {
                StructuralEstablishmentRoute::CheckedRequirement {
                    declaration,
                    requirement_identity,
                }
                | StructuralEstablishmentRoute::BoundaryRequirement {
                    declaration,
                    requirement_identity,
                } => {
                    normalize_nominal_identity(identities, declaration, &mut identity_texts);
                    take_identity(identities, requirement_identity, &mut identity_texts);
                }
                StructuralEstablishmentRoute::ExactMachine {
                    declaration,
                    machine_identity,
                } => {
                    normalize_nominal_identity(identities, declaration, &mut identity_texts);
                    take_identity(identities, machine_identity, &mut identity_texts);
                }
            }
        }
    }
    NormalizedStructuralDomain {
        declaration: cloned,
        identity_texts,
    }
}

fn normalize_boundary(
    identities: &TerminalIdentityTable,
    declaration: &BoundaryMachineDeclaration,
) -> Option<NormalizedBoundaryMachine> {
    let mut cloned = declaration.clone();
    let mut identity_texts = Vec::new();
    take_identity(identities, &mut cloned.identity, &mut identity_texts);
    normalize_nominal_identity(identities, &mut cloned.owner, &mut identity_texts);
    if let Some(checked) = &mut cloned.declaration {
        if !checked.method_arguments.is_empty() || checked.source.specialization.is_some() {
            return None;
        }
        normalize_nominal_identity(identities, &mut checked.source.machine, &mut identity_texts);
        normalize_nominal_identity(identities, &mut checked.source.state, &mut identity_texts);
        take_identity(
            identities,
            &mut checked.source.semantic_declaration,
            &mut identity_texts,
        );
        for param_type in &mut checked.source.parameter_types {
            take_identity(identities, param_type, &mut identity_texts);
        }
        take_identity(
            identities,
            &mut checked.source.callable,
            &mut identity_texts,
        );
        take_identity(
            identities,
            &mut checked.source.result_type,
            &mut identity_texts,
        );
    }
    Some(NormalizedBoundaryMachine {
        declaration: cloned,
        identity_texts,
    })
}

impl NormalizedBoundaryMachine {
    fn matches_live(
        &self,
        identities: &TerminalIdentityTable,
        live: &BoundaryMachineDeclaration,
    ) -> bool {
        let BoundaryMachineDeclaration {
            id: s_id,
            declaration: s_decl,
            numeric_intrinsic: s_ni,
            role: s_role,
            kind: s_kind,
            completion: s_comp,
            unconditional_termination: s_ut,
            identity: _,
            owner: _,
            attachment: s_att,
            parameter_order: s_po,
            scalar_parameters: s_sp,
            crash_routes: s_cr,
            structural_parameters: s_stp,
            result: s_res,
            result_reference_regions: s_rrr,
            result_lifetimes: s_rl,
            requires: s_req,
            normal_qualifications: s_nq,
            scalar_domain_requirements: s_sdr,
            membership_requires: s_mr,
            membership_ensures: s_me,
            scalar_requires: s_sr,
            scalar_ensures: s_se,
            reference_outputs: s_ro,
            program_local_root_introductions: s_plri,
            content_guarantees: s_cg,
            fixed_service_reach: s_fsr,
            service_reach_is_installation_bound: s_srib,
            owning_service: s_os,
            published_service_ceiling: s_psc,
            published_synchronous_entries: s_pse,
        } = &self.declaration;
        let BoundaryMachineDeclaration {
            id: l_id,
            declaration: l_decl,
            numeric_intrinsic: l_ni,
            role: l_role,
            kind: l_kind,
            completion: l_comp,
            unconditional_termination: l_ut,
            identity: l_ident,
            owner: l_owner,
            attachment: l_att,
            parameter_order: l_po,
            scalar_parameters: l_sp,
            crash_routes: l_cr,
            structural_parameters: l_stp,
            result: l_res,
            result_reference_regions: l_rrr,
            result_lifetimes: l_rl,
            requires: l_req,
            normal_qualifications: l_nq,
            scalar_domain_requirements: l_sdr,
            membership_requires: l_mr,
            membership_ensures: l_me,
            scalar_requires: l_sr,
            scalar_ensures: l_se,
            reference_outputs: l_ro,
            program_local_root_introductions: l_plri,
            content_guarantees: l_cg,
            fixed_service_reach: l_fsr,
            service_reach_is_installation_bound: l_srib,
            owning_service: l_os,
            published_service_ceiling: l_psc,
            published_synchronous_entries: l_pse,
        } = live;

        if s_id != l_id
            || s_ni != l_ni
            || s_role != l_role
            || s_kind != l_kind
            || s_comp != l_comp
            || s_ut != l_ut
            || s_att != l_att
            || s_po != l_po
            || s_sp != l_sp
            || s_cr != l_cr
            || s_stp != l_stp
            || s_res != l_res
            || s_rrr != l_rrr
            || s_rl != l_rl
            || s_req != l_req
            || s_nq != l_nq
            || s_sdr != l_sdr
            || s_mr != l_mr
            || s_me != l_me
            || s_sr != l_sr
            || s_se != l_se
            || s_ro != l_ro
            || s_plri != l_plri
            || s_cg != l_cg
            || s_fsr != l_fsr
            || s_srib != l_srib
            || s_os != l_os
            || s_psc != l_psc
            || s_pse != l_pse
        {
            return false;
        }
        let mut cursor = 0;
        if !check_identity(identities, *l_ident, &self.identity_texts, &mut cursor)
            || !check_identity(
                identities,
                l_owner.identity(),
                &self.identity_texts,
                &mut cursor,
            )
        {
            return false;
        }
        match (s_decl, l_decl) {
            (Some(sc), Some(lc)) => {
                if sc.service_declaration != lc.service_declaration
                    || sc.execution != lc.execution
                    || !lc.method_arguments.is_empty()
                    || lc.source.specialization.is_some()
                    || sc.source.crypto_round != lc.source.crypto_round
                    || sc.source.contract != lc.source.contract
                    || sc.source.published_may_suspend != lc.source.published_may_suspend
                    || sc.source.published_may_block != lc.source.published_may_block
                    || sc.source.parameter_types.len() != lc.source.parameter_types.len()
                    || !check_identity(
                        identities,
                        lc.source.machine.identity(),
                        &self.identity_texts,
                        &mut cursor,
                    )
                    || !check_identity(
                        identities,
                        lc.source.state.identity(),
                        &self.identity_texts,
                        &mut cursor,
                    )
                    || !check_identity(
                        identities,
                        lc.source.semantic_declaration,
                        &self.identity_texts,
                        &mut cursor,
                    )
                {
                    return false;
                }
                for &param_type in &lc.source.parameter_types {
                    if !check_identity(identities, param_type, &self.identity_texts, &mut cursor) {
                        return false;
                    }
                }
                if !check_identity(
                    identities,
                    lc.source.callable,
                    &self.identity_texts,
                    &mut cursor,
                ) || !check_identity(
                    identities,
                    lc.source.result_type,
                    &self.identity_texts,
                    &mut cursor,
                ) {
                    return false;
                }
            }
            (None, None) => {}
            _ => return false,
        }
        cursor == self.identity_texts.len()
    }
}

fn collect_field_type_ids(field_type: &StructuralFieldType, queue: &mut Vec<StructuralTypeId>) {
    match field_type {
        StructuralFieldType::Structural(type_id) => queue.push(*type_id),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => {}
    }
}

/// Collects sorted, deduplicated referenced `BoundaryMachineId`s and
/// transitively referenced `StructuralTypeId`s without cloning any declarations.
fn collect_referenced_ids(
    module: &TerminalModule,
    sub_slots: &[usize],
) -> Option<(Vec<BoundaryMachineId>, Vec<StructuralTypeId>)> {
    let mut boundary_ids: Vec<BoundaryMachineId> = Vec::new();
    let mut type_queue: Vec<StructuralTypeId> = Vec::new();

    for &slot in sub_slots {
        let machine = &module.machines[slot];
        if let Some(attachment) = machine.attachment {
            type_queue.push(attachment);
        }
        for parameter in &machine.structural_parameters {
            type_queue.push(parameter.structural_type);
        }
        for place in &machine.structural_places {
            if let Some(place_type) = machine.structural_place_type(place.id) {
                type_queue.push(place_type);
            }
        }
        if let Some(result) = machine.result.structural() {
            type_queue.push(result.structural_type);
        }
        for block in &machine.blocks {
            for parameter in &block.structural_parameters {
                type_queue.push(parameter.structural_type);
            }
            for operation in &block.operations {
                if let Some(result) = operation.result.structural() {
                    type_queue.push(result.structural_type);
                }
            }
        }
        for invocation in machine.boundary_invocations() {
            boundary_ids.push(invocation.boundary);
        }
    }

    boundary_ids.sort_unstable();
    boundary_ids.dedup();

    for &boundary_id in &boundary_ids {
        let declaration = module
            .interfaces
            .boundary_machines
            .iter()
            .find(|row| row.id == boundary_id)?;
        if let Some(attachment) = declaration.attachment {
            type_queue.push(attachment);
        }
        for parameter in &declaration.structural_parameters {
            type_queue.push(parameter.structural_type);
        }
        if let BoundaryMachineResult::Structural(result) = &declaration.result {
            type_queue.push(result.structural_type);
        }
    }

    let mut seen_types: Vec<StructuralTypeId> = Vec::new();
    while let Some(type_id) = type_queue.pop() {
        if seen_types.contains(&type_id) {
            continue;
        }
        seen_types.push(type_id);
        let declaration = module
            .types
            .structural_types
            .iter()
            .find(|row| row.id == type_id)?;
        if let Some(carrier) = declaration.quotient_carrier {
            type_queue.push(carrier);
        }
        if let Some(restriction) = &declaration.scalar_restriction {
            collect_field_type_ids(restriction, &mut type_queue);
        }
        match &declaration.shape {
            StructuralTypeShape::Reference { referent, .. } => type_queue.push(*referent),
            StructuralTypeShape::ElementView { element, .. }
            | StructuralTypeShape::FixedArray { element, .. } => type_queue.push(*element),
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    collect_field_type_ids(&field.field_type, &mut type_queue);
                }
            }
            StructuralTypeShape::Sum { cases } => {
                for case_row in cases {
                    for field in &case_row.fields {
                        collect_field_type_ids(&field.field_type, &mut type_queue);
                    }
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                for field in fields {
                    collect_field_type_ids(&field.field_type, &mut type_queue);
                }
                for case_row in cases {
                    for field in &case_row.fields {
                        collect_field_type_ids(&field.field_type, &mut type_queue);
                    }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
    }
    seen_types.sort_unstable();
    Some((boundary_ids, seen_types))
}

fn compute_live_fingerprint(
    machine_id: MachineId,
    module: &TerminalModule,
    tables: &MachineTables,
    sub_slots: &[usize],
    boundary_ids: &[BoundaryMachineId],
    type_ids: &[StructuralTypeId],
) -> u64 {
    let mut hasher = DefaultHasher::new();
    machine_id.hash(&mut hasher);
    sub_slots.len().hash(&mut hasher);
    for &slot in sub_slots {
        let machine = &module.machines[slot];
        machine.id.hash(&mut hasher);
        machine.blocks.len().hash(&mut hasher);
        machine.structural_places.len().hash(&mut hasher);
        machine.parameters.len().hash(&mut hasher);
        machine.structural_parameters.len().hash(&mut hasher);
        machine.requires.len().hash(&mut hasher);
        machine.ensures.len().hash(&mut hasher);
        for block in &machine.blocks {
            block.id.hash(&mut hasher);
            block.operations.len().hash(&mut hasher);
        }
    }
    tables.values.len().hash(&mut hasher);
    tables.knowledge.len().hash(&mut hasher);
    tables.obligations.len().hash(&mut hasher);
    tables.places.len().hash(&mut hasher);
    tables.edges.len().hash(&mut hasher);
    tables.invocations.len().hash(&mut hasher);
    type_ids.len().hash(&mut hasher);
    for &type_id in type_ids {
        type_id.hash(&mut hasher);
    }
    boundary_ids.len().hash(&mut hasher);
    for &boundary_id in boundary_ids {
        boundary_id.hash(&mut hasher);
    }
    hasher.finish()
}

impl VerifiedPreludeKey {
    #[allow(clippy::too_many_arguments)]
    fn capture(
        fingerprint: u64,
        machine_id: MachineId,
        module: &TerminalModule,
        tables: &MachineTables,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
    ) -> Option<Self> {
        let machine_tables = MachineTablesSnapshot::capture(tables, sub_machine_ids)?;

        let mut referenced_boundaries = Vec::with_capacity(referenced_boundary_ids.len());
        for &boundary_id in referenced_boundary_ids {
            let declaration = module
                .interfaces
                .boundary_machines
                .iter()
                .find(|row| row.id == boundary_id)?;
            referenced_boundaries.push(normalize_boundary(&module.identities, declaration)?);
        }

        let mut referenced_types = Vec::with_capacity(referenced_type_ids.len());
        for &type_id in referenced_type_ids {
            let declaration = module
                .types
                .structural_types
                .iter()
                .find(|row| row.id == type_id)?;
            referenced_types.push(normalize_structural_type(&module.identities, declaration));
        }

        let referenced_referents: Vec<NormalizedReferent> = module
            .types
            .structural_referents
            .iter()
            .filter(|referent| referenced_type_ids.binary_search(&referent.id).is_ok())
            .map(|referent| {
                let mut cloned = referent.clone();
                let identity_text =
                    identity_text_at(&module.identities, cloned.identity).map(str::to_owned);
                cloned.identity = TerminalIdentityIndex::ABSENT;
                NormalizedReferent {
                    referent: cloned,
                    identity_text,
                }
            })
            .collect();

        let referenced_domains: Vec<NormalizedStructuralDomain> = module
            .types
            .structural_domains
            .iter()
            .filter(|domain| referenced_type_ids.binary_search(&domain.carrier).is_ok())
            .map(|domain| normalize_domain(&module.identities, domain))
            .collect();

        let referenced_services: Vec<NormalizedService> = module
            .interfaces
            .services
            .iter()
            .map(|service| {
                let mut cloned = service.clone();
                let identity_text =
                    identity_text_at(&module.identities, cloned.identity).map(str::to_owned);
                cloned.identity = TerminalIdentityIndex::ABSENT;
                NormalizedService {
                    declaration: cloned,
                    identity_text,
                }
            })
            .collect();

        let referenced_opaque_representations: Vec<NormalizedOpaqueRepresentation> = module
            .types
            .opaque_representations
            .iter()
            .filter(|representation| {
                referenced_type_ids
                    .binary_search(&representation.opaque)
                    .is_ok()
                    || referenced_type_ids
                        .binary_search(&representation.carrier)
                        .is_ok()
            })
            .map(|representation| {
                let mut cloned = representation.clone();
                let mut identity_texts = Vec::with_capacity(2);
                take_identity(
                    &module.identities,
                    &mut cloned.opaque_storage_identity,
                    &mut identity_texts,
                );
                take_identity(
                    &module.identities,
                    &mut cloned.carrier_storage_identity,
                    &mut identity_texts,
                );
                NormalizedOpaqueRepresentation {
                    representation: cloned,
                    identity_texts,
                }
            })
            .collect();

        let sub_machines: Vec<TerminalMachine> = sub_slots
            .iter()
            .map(|&sub_slot| module.machines[sub_slot].clone())
            .collect();
        let unoptimized_behavior: Vec<UnoptimizedMachineBehavior> = module
            .execution
            .unoptimized_behavior
            .iter()
            .filter(|behavior| sub_machine_ids.binary_search(&behavior.machine).is_ok())
            .cloned()
            .collect();
        let machine_envelopes: Vec<Option<terminal_psi::TerminalMachineEnvelope>> = sub_slots
            .iter()
            .map(|&sub_slot| {
                module
                    .execution
                    .callables
                    .machine_envelopes
                    .get(sub_slot)
                    .cloned()
                    .flatten()
            })
            .collect();
        let boundary_envelopes: Vec<Option<terminal_psi::TerminalBoundaryEnvelope>> =
            referenced_boundary_ids
                .iter()
                .map(|&boundary_id| {
                    usize::try_from(boundary_id.get() - 1)
                        .ok()
                        .and_then(|boundary_slot| {
                            module
                                .execution
                                .callables
                                .boundary_envelopes
                                .get(boundary_slot)
                                .cloned()
                                .flatten()
                        })
                })
                .collect();
        let structural_qualification_changes: Vec<terminal_psi::StructuralQualificationChange> =
            module
                .types
                .structural_qualification_changes
                .iter()
                .filter(|change| sub_machine_ids.binary_search(&change.machine).is_ok())
                .cloned()
                .collect();

        let mut scalar_qualifications_catalog = module.types.scalar_qualifications.clone();
        let mut scalar_domain_identity_texts =
            Vec::with_capacity(scalar_qualifications_catalog.domains.len());
        for domain in &mut scalar_qualifications_catalog.domains {
            take_identity(
                &module.identities,
                &mut domain.identity,
                &mut scalar_domain_identity_texts,
            );
        }
        let scalar_qualifications = NormalizedScalarQualifications {
            catalog: scalar_qualifications_catalog,
            domain_identity_texts: scalar_domain_identity_texts,
        };

        let mut scalars = module.scalars.clone();
        if scalars.scalar_applications.is_empty()
            && scalars.scalar_applications.conditions == Default::default()
        {
            scalars.scalar_applications.proof_scope = Default::default();
        }

        Some(Self {
            fingerprint,
            machine_id,
            vocabulary_marker: module.vocabulary_marker,
            root_service_reach: module.interfaces.root_service_reach.clone(),
            sub_machines,
            unoptimized_behavior,
            machine_envelopes,
            boundary_envelopes,
            referenced_types,
            referenced_referents,
            referenced_domains,
            referenced_boundaries,
            referenced_services,
            referenced_opaque_representations,
            scalar_qualifications,
            structural_qualification_changes,
            scalars,
            access: module.access.clone(),
            proofs: module.proofs.clone(),
            layouts: module.layouts.clone(),
            machine_tables,
        })
    }

    /// Zero-clone exact structural comparison against live `TerminalModule` and `MachineTables`.
    fn matches_live(
        &self,
        module: &TerminalModule,
        tables: &MachineTables,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
    ) -> bool {
        if self.vocabulary_marker != module.vocabulary_marker
            || self.root_service_reach != module.interfaces.root_service_reach
            || self.sub_machines.len() != sub_slots.len()
            || self.referenced_boundaries.len() != referenced_boundary_ids.len()
            || self.referenced_types.len() != referenced_type_ids.len()
            || self.referenced_services.len() != module.interfaces.services.len()
            || self.access != module.access
            || self.proofs != module.proofs
            || self.layouts != module.layouts
        {
            return false;
        }

        if !self
            .sub_machines
            .iter()
            .zip(sub_slots)
            .all(|(stored, &slot)| stored == &module.machines[slot])
        {
            return false;
        }

        if !self.machine_tables.matches_live(tables, sub_machine_ids) {
            return false;
        }

        // Compare `scalars` (ignoring `proof_scope` only when `scalar_applications` and `conditions` are empty).
        if self.scalars.folded_constants != module.scalars.folded_constants
            || self.scalars.float_meaning_projections != module.scalars.float_meaning_projections
            || self.scalars.float_meaning_equalities != module.scalars.float_meaning_equalities
            || self.scalars.scalar_predicate_definitions
                != module.scalars.scalar_predicate_definitions
            || self.scalars.scalar_applications.declarations()
                != module.scalars.scalar_applications.declarations()
            || self.scalars.scalar_applications.conditions
                != module.scalars.scalar_applications.conditions
        {
            return false;
        }
        if !(module.scalars.scalar_applications.is_empty()
            && module.scalars.scalar_applications.conditions == Default::default())
            && self.scalars.scalar_applications.proof_scope
                != module.scalars.scalar_applications.proof_scope
        {
            return false;
        }

        // Compare per-sub-DAG `unoptimized_behavior`.
        let mut behavior_iter = module
            .execution
            .unoptimized_behavior
            .iter()
            .filter(|behavior| sub_machine_ids.binary_search(&behavior.machine).is_ok());
        if !self
            .unoptimized_behavior
            .iter()
            .all(|stored| behavior_iter.next() == Some(stored))
            || behavior_iter.next().is_some()
        {
            return false;
        }

        // Compare `machine_envelopes` and `boundary_envelopes`.
        if self.machine_envelopes.len() != sub_slots.len()
            || !self
                .machine_envelopes
                .iter()
                .zip(sub_slots)
                .all(|(stored, &slot)| {
                    let live = module
                        .execution
                        .callables
                        .machine_envelopes
                        .get(slot)
                        .and_then(Option::as_ref);
                    stored.as_ref() == live
                })
        {
            return false;
        }
        if self.boundary_envelopes.len() != referenced_boundary_ids.len()
            || !self
                .boundary_envelopes
                .iter()
                .zip(referenced_boundary_ids)
                .all(|(stored, &boundary_id)| {
                    let live = usize::try_from(boundary_id.get() - 1)
                        .ok()
                        .and_then(|slot| {
                            module
                                .execution
                                .callables
                                .boundary_envelopes
                                .get(slot)
                                .and_then(Option::as_ref)
                        });
                    stored.as_ref() == live
                })
        {
            return false;
        }

        // Compare `structural_qualification_changes` filtered to `sub_machine_ids`.
        let mut change_iter = module
            .types
            .structural_qualification_changes
            .iter()
            .filter(|change| sub_machine_ids.binary_search(&change.machine).is_ok());
        if !self
            .structural_qualification_changes
            .iter()
            .all(|stored| change_iter.next() == Some(stored))
            || change_iter.next().is_some()
        {
            return false;
        }

        // Compare `scalar_qualifications`.
        let sq_stored = &self.scalar_qualifications.catalog;
        let sq_live = &module.types.scalar_qualifications;
        if sq_stored.fields != sq_live.fields
            || sq_stored.primitives != sq_live.primitives
            || sq_stored.returns != sq_live.returns
            || sq_stored.sets != sq_live.sets
            || sq_stored.coercions != sq_live.coercions
            || sq_stored.float_entry_ranges != sq_live.float_entry_ranges
            || sq_stored.integer_entry_ranges != sq_live.integer_entry_ranges
            || sq_stored.domains.len() != sq_live.domains.len()
            || self.scalar_qualifications.domain_identity_texts.len() != sq_live.domains.len()
        {
            return false;
        }
        for ((stored_domain, live_domain), expected_text) in sq_stored
            .domains
            .iter()
            .zip(&sq_live.domains)
            .zip(&self.scalar_qualifications.domain_identity_texts)
        {
            if stored_domain.id != live_domain.id
                || stored_domain.semantic_domain != live_domain.semantic_domain
                || stored_domain.carrier != live_domain.carrier
                || stored_domain.required_memberships != live_domain.required_memberships
                || stored_domain.predicate != live_domain.predicate
                || stored_domain.establishment_routes != live_domain.establishment_routes
                || stored_domain.access_policy != live_domain.access_policy
                || identity_text_at(&module.identities, live_domain.identity)
                    != expected_text.as_deref()
            {
                return false;
            }
        }

        // Compare `referenced_services`.
        for (stored, live) in self
            .referenced_services
            .iter()
            .zip(&module.interfaces.services)
        {
            if stored.declaration.id != live.id
                || stored.declaration.parents != live.parents
                || identity_text_at(&module.identities, live.identity)
                    != stored.identity_text.as_deref()
            {
                return false;
            }
        }

        // Compare `referenced_boundaries`.
        for (stored, &boundary_id) in self
            .referenced_boundaries
            .iter()
            .zip(referenced_boundary_ids)
        {
            let Some(live) = module
                .interfaces
                .boundary_machines
                .iter()
                .find(|row| row.id == boundary_id)
            else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }

        // Compare `referenced_types`.
        for (stored, &type_id) in self.referenced_types.iter().zip(referenced_type_ids) {
            let Some(live) = module
                .types
                .structural_types
                .iter()
                .find(|row| row.id == type_id)
            else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }

        // Compare `referenced_referents`.
        let mut referent_iter = module
            .types
            .structural_referents
            .iter()
            .filter(|referent| referenced_type_ids.binary_search(&referent.id).is_ok());
        for stored in &self.referenced_referents {
            let Some(live) = referent_iter.next() else {
                return false;
            };
            if stored.referent.id != live.id
                || stored.referent.foreign_descriptor != live.foreign_descriptor
                || identity_text_at(&module.identities, live.identity)
                    != stored.identity_text.as_deref()
            {
                return false;
            }
        }
        if referent_iter.next().is_some() {
            return false;
        }

        // Compare `referenced_domains`.
        let mut domain_iter = module
            .types
            .structural_domains
            .iter()
            .filter(|domain| referenced_type_ids.binary_search(&domain.carrier).is_ok());
        for stored in &self.referenced_domains {
            let Some(live) = domain_iter.next() else {
                return false;
            };
            if normalize_domain(&module.identities, live) != *stored {
                return false;
            }
        }
        if domain_iter.next().is_some() {
            return false;
        }

        // Compare `referenced_opaque_representations`.
        let mut opaque_iter = module
            .types
            .opaque_representations
            .iter()
            .filter(|representation| {
                referenced_type_ids
                    .binary_search(&representation.opaque)
                    .is_ok()
                    || referenced_type_ids
                        .binary_search(&representation.carrier)
                        .is_ok()
            });
        for stored in &self.referenced_opaque_representations {
            let Some(live) = opaque_iter.next() else {
                return false;
            };
            if stored.representation.opaque != live.opaque
                || stored.representation.carrier != live.carrier
                || stored.representation.application != live.application
                || stored.identity_texts.len() != 2
                || identity_text_at(&module.identities, live.opaque_storage_identity)
                    != stored.identity_texts[0].as_deref()
                || identity_text_at(&module.identities, live.carrier_storage_identity)
                    != stored.identity_texts[1].as_deref()
            {
                return false;
            }
        }
        opaque_iter.next().is_none()
    }
}

fn closure_is_eligible(
    elaboration: &Elaboration,
    carried: &[crate::Carried<'_>],
    laws: &[crate::laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    retention: crate::discharge::DischargeRetention,
    policy: ProofWorkPolicy,
) -> bool {
    if policy != ProofWorkPolicy::default()
        || !carried.is_empty()
        || !laws.is_empty()
        || identities.is_some()
        || !elaboration.calling_policy_requests.is_empty()
        || !elaboration.static_schemas.is_empty()
        || !elaboration.requirements.is_empty()
        || !elaboration.nominal_calls.is_empty()
        || !elaboration.generic_binders.is_empty()
    {
        return false;
    }
    let retention_matches = matches!(
        retention,
        crate::discharge::DischargeRetention::ReleaseProofEvidence {
            seal_operations: true,
            retain_branch_warnings: true,
            eager_branch_warnings: false,
            release_obligations: false,
            fact_accounting: crate::FactAccountingMode::Disabled,
        }
    );
    if !retention_matches {
        return false;
    }
    let module = &elaboration.module;
    let interfaces = &module.interfaces;
    if !interfaces.calling_signatures.is_empty()
        || !interfaces.calling_abi_signatures.is_empty()
        || !interfaces.calling_policy_requests.is_empty()
        || !interfaces.service_schemas.is_empty()
        || !interfaces.provider_selections.is_empty()
        || !interfaces.provider_exports.is_empty()
        || !interfaces.external_providers.is_empty()
        || !interfaces.provider_candidates.is_empty()
        || !interfaces.provider_instance_requirements.is_empty()
        || !interfaces.boundary_application_candidates.is_empty()
        || !interfaces.callback_applications.is_empty()
        || !interfaces.installed_interrupt_registrations.is_empty()
        || !interfaces.boundary_application_demands.is_empty()
    {
        return false;
    }
    let execution = &module.execution;
    if !execution.callables.contracts.is_empty()
        || !execution.callables.descriptors.is_empty()
        || !execution.callables.declaration_envelopes.is_empty()
        || execution.packages != Default::default()
        || !execution.declaration_contracts.is_empty()
        || !execution.suspension_call_sites.is_empty()
        || !execution.suspension_call_plans.is_empty()
        || !execution.task_activation_demands.is_empty()
    {
        return false;
    }
    let types = &module.types;
    types.mathematical_carriers.is_empty()
        && types.identity_formations == Default::default()
        && types.quotients == Default::default()
}

/// Computes the per-machine prelude reuse plan right after
/// `prepare_discharge_collecting` (when `elaboration.module` and
/// `elaboration.tables` are frozen for `check_affine` and `finish_discharge`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_closure_reuse(
    context: VerifiedPreludeContext<'_>,
    elaboration: &Elaboration,
    carried: &[crate::Carried<'_>],
    laws: &[crate::laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    retention: crate::discharge::DischargeRetention,
    policy: ProofWorkPolicy,
) -> Option<PreludeClosurePlan> {
    if !closure_is_eligible(elaboration, carried, laws, identities, retention, policy) {
        return None;
    }
    let module = &elaboration.module;
    let machine_count = module.machines.len();
    if machine_count <= 1 || context.prelude_source_mask.len() != machine_count {
        return None;
    }

    for (slot, machine) in module.machines.iter().enumerate() {
        if usize::try_from(machine.id.get() - 1).ok() != Some(slot) {
            return None;
        }
    }

    let mut closed_prelude = vec![false; machine_count];
    for slot in 1..machine_count {
        let machine = &module.machines[slot];
        if context.prelude_source_mask[slot]
            && !machine.blocks.is_empty()
            && machine.callable_invocations().next().is_none()
        {
            closed_prelude[slot] = true;
        }
    }
    loop {
        let mut changed = false;
        for slot in 1..machine_count {
            if !closed_prelude[slot] {
                continue;
            }
            let machine = &module.machines[slot];
            let all_callees_closed = machine.module_invocations().all(|invocation| {
                usize::try_from(invocation.inputs.callee.get() - 1)
                    .ok()
                    .is_some_and(|callee_slot| {
                        callee_slot < machine_count && closed_prelude[callee_slot]
                    })
            });
            if !all_callees_closed {
                closed_prelude[slot] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if !closed_prelude.iter().any(|&flag| flag) {
        return None;
    }

    let mut hits: Vec<Option<Arc<VerifiedPreludeEntry>>> = vec![None; machine_count];
    let mut pending_captures: Vec<PendingPreludeCapture> = Vec::new();

    for slot in 1..machine_count {
        if !closed_prelude[slot] {
            continue;
        }
        let machine = &module.machines[slot];
        let Some(tables) = elaboration.tables.machines.get(machine.id) else {
            continue;
        };

        let mut sub_slots: Vec<usize> = vec![slot];
        let mut work_index = 0;
        while work_index < sub_slots.len() {
            let current_slot = sub_slots[work_index];
            work_index += 1;
            for invocation in module.machines[current_slot].module_invocations() {
                if let Ok(callee_slot) = usize::try_from(invocation.inputs.callee.get() - 1)
                    && !sub_slots.contains(&callee_slot)
                {
                    sub_slots.push(callee_slot);
                }
            }
        }
        sub_slots.sort_unstable();
        let sub_machine_ids: Vec<MachineId> = sub_slots
            .iter()
            .map(|&sub_slot| module.machines[sub_slot].id)
            .collect();

        let Some((referenced_boundary_ids, referenced_type_ids)) =
            collect_referenced_ids(module, &sub_slots)
        else {
            continue;
        };
        let fingerprint = compute_live_fingerprint(
            machine.id,
            module,
            tables,
            &sub_slots,
            &referenced_boundary_ids,
            &referenced_type_ids,
        );

        if let Some(entry) = context.ledger.lookup_live(
            fingerprint,
            machine.id,
            module,
            tables,
            &sub_slots,
            &sub_machine_ids,
            &referenced_boundary_ids,
            &referenced_type_ids,
        ) {
            hits[slot] = Some(entry);
        } else if let Some(key) = VerifiedPreludeKey::capture(
            fingerprint,
            machine.id,
            module,
            tables,
            &sub_slots,
            &sub_machine_ids,
            &referenced_boundary_ids,
            &referenced_type_ids,
        ) {
            pending_captures.push(PendingPreludeCapture {
                machine_id: machine.id,
                key,
                affine: None,
            });
        }
    }

    if hits.iter().all(Option::is_none) && pending_captures.is_empty() {
        return None;
    }
    Some(PreludeClosurePlan {
        hits,
        pending_captures,
    })
}

/// Records accepted closed prelude machines into `ledger` ONLY after the entire
/// closure has been accepted by `conclude(...)`.
pub(crate) fn record_accepted_captures(
    ledger: &VerifiedPreludeLedger,
    captures: Vec<PendingPreludeCapture>,
    accepted: &crate::publication::AcceptedClosure,
) {
    for capture in captures {
        let Some((borrowed_header_ends, claims)) = capture.affine else {
            continue;
        };
        let Some(discharge) = accepted.discharge.machines.get(capture.machine_id) else {
            continue;
        };
        if !discharge.conflicts.is_empty()
            || !discharge.counterexamples.is_empty()
            || discharge
                .verdicts
                .iter()
                .any(|(_, verdict)| verdict.is_err())
            || discharge.uses.iter().any(|row| row.verdict.is_err())
            || discharge.windows.iter().any(|row| row.verdict.is_err())
        {
            continue;
        }
        let seals: Vec<ObligationEvidenceSeal> = accepted
            .seals
            .iter()
            .filter(|seal| seal.machine == capture.machine_id)
            .cloned()
            .collect();
        ledger.insert(
            capture.key,
            VerifiedPreludeEntry {
                borrowed_header_ends,
                claims,
                verdicts: discharge.verdicts.clone(),
                uses: discharge.uses.clone(),
                windows: discharge.windows.clone(),
                seals,
            },
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn production_retention() -> crate::discharge::DischargeRetention {
        crate::discharge::DischargeRetention::ReleaseProofEvidence {
            seal_operations: true,
            retain_branch_warnings: true,
            eager_branch_warnings: false,
            release_obligations: false,
            fact_accounting: crate::FactAccountingMode::Disabled,
        }
    }

    #[test]
    fn ledger_hits_identical_closed_prelude_and_fails_closed_on_changes() {
        let source_a = r#"
machine helper_leaf(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
{
    value + 1u64
}

machine entry(input: u64) -> u64
requires input < 50u64
{
    helper_leaf(input)
}
"#;
        let source_b = r#"
machine helper_leaf(value: u64) -> u64
requires value < 100u64
ensures result == value + 2u64
{
    value + 2u64
}

machine entry(input: u64) -> u64
requires input < 50u64
{
    helper_leaf(input)
}
"#;
        let elab_a = crate::test_pipeline::lower_source_with_core_and_publication(
            source_a,
            Some("entry"),
            terminal_codec::TerminalPublication::Invocation,
        );
        assert!(elab_a.module.machines.len() >= 2);
        let mask = vec![true; elab_a.module.machines.len()];
        let ledger = VerifiedPreludeLedger::new();
        let ctx = VerifiedPreludeContext {
            ledger: &ledger,
            prelude_source_mask: &mask,
        };

        // First encounter: slot 0 (entry) is never eligible; slot 1 misses and queues capture.
        let plan_first = plan_closure_reuse(
            ctx,
            &elab_a,
            &[],
            &[],
            None,
            production_retention(),
            ProofWorkPolicy::default(),
        )
        .expect("closed prelude helper must be eligible");
        assert!(plan_first.hit_for_slot(0).is_none());
        assert!(plan_first.hit_for_slot(1).is_none());
        assert_eq!(plan_first.pending_captures.len(), 1);
        assert_eq!(
            plan_first.pending_captures[0].machine_id,
            elab_a.module.machines[1].id
        );

        let capture = plan_first
            .pending_captures
            .into_iter()
            .next()
            .expect("capture");
        ledger.insert(
            capture.key,
            VerifiedPreludeEntry {
                borrowed_header_ends: Vec::new(),
                claims: Ok(terminal_semantics::plain_affine::ClaimsPlan::default()),
                verdicts: IdTable::default(),
                uses: Vec::new(),
                windows: Vec::new(),
                seals: Vec::new(),
            },
        );

        // Identical second elaboration must hit slot 1 zero-clone and never hit slot 0.
        let elab_same = crate::test_pipeline::lower_source_with_core_and_publication(
            source_a,
            Some("entry"),
            terminal_codec::TerminalPublication::Invocation,
        );
        let plan_hit = plan_closure_reuse(
            ctx,
            &elab_same,
            &[],
            &[],
            None,
            production_retention(),
            ProofWorkPolicy::default(),
        )
        .expect("identical closed prelude must plan");
        assert!(plan_hit.hit_for_slot(0).is_none());
        assert!(plan_hit.hit_for_slot(1).is_some());
        assert!(plan_hit.pending_captures.is_empty());

        // Modified helper IR must fail closed (miss).
        let elab_diff = crate::test_pipeline::lower_source_with_core_and_publication(
            source_b,
            Some("entry"),
            terminal_codec::TerminalPublication::Invocation,
        );
        let plan_diff = plan_closure_reuse(
            ctx,
            &elab_diff,
            &[],
            &[],
            None,
            production_retention(),
            ProofWorkPolicy::default(),
        )
        .expect("modified helper must plan as miss");
        assert!(plan_diff.hit_for_slot(1).is_none());
        assert_eq!(plan_diff.pending_captures.len(), 1);

        // Modified MachineTables must fail closed (miss).
        let mut elab_tables = elab_a.clone();
        elab_tables
            .tables
            .machines
            .get_mut(elab_a.module.machines[1].id)
            .expect("tables")
            .has_body_law_contract = true;
        let plan_tables = plan_closure_reuse(
            ctx,
            &elab_tables,
            &[],
            &[],
            None,
            production_retention(),
            ProofWorkPolicy::default(),
        )
        .expect("modified tables must plan as miss");
        assert!(plan_tables.hit_for_slot(1).is_none());
        assert_eq!(plan_tables.pending_captures.len(), 1);

        // Non-prelude mask on slot 1 must exclude it completely.
        let no_prelude_mask = vec![false; elab_a.module.machines.len()];
        let no_ctx = VerifiedPreludeContext {
            ledger: &ledger,
            prelude_source_mask: &no_prelude_mask,
        };
        assert!(
            plan_closure_reuse(
                no_ctx,
                &elab_a,
                &[],
                &[],
                None,
                production_retention(),
                ProofWorkPolicy::default(),
            )
            .is_none()
        );
    }
}
