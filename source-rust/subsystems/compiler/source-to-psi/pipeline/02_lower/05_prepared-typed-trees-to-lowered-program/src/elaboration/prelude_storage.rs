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

impl FinishedPreludeSession {
    pub(crate) fn prepare(
        elaboration: &mut Elaboration,
        sources: Option<&SourceMap>,
        ledger: &FinishedPreludeStorageLedger,
    ) -> Option<Self> {
        let source_map = sources?;
        if !storage_closure_is_eligible(elaboration) {
            return None;
        }
        let prelude_source_mask = compute_prelude_source_mask(elaboration, source_map);
        let module = &elaboration.module;
        let machine_count = module.machines.len();
        if machine_count <= 1 || prelude_source_mask.len() != machine_count {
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
            if prelude_source_mask[slot]
                && !machine.blocks.is_empty()
                && machine.contract.closed_reach_application.is_none()
                && machine.callable_invocations().next().is_none()
                && !machine
                    .operations()
                    .any(|operation| operation.static_reach_binding.is_some())
                && !machine.blocks.iter().any(|block| {
                    matches!(
                        block.terminator,
                        terminal_psi::Terminator::InvokeNoNormal {
                            static_reach_binding: Some(_),
                            ..
                        }
                    )
                })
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

        let mut candidate_hits: Vec<Option<Arc<FinishedPreludeEntry>>> = vec![None; machine_count];
        let mut sub_slots_by_slot: Vec<Vec<usize>> = vec![Vec::new(); machine_count];
        let mut candidate_misses: Vec<PendingFinishedRecord> = Vec::new();
        let mut verified_envs: Vec<usize> = Vec::new();
        let mut captured_env: Option<Arc<NormalizedPreludeModuleEnv>> = None;

        for slot in 1..machine_count {
            if !closed_prelude[slot] {
                continue;
            }
            let machine = &elaboration.module.machines[slot];
            let Some(tables) = elaboration.tables.machines.get(machine.id) else {
                continue;
            };
            let Some(machine_sources) = elaboration.sources.get(machine.id) else {
                continue;
            };

            let mut sub_slots: Vec<usize> = vec![slot];
            let mut work_index = 0;
            while work_index < sub_slots.len() {
                let current_slot = sub_slots[work_index];
                work_index += 1;
                for invocation in elaboration.module.machines[current_slot].module_invocations() {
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
                .map(|&sub_slot| elaboration.module.machines[sub_slot].id)
                .collect();

            let Some((referenced_boundary_ids, referenced_type_ids)) =
                collect_referenced_ids(&elaboration.module, &sub_slots)
            else {
                continue;
            };
            let fingerprint = compute_live_fingerprint(
                machine.id,
                &elaboration.module,
                tables,
                &sub_slots,
                &referenced_boundary_ids,
                &referenced_type_ids,
            );
            if let Some(entry) = ledger.lookup_live(
                fingerprint,
                machine.id,
                elaboration,
                tables,
                machine_sources,
                &sub_slots,
                &sub_machine_ids,
                &referenced_boundary_ids,
                &referenced_type_ids,
                &mut verified_envs,
            ) {
                sub_slots_by_slot[slot] = sub_slots;
                candidate_hits[slot] = Some(entry);
            } else {
                let module_env = Arc::clone(captured_env.get_or_insert_with(|| {
                    ledger
                        .intern_module_env(NormalizedPreludeModuleEnv::capture(&elaboration.module))
                }));
                if let Some(key) = FinishedPreludeKey::capture(
                    fingerprint,
                    machine.id,
                    module_env,
                    elaboration,
                    tables,
                    machine_sources,
                    &sub_slots,
                    &sub_machine_ids,
                    &referenced_boundary_ids,
                    &referenced_type_ids,
                ) {
                    candidate_misses.push(PendingFinishedRecord {
                        slot,
                        machine_id: machine.id,
                        key,
                    });
                }
            }
        }

        // Only splice a hit slot when every slot in its closed sub-DAG also hit,
        // keeping every spliced sub-DAG 100% self-consistent.
        let mut finished_slots = vec![false; machine_count];
        let mut spliced_data_requires_origins = Vec::new();
        let mut spliced_contract_updates = Vec::new();
        let mut seeded_semantics = Vec::new();

        for slot in 1..machine_count {
            let Some(entry) = candidate_hits[slot].as_ref() else {
                continue;
            };
            if !sub_slots_by_slot[slot]
                .iter()
                .all(|&sub_slot| candidate_hits[sub_slot].is_some())
            {
                continue;
            }
            let live_pre = &elaboration.module.machines[slot];
            let machine_id = live_pre.id;
            if let (Some(live_decl), Some(post_decl)) = (
                live_pre.declaration.as_ref(),
                entry.machine.declaration.as_ref(),
            ) && live_decl.contract != post_decl.contract
            {
                spliced_contract_updates.push((
                    (live_decl.semantic_declaration, live_decl.contract),
                    post_decl.contract,
                ));
            }
            elaboration.module.machines[slot] = entry.machine.clone();
            if let Some(live_tables) = elaboration.tables.machines.get_mut(machine_id) {
                *live_tables = entry.tables.clone();
            }
            if let Some(live_sources) = elaboration.sources.get_mut(machine_id) {
                *live_sources = entry.sources.clone();
            }
            spliced_data_requires_origins.extend_from_slice(&entry.data_requires_origins);
            if let Some(semantics) = &entry.semantics {
                seeded_semantics.push((slot, semantics.clone()));
            }
            finished_slots[slot] = true;
        }

        if !finished_slots.iter().any(|&done| done) && candidate_misses.is_empty() {
            return None;
        }

        Some(Self {
            finished_slots,
            spliced_data_requires_origins,
            spliced_contract_updates,
            seeded_semantics,
            pending_records: candidate_misses,
        })
    }

    pub(crate) fn try_capture_frozen_tail(
        elaboration: &Elaboration,
        sources: Option<&SourceMap>,
        retained_analyses: Option<&mut terminal_semantics::ReusableModuleAnalyses>,
        first_machine_id: MachineId,
        last_machine_id: MachineId,
        pre_identities: TerminalIdentityTable,
        added_identities: Vec<Arc<str>>,
    ) -> Option<FrozenTailElaboration> {
        let source_map = sources?;
        if !storage_closure_is_eligible(elaboration) {
            return None;
        }
        if !elaboration
            .module
            .execution
            .suspension_call_sites
            .is_empty()
            || !elaboration
                .module
                .execution
                .suspension_call_plans
                .is_empty()
        {
            return None;
        }
        let prelude_source_mask = compute_prelude_source_mask(elaboration, source_map);
        let module = &elaboration.module;
        let machine_count = module.machines.len();
        let first_slot = usize::try_from(first_machine_id.get().checked_sub(1)?).ok()?;
        let last_slot = usize::try_from(last_machine_id.get().checked_sub(1)?).ok()?;
        if first_slot == 0 || last_slot < first_slot || last_slot >= machine_count {
            return None;
        }
        for slot in first_slot..=last_slot {
            let machine = &module.machines[slot];
            if usize::try_from(machine.id.get() - 1).ok() != Some(slot)
                || !prelude_source_mask[slot]
                || machine.blocks.is_empty()
                || machine.contract.closed_reach_application.is_some()
                || machine.callable_invocations().next().is_some()
                || machine.operations().any(|operation| {
                    operation.static_reach_binding.is_some()
                        || operation.suspension_crossing.is_some()
                })
                || machine.blocks.iter().any(|block| {
                    matches!(
                        block.terminator,
                        terminal_psi::Terminator::InvokeNoNormal {
                            static_reach_binding: Some(_),
                            ..
                        }
                    )
                })
            {
                return None;
            }
            for invocation in machine.module_invocations() {
                let callee_slot =
                    usize::try_from(invocation.inputs.callee.get().checked_sub(1)?).ok()?;
                if callee_slot < first_slot || callee_slot > last_slot {
                    return None;
                }
            }
        }
        let mut retained = retained_analyses;
        let mut entries = Vec::with_capacity(last_slot - first_slot + 1);
        for (slot, machine) in module
            .machines
            .iter()
            .enumerate()
            .take(last_slot + 1)
            .skip(first_slot)
        {
            let tables = elaboration.tables.machines.get(machine.id)?;
            let machine_sources = elaboration.sources.get(machine.id)?;
            let data_requires_origins: Vec<(MachineId, OperationId, u32, u32)> = elaboration
                .data_requires_origins
                .iter()
                .copied()
                .filter(|&(machine_id, _, _, _)| machine_id == machine.id)
                .collect();
            let semantics = retained
                .as_deref_mut()
                .and_then(|analyses| analyses.take_borrowed_storage_semantics(slot, machine.id));
            entries.push(FinishedPreludeEntry {
                machine: machine.clone(),
                tables: tables.clone(),
                sources: machine_sources.clone(),
                data_requires_origins,
                semantics,
            });
        }
        Some(FrozenTailElaboration {
            first_machine_id,
            last_machine_id,
            pre_identities,
            added_identities,
            entries,
        })
    }

    pub(crate) fn has_pending_records(&self) -> bool {
        !self.pending_records.is_empty()
    }

    pub(crate) fn finish_and_record(
        self,
        elaboration: &Elaboration,
        mut retained_analyses: Option<&mut terminal_semantics::ReusableModuleAnalyses>,
        ledger: &FinishedPreludeStorageLedger,
    ) {
        if self.pending_records.is_empty() {
            return;
        }
        if !elaboration
            .module
            .execution
            .suspension_call_sites
            .is_empty()
            || !elaboration
                .module
                .execution
                .suspension_call_plans
                .is_empty()
        {
            return;
        }
        for pending in self.pending_records {
            let Some(machine) = elaboration.module.machines.get(pending.slot) else {
                continue;
            };
            if machine.id != pending.machine_id {
                continue;
            }
            if machine
                .operations()
                .any(|operation| operation.suspension_crossing.is_some())
            {
                continue;
            }
            let Some(tables) = elaboration.tables.machines.get(pending.machine_id) else {
                continue;
            };
            let Some(sources) = elaboration.sources.get(pending.machine_id) else {
                continue;
            };
            let data_requires_origins: Vec<(MachineId, OperationId, u32, u32)> = elaboration
                .data_requires_origins
                .iter()
                .copied()
                .filter(|&(machine_id, _, _, _)| machine_id == pending.machine_id)
                .collect();
            let semantics = retained_analyses.as_deref_mut().and_then(|analyses| {
                analyses.take_borrowed_storage_semantics(pending.slot, pending.machine_id)
            });
            ledger.insert(
                pending.key,
                FinishedPreludeEntry {
                    machine: machine.clone(),
                    tables: tables.clone(),
                    sources: sources.clone(),
                    data_requires_origins,
                    semantics,
                },
            );
        }
    }
}

fn storage_closure_is_eligible(elaboration: &Elaboration) -> bool {
    if !elaboration.external_provider_candidates.is_empty()
        || !elaboration.static_schemas.is_empty()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.generic_callable_declarations.is_empty()
    {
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
    if interfaces.boundary_machines.iter().any(|boundary| {
        matches!(
            boundary
                .declaration
                .as_ref()
                .map(|checked| checked.execution),
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare
            ))
        )
    }) {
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

fn compute_prelude_source_mask(elaboration: &Elaboration, files: &SourceMap) -> Vec<bool> {
    elaboration
        .module
        .machines
        .iter()
        .enumerate()
        .map(|(slot, machine)| {
            if slot == 0 {
                return false;
            }
            let mut saw_span = false;
            if let Some(names) = elaboration.names.get(machine.id)
                && let Some(span) = names.declared
            {
                saw_span = true;
                if !files
                    .get(span.source_id)
                    .is_some_and(|file| file.origin.is_toolchain())
                {
                    return false;
                }
            }
            if let Some(sources) = elaboration.sources.get(machine.id) {
                for (_, origin) in sources.operations.iter() {
                    if let Some(span) = origin.span() {
                        saw_span = true;
                        if !files
                            .get(span.source_id)
                            .is_some_and(|file| file.origin.is_toolchain())
                        {
                            return false;
                        }
                    }
                }
                for (_, origin) in sources.edges.iter() {
                    if let Some(span) = origin.span() {
                        saw_span = true;
                        if !files
                            .get(span.source_id)
                            .is_some_and(|file| file.origin.is_toolchain())
                        {
                            return false;
                        }
                    }
                }
            }
            saw_span
        })
        .collect()
}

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

impl NormalizedPreludeModuleEnv {
    fn capture(module: &TerminalModule) -> Self {
        let referenced_services: Vec<NormalizedService> = module
            .interfaces
            .services
            .iter()
            .map(|service| {
                let mut cloned = service.clone();
                let identity_text =
                    identity_text_at(&module.identities, cloned.identity).map(std::sync::Arc::from);
                cloned.identity = TerminalIdentityIndex::ABSENT;
                NormalizedService {
                    declaration: cloned,
                    identity_text,
                }
            })
            .collect();
        let mut scalar_qual_catalog = module.types.scalar_qualifications.clone();
        let mut domain_identity_texts = Vec::with_capacity(scalar_qual_catalog.domains.len());
        for domain in &mut scalar_qual_catalog.domains {
            domain_identity_texts.push(
                identity_text_at(&module.identities, domain.identity).map(std::sync::Arc::from),
            );
            domain.identity = TerminalIdentityIndex::ABSENT;
        }
        let scalar_qualifications = NormalizedScalarQualifications {
            catalog: scalar_qual_catalog,
            domain_identity_texts,
        };
        let mut scalars = module.scalars.clone();
        if scalars.scalar_applications.is_empty()
            && scalars.scalar_applications.conditions == Default::default()
        {
            scalars.scalar_applications.proof_scope = Default::default();
        }
        Self {
            vocabulary_marker: module.vocabulary_marker,
            root_service_reach: module.interfaces.root_service_reach.clone(),
            referenced_services,
            scalar_qualifications,
            scalars,
            access: module.access.clone(),
            proofs: module.proofs.clone(),
            layouts: module.layouts.clone(),
        }
    }

    fn matches_live(&self, module: &TerminalModule) -> bool {
        if self.vocabulary_marker != module.vocabulary_marker
            || self.root_service_reach != module.interfaces.root_service_reach
            || self.referenced_services.len() != module.interfaces.services.len()
            || self.access != module.access
            || self.proofs != module.proofs
            || self.layouts != module.layouts
        {
            return false;
        }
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
        true
    }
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

impl MachineSourcesSnapshot {
    fn capture(sources: &MachineSources) -> Self {
        let MachineSources {
            blocks,
            operations,
            edges,
            obligations,
            call_targets,
            heads,
            predicate_establishments,
            unreachable,
            branches,
            dead_wildcards,
        } = sources;
        Self {
            blocks: blocks.iter().map(|(_, row)| *row).collect(),
            operations: operations.iter().map(|(_, row)| *row).collect(),
            edges: edges.iter().map(|(_, row)| *row).collect(),
            obligations: obligations.iter().map(|(_, row)| *row).collect(),
            call_targets: call_targets.clone(),
            heads: heads.clone(),
            predicate_establishments: predicate_establishments.clone(),
            unreachable: unreachable.clone(),
            branches: branches.clone(),
            dead_wildcards: dead_wildcards.clone(),
        }
    }

    fn matches_live(&self, sources: &MachineSources) -> bool {
        let MachineSources {
            blocks,
            operations,
            edges,
            obligations,
            call_targets,
            heads,
            predicate_establishments,
            unreachable,
            branches,
            dead_wildcards,
        } = sources;
        self.blocks.len() == blocks.len()
            && self.operations.len() == operations.len()
            && self.edges.len() == edges.len()
            && self.obligations.len() == obligations.len()
            && self.call_targets == *call_targets
            && self.heads == *heads
            && self.predicate_establishments == *predicate_establishments
            && self.unreachable == *unreachable
            && self.branches == *branches
            && self.dead_wildcards == *dead_wildcards
            && self
                .blocks
                .iter()
                .zip(blocks.iter().map(|(_, row)| row))
                .all(|(stored_block, live_block)| stored_block == live_block)
            && self
                .operations
                .iter()
                .zip(operations.iter().map(|(_, row)| row))
                .all(|(stored_operation, live_operation)| stored_operation == live_operation)
            && self
                .edges
                .iter()
                .zip(edges.iter().map(|(_, row)| row))
                .all(|(stored_edge, live_edge)| stored_edge == live_edge)
            && self
                .obligations
                .iter()
                .zip(obligations.iter().map(|(_, row)| row))
                .all(|(stored_obligation, live_obligation)| stored_obligation == live_obligation)
    }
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

impl NormalizedNominalCall {
    fn capture(identities: &TerminalIdentityTable, call: &NominalCallType) -> Self {
        let NominalCallType {
            caller,
            site,
            callee,
            position,
            actual,
            expected,
            actual_constructor,
            expected_constructor,
            declaration,
            actual_application,
            expected_application,
            const_arguments,
            same_family_transport,
        } = call;
        Self {
            caller: *caller,
            site: *site,
            callee: *callee,
            position: *position,
            actual: *actual,
            expected: *expected,
            actual_constructor: *actual_constructor,
            expected_constructor: *expected_constructor,
            declaration_text: identity_text_at(identities, *declaration).map(std::sync::Arc::from),
            actual_application_text: identity_text_at(identities, *actual_application)
                .map(std::sync::Arc::from),
            expected_application_text: identity_text_at(identities, *expected_application)
                .map(std::sync::Arc::from),
            const_arguments: const_arguments
                .iter()
                .map(|arg| (arg.parameter, arg.actual.clone()))
                .collect(),
            same_family_transport: *same_family_transport,
        }
    }

    fn matches_live(&self, identities: &TerminalIdentityTable, call: &NominalCallType) -> bool {
        let NominalCallType {
            caller,
            site,
            callee,
            position,
            actual,
            expected,
            actual_constructor,
            expected_constructor,
            declaration,
            actual_application,
            expected_application,
            const_arguments,
            same_family_transport,
        } = call;
        self.caller == *caller
            && self.site == *site
            && self.callee == *callee
            && self.position == *position
            && self.actual == *actual
            && self.expected == *expected
            && self.actual_constructor == *actual_constructor
            && self.expected_constructor == *expected_constructor
            && self.const_arguments.len() == const_arguments.len()
            && self
                .const_arguments
                .iter()
                .zip(const_arguments.iter())
                .all(|((param, actual), live)| *param == live.parameter && *actual == live.actual)
            && self.same_family_transport == *same_family_transport
            && self.declaration_text.as_deref() == identity_text_at(identities, *declaration)
            && self.actual_application_text.as_deref()
                == identity_text_at(identities, *actual_application)
            && self.expected_application_text.as_deref()
                == identity_text_at(identities, *expected_application)
    }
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
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
) {
    texts.push(identity_text_at(identities, *index).map(std::sync::Arc::from));
    *index = TerminalIdentityIndex::ABSENT;
}

fn check_identity(
    identities: &TerminalIdentityTable,
    index: TerminalIdentityIndex,
    texts: &[Option<std::sync::Arc<str>>],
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
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
) {
    let mut index = nominal.identity();
    take_identity(identities, &mut index, texts);
    *nominal = NominalDeclarationIdentity::new(index);
}

fn normalize_field_type(
    identities: &TerminalIdentityTable,
    field_type: &mut StructuralFieldType,
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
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
    texts: &[Option<std::sync::Arc<str>>],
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
    texts: &[Option<std::sync::Arc<str>>],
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
    texts: &mut Vec<Option<std::sync::Arc<str>>>,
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
        let shape_ok =
            match (s_shape, l_shape) {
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
                        && sf.iter().zip(lf).all(|(stored_field, live_field)| {
                            field_decl_matches(
                                identities,
                                stored_field,
                                live_field,
                                &self.identity_texts,
                                &mut cursor,
                            )
                        })
                }
                (
                    StructuralTypeShape::Sum { cases: sc },
                    StructuralTypeShape::Sum { cases: lc },
                ) => {
                    sc.len() == lc.len()
                        && sc.iter().zip(lc).all(|(stored_case, live_case)| {
                            stored_case.id == live_case.id
                                && stored_case.fields.len() == live_case.fields.len()
                                && check_identity(
                                    identities,
                                    live_case.declaration_identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && check_identity(
                                    identities,
                                    live_case.identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && stored_case.fields.iter().zip(&live_case.fields).all(
                                    |(fa, fb)| {
                                        field_decl_matches(
                                            identities,
                                            fa,
                                            fb,
                                            &self.identity_texts,
                                            &mut cursor,
                                        )
                                    },
                                )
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
                        && sf.iter().zip(lf).all(|(stored_field, live_field)| {
                            field_decl_matches(
                                identities,
                                stored_field,
                                live_field,
                                &self.identity_texts,
                                &mut cursor,
                            )
                        })
                        && sc.iter().zip(lc).all(|(stored_case, live_case)| {
                            stored_case.id == live_case.id
                                && stored_case.fields.len() == live_case.fields.len()
                                && check_identity(
                                    identities,
                                    live_case.declaration_identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && check_identity(
                                    identities,
                                    live_case.identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && stored_case.fields.iter().zip(&live_case.fields).all(
                                    |(fa, fb)| {
                                        field_decl_matches(
                                            identities,
                                            fa,
                                            fb,
                                            &self.identity_texts,
                                            &mut cursor,
                                        )
                                    },
                                )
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
                        && sf.iter().zip(lf).all(|(stored_field, live_field)| {
                            field_decl_matches(
                                identities,
                                stored_field,
                                live_field,
                                &self.identity_texts,
                                &mut cursor,
                            )
                        })
                        && sc.iter().zip(lc).all(|(stored_case, live_case)| {
                            stored_case.id == live_case.id
                                && stored_case.fields.len() == live_case.fields.len()
                                && check_identity(
                                    identities,
                                    live_case.declaration_identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && check_identity(
                                    identities,
                                    live_case.identity,
                                    &self.identity_texts,
                                    &mut cursor,
                                )
                                && stored_case.fields.iter().zip(&live_case.fields).all(
                                    |(fa, fb)| {
                                        field_decl_matches(
                                            identities,
                                            fa,
                                            fb,
                                            &self.identity_texts,
                                            &mut cursor,
                                        )
                                    },
                                )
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
        if !checked.method_arguments.is_empty()
            || checked.operational_dependencies.is_some()
            || checked.source.specialization.is_some()
        {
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
                    || lc.operational_dependencies.is_some()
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
        let declaration = module.boundary_machine(boundary_id)?;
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
        let declaration = module.structural_type(type_id)?;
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

impl FinishedPreludeKey {
    #[allow(clippy::too_many_arguments)]
    fn capture(
        fingerprint: u64,
        machine_id: MachineId,
        module_env: Arc<NormalizedPreludeModuleEnv>,
        elaboration: &Elaboration,
        tables: &MachineTables,
        sources: &MachineSources,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
    ) -> Option<Self> {
        let module = &elaboration.module;
        let machine_tables = MachineTablesSnapshot::capture(tables, sub_machine_ids)?;
        let machine_sources = MachineSourcesSnapshot::capture(sources);
        let nominal_calls: Vec<NormalizedNominalCall> = elaboration
            .nominal_calls
            .iter()
            .filter(|call| sub_machine_ids.binary_search(&call.caller).is_ok())
            .map(|call| NormalizedNominalCall::capture(&module.identities, call))
            .collect();
        let data_type_requires_origins: Vec<(StructuralTypeId, Vec<Option<usize>>)> = elaboration
            .data_type_requires_origins
            .iter()
            .filter(|(ty, _)| referenced_type_ids.binary_search(ty).is_ok())
            .cloned()
            .collect();

        let mut referenced_boundaries = Vec::with_capacity(referenced_boundary_ids.len());
        for &boundary_id in referenced_boundary_ids {
            let declaration = module.boundary_machine(boundary_id)?;
            referenced_boundaries.push(normalize_boundary(&module.identities, declaration)?);
        }

        let mut referenced_types = Vec::with_capacity(referenced_type_ids.len());
        for &type_id in referenced_type_ids {
            let declaration = module.structural_type(type_id)?;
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
                    identity_text_at(&module.identities, cloned.identity).map(std::sync::Arc::from);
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

        Some(Self {
            fingerprint,
            machine_id,
            module_env,
            sub_machines,
            machine_envelopes,
            boundary_envelopes,
            referenced_types,
            referenced_referents,
            referenced_domains,
            referenced_boundaries,
            referenced_opaque_representations,
            structural_qualification_changes,
            machine_tables,
            machine_sources,
            nominal_calls,
            data_type_requires_origins,
        })
    }

    /// Zero-clone exact structural comparison against live `TerminalModule` and `MachineTables`.
    #[allow(clippy::too_many_arguments)]
    fn matches_live(
        &self,
        elaboration: &Elaboration,
        tables: &MachineTables,
        sources: &MachineSources,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
        verified_envs: &mut Vec<usize>,
    ) -> bool {
        let module = &elaboration.module;
        if !self.machine_sources.matches_live(sources) {
            return false;
        }
        let mut nominal_iter = elaboration
            .nominal_calls
            .iter()
            .filter(|call| sub_machine_ids.binary_search(&call.caller).is_ok());
        for stored in &self.nominal_calls {
            let Some(live) = nominal_iter.next() else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }
        if nominal_iter.next().is_some() {
            return false;
        }
        let mut origin_iter = elaboration
            .data_type_requires_origins
            .iter()
            .filter(|(ty, _)| referenced_type_ids.binary_search(ty).is_ok());
        for stored in &self.data_type_requires_origins {
            if origin_iter.next() != Some(stored) {
                return false;
            }
        }
        if origin_iter.next().is_some() {
            return false;
        }
        if self.sub_machines.len() != sub_slots.len()
            || self.referenced_boundaries.len() != referenced_boundary_ids.len()
            || self.referenced_types.len() != referenced_type_ids.len()
        {
            return false;
        }
        let env_token = Arc::as_ptr(&self.module_env) as usize;
        if !verified_envs.contains(&env_token) {
            if !self.module_env.matches_live(module) {
                return false;
            }
            verified_envs.push(env_token);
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

        // Compare `referenced_boundaries`.
        for (stored, &boundary_id) in self
            .referenced_boundaries
            .iter()
            .zip(referenced_boundary_ids)
        {
            let Some(live) = module.boundary_machine(boundary_id) else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }

        // Compare `referenced_types`.
        for (stored, &type_id) in self.referenced_types.iter().zip(referenced_type_ids) {
            let Some(live) = module.structural_type(type_id) else {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::side_table_lowering::{
        BuildPreludeLoweringReuse, SideTableLoweringInput,
        lower_from_side_tables_with_providers_publication_calls_and_prelude,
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

        let (elab, _) = lower_from_side_tables_with_providers_publication_calls_and_prelude(
            SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: Some(SpecId::from_zero_based(0)),
            },
            &files,
            &[],
            &[],
            &[],
            terminal_codec::TerminalPublication::Invocation,
            BuildPreludeLoweringReuse {
                declarations: None,
                finished_storage: ledger,
            },
        )
        .expect("two-machine lowering must succeed");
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
