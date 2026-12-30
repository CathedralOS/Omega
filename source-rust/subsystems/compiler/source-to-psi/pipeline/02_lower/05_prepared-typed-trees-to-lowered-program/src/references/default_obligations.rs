// Support for `references`: installs `DataDomain` obligations and resolved
// backing storage contents so writes through borrowed descriptors preserve the
// lent storage's default domains.

use super::identity;
use super::results::analysis_waves;
use crate::{Unserved, refuse};
use arena::NumericId;
use semantic_vocabulary::MachineId;
use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
use terminal_check_tables::program::MachineSources;
use terminal_check_tables::{CheckTables, Checked, Construct, ProgramPoint};
use terminal_psi::TerminalModule;
use terminal_semantics::ModuleAnalyses;
use terminal_semantics::descriptor_lifetimes::StructuralTypeIndex;
use terminal_semantics::descriptor_results::DescriptorSlotKind;
use terminal_semantics::structural_qualifications::DefaultRequirements;

fn build_defaults<'a>(
    module: &'a TerminalModule,
    machine: &'a terminal_psi::TerminalMachine,
    type_index: &'a StructuralTypeIndex<'a>,
) -> Checked<DefaultRequirements<'a>> {
    DefaultRequirements::with_type_index(type_index, &module.types.structural_domains, machine)
        .map_err(|error| {
            refuse(
                machine.id,
                Construct::Machine,
                Unserved::Machine(error.detail),
            )
        })
}

#[derive(Clone, Copy)]
pub(crate) struct DefaultObligationReuse<'a> {
    pub dirty: &'a [usize],
    pub finished_slots: &'a [bool],
    pub spliced_origins: &'a [(MachineId, semantic_vocabulary::OperationId, u32, u32)],
    pub parallel: bool,
}

// Tiles flag every descriptor-bearing declaration and operation result, including
// all possible borrowed read sources. For ordinary shared parameters the write
// predicate used by DefaultRequirements is sufficient, without constructing
// the requirements twice. Keep exclusive parameters on the graph path.
fn plain_defaults(
    machine: &terminal_psi::TerminalMachine,
    row: &terminal_semantics::module_analyses::MachineSummary,
) -> bool {
    use terminal_psi::StructuralAccess;
    if row.has_native_address() || row.has_borrowed_storage() {
        return false;
    }
    let read_only = |parameter: &terminal_psi::StructuralParameterDeclaration| {
        matches!(
            parameter.access,
            StructuralAccess::Owned | StructuralAccess::SharedBorrow
        )
    };
    machine.contract.structural_parameters.iter().all(read_only)
        && (!row.has_reference_parameters || machine.block_structural_parameters().all(read_only))
        && !machine.operations().any(|operation| {
            if row.has_reference_parameters {
                terminal_semantics::structural_qualifications::operation_writes_default_storage(
                    &operation.kind,
                )
            } else {
                // A local store alone needs no backing graph.
                operation
                    .kind
                    .structural_arguments()
                    .iter()
                    .any(|argument| {
                        matches!(
                            argument.access,
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        )
                    })
            }
        })
}

pub(crate) fn install(
    module: &TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    data_type_requires_origins: &[(semantic_vocabulary::StructuralTypeId, Vec<Option<usize>>)],
    tables: &mut CheckTables,
    sources: &mut terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    reuse: DefaultObligationReuse<'_>,
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    Vec<(MachineId, semantic_vocabulary::OperationId, u32, u32)>,
)> {
    let DefaultObligationReuse {
        dirty,
        finished_slots,
        spliced_origins,
        parallel,
    } = reuse;
    let no_graph = |error: terminal_semantics::descriptor_results::DescriptorGraphError| {
        if matches!(
            error,
            terminal_semantics::descriptor_results::DescriptorGraphError::MissingOrAmbiguousMachine(
                _
            )
        ) {
            return crate::publication::identity(
                error.machine(),
                format!(
                    "default restoration has no complete borrowed-storage graph: {}",
                    error.in_module(module)
                ),
            );
        }
        let mut refused = refuse(
            error.machine(),
            Construct::Machine,
            Unserved::Machine("default restoration has no complete borrowed-storage graph"),
        );
        refused.detail =
            format!("{}: {}", refused.detail, error.in_module(module)).into_boxed_str();
        refused
    };
    // Rebind the warm `ModuleAnalyses` bundle first so `default_obligations`
    // reuses its pre-built `StructuralTypeIndex` and `type_defaults` instead
    // of rebuilding them on every pass. This pass edits no machine, so one
    // bundle serves every analysis.
    let mut analyses = match carried {
        Some(reusable) => ModuleAnalyses::from_reusable(module, reusable, dirty),
        None => ModuleAnalyses::new_for_storage(module, parallel),
    }
    .map_err(no_graph)?
    .with_nominal_calls(nominal_calls);
    struct PendingMachineDefaults<'m> {
        obligations: Box<[(ObligationRow, terminal_check_tables::program::SourceOrigin)]>,
        extra_demands: Box<
            [(
                semantic_vocabulary::PlaceId,
                Box<[terminal_check_tables::bindings::Segment]>,
                semantic_vocabulary::ScalarType,
            )],
        >,
        extra_clauses: Box<
            [(
                semantic_vocabulary::PlaceId,
                Box<[terminal_check_tables::bindings::Segment]>,
                semantic_vocabulary::StructuralTypeId,
                semantic_vocabulary::Proposition,
            )],
        >,
        remapped_origins: Box<[(semantic_vocabulary::OperationId, u32, u32)]>,
        required_for_append: Option<DefaultRequirements<'m>>,
    }
    fn compute_machine<'m>(
        module: &'m TerminalModule,
        data_type_requires_origins: &[(
            semantic_vocabulary::StructuralTypeId,
            Vec<Option<usize>>,
        )],
        machine: &'m terminal_psi::TerminalMachine,
        required: DefaultRequirements<'m>,
        resolve_reads: bool,
        machine_tables: &terminal_check_tables::MachineTables,
        source: &MachineSources,
        references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
    ) -> Checked<PendingMachineDefaults<'m>> {
        use crate::lower::places::contents::{interned_place, structural_path_to_segments};
        let types = &module.types.structural_types;
        let mut obligations = Vec::new();
        let mut extra_demands = Vec::new();
        let mut extra_clauses = Vec::new();
        let mut remapped_origins = Vec::new();
        let mut existing_contents: Option<ContentIndexBitset> = None;
        for block in &machine.blocks {
            let mut at = ProgramPoint::BlockEntry(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                let position = u32::try_from(position).map_err(|_| {
                    identity(
                        machine.id,
                        "default restoration position exceeds the descriptor graph",
                    )
                })?;
                let origin = source.operations.get(operation.id).ok_or_else(|| {
                    identity(machine.id, "default restoration lost its operation source")
                })?;
                let clauses = required
                    .operation(module, operation, (block.id, position), references)
                    .map_err(|error| {
                        refuse(
                            machine.id,
                            Construct::Operation(operation.id),
                            Unserved::Machine(error.detail),
                        )
                        .with_source_span(origin.authored_span())
                    })?;
                if !clauses.is_empty()
                    && !matches!(
                        operation.kind,
                        terminal_psi::OperationKind::EstablishZeroedStructural {}
                    )
                {
                    for item in &clauses {
                        if let Some(&exact_root) = machine_tables.roots.get(item.root)
                            && let Some(root_type) = machine.structural_place_type(item.root)
                            && let Some(segments) =
                                structural_path_to_segments(types, root_type, &item.path)
                            && interned_place(&machine_tables.places, exact_root, &segments)
                                .is_none()
                        {
                            let clause = required
                                .clause(item)
                                .map_err(|error| identity(machine.id, error.detail))?;
                            extra_clauses.push((
                                item.root,
                                segments.into_boxed_slice(),
                                item.carrier,
                                clause,
                            ));
                        }
                    }
                }
                if resolve_reads
                    && let Some(scalar) = operation.result.scalar_ref()
                    && let Some((read_root, read_path)) =
                        referent_read_path(machine, types, &operation.kind)
                {
                    for (backing_root, backing_path) in required.resolved_read_backings(
                        read_root,
                        &read_path,
                        (block.id, position),
                        references,
                    ) {
                        let Some(&exact_root) = machine_tables.roots.get(backing_root) else {
                            continue;
                        };
                        let Some(root_type) = machine.structural_place_type(backing_root) else {
                            continue;
                        };
                        let Some(segments) =
                            structural_path_to_segments(types, root_type, &backing_path)
                        else {
                            continue;
                        };
                        let named = interned_place(
                                &machine_tables.places,
                                exact_root,
                                &segments,
                            )
                            .is_some_and(|leaf| {
                                let present = existing_contents.get_or_insert_with(|| {
                                    let mut present =
                                        ContentIndexBitset::with_len(machine_tables.places.len());
                                    for row in machine_tables.values.values() {
                                        if let terminal_check_tables::values::ValueOrigin::StorageContent {
                                            place,
                                            ..
                                        } = row.origin
                                        {
                                            present.insert((place.get() - 1) as usize);
                                        }
                                    }
                                    present
                                });
                                present.contains((leaf.get() - 1) as usize)
                            });
                        if !named {
                            extra_demands.push((
                                backing_root,
                                segments.into_boxed_slice(),
                                scalar.scalar_type,
                            ));
                        }
                    }
                }
                for (clause, requirement) in clauses.iter().enumerate() {
                    let clause = u32::try_from(clause).map_err(|_| {
                        identity(machine.id, "default restoration has too many clauses")
                    })?;
                    if !data_type_requires_origins.is_empty()
                        && let Some(type_index) = requirement.type_clause_index()
                        && let Some((_, origins)) = data_type_requires_origins
                            .iter()
                            .find(|(id, _)| *id == requirement.carrier)
                        && let Some(Some(authored)) = origins.get(type_index).copied()
                        && let Ok(authored) = u32::try_from(authored)
                        && authored != clause
                    {
                        remapped_origins.push((operation.id, clause, authored));
                    }
                    obligations.push((
                        ObligationRow {
                            kind: ObligationKind::DataDomain {
                                operation: operation.id,
                                clause,
                            },
                            created_at: at,
                        },
                        origin,
                    ));
                }
                at = ProgramPoint::AfterOperation(operation.id);
            }
        }
        let required_for_append =
            (!extra_demands.is_empty() || !extra_clauses.is_empty()).then_some(required);
        Ok(PendingMachineDefaults {
            obligations: obligations.into_boxed_slice(),
            extra_demands: extra_demands.into_boxed_slice(),
            extra_clauses: extra_clauses.into_boxed_slice(),
            remapped_origins: remapped_origins.into_boxed_slice(),
            required_for_append,
        })
    }
    let apply_pending = |machine: &terminal_psi::TerminalMachine,
                         pending: PendingMachineDefaults<'_>,
                         machine_tables: &mut terminal_check_tables::MachineTables,
                         source: &mut MachineSources|
     -> Checked<Vec<(semantic_vocabulary::OperationId, u32, u32)>> {
        for (row, origin) in pending.obligations.into_vec() {
            let obligation = machine_tables.obligations.push(row);
            if source.obligations.push(origin) != obligation {
                return Err(identity(
                    machine.id,
                    "default restoration question/source identities differ",
                ));
            }
        }
        if let Some(required) = pending.required_for_append {
            let extra_demands: Vec<_> = pending
                .extra_demands
                .into_vec()
                .into_iter()
                .map(|(root, segments, scalar)| (root, segments.into_vec(), scalar))
                .collect();
            let extra_clauses: Vec<_> = pending
                .extra_clauses
                .into_vec()
                .into_iter()
                .map(|(root, segments, carrier, clause)| {
                    (root, segments.into_vec(), carrier, clause)
                })
                .collect();
            crate::lower::places::contents::append_resolved_storage_contents(
                module,
                machine,
                &required,
                machine_tables,
                &extra_demands,
                &extra_clauses,
            )?;
        }
        Ok(pending.remapped_origins.into_vec())
    };
    // Classify active machines into plain (no borrowed-storage graph needed)
    // vs borrowed (scheduled in bottom-up call-graph waves so callees summarize
    // before callers).
    let machine_count = module.machines.len();
    let mut plain_slots = Vec::new();
    let mut borrowed_slots = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if finished_slots.get(slot).copied().unwrap_or(false) {
            continue;
        }
        let row = analyses.tiles().get(slot);
        if row.is_some_and(|row| !row.default_work())
            && tables.machines.get(machine.id).is_some()
            && sources.get(machine.id).is_some()
        {
            continue;
        }
        if row.is_some_and(|row| plain_defaults(machine, row)) {
            plain_slots.push(slot);
        } else {
            borrowed_slots.push(slot);
        }
    }
    let mut per_slot_origins: Vec<Vec<(semantic_vocabulary::OperationId, u32, u32)>> =
        (0..machine_count).map(|_| Vec::new()).collect();
    let mut first_error: Option<(usize, terminal_check_tables::Refusal)> = None;
    let record_error = |first_error: &mut Option<(usize, terminal_check_tables::Refusal)>,
                        slot: usize,
                        error: terminal_check_tables::Refusal| {
        let keep = first_error
            .as_ref()
            .is_some_and(|(existing_slot, _)| slot >= *existing_slot);
        if !keep {
            *first_error = Some((slot, error));
        }
    };
    let run_wave =
        |analyses: &ModuleAnalyses<'_>,
         wave_slots: &mut [usize],
         graph: &terminal_semantics::DescriptorRows<'_>,
         tables: &mut CheckTables,
         sources: &mut terminal_check_tables::CheckingRows<MachineId, MachineSources>,
         per_slot_origins: &mut [Vec<(semantic_vocabulary::OperationId, u32, u32)>],
         first_error: &mut Option<(usize, terminal_check_tables::Refusal)>|
         -> Checked<()> {
            if wave_slots.is_empty() {
                return Ok(());
            }
            let tables_ref = &tables.machines;
            let sources_ref = &*sources;
            let solve_slot =
                |references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<
                    '_,
                >,
                 slot: usize|
                 -> (usize, Checked<PendingMachineDefaults<'_>>) {
                    let machine = &module.machines[slot];
                    let result = (|| {
                        let machine_tables = tables_ref.get(machine.id).ok_or_else(|| {
                            identity(machine.id, "default restoration lost its check tables")
                        })?;
                        let source = sources_ref.get(machine.id).ok_or_else(|| {
                            identity(machine.id, "default restoration lost its source owner")
                        })?;
                        let required = build_defaults(module, machine, analyses.type_index())?;
                        let has_borrowed_read = required.has_borrowed_read_source();
                        compute_machine(
                            module,
                            data_type_requires_origins,
                            machine,
                            required,
                            has_borrowed_read,
                            machine_tables,
                            source,
                            references,
                        )
                    })();
                    references.release_storage_snapshots();
                    (slot, result)
                };
            let computed: Vec<(usize, Checked<PendingMachineDefaults<'_>>)> = if parallel
                && wave_slots.len() > 1
            {
                use worker_budget::prelude::*;
                wave_slots.sort_by_cached_key(|&slot| {
                    let machine = &module.machines[slot];
                    std::cmp::Reverse(
                        machine.blocks.len()
                            + machine
                                .blocks
                                .iter()
                                .map(|block| block.operations.len())
                                .sum::<usize>(),
                    )
                });
                wave_slots
                    .par_iter()
                    .copied()
                    .map_init(
                        || analyses.analysis(DescriptorSlotKind::BorrowedStorage, graph),
                        solve_slot,
                    )
                    .collect()
            } else {
                let mut references = analyses.analysis(DescriptorSlotKind::BorrowedStorage, graph);
                wave_slots
                    .iter()
                    .copied()
                    .map(|slot| solve_slot(&mut references, slot))
                    .collect()
            };
            for (slot, outcome) in computed {
                match outcome {
                    Ok(pending) => {
                        let machine = &module.machines[slot];
                        let machine_tables =
                            tables.machines.get_mut(machine.id).ok_or_else(|| {
                                identity(machine.id, "default restoration lost its check tables")
                            })?;
                        let source = sources.get_mut(machine.id).ok_or_else(|| {
                            identity(machine.id, "default restoration lost its source owner")
                        })?;
                        match apply_pending(machine, pending, machine_tables, source) {
                            Ok(origins) => per_slot_origins[slot] = origins,
                            Err(error) => record_error(first_error, slot, error),
                        }
                    }
                    Err(error) => record_error(first_error, slot, error),
                }
            }
            Ok(())
        };
    run_wave(
        &analyses,
        &mut plain_slots,
        &terminal_semantics::DescriptorRows::from(Vec::new()),
        tables,
        sources,
        &mut per_slot_origins,
        &mut first_error,
    )?;
    let evict_between_waves = module.machines.len() > crate::KEEP_WARM_STORAGE_MACHINES;
    let mut borrowed_waves = analysis_waves(module, &analyses, borrowed_slots, parallel);
    for batch in super::results::analysis_batches(&analyses, &mut borrowed_waves, true) {
        let graph = analyses
            .descriptor_closure(
                DescriptorSlotKind::BorrowedStorage,
                batch.iter().flatten().map(|&slot| module.machines[slot].id),
            )
            .map_err(no_graph)?;
        for wave_slots in batch {
            run_wave(
                &analyses,
                wave_slots,
                &graph,
                tables,
                sources,
                &mut per_slot_origins,
                &mut first_error,
            )?;
        }
        drop(graph);
        if evict_between_waves {
            analyses.evict_storage_wave();
        }
    }
    if let Some((_, error)) = first_error {
        return Err(error);
    }
    let mut data_requires_origins = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if finished_slots.get(slot).copied().unwrap_or(false) {
            for &(owner, operation_id, clause, authored) in spliced_origins {
                if owner == machine.id {
                    data_requires_origins.push((owner, operation_id, clause, authored));
                }
            }
        } else {
            for (operation_id, clause, authored) in std::mem::take(&mut per_slot_origins[slot]) {
                data_requires_origins.push((machine.id, operation_id, clause, authored));
            }
        }
    }
    Ok((Some(analyses.into_reusable()), data_requires_origins))
}

fn referent_read_path(
    machine: &terminal_psi::TerminalMachine,
    types: &[terminal_psi::StructuralTypeDeclaration],
    kind: &terminal_psi::OperationKind,
) -> Option<(
    semantic_vocabulary::PlaceId,
    Vec<terminal_psi::StructuralPathSegment>,
)> {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Canonical;
    use terminal_check_tables::bindings::Segment;
    use terminal_psi::{OperationKind, StructuralPathSegment};

    let canonical_to_segment = |step: Canonical| match step {
        Canonical::Field(field) => Segment::Field(field),
        Canonical::Case(case) => Segment::Case(case),
        Canonical::FixedIndex(index) => Segment::FixedIndex(index),
        Canonical::Referent => Segment::Referent,
    };

    match kind {
        OperationKind::PrimitiveScalarRead { source, path }
        | OperationKind::StructuralLeafCopy { source, path }
            if path.contains(&StructuralPathSegment::Referent) =>
        {
            Some((*source, path.clone()))
        }
        OperationKind::ScalarStructuralField {
            source,
            path,
            field,
        }
        | OperationKind::BooleanStructuralField {
            source,
            path,
            field,
        } if path.contains(&Canonical::Referent) => {
            let root_type = machine.structural_place_type(*source)?;
            let mut segments = Vec::with_capacity(path.len() + 1);
            segments.extend(path.iter().copied().map(canonical_to_segment));
            segments.push(Segment::Field(*field));
            let resolved = terminal_semantics::descriptor_lifetimes::descriptor_path(
                types, root_type, &segments,
            )?;
            Some((*source, resolved))
        }
        OperationKind::StructuralCaseLeafCopy { source, path }
            if path.contains(&Canonical::Referent) =>
        {
            let root_type = machine.structural_place_type(*source)?;
            let segments: Vec<Segment> = path.iter().copied().map(canonical_to_segment).collect();
            let resolved = terminal_semantics::descriptor_lifetimes::descriptor_path(
                types, root_type, &segments,
            )?;
            Some((*source, resolved))
        }
        _ => None,
    }
}

/// Packed bitset over place indices with zero heap allocation for up to 64 places.
struct ContentIndexBitset {
    len: usize,         // Upper bound (exclusive) on valid 0-based place indices.
    inline: u64,        // Bits for indices `0..64`; avoids a heap allocation on small machines.
    overflow: Vec<u64>, // 64-bit words for indices `64..len`, empty when `len <= 64`.
}

impl ContentIndexBitset {
    fn with_len(len: usize) -> Self {
        let overflow_words = len.saturating_sub(64).div_ceil(64);
        Self {
            len,
            inline: 0,
            overflow: vec![0; overflow_words],
        }
    }

    fn insert(&mut self, index: usize) {
        if index >= self.len {
            return;
        }
        if index < 64 {
            self.inline |= 1u64 << index;
        } else {
            let word = (index - 64) / 64;
            let bit = (index - 64) % 64;
            self.overflow[word] |= 1u64 << bit;
        }
    }

    fn contains(&self, index: usize) -> bool {
        if index >= self.len {
            return false;
        }
        if index < 64 {
            (self.inline & (1u64 << index)) != 0
        } else {
            let word = (index - 64) / 64;
            let bit = (index - 64) % 64;
            (self.overflow[word] & (1u64 << bit)) != 0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_check_tables::RefusalReason;

    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralAccess, StructuralMultiplicity,
        StructuralTypeShape,
    };
    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    fn layered_program(access: StructuralAccess) -> crate::Elaboration {
        layered_program_with_count(access, 5)
    }

    fn layered_program_with_count(access: StructuralAccess, count: u64) -> crate::Elaboration {
        let mut program = crate::elaboration::lower_side_table_program(
            &mut Default::default(),
            &mut Default::default(),
            Default::default(),
        )
        .unwrap();
        let module = &mut program.module;
        let multiplicity = StructuralMultiplicity::Unrestricted;
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: id(1),
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        for owner in 1..=count {
            let mut machine = super::super::empty_machine(id(owner));
            let mut block = terminal_psi::Block::plain(
                id(1),
                Vec::new(),
                terminal_psi::Terminator::ReturnUnit {
                    edge: id(1),
                    cleanup_actions: Default::default(),
                },
            );
            block.structural_parameters = vec![terminal_psi::StructuralParameterDeclaration {
                place: id(1),
                position: 0,
                structural_type: id(1),
                access,
                multiplicity,
                qualifications: Default::default(),
                projected_qualifications: Default::default(),
                additional_input_qualifications: Default::default(),
            }]
            .into();
            machine
                .structural_places
                .push(terminal_psi::StructuralPlaceDeclaration {
                    id: id(1),
                    kind: semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                        block: id(1),
                        position: 0,
                    },
                });
            machine
                .structural_places
                .push(terminal_psi::StructuralPlaceDeclaration {
                    id: id(2),
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: id(1),
                        structural_type: id(1),
                    },
                });
            let mut operations = vec![Operation::unsuspended(
                id(1),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    terminal_psi::StructuralOperationResult {
                        place: id(2),
                        structural_type: id(1),
                        multiplicity,
                        qualifications: Default::default(),
                        projected_qualifications: Default::default(),
                        additional_input_qualifications: Default::default(),
                        claims: Default::default(),
                        qualification_establishments: Default::default(),
                    },
                )),
                OperationKind::EstablishZeroedStructural {},
            )];
            if owner < count {
                operations.push(Operation::unsuspended(
                    id(2),
                    OperationResult::Unit,
                    OperationKind::CallUnit {
                        callee: id(if owner < count - 1 { count - 1 } else { count }),
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        claim_transfers: Default::default(),
                        requirement_obligations: Default::default(),
                        crash_continuations: Default::default(),
                    },
                ));
            }
            let mut source = MachineSources::default();
            for operation in &operations {
                assert_eq!(
                    source.operations.push(
                        crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent).into()
                    ),
                    operation.id
                );
            }
            block.operations = operations.into();
            machine.blocks = vec![block].into();
            module.machines.push(machine);
            program.tables.machines.push(Default::default());
            program.sources.push(source);
        }
        program
    }

    fn check_defaults(
        mut program: crate::Elaboration,
        workers: usize,
        full: bool,
    ) -> Checked<String> {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let parallel = workers > 1;
                // An untiled bundle forces every machine through the full graph.
                let carried = if full {
                    Some(
                        ModuleAnalyses::new(&program.module)
                            .unwrap()
                            .into_reusable(),
                    )
                } else {
                    super::super::results::publish(&mut program, &[], &[], None, &[], parallel)?
                };
                let (_, origins) = install(
                    &program.module,
                    &[],
                    &[],
                    &mut program.tables,
                    &mut program.sources,
                    carried,
                    DefaultObligationReuse {
                        dirty: &[],
                        finished_slots: &[],
                        spliced_origins: &[],
                        parallel,
                    },
                )?;
                Ok(format!(
                    "{:?}{:?}{:?}{origins:?}",
                    program.module, program.tables, program.sources
                ))
            })
    }

    #[test]
    fn layered_defaults_and_loans_match_full_graph_and_worker_counts() {
        for access in [
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow,
            StructuralAccess::WriteOnlyBorrow,
        ] {
            let program = layered_program(access);
            let analyses = ModuleAnalyses::new_for_storage(&program.module, false).unwrap();
            let row = analyses.tiles().get(0).unwrap();
            assert!(row.default_work() && row.has_reference_parameters);
            assert_eq!(
                plain_defaults(&program.module.machines[0], row),
                access == StructuralAccess::SharedBorrow
            );
            assert_eq!(
                analysis_waves(&program.module, &analyses, (0..5).collect(), true),
                [vec![4], vec![3], vec![0, 1, 2]]
            );
            let serial = check_defaults(program.clone(), 1, false).unwrap();
            assert_eq!(serial, check_defaults(program.clone(), 4, false).unwrap());
            assert_eq!(serial, check_defaults(program.clone(), 16, false).unwrap());
            assert_eq!(serial, check_defaults(program.clone(), 1, true).unwrap());
        }
    }

    #[test]
    fn large_layered_defaults_match_across_workers() {
        let program = layered_program_with_count(StructuralAccess::MutableBorrow, 330);
        let serial = check_defaults(program.clone(), 1, false).unwrap();
        for workers in [4, 16] {
            assert_eq!(
                serial,
                check_defaults(program.clone(), workers, false).unwrap()
            );
        }
    }

    #[test]
    fn shared_parameters_preserve_failed_defaults() {
        let mut program = layered_program(StructuralAccess::SharedBorrow);
        // Opaque storage cannot be zero-initialized. Make the first machine
        // lighter so weighted dispatch visits later failures first.
        program.module.types.structural_types[0].shape = StructuralTypeShape::Opaque;
        program.module.machines[0].blocks[0].operations.truncate(1);
        let refusal = check_defaults(program.clone(), 1, true).unwrap_err();
        assert_eq!(
            refusal.site,
            terminal_check_tables::RefusalSite::Machine(id(1), Construct::Operation(id(1))),
            "{refusal:?}"
        );
        assert!(refusal.detail.contains("zero storage"), "{refusal:?}");
        assert_eq!(refusal, check_defaults(program, 16, false).unwrap_err());
    }

    #[test]
    fn returned_references_keep_borrowed_reads_and_publish_identical_sources() {
        let mut program = layered_program(StructuralAccess::SharedBorrow);
        let module = &mut program.module;
        let mut descriptor = module.types.structural_types[0].clone();
        descriptor.id = id(2);
        descriptor.shape = StructuralTypeShape::Reference {
            referent: id(1),
            access: StructuralAccess::SharedBorrow,
        };
        module.types.structural_types.push(descriptor);
        for machine in &mut module.machines {
            let block = &mut machine.blocks[0];
            let mut parameter = block.structural_parameters[0].clone();
            block.structural_parameters = Default::default();
            parameter.structural_type = id(2);
            parameter.access = StructuralAccess::Owned;
            machine.contract.structural_parameters.push(parameter);
            machine
                .contract
                .parameter_order
                .push(terminal_psi::BoundaryParameterKind::Structural);
            machine.structural_places[0].kind =
                semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 };
            machine.structural_places[1].kind = semantic_vocabulary::StructuralPlaceKind::Result;
            machine.contract.result = terminal_psi::TerminalMachineResult::Structural(
                terminal_psi::StructuralResultDeclaration {
                    place: id(2),
                    structural_type: id(2),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Default::default(),
                    projected_qualifications: Default::default(),
                    reference_sources: Default::default(),
                },
            );
            let source = if let Some(call) = block.operations.get(1) {
                let callee = call.kind.direct_callee().unwrap();
                let mut operation = block.operations[0].clone();
                let OperationResult::Structural(result) = &mut operation.result else {
                    unreachable!()
                };
                result.structural_type = id(2);
                result.place = id(3);
                operation.kind = OperationKind::CallStructural {
                    callee,
                    structural_arguments: vec![terminal_psi::StructuralArgument {
                        place: id(1),
                        path: Default::default(),
                        access: StructuralAccess::Owned,
                    }]
                    .into(),
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                    selected_evidence: Default::default(),
                };
                machine
                    .structural_places
                    .push(terminal_psi::StructuralPlaceDeclaration {
                        id: id(3),
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: id(1),
                            structural_type: id(2),
                        },
                    });
                block.operations = vec![operation].into();
                id(3)
            } else {
                block.operations = Default::default();
                id(1)
            };
            block.terminator = terminal_psi::Terminator::ReturnStructural {
                edge: id(1),
                source,
                returned_claims: Vec::new(),
                cleanup_actions: Default::default(),
            };
        }
        let analyses = ModuleAnalyses::new_for_storage(module, false).unwrap();
        let machine = &module.machines[0];
        assert!(
            build_defaults(module, machine, analyses.type_index())
                .unwrap()
                .has_borrowed_read_source()
        );
        assert!(!plain_defaults(machine, analyses.tiles().get(0).unwrap()));
        for wave in analysis_waves(module, &analyses, (0..5).collect(), true) {
            let graph = analyses
                .descriptor_closure(
                    DescriptorSlotKind::BorrowedStorage,
                    wave.iter().map(|&slot| module.machines[slot].id),
                )
                .unwrap();
            let mut analysis = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
            for slot in wave {
                let machine = &module.machines[slot];
                for callee in machine
                    .operations()
                    .filter_map(|operation| operation.kind.direct_callee())
                {
                    assert!(analyses.holds_summary(callee));
                }
                assert!(analysis.result_contents(module, machine.id).is_some());
            }
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut published = program.clone();
                    super::super::results::publish(
                        &mut published,
                        &[],
                        &[],
                        None,
                        &[],
                        workers > 1,
                    )
                    .unwrap();
                    for machine in &published.module.machines {
                        assert_eq!(
                            machine
                                .contract
                                .result
                                .structural()
                                .unwrap()
                                .reference_sources
                                .len(),
                            1
                        );
                    }
                    published
                })
        };
        let serial = run(1);
        let parallel = run(16);
        assert_eq!(serial.module, parallel.module);
        assert_eq!(
            check_defaults(serial, 1, true).unwrap(),
            check_defaults(parallel, 16, false).unwrap()
        );
    }

    #[test]
    fn install_rejects_missing_machine_tables_as_foreign_identity() {
        let machine_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(machine_id);
        module
            .machines
            .push(super::super::empty_machine(machine_id));
        let mut tables = CheckTables::default();
        let mut sources = terminal_check_tables::CheckingRows::default();
        let error = match install(
            &module,
            &[],
            &[],
            &mut tables,
            &mut sources,
            None,
            DefaultObligationReuse {
                dirty: &[],
                finished_slots: &[],
                spliced_origins: &[],
                parallel: false,
            },
        ) {
            Ok(_) => panic!("missing machine tables must be refused"),
            Err(error) => error,
        };
        assert_eq!(error.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            error.detail.as_ref(),
            "default restoration lost its check tables"
        );
    }

    #[test]
    fn content_index_bitset_handles_inline_overflow_and_out_of_bounds_indices() {
        let mut small = ContentIndexBitset::with_len(32);
        assert!(small.overflow.is_empty());
        small.insert(0);
        small.insert(31);
        small.insert(32);
        assert!(small.contains(0));
        assert!(small.contains(31));
        assert!(!small.contains(1));
        assert!(!small.contains(32));

        let mut large = ContentIndexBitset::with_len(130);
        large.insert(63);
        large.insert(64);
        large.insert(129);
        large.insert(130);
        assert!(large.contains(63));
        assert!(large.contains(64));
        assert!(large.contains(129));
        assert!(!large.contains(65));
        assert!(!large.contains(130));
    }
}
