// Support for `references`: installs `DataDomain` obligations and resolved
// backing storage contents so writes through borrowed descriptors preserve the
// lent storage's default domains.

use super::identity;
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
        None => ModuleAnalyses::new(module),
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
    let flags: Vec<Option<(bool, bool)>> =
        crate::lower::machine_order::map_ordered(parallel, 0..machine_count, |slot| {
            if finished_slots.get(slot).copied().unwrap_or(false) {
                return Ok(None);
            }
            let machine = &module.machines[slot];
            let required = build_defaults(module, machine, analyses.type_index())?;
            let has_borrowed_read = required.has_borrowed_read_source();
            let needs_graph = has_borrowed_read || required.needs_borrowed_storage();
            Ok(Some((has_borrowed_read, needs_graph)))
        })
        .into_iter()
        .collect::<Checked<Vec<_>>>()?;
    let mut plain_slots = Vec::new();
    let mut borrowed_slots = Vec::new();
    for (slot, flag) in flags.iter().enumerate() {
        if let Some(&(_, needs_graph)) = flag.as_ref() {
            if needs_graph {
                borrowed_slots.push(slot);
            } else {
                plain_slots.push(slot);
            }
        }
    }
    let mut per_slot_origins: Vec<Vec<(semantic_vocabulary::OperationId, u32, u32)>> =
        (0..machine_count).map(|_| Vec::new()).collect();
    let mut first_error: Option<(usize, terminal_check_tables::Refusal)> = None;
    let record_error = |first_error: &mut Option<(usize, terminal_check_tables::Refusal)>,
                        slot: usize,
                        error: terminal_check_tables::Refusal| {
        let replace = first_error
            .as_ref()
            .is_none_or(|(existing_slot, _)| slot < *existing_slot);
        if replace {
            *first_error = Some((slot, error));
        }
    };
    let run_wave =
        |analyses: &ModuleAnalyses<'_>,
         wave_slots: &[usize],
         with_graph: bool,
         tables: &mut CheckTables,
         sources: &mut terminal_check_tables::CheckingRows<MachineId, MachineSources>,
         per_slot_origins: &mut [Vec<(semantic_vocabulary::OperationId, u32, u32)>],
         first_error: &mut Option<(usize, terminal_check_tables::Refusal)>|
         -> Checked<()> {
            if wave_slots.is_empty() {
                return Ok(());
            }
            let graph = if with_graph {
                analyses
                    .descriptor_closure(
                        DescriptorSlotKind::BorrowedStorage,
                        wave_slots.iter().map(|&slot| module.machines[slot].id),
                    )
                    .map_err(no_graph)?
            } else {
                analyses
                    .descriptor_closure(DescriptorSlotKind::BorrowedStorage, std::iter::empty())
                    .map_err(no_graph)?
            };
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
                        let has_borrowed_read = flags[slot].is_some_and(|(has_read, _)| has_read);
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
                wave_slots
                    .par_iter()
                    .copied()
                    .map_init(
                        || analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph),
                        solve_slot,
                    )
                    .collect()
            } else {
                let mut references = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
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
            drop(graph);
            Ok(())
        };
    run_wave(
        &analyses,
        &plain_slots,
        false,
        tables,
        sources,
        &mut per_slot_origins,
        &mut first_error,
    )?;
    let evict_between_waves = module.machines.len() > crate::KEEP_WARM_STORAGE_MACHINES;
    let borrowed_waves = if !evict_between_waves {
        if borrowed_slots.is_empty() {
            Vec::new()
        } else {
            vec![borrowed_slots.clone()]
        }
    } else {
        terminal_semantics::borrowed_storage::bottom_up_slot_waves(
            module,
            &borrowed_slots,
            crate::ANALYSIS_WAVE,
        )
    };
    for wave_slots in borrowed_waves {
        run_wave(
            &analyses,
            &wave_slots,
            true,
            tables,
            sources,
            &mut per_slot_origins,
            &mut first_error,
        )?;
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
