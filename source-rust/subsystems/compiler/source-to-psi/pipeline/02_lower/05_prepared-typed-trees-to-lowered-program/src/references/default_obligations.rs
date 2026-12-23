// Support for `references`: installs `DataDomain` obligations and resolved
// backing storage contents so writes through borrowed descriptors preserve the
// lent storage's default domains.

use super::identity;
use crate::{Unserved, refuse};
use arena::{IdTable, NumericId};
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

#[allow(clippy::too_many_arguments)]
pub(crate) fn install(
    module: &TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    data_type_requires_origins: &[(semantic_vocabulary::StructuralTypeId, Vec<Option<usize>>)],
    tables: &mut CheckTables,
    sources: &mut IdTable<MachineId, MachineSources>,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    dirty: &[usize],
    finished_slots: &[bool],
    spliced_origins: &[(MachineId, semantic_vocabulary::OperationId, u32, u32)],
    parallel: bool,
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    Vec<(MachineId, semantic_vocabulary::OperationId, u32, u32)>,
)> {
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
        refused.detail = format!("{}: {}", refused.detail, error.in_module(module));
        refused
    };
    // Rebind the warm `ModuleAnalyses` bundle first so `default_obligations`
    // reuses its pre-built `StructuralTypeIndex` and `type_defaults` instead
    // of rebuilding them on every pass. This pass edits no machine, so one
    // bundle serves every analysis.
    let analyses = match carried {
        Some(reusable) => ModuleAnalyses::from_reusable(module, reusable, dirty),
        None => ModuleAnalyses::new(module),
    }
    .map_err(no_graph)?
    .with_nominal_calls(nominal_calls);
    let type_index = analyses.types();
    let is_finished = |slot: usize| finished_slots.get(slot).copied().unwrap_or(false);
    let defaults = if parallel && module.machines.len() >= 2 {
        use worker_budget::prelude::*;
        module
            .machines
            .par_iter()
            .enumerate()
            .with_max_len(1)
            .map(|(slot, machine)| {
                if is_finished(slot) {
                    return Ok(None);
                }
                let required = build_defaults(module, machine, type_index)?;
                let needs_borrowed = required.needs_borrowed_storage();
                let has_borrowed_read = required.has_borrowed_read_source();
                Ok(Some((required, needs_borrowed, has_borrowed_read)))
            })
            .collect::<Checked<Vec<_>>>()?
    } else {
        module
            .machines
            .iter()
            .enumerate()
            .map(|(slot, machine)| {
                if is_finished(slot) {
                    return Ok(None);
                }
                let required = build_defaults(module, machine, type_index)?;
                let needs_borrowed = required.needs_borrowed_storage();
                let has_borrowed_read = required.has_borrowed_read_source();
                Ok(Some((required, needs_borrowed, has_borrowed_read)))
            })
            .collect::<Checked<Vec<_>>>()?
    };
    let roots: Vec<MachineId> = module
        .machines
        .iter()
        .zip(&defaults)
        .filter(|(_, entry)| {
            entry
                .as_ref()
                .is_some_and(|(_, needs_borrowed, has_borrowed_read)| {
                    *needs_borrowed || *has_borrowed_read
                })
        })
        .map(|(machine, _)| machine.id)
        .collect();
    let graph = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, roots.iter().copied())
        .map_err(no_graph)?;
    let install_machine =
        |machine: &terminal_psi::TerminalMachine,
         required: DefaultRequirements,
         resolve_reads: bool,
         machine_tables: &mut terminal_check_tables::MachineTables,
         source: &mut MachineSources,
         references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>|
         -> Checked<Vec<(semantic_vocabulary::OperationId, u32, u32)>> {
            use crate::lower::places::contents::{
                append_resolved_storage_contents, interned_place, structural_path_to_segments,
            };
            let types = &module.types.structural_types;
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
                    let origin = *source.operations.get(operation.id).ok_or_else(|| {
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
                                extra_clauses.push((item.root, segments, item.carrier, clause));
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
                            let Some(root_type) = machine.structural_place_type(backing_root)
                            else {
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
                                extra_demands.push((backing_root, segments, scalar.scalar_type));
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
                        let obligation = machine_tables.obligations.push(ObligationRow {
                            kind: ObligationKind::DataDomain {
                                operation: operation.id,
                                clause,
                            },
                            created_at: at,
                        });
                        if source.obligations.push(origin) != obligation {
                            return Err(identity(
                                machine.id,
                                "default restoration question/source identities differ",
                            ));
                        }
                    }
                    at = ProgramPoint::AfterOperation(operation.id);
                }
            }
            if !extra_demands.is_empty() || !extra_clauses.is_empty() {
                append_resolved_storage_contents(
                    module,
                    machine,
                    &required,
                    machine_tables,
                    &extra_demands,
                    &extra_clauses,
                )?;
            }
            Ok(remapped_origins)
        };
    let aligned = module.machines.len() == tables.machines.len()
        && module.machines.len() == sources.len()
        && module
            .machines
            .iter()
            .zip(tables.machines.keys().zip(sources.keys()))
            .all(|(machine, (table_id, source_id))| {
                machine.id == table_id && machine.id == source_id
            });
    let mut data_requires_origins = Vec::new();
    if parallel && aligned && module.machines.len() >= 2 {
        use worker_budget::prelude::*;
        let work: Vec<_> = module
            .machines
            .iter()
            .zip(defaults)
            .zip(
                tables
                    .machines
                    .iter_mut()
                    .map(|(_, tables)| tables)
                    .zip(sources.iter_mut().map(|(_, source)| source)),
            )
            .collect();
        let results: Vec<
            Checked<(
                MachineId,
                Option<Vec<(semantic_vocabulary::OperationId, u32, u32)>>,
            )>,
        > = work
            .into_par_iter()
            .with_max_len(1)
            .map_init(
                || analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph),
                |references, ((machine, entry), (machine_tables, source))| {
                    let Some((required, _, has_borrowed_read)) = entry else {
                        return Ok((machine.id, None));
                    };
                    install_machine(
                        machine,
                        required,
                        has_borrowed_read,
                        machine_tables,
                        source,
                        references,
                    )
                    .map(|origins| (machine.id, Some(origins)))
                },
            )
            .collect();
        for result in results {
            let (machine_id, origins) = result?;
            match origins {
                Some(origins) => {
                    for (operation_id, clause, authored) in origins {
                        data_requires_origins.push((machine_id, operation_id, clause, authored));
                    }
                }
                None => {
                    for &(owner, operation_id, clause, authored) in spliced_origins {
                        if owner == machine_id {
                            data_requires_origins.push((owner, operation_id, clause, authored));
                        }
                    }
                }
            }
        }
    } else {
        let mut references = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
        for (machine, entry) in module.machines.iter().zip(defaults) {
            let Some((required, _, has_borrowed_read)) = entry else {
                for &(owner, operation_id, clause, authored) in spliced_origins {
                    if owner == machine.id {
                        data_requires_origins.push((owner, operation_id, clause, authored));
                    }
                }
                continue;
            };
            let machine_tables = tables
                .machines
                .get_mut(machine.id)
                .ok_or_else(|| identity(machine.id, "default restoration lost its check tables"))?;
            let source = sources
                .get_mut(machine.id)
                .ok_or_else(|| identity(machine.id, "default restoration lost its source owner"))?;
            for (operation_id, clause, authored) in install_machine(
                machine,
                required,
                has_borrowed_read,
                machine_tables,
                source,
                &mut references,
            )? {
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
        let mut sources = IdTable::default();
        let err = match install(
            &module,
            &[],
            &[],
            &mut tables,
            &mut sources,
            None,
            &[],
            &[],
            &[],
            false,
        ) {
            Ok(_) => panic!("missing machine tables must be refused"),
            Err(err) => err,
        };
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);
        assert_eq!(err.detail, "default restoration lost its check tables");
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
