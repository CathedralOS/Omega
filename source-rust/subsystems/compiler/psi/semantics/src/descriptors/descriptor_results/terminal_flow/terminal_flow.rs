//! Adapt one [`TerminalMachine`] into a [`DescriptorMachine`] storage-flow graph.
//!
//! - [`storage_and_writes`]: scalar observations, storage uses, payload invalidations and owned consumption.
//! - [`operations`]: per-operation descriptor derivations, views, copies, stores and constructors.
//! - [`calls`]: machine, dynamic, direct and boundary call adaptation and dynamic effects selection.
//! - [`terminators`]: block terminator arrivals, returns, terminal invocations and cleanup rosters.
//! - [`native_borrows`]: residence rules, captured storage sources, native borrows and mutability upgrades.

mod calls;
mod native_borrows;
mod operations;
mod storage_and_writes;
mod terminators;

use super::*;
use semantic_vocabulary::{ScalarTerm, StructuralFieldId};

pub(crate) use native_borrows::{
    CapturedBacking, captured_storage_source_indexed, residence_rules,
};

#[derive(Clone, Copy)]
pub(crate) enum RowPurpose {
    Analysis(DescriptorSlotKind),
    WriteFrame,
}

impl From<DescriptorSlotKind> for RowPurpose {
    fn from(kind: DescriptorSlotKind) -> Self {
        Self::Analysis(kind)
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn adapt(
    tracks_native_addresses: bool,
    module: &TerminalModule,
    machines: &[&TerminalMachine],
    machine: &TerminalMachine,
    purpose: impl Into<RowPurpose>,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    _selector_graph: Option<&[DescriptorMachine]>,
    generic_calls: super::GenericCallInputs<'_>,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    machine_slots: Option<&crate::module_analyses::MachineSlots>,
) -> Result<DescriptorMachine, super::DescriptorGraphError> {
    // Setup failures have no operation. Reuse the same typed error
    // as the reader advances, so a later failure keeps its real site.
    let mut failure = super::DescriptorGraphError::IncompleteMachine {
        machine: machine.id,
        position: None,
        successor: None,
        detail: None,
    };
    adapt_flow(
        tracks_native_addresses,
        module,
        machines,
        machine,
        purpose.into(),
        selected_calls,
        generic_calls,
        zeroed_cases,
        machine_slots,
        &mut failure,
    )
    .ok_or(failure)
}

enum BlockLookup {
    /// Small machines (<= 8 blocks): linear scan preserves duplicate detection with zero allocation.
    Linear,
    /// Contiguous `base..base+N` block IDs in slot order: O(1) direct index with zero heap allocation.
    Dense(u64),
    /// Sparse or reordered block IDs: sorted flat pairs; duplicates are detected via neighbors.
    Sorted(Vec<(semantic_vocabulary::BlockId, usize)>),
}

impl BlockLookup {
    fn new(blocks: &[terminal_psi::Block]) -> Self {
        if blocks.len() <= 8 {
            return Self::Linear;
        }
        let base = blocks[0].id.get();
        if base.checked_add((blocks.len() - 1) as u64).is_some()
            && blocks
                .iter()
                .enumerate()
                .all(|(index, block)| block.id.get() == base + index as u64)
        {
            return Self::Dense(base);
        }
        let mut entries: Vec<(semantic_vocabulary::BlockId, usize)> = blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.id, index))
            .collect();
        if !entries.is_sorted_by_key(|&(id, _)| id) {
            entries.sort_unstable_by_key(|&(id, _)| id);
        }
        Self::Sorted(entries)
    }

    fn unique<'a>(
        &self,
        blocks: &'a [terminal_psi::Block],
        target: semantic_vocabulary::BlockId,
    ) -> Option<&'a terminal_psi::Block> {
        match self {
            Self::Linear => exactly_one(blocks.iter(), |block| block.id == target),
            Self::Dense(base) => {
                let offset = target.get().checked_sub(*base)?;
                let index = usize::try_from(offset).ok()?;
                blocks.get(index)
            }
            Self::Sorted(entries) => {
                let first = entries.first()?.0;
                let last = entries.last()?.0;
                if target < first || target > last {
                    return None;
                }
                let pos = entries.binary_search_by_key(&target, |&(id, _)| id).ok()?;
                if (pos > 0 && entries[pos - 1].0 == target)
                    || (pos + 1 < entries.len() && entries[pos + 1].0 == target)
                {
                    return None;
                }
                blocks.get(entries[pos].1)
            }
        }
    }
}

struct FlowAdapter<'a> {
    tracks_native_addresses: bool,
    module: &'a TerminalModule,
    machines: &'a [&'a TerminalMachine],
    machine: &'a TerminalMachine,
    slot_kind: DescriptorSlotKind,
    scalar_premises: bool,
    selected_calls: &'a [(semantic_vocabulary::BoundaryMachineId, MachineId)],
    generic_calls: super::GenericCallInputs<'a>,
    zeroed_cases: &'a crate::module_analyses::ZeroedCases<'a>,
    machine_slots: Option<&'a crate::module_analyses::MachineSlots>,
    blocks_by_id: BlockLookup,
    scalar_expressions:
        std::cell::OnceCell<super::payload_predicates::TerminalScalarExpressions<'a>>,
    scalar_value_types: std::cell::OnceCell<super::scalar_contracts::MachineScalarValueTypes>,
    scalar_formals: Vec<ValueId>,
    owned_place_retained: FlatIdMap<PlaceId, bool>,
    graph: DescriptorMachine,
    local_homes: super::private_parameters::PrivateLocations,
    private_tags: super::private_parameters::PrivateLocations,
    failure_position: &'a mut Option<DescriptorPosition>,
    failure_successor: &'a mut Option<(semantic_vocabulary::EdgeId, semantic_vocabulary::BlockId)>,
    failure_detail: &'a mut Option<&'static str>,
}

impl<'a> FlowAdapter<'a> {
    fn callee_machine(&self, callee: MachineId) -> Option<&'a TerminalMachine> {
        if let Some(slots) = self.machine_slots {
            return slots.slot(callee).map(|slot| &self.module.machines[slot]);
        }
        terminal_graph_machine(self.machines, callee)
    }

    fn unique_block(
        &self,
        target: semantic_vocabulary::BlockId,
    ) -> Option<&'a terminal_psi::Block> {
        self.blocks_by_id.unique(&self.machine.blocks, target)
    }

    fn scalar_expressions(&self) -> &super::payload_predicates::TerminalScalarExpressions<'a> {
        self.scalar_expressions
            .get_or_init(|| super::payload_predicates::TerminalScalarExpressions::new(self.machine))
    }

    fn scalar_value_types(&self) -> &super::scalar_contracts::MachineScalarValueTypes {
        self.scalar_value_types
            .get_or_init(|| super::scalar_contracts::MachineScalarValueTypes::new(self.machine))
    }

    fn scalar_expression(&self, value: ValueId) -> Option<ScalarTerm> {
        self.scalar_expressions().expression(value)
    }

    fn location(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorLocation> {
        self.zeroed_cases.types().descriptor_location(
            root,
            *self.graph.place_types.get(&root)?,
            path,
            field,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn adapt_flow(
    tracks_native_addresses: bool,
    module: &TerminalModule,
    machines: &[&TerminalMachine],
    machine: &TerminalMachine,
    purpose: RowPurpose,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    generic_calls: super::GenericCallInputs<'_>,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    machine_slots: Option<&crate::module_analyses::MachineSlots>,
    failure: &mut super::DescriptorGraphError,
) -> Option<DescriptorMachine> {
    let super::DescriptorGraphError::IncompleteMachine {
        position: failure_position,
        successor: failure_successor,
        detail: failure_detail,
        ..
    } = failure
    else {
        return None;
    };
    let slot_kind = match purpose {
        RowPurpose::Analysis(kind) => kind,
        RowPurpose::WriteFrame => DescriptorSlotKind::BorrowedStorage,
    };
    let scalar_premises = matches!(purpose, RowPurpose::Analysis(_));
    let mut scalar_formals = machine
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect::<Vec<_>>();
    if !scalar_formals.is_sorted() {
        scalar_formals.sort_unstable();
    }
    let mut graph = DescriptorMachine {
        id: machine.id,
        returns: machine
            .result
            .structural()
            .filter(|result| {
                slot_kind.tracks_returned_value_indexed(
                    zeroed_cases.types(),
                    result.place,
                    result.structural_type,
                )
            })
            .map(|_| Vec::new()),
        places: Vec::new(),
        place_types: FlatIdMap::new(),
        entry: (machine.entry, 0),
        flow: FlatIdMap::new(),
        case_constructors: FlatIdMap::new(),
        zeroed_case_roots: FlatIdMap::new(),
        case_successors: FlatIdMap::new(),
        originations: FlatIdMap::new(),
        projections: FlatIdMap::new(),
        contents_queries: FlatIdMap::new(),
        contents_transfers: FlatIdMap::new(),
        payload_invalidations: FlatIdMap::new(),
        payload_producers: FlatIdMap::new(),
        payload_entry_predicates: {
            let formals = machine
                .parameters
                .iter()
                .chain(&machine.contract.erased_scalar_formals);
            let types = formals.clone().map(|value| (value.id, value.scalar_type));
            if scalar_premises {
                Some((
                    semantic_vocabulary::PropositionContext::from_value_types_and_places(
                        types,
                        machine
                            .structural_places
                            .iter()
                            .map(|place| (place.id, place.kind)),
                    )
                    .ok()?,
                    machine.contract.requires.clone(),
                ))
            } else {
                // Conflicting declarations still make the body unreadable. Ordered,
                // distinct scalar IDs cannot conflict. adapt_places checks place IDs.
                if !formals.is_sorted_by(|a, b| a.id < b.id) {
                    semantic_vocabulary::PropositionContext::from_value_types(types).ok()?;
                }
                None
            }
        },
        scalar_payload_writes: FlatIdMap::new(),
        scalar_payload_reads: FlatIdMap::new(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: FlatIdMap::new(),
        payload_scalar_postconditions: FlatIdMap::new(),
        payload_scalar_parameters: FlatIdMap::new(),
        payload_edge_predicates: FlatIdMap::new(),
        payload_scalar_bindings: FlatIdMap::new(),
        private_storage: super::private_parameters::across_closed_observations(module, machine),
        unresolved_contents_writes: FlatIdSet::new(),
        indexed_call_storage: FlatIdMap::new(),
        storage_derivations: FlatIdSet::new(),
        calls: FlatIdMap::new(),
        normal_exits: Vec::new(),
    };
    graph.private_storage.typed_memory = machine.operations().all(|operation| {
        matches!(
            crate::storage::native_borrows::required_authority(module, operation),
            Ok(None)
        ) && !matches!(
            operation.kind,
            OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. }
        )
    });
    graph.private_storage.no_native_write_reach = {
        use semantic_vocabulary::dependency_reach::UnsafeAtom::{
            BorrowMutabilityUpgrade, RawMemoryWrite,
        };
        let reach = machine.contract.published_service_ceiling.as_slice();
        reach.is_empty()
            || ![BorrowMutabilityUpgrade, RawMemoryWrite]
                .iter()
                .any(|atom| {
                    module
                        .core_unsafe_service(*atom)
                        .ok()
                        .is_some_and(|row| reach.binary_search(&row.id).is_ok())
                })
    };
    let (declarations, owned_place_retained) = definitions::adapt_places(machine, &mut graph)?;
    let local_homes = super::private_parameters::PrivateLocations::new(
        machine
            .operations()
            .filter_map(|operation| {
                let result = operation.result.structural()?;
                matches!(operation.kind, OperationKind::EstablishStructuralLocal {})
                    .then(|| DescriptorLocation::whole(result.place))
            })
            // Owned parameters and block arrivals also have independent
            // inline storage. A borrowed parameter still names its lender.
            .chain(
                machine
                    .structural_parameters
                    .iter()
                    .chain(
                        machine
                            .blocks
                            .iter()
                            .flat_map(|block| &block.structural_parameters),
                    )
                    .filter(|parameter| parameter.access == StructuralAccess::Owned)
                    .map(|parameter| DescriptorLocation::whole(parameter.place)),
            )
            .collect(),
    );
    let private_tags = super::private_parameters::PrivateLocations::new(
        machine
            .blocks
            .iter()
            .filter_map(|block| {
                let Terminator::StructuralCase { source, path, .. } = &block.terminator else {
                    return None;
                };
                if !matches!(
                    machine.structural_place(*source)?.kind,
                    StructuralPlaceKind::OperationResult { .. }
                ) {
                    return None;
                }
                zeroed_cases.types().descriptor_location(
                    *source,
                    *graph.place_types.get(source)?,
                    path,
                    None,
                )
            })
            .collect(),
    );
    let blocks_by_id = BlockLookup::new(&machine.blocks);
    let mut adapter = FlowAdapter {
        tracks_native_addresses,
        module,
        machines,
        machine,
        slot_kind,
        scalar_premises,
        selected_calls,
        generic_calls,
        zeroed_cases,
        machine_slots,
        blocks_by_id,
        scalar_expressions: std::cell::OnceCell::new(),
        scalar_value_types: std::cell::OnceCell::new(),
        scalar_formals,
        owned_place_retained,
        graph,
        local_homes,
        private_tags,
        failure_position,
        failure_successor,
        failure_detail,
    };
    for block in &machine.blocks {
        adapter.graph.payload_scalar_parameters.insert(
            block.id,
            block.parameters.iter().map(|value| value.id).collect(),
        );
        for (index, operation) in block.operations.iter().enumerate() {
            adapter.adapt_operation(block, index, operation, &declarations)?;
        }
        adapter.adapt_terminator(block)?;
    }
    adapter.graph.private_storage.case_tags = adapter.private_tags.finish();
    adapter.graph.private_storage.unexposed_locals = adapter
        .local_homes
        .finish()
        .into_iter()
        .map(|location| location.root)
        .collect();
    adapter.graph.finish_index_literals()
}
