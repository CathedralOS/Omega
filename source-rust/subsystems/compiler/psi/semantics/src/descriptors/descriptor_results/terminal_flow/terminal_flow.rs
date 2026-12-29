// We lower one `TerminalMachine` into a `DescriptorMachine` storage-flow graph
// in a single pass over its blocks and operations. `adapt_flow` pre-sizes the
// flat `flow` table to `blocks.len() + sum(block.operations.len())`, seeds
// `private_storage` (typed-memory and native-write-reach flags, unexposed local
// homes, and private case-tag roots), and builds an adaptive `BlockLookup`
// (`Linear` / `Dense` / `Ordered` / `Sorted`) so successor resolution stays
// allocation-free for already-ordered blocks while still rejecting duplicate
// `BlockId`s. As we walk each operation (`operations.rs`, `storage_and_writes.rs`,
// `calls.rs`) and terminator (`terminators.rs`), we thread one mutable
// `DescriptorGraphError::IncompleteMachine` cursor so any `None` bailout
// preserves the exact failing position, successor edge, and detail message.
//
// This module stops at per-machine flow-graph construction: it records local
// definitions, derivations, originations, invocations, and payload invalidations,
// but does not run fixed-point descriptor dataflow, interprocedural summary
// resolution, or path-version checking (those belong to `descriptors::dataflow`
// and `descriptor_results::payload`).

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
use semantic_vocabulary::{BlockId, ScalarTerm, StructuralFieldId};
use terminal_psi::Block;

pub(crate) use native_borrows::{
    CapturedBacking, borrowed_source_projection, captured_storage_source_indexed, residence_rules,
};

#[derive(Clone, Copy)]
pub(crate) enum RowPurpose {
    Analysis(DescriptorSlotKind), // Full graph build including scalar premises and entry predicates.
    AnalysisNoScalarPremises(DescriptorSlotKind), // Full structural/provider graph without scalar premises.
    WriteFrame, // Borrowed-storage graph only; skips scalar premises while still checking formal ID collisions.
}

impl From<DescriptorSlotKind> for RowPurpose {
    fn from(kind: DescriptorSlotKind) -> Self {
        Self::Analysis(kind)
    }
}

pub(crate) fn adapt(
    tracks_native_addresses: bool,
    module: &TerminalModule,
    machines: &[&TerminalMachine],
    machine: &TerminalMachine,
    purpose: impl Into<RowPurpose>,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    summary: Option<&crate::module_analyses::MachineSummary>,
    generic_calls: super::GenericCallInputs<'_>,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    machine_slots: Option<&crate::module_analyses::MachineSlots>,
    unsafe_write_services: Option<[Option<semantic_vocabulary::ServiceId>; 2]>,
    boundary_providers: Option<&crate::module_analyses::BoundaryProviderIndex>,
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
        summary,
        selected_calls,
        generic_calls,
        zeroed_cases,
        machine_slots,
        unsafe_write_services,
        boundary_providers,
        &mut failure,
    )
    .ok_or(failure)
}

/// Descriptor flow and callback write refinement must agree on the
/// unique block at a program position. Only unordered rows need an index.
pub(crate) enum BlockLookup<'machine> {
    Linear(&'machine [Block]), // <= 8 blocks: linear scan with duplicate detection.
    Dense(&'machine [Block]),  // Strictly contiguous `BlockId`s: O(1) offset index.
    Ordered(&'machine [Block]), // Strictly increasing sparse `BlockId`s: binary search.
    Sorted(std::sync::Arc<[&'machine Block]>), // Unordered input: sorted index that checks adjacent entries for duplicates.
}

impl<'machine> BlockLookup<'machine> {
    pub(crate) fn new(blocks: &'machine [Block]) -> Self {
        if blocks.len() <= 8 {
            return Self::Linear(blocks);
        }
        let mut dense = true;
        for pair in blocks.windows(2) {
            if pair[0].id >= pair[1].id {
                let mut sorted: Vec<_> = blocks.iter().collect();
                sorted.sort_unstable_by_key(|block| block.id);
                return Self::Sorted(std::sync::Arc::from(sorted));
            }
            dense &= pair[1].id.get() - pair[0].id.get() == 1;
        }
        if dense {
            Self::Dense(blocks)
        } else {
            Self::Ordered(blocks)
        }
    }

    pub(crate) fn unique(&self, target: BlockId) -> Option<&'machine Block> {
        match self {
            Self::Linear(blocks) => exactly_one(blocks.iter(), |block| block.id == target),
            Self::Dense(blocks) => {
                let offset = target.get().checked_sub(blocks.first()?.id.get())?;
                blocks.get(usize::try_from(offset).ok()?)
            }
            Self::Ordered(blocks) => {
                let position = blocks
                    .binary_search_by_key(&target, |block| block.id)
                    .ok()?;
                Some(&blocks[position])
            }
            Self::Sorted(blocks) => {
                let position = blocks.partition_point(|block| block.id < target);
                let block = *blocks.get(position)?;
                (block.id == target
                    && !blocks
                        .get(position + 1)
                        .is_some_and(|next| next.id == target))
                .then_some(block)
            }
        }
    }
}

#[test]
fn block_lookup_borrows_ordered_rows_and_refuses_ambiguous_blocks() {
    use semantic_vocabulary::EdgeId;
    use terminal_psi::Terminator;

    let identity = |number| BlockId::new(number).unwrap();
    let mut blocks = std::array::from_fn::<_, 9, _>(|position| {
        Block::plain(
            identity(20 + position as u64),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        )
    });
    let dense = BlockLookup::new(&blocks);
    assert!(matches!(dense, BlockLookup::Dense(_)));
    assert!(std::ptr::eq(
        dense.unique(identity(28)).unwrap(),
        &blocks[8]
    ));
    assert!(dense.unique(identity(19)).is_none());
    blocks[8].id = identity(u64::MAX);
    let ordered = BlockLookup::new(&blocks);
    assert!(matches!(ordered, BlockLookup::Ordered(_)));
    assert!(std::ptr::eq(
        ordered.unique(identity(u64::MAX)).unwrap(),
        &blocks[8]
    ));
    assert!(ordered.unique(identity(28)).is_none());
    blocks.swap(0, 8);
    blocks[2].id = identity(20);
    let shuffled = BlockLookup::new(&blocks);
    assert!(shuffled.unique(identity(20)).is_none());
    assert!(std::ptr::eq(
        shuffled.unique(identity(u64::MAX)).unwrap(),
        &blocks[0]
    ));
    blocks[1].id = identity(20);
    assert!(
        BlockLookup::new(&blocks[..8])
            .unique(identity(20))
            .is_none()
    );
}

struct FlowAdapter<'a> {
    tracks_native_addresses: bool,
    module: &'a TerminalModule,
    machines: &'a [&'a TerminalMachine],
    machine: &'a TerminalMachine,
    slot_kind: DescriptorSlotKind,
    scalar_premises: bool,
    allow_checked_provider: bool,
    selected_calls: &'a [(semantic_vocabulary::BoundaryMachineId, MachineId)],
    generic_calls: super::GenericCallInputs<'a>,
    zeroed_cases: &'a crate::module_analyses::ZeroedCases<'a>,
    machine_slots: Option<&'a crate::module_analyses::MachineSlots>,
    unsafe_write_services: [Option<semantic_vocabulary::ServiceId>; 2],
    boundary_providers: Option<&'a crate::module_analyses::BoundaryProviderIndex>,
    blocks_by_id: BlockLookup<'a>,
    scalar_expressions:
        std::cell::OnceCell<super::payload_predicates::TerminalScalarExpressions<'a>>, // Built lazily on first scalar-expression query.
    scalar_value_types: std::cell::OnceCell<super::scalar_contracts::MachineScalarValueTypes>, // Built lazily on first call-postcondition or ProcessExit check.
    address_index: std::cell::OnceCell<crate::storage::native_borrows::MachineAddressIndex>, // Built lazily on first native-address provenance query.
    return_sources: std::cell::RefCell<crate::storage::native_borrows::ReturnSources>, // Shared callee return-address summary cache for this machine.
    scalar_formals: Vec<ValueId>, // Sorted machine scalar parameter IDs for binary search.
    owned_place_retained: FlatIdMap<PlaceId, bool>,
    graph: DescriptorMachine,
    local_homes: super::private_parameters::PrivateLocations, // Owned homes still unexposed to external addresses.
    private_tags: super::private_parameters::PrivateLocations, // Sum-tag locations whose address has not escaped.
    failure_position: &'a mut Option<DescriptorPosition>, // Mutable error cursor updated as each op/terminator runs.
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
        self.blocks_by_id.unique(target)
    }

    fn scalar_expressions(&self) -> &super::payload_predicates::TerminalScalarExpressions<'a> {
        self.scalar_expressions
            .get_or_init(|| super::payload_predicates::TerminalScalarExpressions::new(self.machine))
    }

    fn scalar_value_types(&self) -> &super::scalar_contracts::MachineScalarValueTypes {
        self.scalar_value_types
            .get_or_init(|| super::scalar_contracts::MachineScalarValueTypes::new(self.machine))
    }

    fn address_origin(
        &self,
        value: ValueId,
    ) -> crate::storage::native_borrows::NativeAddressOrigin<StructuralArgument> {
        let machine_index = self
            .address_index
            .get_or_init(|| crate::storage::native_borrows::MachineAddressIndex::new(self.machine));
        let mut return_sources = self.return_sources.borrow_mut();
        crate::storage::native_borrows::address_origin_indexed(
            self.module,
            self.zeroed_cases.types(),
            self.machine_slots,
            machine_index,
            &mut return_sources,
            value,
        )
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

fn adapt_flow(
    tracks_native_addresses: bool,
    module: &TerminalModule,
    machines: &[&TerminalMachine],
    machine: &TerminalMachine,
    purpose: RowPurpose,
    summary: Option<&crate::module_analyses::MachineSummary>,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    generic_calls: super::GenericCallInputs<'_>,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    machine_slots: Option<&crate::module_analyses::MachineSlots>,
    unsafe_write_services: Option<[Option<semantic_vocabulary::ServiceId>; 2]>,
    boundary_providers: Option<&crate::module_analyses::BoundaryProviderIndex>,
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
        RowPurpose::Analysis(kind) | RowPurpose::AnalysisNoScalarPremises(kind) => kind,
        RowPurpose::WriteFrame => DescriptorSlotKind::BorrowedStorage,
    };
    let scalar_premises = matches!(purpose, RowPurpose::Analysis(_));
    let allow_checked_provider = !matches!(purpose, RowPurpose::WriteFrame);
    let mut scalar_formals = machine
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect::<Vec<_>>();
    if !scalar_formals.is_sorted() {
        scalar_formals.sort_unstable();
    }
    // Every operation contributes one position and every block ends with
    // one terminator. Count the positions without visiting the operations.
    let flow_positions = machine
        .blocks
        .iter()
        .fold(machine.blocks.len(), |count, block| {
            count + block.operations.len()
        });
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
        flow: FlatIdMap(Vec::with_capacity(flow_positions)).into(),
        case_constructors: super::FlatIdSlices::new(),
        zeroed_case_roots: FlatIdMap::new(),
        case_successors: super::FlatIdSlices::new(),
        originations: super::FlatIdSlices::new(),
        projections: FlatIdMap::new(),
        contents_queries: FlatIdMap::new(),
        contents_transfers: super::FlatIdSlices::new(),
        payload_invalidations: super::FlatIdSlices::new(),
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
                if !formals
                    .is_sorted_by(|left_formal, right_formal| left_formal.id < right_formal.id)
                {
                    semantic_vocabulary::PropositionContext::from_value_types(types).ok()?;
                }
                None
            }
        },
        scalar_payload_writes: super::FlatIdSlices::new(),
        scalar_payload_reads: super::FlatIdSlices::new(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: FlatIdMap::new(),
        payload_scalar_postconditions: super::FlatIdSlices::new(),
        payload_scalar_parameters: FlatIdMap::new(),
        payload_edge_predicates: super::FlatIdSlices::new(),
        payload_scalar_bindings: super::FlatIdSlices::new(),
        private_storage: Default::default(),
        unresolved_contents_writes: FlatIdSet::new(),
        indexed_call_storage: FlatIdMap::new(),
        storage_derivations: FlatIdSet::new(),
        calls: FlatIdMap::new(),
        normal_exits: Vec::new(),
    };
    let (declarations, owned_place_retained) = definitions::adapt_places(machine, &mut graph)?;
    let (mut private_storage, local_homes, private_tags) =
        super::private_parameters::across_closed_observations(
            module,
            machine,
            zeroed_cases.types(),
            &graph.place_types,
        );
    let resolved_unsafe_write_services = unsafe_write_services
        .unwrap_or_else(|| crate::module_analyses::resolve_unsafe_write_services(module));
    private_storage.no_native_write_reach = {
        let reach = machine.contract.published_service_ceiling.as_slice();
        if reach.is_empty() {
            true
        } else {
            !resolved_unsafe_write_services
                .into_iter()
                .flatten()
                .any(|service_id| reach.binary_search(&service_id).is_ok())
        }
    };
    graph.private_storage = private_storage;
    let blocks_by_id = BlockLookup::new(&machine.blocks);
    let mut adapter = FlowAdapter {
        tracks_native_addresses,
        module,
        machines,
        machine,
        slot_kind,
        scalar_premises,
        allow_checked_provider,
        selected_calls,
        generic_calls,
        zeroed_cases,
        machine_slots,
        unsafe_write_services: resolved_unsafe_write_services,
        boundary_providers,
        blocks_by_id,
        scalar_expressions: std::cell::OnceCell::new(),
        scalar_value_types: std::cell::OnceCell::new(),
        address_index: std::cell::OnceCell::new(),
        return_sources: std::cell::RefCell::new(Default::default()),
        scalar_formals,
        owned_place_retained,
        graph,
        local_homes,
        private_tags,
        failure_position,
        failure_successor,
        failure_detail,
    };
    for (block_slot, block) in machine.blocks.iter().enumerate() {
        let scalar = summary.is_some_and(|row| {
            row.block_masks_valid() && row.scalar_blocks & (1 << block_slot) != 0
        });
        if adapter.scalar_premises && !block.parameters.is_empty() {
            adapter.graph.payload_scalar_parameters.insert(
                block.id,
                block.parameters.iter().map(|value| value.id).collect(),
            );
        }
        for (index, operation) in block.operations.iter().enumerate() {
            adapter.adapt_operation(block, index, operation, &declarations, scalar)?;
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
    // The complete graph lives through judgment. Retain just the inputs
    // and edges that were emitted, especially for single-successor steps.
    for (_, step) in &mut adapter.graph.flow {
        step.compact();
    }
    adapter.graph.compact();
    adapter.graph.finish_index_literals()
}
