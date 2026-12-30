#![deny(clippy::wildcard_enum_match_arm)]

// Always-on O(N) post-allocation, spill-slot, and frame-layout invariant
// verifier ensuring overlapping physical registers, clobbered spill reloads,
// unmapped frame slots, or overlapping frame-layout byte ranges fail
// immediately as compiler errors instead of emitting silent corruption.

use crate::register_mask::RegisterMask;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::{FunctionRegisterHomes, RegisterHomePlan};
use register_model::{RegisterUnitId, RegisterViewId};
use selected_instruction_analyses::live_ranges::compute::InterferenceView;
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    FrameStorageSlotId, FunctionLiveRanges, LiveRangePlan, LocalStorageSlotId, SelectedFunction,
    SelectedFunctionInvariantError, SelectedInstructionId, SelectedInstructionPlan,
    SelectedInvariantScratch, VirtualRegisterId, terminator_instruction, terminator_successors,
    verify_selected_function_invariants_with_scratch, verify_selected_function_value_ranges,
};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PostAllocationInvariantError {
    Selected(SelectedFunctionInvariantError),
    FunctionCountMismatch {
        selected: usize,
        ranges: usize,
        homes: usize,
    },
    FunctionMachineMismatch {
        selected: MachineId,
        ranges: MachineId,
        homes: MachineId,
    },
    MissingRegisterHome {
        machine: MachineId,
        register: VirtualRegisterId,
    },
    DuplicateRegisterHome {
        machine: MachineId,
        register: VirtualRegisterId,
    },
    UnknownRegisterView {
        machine: MachineId,
        register: VirtualRegisterId,
        view: RegisterViewId,
    },
    OverlappingPhysicalRegister {
        machine: MachineId,
        first: VirtualRegisterId,
        second: VirtualRegisterId,
        first_view: RegisterViewId,
        second_view: RegisterViewId,
        shared_unit: Option<RegisterUnitId>,
    },
    ClobberedSpillReload {
        machine: MachineId,
        slot: LocalStorageSlotId,
        reload_instruction: SelectedInstructionId,
        clobbering_store: SelectedInstructionId,
    },
    OverlappingFrameLayoutSlots {
        machine: MachineId,
        first: LocalStorageSlotId,
        second: LocalStorageSlotId,
    },
    FrameLayoutSlotOutOfBounds {
        machine: MachineId,
        slot: LocalStorageSlotId,
        end_byte: u64,
        frame_size: u64,
    },
}

failed_display!(
    PostAllocationInvariantError,
    "post-allocation invariant violated"
);

const INLINE_VIEW_LIMIT: usize = RegisterMask::CAPACITY;

/// Stack-inline per-view unit-footprint bitmasks (`units ∪ write_units`) for
/// O(1) interference-edge overlap checks without repeated `footprints_overlap`
/// slice scans. Falls back to `PhysicalRegisterModel::view` when a target
/// exposes more than 256 views or unit IDs >= 256.
pub(crate) struct ViewUnitFootprints {
    active: bool, // Non-dense or oversized models use PhysicalRegisterModel::view.
    view_count: usize,
    masks: [RegisterMask; INLINE_VIEW_LIMIT],
}

impl ViewUnitFootprints {
    pub(crate) fn from_model(model: &register_model::PhysicalRegisterModel) -> Self {
        let mut table = Self {
            active: false,
            view_count: model.views.len(),
            masks: [RegisterMask::EMPTY; INLINE_VIEW_LIMIT],
        };
        if model.views.len() > INLINE_VIEW_LIMIT {
            return table;
        }
        for (view_index, view) in model.views.iter().enumerate() {
            if usize::from(view.id.0) != view_index {
                return table;
            }
            let mut mask = RegisterMask::EMPTY;
            for unit in view.units.iter().chain(&view.write_units) {
                if usize::from(unit.0) >= RegisterMask::CAPACITY {
                    return table;
                }
                mask.set(usize::from(unit.0));
            }
            table.masks[view_index] = mask;
        }
        table.active = true;
        table
    }

    #[inline]
    fn contains_view(
        &self,
        model: &register_model::PhysicalRegisterModel,
        id: RegisterViewId,
    ) -> bool {
        if self.active {
            usize::from(id.0) < self.view_count
        } else {
            model.view(id).is_some()
        }
    }

    #[inline]
    fn footprints_overlap(
        &self,
        model: &register_model::PhysicalRegisterModel,
        first: RegisterViewId,
        second: RegisterViewId,
    ) -> bool {
        if self.active {
            self.masks[usize::from(first.0)].intersects(self.masks[usize::from(second.0)])
        } else {
            let first_model = model.view(first).expect("validated above");
            let second_model = model.view(second).expect("validated above");
            first_model.footprints_overlap(second_model)
        }
    }
}

pub(crate) struct StreamedInvariantScratch {
    selected: SelectedInvariantScratch,
    assigned: StampMap<RegisterViewId>,
}

impl Default for StreamedInvariantScratch {
    fn default() -> Self {
        Self {
            selected: SelectedInvariantScratch::new(),
            assigned: StampMap::new(),
        }
    }
}

pub(crate) fn verify_selected_value_ranges_contracts(
    contracts: &selected_instructions::SelectedProgramContracts,
) -> Result<(), PostAllocationInvariantError> {
    let range_entries = contracts.all_selected_value_ranges();
    if let Some(pair) = range_entries
        .windows(2)
        .find(|window| window[0].0 >= window[1].0)
    {
        return Err(PostAllocationInvariantError::Selected(
            SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                machine: pair[1].0,
                reason: "selected value range entries are unordered or duplicated by machine",
            },
        ));
    }
    for (machine, value_ranges) in range_entries {
        value_ranges.verify_invariants().map_err(|reason| {
            PostAllocationInvariantError::Selected(
                SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                    machine: *machine,
                    reason,
                },
            )
        })?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_streamed_function_invariants(
    contracts: &selected_instructions::SelectedProgramContracts,
    value_ranges: Option<&selected_instructions::SelectedValueRanges>,
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    interference: InterferenceView<'_>,
    homes: &FunctionRegisterHomes,
    environment: &ValidatedTargetRegisterEnvironment,
    footprints: &ViewUnitFootprints,
    scratch: &mut StreamedInvariantScratch,
    skip_selected_invariants: bool,
) -> Result<(), PostAllocationInvariantError> {
    if !skip_selected_invariants {
        verify_selected_function_invariants_with_scratch(function, &mut scratch.selected)
            .map_err(PostAllocationInvariantError::Selected)?;
        if let Some(value_ranges) =
            value_ranges.or_else(|| contracts.selected_value_ranges(function.machine))
        {
            verify_selected_function_value_ranges(function, value_ranges)
                .map_err(PostAllocationInvariantError::Selected)?;
        }
    } else if value_ranges.is_none()
        && let Some(contract_ranges) = contracts.selected_value_ranges(function.machine)
    {
        verify_selected_function_value_ranges(function, contract_ranges)
            .map_err(PostAllocationInvariantError::Selected)?;
    }
    if function.machine != ranges.machine || function.machine != homes.machine {
        return Err(PostAllocationInvariantError::FunctionMachineMismatch {
            selected: function.machine,
            ranges: ranges.machine,
            homes: homes.machine,
        });
    }
    verify_function_register_homes_with_scratch(
        function,
        ranges,
        interference,
        homes,
        environment,
        footprints,
        &mut scratch.assigned,
    )
}

/// Verifies all post-allocation invariants across a compiled program in O(N) time:
/// 1. Selected-function structural invariants (every `FrameStorageSlotId` /
///    `LocalStorageSlotId` exists, every `VirtualRegisterOrigin` is live, and
///    every vreg use is backed by a valid definition).
/// 2. Every live virtual register has a unique physical register home.
/// 3. No two interfering virtual registers share any physical register unit.
pub fn verify_post_allocation_invariants(
    selected: &SelectedInstructionPlan,
    ranges: &LiveRangePlan,
    homes: &RegisterHomePlan,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), PostAllocationInvariantError> {
    let verify_selected_function =
        |selected_scratch: &mut SelectedInvariantScratch, function: &SelectedFunction| {
            verify_selected_function_invariants_with_scratch(function, selected_scratch)
                .map_err(PostAllocationInvariantError::Selected)?;
            if let Some(value_ranges) = selected.contracts.selected_value_ranges(function.machine) {
                verify_selected_function_value_ranges(function, value_ranges)
                    .map_err(PostAllocationInvariantError::Selected)?;
            }
            Ok(())
        };

    let range_entries = selected.contracts.all_selected_value_ranges();
    if let Some(pair) = range_entries
        .windows(2)
        .find(|window| window[0].0 >= window[1].0)
    {
        return Err(PostAllocationInvariantError::Selected(
            SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                machine: pair[1].0,
                reason: "selected value range entries are unordered or duplicated by machine",
            },
        ));
    }
    for (machine, value_ranges) in range_entries {
        value_ranges.verify_invariants().map_err(|reason| {
            PostAllocationInvariantError::Selected(
                SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                    machine: *machine,
                    reason,
                },
            )
        })?;
    }

    if selected.functions.len() != ranges.functions.len()
        || selected.functions.len() != homes.functions.len()
    {
        let mut selected_scratch = SelectedInvariantScratch::new();
        for function in &selected.functions {
            verify_selected_function(&mut selected_scratch, function)?;
        }
        return Err(PostAllocationInvariantError::FunctionCountMismatch {
            selected: selected.functions.len(),
            ranges: ranges.functions.len(),
            homes: homes.functions.len(),
        });
    }

    let footprints = ViewUnitFootprints::from_model(environment.physical().model());
    let verify = |(selected_scratch, assigned): &mut (
        SelectedInvariantScratch,
        StampMap<RegisterViewId>,
    ),
                  index: usize| {
        let function = &selected.functions[index];
        verify_selected_function(selected_scratch, function)?;
        let function_ranges = &ranges.functions[index];
        let function_homes = &homes.functions[index];
        if function.machine != function_ranges.machine || function.machine != function_homes.machine
        {
            return Err(PostAllocationInvariantError::FunctionMachineMismatch {
                selected: function.machine,
                ranges: function_ranges.machine,
                homes: function_homes.machine,
            });
        }
        verify_function_register_homes_with_scratch(
            function,
            function_ranges,
            InterferenceView::published(&function_ranges.interference),
            function_homes,
            environment,
            &footprints,
            assigned,
        )
    };
    crate::allocation::map_function_tiles(
        selected.functions.len(),
        |index| {
            let function = &selected.functions[index];
            function.virtual_registers.len() * size_of::<register_homes::VirtualRegisterHome>()
                + function.blocks.len() * size_of::<usize>()
        },
        || (SelectedInvariantScratch::new(), StampMap::new()),
        verify,
    )
    .collect()
}

/// Verifies physical register home completeness and non-overlap for one function
/// in O(|V| + |E|) linear time.
#[cfg(test)]
pub fn verify_function_register_homes(
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    homes: &FunctionRegisterHomes,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), PostAllocationInvariantError> {
    let footprints = ViewUnitFootprints::from_model(environment.physical().model());
    let mut assigned = StampMap::new();
    verify_function_register_homes_with_scratch(
        function,
        ranges,
        InterferenceView::published(&ranges.interference),
        homes,
        environment,
        &footprints,
        &mut assigned,
    )
}

fn verify_function_register_homes_with_scratch(
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    interference: InterferenceView<'_>,
    homes: &FunctionRegisterHomes,
    environment: &ValidatedTargetRegisterEnvironment,
    footprints: &ViewUnitFootprints,
    assigned: &mut StampMap<RegisterViewId>,
) -> Result<(), PostAllocationInvariantError> {
    assigned.clear();
    let machine = function.machine;
    let model = environment.physical().model();
    assigned.prepare_len(function.virtual_registers.len());

    for home in &homes.assignments {
        if !footprints.contains_view(model, home.view) {
            return Err(PostAllocationInvariantError::UnknownRegisterView {
                machine,
                register: home.virtual_register,
                view: home.view,
            });
        }
        if assigned
            .insert(home.virtual_register.0, home.view)
            .is_some()
        {
            return Err(PostAllocationInvariantError::DuplicateRegisterHome {
                machine,
                register: home.virtual_register,
            });
        }
    }

    for range in &ranges.virtual_registers {
        let is_live = !range.occurrences.is_empty() || !range.fragments.is_empty();
        if is_live && !assigned.contains_key(range.virtual_register.0) {
            return Err(PostAllocationInvariantError::MissingRegisterHome {
                machine,
                register: range.virtual_register,
            });
        }
    }

    for edge in interference.iter() {
        let Some(&first_view) = assigned.get(edge.lower.0) else {
            continue;
        };
        let Some(&second_view) = assigned.get(edge.higher.0) else {
            continue;
        };
        if first_view == second_view {
            let shared_unit = model
                .view(first_view)
                .and_then(|view| view.units.first().copied());
            return Err(PostAllocationInvariantError::OverlappingPhysicalRegister {
                machine,
                first: edge.lower,
                second: edge.higher,
                first_view,
                second_view,
                shared_unit,
            });
        }
        if footprints.footprints_overlap(model, first_view, second_view) {
            let first_model = model.view(first_view).expect("validated above");
            let second_model = model.view(second_view).expect("validated above");
            let shared_unit = first_model
                .units
                .iter()
                .chain(&first_model.write_units)
                .copied()
                .find(|unit| {
                    second_model.units.contains(unit) || second_model.write_units.contains(unit)
                });
            return Err(PostAllocationInvariantError::OverlappingPhysicalRegister {
                machine,
                first: edge.lower,
                second: edge.higher,
                first_view,
                second_view,
                shared_unit,
            });
        }
    }

    // A dying input need not have an ordinary interference edge to the
    // output. Check its read units against the early write independently.
    for early in &ranges.early_clobbers {
        let home = |register: VirtualRegisterId| {
            assigned
                .get(register.0)
                .copied()
                .ok_or(PostAllocationInvariantError::MissingRegisterHome { machine, register })
        };
        let first_view = home(early.def_virtual_register)?;
        let definition = model.view(first_view).expect("validated above");
        for used in &early.uses {
            let second_view = home(used.virtual_register)?;
            let input = model.view(second_view).expect("validated above");
            let shared_unit = definition
                .write_units
                .iter()
                .copied()
                .find(|unit| input.units.contains(unit));
            if first_view == second_view || shared_unit.is_some() {
                return Err(PostAllocationInvariantError::OverlappingPhysicalRegister {
                    machine,
                    first: early.def_virtual_register,
                    second: used.virtual_register,
                    first_view,
                    second_view,
                    shared_unit,
                });
            }
        }
    }

    Ok(())
}

/// Address definitions, pointer transfers and control-flow edges are fixed
/// for the lifetime of a rewritten function. Each victim supplies its own
/// boundaries and starts with an empty reachability set.
pub(crate) struct SpillReloadVerifier<'function> {
    function: &'function SelectedFunction,
    addresses: Option<SpillAddresses>,
    predecessors: Option<(Vec<u32>, Vec<u32>)>,
    visited: StampSet,
    worklist: Vec<usize>,
    boundaries: StampSet,
    block_boundaries: StampSet,
}

#[derive(Default)]
struct SpillAddresses {
    roots: Vec<(LocalStorageSlotId, VirtualRegisterId)>,
    transfers: Option<AddressTransfers>,
    reached: StampSet,
    pending: Vec<VirtualRegisterId>,
}

#[derive(Default)]
struct AddressTransfers {
    first: StampMap<usize>,
    edges: Vec<(VirtualRegisterId, Option<usize>)>,
}

impl AddressTransfers {
    fn add(&mut self, source: VirtualRegisterId, destination: VirtualRegisterId) {
        let previous = self.first.insert(source.0, self.edges.len());
        self.edges.push((destination, previous));
    }

    fn collect(function: &SelectedFunction) -> Self {
        use register_model::RegisterOperandAccess;
        use selected_instructions::SelectedInstructionKind;
        let mut transfers = Self::default();
        for block in &function.blocks {
            for instruction in &block.instructions {
                if matches!(
                    instruction.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                        | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                ) {
                    for source in &instruction.operands {
                        if source.access != RegisterOperandAccess::Def {
                            for destination in &instruction.operands {
                                if destination.access != RegisterOperandAccess::Use {
                                    transfers
                                        .add(source.virtual_register, destination.virtual_register);
                                }
                            }
                        }
                    }
                }
            }
            for successor in terminator_successors(&block.terminator) {
                for binding in &successor.bindings {
                    if let selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        transfers.add(argument, parameter);
                    }
                }
                if let Some(case) = &successor.structural_case {
                    for payload in &case.payloads {
                        if let selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } = payload.transport
                        {
                            transfers.add(argument, parameter);
                        }
                    }
                }
            }
        }
        transfers
    }
}

impl SpillAddresses {
    fn collect(function: &SelectedFunction) -> Self {
        let mut addresses = Self::default();
        for block in &function.blocks {
            for instruction in &block.instructions {
                if let selected_instructions::SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    ..
                } = instruction.kind
                    && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                {
                    for operand in &instruction.operands {
                        if operand.access != register_model::RegisterOperandAccess::Use {
                            addresses.roots.push((slot, operand.virtual_register));
                        }
                    }
                }
            }
        }
        addresses.roots.sort_unstable();
        addresses
    }

    fn follow(
        &mut self,
        function: &SelectedFunction,
        slot: LocalStorageSlotId,
    ) -> Option<&StampSet> {
        self.reached.clear();
        self.pending.clear();
        let start = self
            .roots
            .partition_point(|&(candidate, _)| candidate < slot);
        for &(candidate, register) in &self.roots[start..] {
            if candidate != slot {
                break;
            }
            if self.reached.insert(register.0) {
                self.pending.push(register);
            }
        }
        if self.pending.is_empty() {
            return None;
        }
        let transfers = self
            .transfers
            .get_or_insert_with(|| AddressTransfers::collect(function));
        while let Some(register) = self.pending.pop() {
            let mut edge = transfers.first.get(register.0).copied();
            while let Some(index) = edge {
                let (destination, next) = transfers.edges[index];
                if self.reached.insert(destination.0) {
                    self.pending.push(destination);
                }
                edge = next;
            }
        }
        Some(&self.reached)
    }
}

impl<'function> SpillReloadVerifier<'function> {
    pub(crate) fn new(function: &'function SelectedFunction) -> Self {
        Self {
            function,
            addresses: None,
            predecessors: None,
            visited: StampSet::new(),
            worklist: Vec::new(),
            boundaries: StampSet::new(),
            block_boundaries: StampSet::new(),
        }
    }

    pub(crate) fn verify(
        &mut self,
        slot: LocalStorageSlotId,
        victim_boundaries: &[SelectedInstructionId],
        victim_block_start_boundaries: &[usize],
        victim_reloads: &[(usize, SelectedInstructionId)],
    ) -> Result<(), PostAllocationInvariantError> {
        if victim_reloads.is_empty() {
            return Ok(());
        }
        let function = self.function;
        let machine = function.machine;
        let target_frame = FrameStorageSlotId::Local(slot);
        let slot_address_registers = self
            .addresses
            .get_or_insert_with(|| SpillAddresses::collect(function))
            .follow(function, slot);
        self.boundaries.clear();
        for boundary in victim_boundaries {
            self.boundaries.insert(boundary.0);
        }
        self.block_boundaries.clear();
        for &block in victim_block_start_boundaries {
            if let Ok(index) = u32::try_from(block) {
                self.block_boundaries.insert(index);
            }
        }
        let block_count = function.blocks.len();
        let visited = &mut self.visited;
        visited.clear();
        let worklist = &mut self.worklist;
        worklist.clear();

        for &(block_idx, reload_id) in victim_reloads {
            let block = &function.blocks[block_idx];
            let term = terminator_instruction(&block.terminator);

            // Locate the reload instruction in `block` (body or terminator) and scan
            // strictly preceding instructions in reverse order.
            let mut found_reload = term.id == reload_id;
            let mut safe_in_block = false;
            let start_body_index = if found_reload {
                block.instructions.len()
            } else if let Some(instruction_position) = function
                .blocks
                .instruction_index_in_block(block_idx, reload_id)
            {
                found_reload = true;
                instruction_position
            } else {
                continue;
            };

            if found_reload {
                for instruction in block.instructions[..start_body_index].iter().rev() {
                    if self.boundaries.contains(instruction.id.0) {
                        safe_in_block = true;
                        break;
                    }
                    if instruction_writes_frame_slot(
                        instruction,
                        target_frame,
                        slot_address_registers,
                    ) {
                        return Err(PostAllocationInvariantError::ClobberedSpillReload {
                            machine,
                            slot,
                            reload_instruction: reload_id,
                            clobbering_store: instruction.id,
                        });
                    }
                }
            }

            if !safe_in_block && self.block_boundaries.contains(block_idx as u32) {
                safe_in_block = true;
            }

            if safe_in_block {
                continue;
            }

            // Reached the top of `block_idx` without hitting a victim boundary;
            // walk CFG predecessors (visiting each block at most once) via flat CSR.
            let (pred_offsets, pred_edges) = self.predecessors.get_or_insert_with(|| {
                let mut offsets = vec![0u32; block_count + 1];
                for source_block in function.blocks.iter() {
                    for succ in terminator_successors(&source_block.terminator) {
                        if let Some(dst_idx) = function.block_index(succ.block) {
                            offsets[dst_idx + 1] += 1;
                        }
                    }
                }
                for block_index in 0..block_count {
                    offsets[block_index + 1] += offsets[block_index];
                }
                let total_edges = offsets[block_count] as usize;
                let mut cursors = offsets[..block_count].to_vec();
                let mut edges = vec![0u32; total_edges];
                for (source_index, source_block) in function.blocks.iter().enumerate() {
                    for succ in terminator_successors(&source_block.terminator) {
                        if let Some(dst_idx) = function.block_index(succ.block) {
                            let slot = cursors[dst_idx] as usize;
                            edges[slot] = source_index as u32;
                            cursors[dst_idx] += 1;
                        }
                    }
                }
                (offsets, edges)
            });

            let start = pred_offsets[block_idx] as usize;
            let end = pred_offsets[block_idx + 1] as usize;
            for &pred_u32 in &pred_edges[start..end] {
                let pred = pred_u32 as usize;
                if visited.insert(pred_u32) {
                    worklist.push(pred);
                }
            }

            while let Some(pred_idx) = worklist.pop() {
                let pred_block = &function.blocks[pred_idx];
                let pred_term = terminator_instruction(&pred_block.terminator);
                let mut hit_boundary = false;
                for instruction in
                    std::iter::once(pred_term).chain(pred_block.instructions.iter().rev())
                {
                    if self.boundaries.contains(instruction.id.0) {
                        hit_boundary = true;
                        break;
                    }
                    if instruction_writes_frame_slot(
                        instruction,
                        target_frame,
                        slot_address_registers,
                    ) {
                        return Err(PostAllocationInvariantError::ClobberedSpillReload {
                            machine,
                            slot,
                            reload_instruction: reload_id,
                            clobbering_store: instruction.id,
                        });
                    }
                }
                if !hit_boundary && !self.block_boundaries.contains(pred_idx as u32) {
                    let pstart = pred_offsets[pred_idx] as usize;
                    let pend = pred_offsets[pred_idx + 1] as usize;
                    for &next_pred_u32 in &pred_edges[pstart..pend] {
                        let next_pred = next_pred_u32 as usize;
                        if visited.insert(next_pred_u32) {
                            worklist.push(next_pred);
                        }
                    }
                }
            }
        }

        Ok(())
    }
}

fn instruction_writes_frame_slot(
    instruction: &selected_instructions::SelectedInstruction,
    target_frame: FrameStorageSlotId,
    slot_address_registers: Option<&StampSet>,
) -> bool {
    if instruction.kind.writes_frame_slot() == Some(target_frame) {
        return true;
    }
    let Some(slot_address_registers) = slot_address_registers else {
        return false;
    };
    instruction.kind.may_write_memory()
        && instruction.kind.writes_frame_slot().is_none()
        && instruction.operands.iter().any(|operand| {
            operand.access != register_model::RegisterOperandAccess::Def
                && slot_address_registers.contains(operand.virtual_register.0)
        })
}

/// Verifies in O(|B| + |I|) linear time that no unrelated store to `slot` can
/// reach any reload in `victim_reloads` without first passing through one of the
/// victim's own write/elided-def boundaries in `victim_boundaries`.
///
/// Directly catches the `#10455` bug class where a reused spill slot is
/// overwritten (directly or indirectly via `FrameAddress`) between a victim's
/// spill store and a later reload.
pub fn verify_spill_reload_not_clobbered(
    function: &SelectedFunction,
    slot: LocalStorageSlotId,
    victim_boundaries: &[SelectedInstructionId],
    victim_reloads: &[(usize, SelectedInstructionId)],
) -> Result<(), PostAllocationInvariantError> {
    SpillReloadVerifier::new(function).verify(slot, victim_boundaries, &[], victim_reloads)
}

/// Verifies in O(S) for sorted layouts (O(S log S) fallback) that all local/spill
/// frame slots fit within `frame_size` and no two slots overlap in stack bytes
/// `[offset, offset + size)`.
pub fn verify_frame_layout_disjointness(
    machine: MachineId,
    frame_size: u64,
    slots: &[(LocalStorageSlotId, u64, u64)],
) -> Result<(), PostAllocationInvariantError> {
    let mut prev: Option<(u64, u64, LocalStorageSlotId)> = None;
    let mut sorted = true;
    let mut first_overlap: Option<(LocalStorageSlotId, LocalStorageSlotId)> = None;
    let mut nonempty_count = 0usize;
    for &(slot, offset, size) in slots {
        let Some(end) = offset.checked_add(size) else {
            return Err(PostAllocationInvariantError::FrameLayoutSlotOutOfBounds {
                machine,
                slot,
                end_byte: u64::MAX,
                frame_size,
            });
        };
        if end > frame_size {
            return Err(PostAllocationInvariantError::FrameLayoutSlotOutOfBounds {
                machine,
                slot,
                end_byte: end,
                frame_size,
            });
        }
        if size > 0 {
            nonempty_count += 1;
            if sorted {
                if let Some((prev_start, prev_end, prev_slot)) = prev {
                    if (offset, end) < (prev_start, prev_end) {
                        sorted = false;
                        first_overlap = None;
                    } else if offset < prev_end && first_overlap.is_none() {
                        first_overlap = Some((prev_slot, slot));
                    }
                }
                prev = Some((offset, end, slot));
            }
        }
    }
    if sorted {
        if let Some((first, second)) = first_overlap {
            return Err(PostAllocationInvariantError::OverlappingFrameLayoutSlots {
                machine,
                first,
                second,
            });
        }
        return Ok(());
    }
    if nonempty_count < 2 {
        return Ok(());
    }
    let mut intervals: Vec<(u64, u64, LocalStorageSlotId)> = Vec::with_capacity(nonempty_count);
    for &(slot, offset, size) in slots {
        if size > 0 {
            intervals.push((offset, offset + size, slot));
        }
    }
    intervals.sort_unstable_by_key(|&(start, end, _)| (start, end));
    for pair in intervals.windows(2) {
        let (_, prev_end, prev_slot) = pair[0];
        let (curr_start, _, curr_slot) = pair[1];
        if curr_start < prev_end {
            return Err(PostAllocationInvariantError::OverlappingFrameLayoutSlots {
                machine,
                first: prev_slot,
                second: curr_slot,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use optimization_core::OptimizationUnitIdentity;
    use register_homes::{
        AllocatorAvailabilityIdentity, FunctionRegisterHomes, RegisterHomePlan, VirtualRegisterHome,
    };
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        LiveRangePlan, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
        SelectedBlocks, SelectedFunction, SelectedFunctionContracts, SelectedInstruction,
        SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan,
        SelectedInstructionProvenance, SelectedLocalStorageSlot, SelectedOperand,
        SelectedTerminator, VirtualInterference, VirtualInterferences, VirtualLiveRange,
        VirtualOccurrence, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, MachineId, ScalarType, ValueId, WorkScheduleIdentity,
    };
    use target::NativeTarget;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    use super::*;

    fn test_machine() -> MachineId {
        MachineId::new(1).expect("nonzero machine")
    }

    fn test_constraint() -> RegisterConstraintKey {
        RegisterConstraintKey::instruction(1)
    }

    fn test_environment() -> register_environment::ValidatedTargetRegisterEnvironment {
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("macos_arm64 register environment")
    }

    fn make_two_vreg_function(
        class: RegisterClassId,
        slot: LocalStorageSlotId,
        declare_slot: bool,
    ) -> SelectedFunction {
        let machine = test_machine();
        let v0 = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).expect("nonzero value"),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let v1 = VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(2).expect("nonzero value"),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let inst0 = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            constraint: test_constraint(),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Def,
                class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let inst1 = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::CopyI64,
            constraint: test_constraint(),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let inst2 = SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: test_constraint(),
            operands: (vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: VirtualRegisterId(1),
                    access: RegisterOperandAccess::Use,
                    class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 2,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Def,
                    class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let return_instruction = SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: test_constraint(),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: if declare_slot {
                    vec![SelectedLocalStorageSlot {
                        id: slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                    }]
                } else {
                    Vec::new()
                },
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![v0, v1],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).expect("nonzero block")),
                instructions: vec![inst0, inst1, inst2],
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: EdgeId::new(1).expect("nonzero edge"),
                },
            }]),
        }
    }

    fn make_plan_and_ranges(
        function: SelectedFunction,
        class: RegisterClassId,
        interfering: bool,
    ) -> (Arc<SelectedInstructionPlan>, LiveRangePlan) {
        let machine = function.machine;
        let psi = TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([2; 32]),
        };
        let work_schedule = WorkScheduleIdentity::new(1).expect("nonzero schedule");
        let selected = Arc::new(SelectedInstructionPlan {
            contracts: Default::default(),
            psi,
            work_schedule,
            target: NativeTarget::macos_arm64(),
            entry: machine,
            functions: selected_instructions::SelectedFunctions::from(vec![function]),
        });
        let mut interference = VirtualInterferences::new();
        if interfering {
            interference.push(VirtualInterference {
                lower: VirtualRegisterId(0),
                higher: VirtualRegisterId(1),
            });
        }
        let make_vr = |id: VirtualRegisterId, occ_idx: usize| VirtualLiveRange {
            virtual_register: id,
            class,
            occurrences: selected_instructions::LiveRangeSlice::from_parts(occ_idx, 1),
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: selected_instructions::LiveRangeSlice::EMPTY,
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        };
        let make_occ = |inst: SelectedInstructionId| VirtualOccurrence {
            position: selected_instructions::LivenessPosition(inst.0),
            point: selected_instructions::LiveRangePoint(inst.0 * 2),
            instruction: inst,
            operand: 0,
            access: RegisterOperandAccess::Def,
        };
        let ranges = LiveRangePlan {
            selected: Arc::clone(&selected),
            optimization_unit: OptimizationUnitIdentity::from_bytes([4; 32]),
            work_schedule,
            target: NativeTarget::macos_arm64(),
            functions: vec![Arc::new(FunctionLiveRanges {
                machine,
                block_domains: Default::default(),
                virtual_occurrences: Box::new([
                    make_occ(SelectedInstructionId(0)),
                    make_occ(SelectedInstructionId(1)),
                ]),
                virtual_fixed_constraints: Box::new([]),
                virtual_fragments: Box::new([]),
                virtual_edge_connectors: Box::new([]),
                arch_actions: Box::new([]),
                arch_fragments: Box::new([]),
                arch_edge_connectors: Box::new([]),
                virtual_registers: vec![
                    make_vr(VirtualRegisterId(0), 0),
                    make_vr(VirtualRegisterId(1), 1),
                ],
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                consecutive_tuples: Vec::new(),
                early_clobbers: Vec::new(),
                architectural_units: Vec::new(),
                interference,
            })],
        };
        (selected, ranges)
    }

    #[test]
    fn catches_overlapping_physical_register_assignment() {
        let env = test_environment();
        let x0 = env.physical().model().view_named("x0").expect("x0");
        let w0 = env.physical().model().view_named("w0").expect("w0");
        let x1 = env.physical().model().view_named("x1").expect("x1");
        let slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let function = make_two_vreg_function(x0.class, slot, true);
        let (selected, ranges) = make_plan_and_ranges(function, x0.class, true);

        // Distinct physical registers pass.
        let valid_homes = RegisterHomePlan {
            selected: Arc::clone(&selected),
            register_environment: env.identity(),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            functions: vec![FunctionRegisterHomes {
                machine: test_machine(),
                assignments: vec![
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(0),
                        class: x0.class,
                        view: x0.id,
                    },
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(1),
                        class: x1.class,
                        view: x1.id,
                    },
                ],
            }],
        };
        assert_eq!(
            verify_post_allocation_invariants(&selected, &ranges, &valid_homes, &env),
            Ok(())
        );

        // Identical physical register fails.
        let same_reg_homes = RegisterHomePlan {
            selected: Arc::clone(&selected),
            register_environment: env.identity(),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            functions: vec![FunctionRegisterHomes {
                machine: test_machine(),
                assignments: vec![
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(0),
                        class: x0.class,
                        view: x0.id,
                    },
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(1),
                        class: x0.class,
                        view: x0.id,
                    },
                ],
            }],
        };
        assert!(matches!(
            verify_post_allocation_invariants(&selected, &ranges, &same_reg_homes, &env),
            Err(PostAllocationInvariantError::OverlappingPhysicalRegister {
                first: VirtualRegisterId(0),
                second: VirtualRegisterId(1),
                ..
            })
        ));

        // Aliasing physical sub-register (x0 vs w0) also fails.
        let alias_reg_homes = RegisterHomePlan {
            selected: Arc::clone(&selected),
            register_environment: env.identity(),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            functions: vec![FunctionRegisterHomes {
                machine: test_machine(),
                assignments: vec![
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(0),
                        class: x0.class,
                        view: x0.id,
                    },
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(1),
                        class: w0.class,
                        view: w0.id,
                    },
                ],
            }],
        };
        assert!(matches!(
            verify_post_allocation_invariants(&selected, &ranges, &alias_reg_homes, &env),
            Err(PostAllocationInvariantError::OverlappingPhysicalRegister {
                first: VirtualRegisterId(0),
                second: VirtualRegisterId(1),
                ..
            })
        ));
    }

    #[test]
    fn catches_unmapped_frame_storage_slot_after_allocation() {
        let env = test_environment();
        let x0 = env.physical().model().view_named("x0").expect("x0");
        let x1 = env.physical().model().view_named("x1").expect("x1");
        let slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(77),
        };
        // `declare_slot = false` leaves the Load64Frame slot unmapped.
        let function = make_two_vreg_function(x0.class, slot, false);
        let (selected, ranges) = make_plan_and_ranges(function, x0.class, false);
        let homes = RegisterHomePlan {
            selected: Arc::clone(&selected),
            register_environment: env.identity(),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            functions: vec![FunctionRegisterHomes {
                machine: test_machine(),
                assignments: vec![
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(0),
                        class: x0.class,
                        view: x0.id,
                    },
                    VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(1),
                        class: x1.class,
                        view: x1.id,
                    },
                ],
            }],
        };
        assert_eq!(
            verify_post_allocation_invariants(&selected, &ranges, &homes, &env),
            Err(PostAllocationInvariantError::Selected(
                SelectedFunctionInvariantError::UnmappedLocalSlot {
                    machine: test_machine(),
                    instruction: SelectedInstructionId(0),
                    slot,
                }
            ))
        );
    }

    #[test]
    fn catches_clobbered_spill_reload() {
        let spill_slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };

        // #10455 scenario: victim stores to `spill_slot` at inst 0, another value
        // overwrites `spill_slot` at inst 1, then victim reloads at inst 2.
        let machine = test_machine();
        let mk_inst = |id: u32, kind: SelectedInstructionKind| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: test_constraint(),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let clobbered_fn = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: spill_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(spill_slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).expect("nonzero block")),
                instructions: vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(spill_slot).into(),
                            byte_offset: 0,
                        },
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(spill_slot).into(),
                            byte_offset: 0,
                        },
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(spill_slot).into(),
                            byte_offset: 0,
                        },
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(3, SelectedInstructionKind::ReturnUnit),
                    psi_return_edge: EdgeId::new(1).expect("nonzero edge"),
                },
            }]),
        };

        assert_eq!(
            verify_spill_reload_not_clobbered(
                &clobbered_fn,
                spill_slot,
                &[SelectedInstructionId(0)],
                &[(0, SelectedInstructionId(2))],
            ),
            Err(PostAllocationInvariantError::ClobberedSpillReload {
                machine,
                slot: spill_slot,
                reload_instruction: SelectedInstructionId(2),
                clobbering_store: SelectedInstructionId(1),
            })
        );

        // If inst 1 is instead the victim's own store (or no intervening store),
        // verification passes.
        assert_eq!(
            verify_spill_reload_not_clobbered(
                &clobbered_fn,
                spill_slot,
                &[SelectedInstructionId(0), SelectedInstructionId(1)],
                &[(0, SelectedInstructionId(2))],
            ),
            Ok(())
        );
    }

    #[test]
    fn catches_overlapping_frame_layout_slots() {
        let machine = test_machine();
        let s0 = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let s1 = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(1),
        };
        assert_eq!(
            verify_frame_layout_disjointness(machine, 16, &[(s0, 0, 8), (s1, 8, 8)]),
            Ok(())
        );
        assert_eq!(
            verify_frame_layout_disjointness(machine, 16, &[(s0, 0, 8), (s1, 4, 8)]),
            Err(PostAllocationInvariantError::OverlappingFrameLayoutSlots {
                machine,
                first: s0,
                second: s1,
            })
        );
        assert_eq!(
            verify_frame_layout_disjointness(machine, 12, &[(s0, 0, 8), (s1, 8, 8)]),
            Err(PostAllocationInvariantError::FrameLayoutSlotOutOfBounds {
                machine,
                slot: s1,
                end_byte: 16,
                frame_size: 12,
            })
        );
        // `offset + size` overflow must fail closed even when `frame_size == u64::MAX`.
        assert_eq!(
            verify_frame_layout_disjointness(machine, u64::MAX, &[(s0, u64::MAX - 4, 8)]),
            Err(PostAllocationInvariantError::FrameLayoutSlotOutOfBounds {
                machine,
                slot: s0,
                end_byte: u64::MAX,
                frame_size: u64::MAX,
            })
        );
    }

    #[test]
    fn catches_indirect_frame_address_clobbered_spill_reload() {
        let env = test_environment();
        let x0 = env.physical().model().view_named("x0").expect("x0");
        let spill_slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let machine = test_machine();
        let make_operand =
            |operand_index: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
                operand: operand_index,
                virtual_register: VirtualRegisterId(reg),
                access,
                class: x0.class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: test_constraint(),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        // inst 0..=1: victim stores via FrameAddress + PackedStore256
        // inst 2..=3: another value computes FrameAddress (copied through CopyI64)
        //             and clobbers `spill_slot` via indirect PackedStore256 (inst 4)
        // inst 5..=6: victim reloads via FrameAddress + PackedLoad256
        let indirect_fn = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: spill_slot,
                    byte_size: 32,
                    alignment: 32,
                    reason: selected_instructions::StackSlotReason::for_test_slot(spill_slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).expect("nonzero block")),
                instructions: vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(spill_slot).into(),
                            byte_offset: 0,
                        },
                        vec![make_operand(0, 10, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                        vec![
                            make_operand(0, 10, RegisterOperandAccess::Use),
                            make_operand(1, 0, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(spill_slot).into(),
                            byte_offset: 0,
                        },
                        vec![make_operand(0, 11, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            make_operand(0, 11, RegisterOperandAccess::Use),
                            make_operand(1, 12, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                        vec![
                            make_operand(0, 12, RegisterOperandAccess::Use),
                            make_operand(1, 1, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        5,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(spill_slot).into(),
                            byte_offset: 0,
                        },
                        vec![make_operand(0, 13, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                        vec![
                            make_operand(0, 13, RegisterOperandAccess::Use),
                            make_operand(1, 2, RegisterOperandAccess::Def),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(7, SelectedInstructionKind::ReturnUnit, Vec::new()),
                    psi_return_edge: EdgeId::new(1).expect("nonzero edge"),
                },
            }]),
        };

        assert_eq!(
            verify_spill_reload_not_clobbered(
                &indirect_fn,
                spill_slot,
                &[SelectedInstructionId(0), SelectedInstructionId(1)],
                &[(0, SelectedInstructionId(5))],
            ),
            Err(PostAllocationInvariantError::ClobberedSpillReload {
                machine,
                slot: spill_slot,
                reload_instruction: SelectedInstructionId(5),
                clobbering_store: SelectedInstructionId(4),
            })
        );
        // Including inst 4 as the victim's own store boundary makes the reload safe.
        assert_eq!(
            verify_spill_reload_not_clobbered(
                &indirect_fn,
                spill_slot,
                &[
                    SelectedInstructionId(0),
                    SelectedInstructionId(1),
                    SelectedInstructionId(4),
                ],
                &[(0, SelectedInstructionId(5))],
            ),
            Ok(())
        );
    }

    #[test]
    fn view_unit_footprints_matches_model_for_all_view_pairs() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = register_environment::baseline_target_register_environment(target)
                .expect("baseline target register environment");
            let model = env.physical().model();
            let footprints = ViewUnitFootprints::from_model(model);
            for first in &model.views {
                assert!(footprints.contains_view(model, first.id));
                for second in &model.views {
                    assert_eq!(
                        footprints.footprints_overlap(model, first.id, second.id),
                        first.footprints_overlap(second),
                        "mismatch for views {:?} and {:?} on {:?}",
                        first.id,
                        second.id,
                        target
                    );
                }
            }
            let invalid = RegisterViewId(u16::try_from(model.views.len()).unwrap_or(u16::MAX));
            assert!(!footprints.contains_view(model, invalid));
        }
    }

    #[test]
    fn verify_spill_reload_block_start_boundary_catches_later_store_and_edge_propagated_address() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionKind,
            SelectedInstructionProvenance, SelectedLocalStorageSlot, SelectedOperand,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
            SelectedValueTransport,
        };
        use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, ScalarType, ValueId};
        use std::sync::Arc;
        use target_vocabulary::ValueBinding;

        let machine = MachineId::new(1).expect("nonzero machine");
        let spill_slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: test_constraint(),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let make_operand =
            |operand: u16, reg: u32, access: register_model::RegisterOperandAccess| {
                SelectedOperand {
                    operand,
                    virtual_register: VirtualRegisterId(reg),
                    class: register_model::RegisterClassId(0),
                    access,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }
            };
        let mk_succ =
            |block: u32, edge: u32, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                block: SelectedBlockId(block),
                source_target: BlockId::new(u64::from(block + 1)).unwrap(),
                psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
                bindings,
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            };

        // Block 0 (entry): clobbering store to `spill_slot` -> jumps to Block 1
        // Block 1: has a block-start boundary AND a later clobbering store (inst 1) -> jumps to Block 2
        // Block 2: reloads `spill_slot` (inst 3)
        let mk_fn = |b1_has_clobber: bool| {
            let mut b1_insts = Vec::new();
            if b1_has_clobber {
                b1_insts.push(mk_inst(
                    1,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(spill_slot).into(),
                        byte_offset: 0,
                    },
                    vec![make_operand(
                        0,
                        1,
                        register_model::RegisterOperandAccess::Use,
                    )],
                ));
            }
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    machine,
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: spill_slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(spill_slot),
                    }],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![mk_inst(
                            0,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(spill_slot).into(),
                                byte_offset: 0,
                            },
                            vec![make_operand(
                                0,
                                0,
                                register_model::RegisterOperandAccess::Use,
                            )],
                        )],
                        terminator: SelectedTerminator::Jump {
                            instruction: mk_inst(10, SelectedInstructionKind::Jump, Vec::new()),
                            successor: mk_succ(1, 1, Vec::new()),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: b1_insts,
                        terminator: SelectedTerminator::Jump {
                            instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
                            successor: mk_succ(2, 2, Vec::new()),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![mk_inst(
                            3,
                            SelectedInstructionKind::Load64Frame {
                                slot: FrameStorageSlotId::Local(spill_slot).into(),
                                byte_offset: 0,
                            },
                            vec![make_operand(
                                0,
                                2,
                                register_model::RegisterOperandAccess::Def,
                            )],
                        )],
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                12,
                                SelectedInstructionKind::ReturnUnit,
                                Vec::new(),
                            ),
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    },
                ]),
            }
        };

        let clobbered = mk_fn(true);
        let mut verifier = SpillReloadVerifier::new(&clobbered);
        // The same predecessor is safe for the first victim and clobbered for the next.
        assert_eq!(
            verifier.verify(
                spill_slot,
                &[SelectedInstructionId(1)],
                &[1],
                &[(2, SelectedInstructionId(3))]
            ),
            Ok(())
        );
        // Block 1 has a block-start boundary AND a later clobber (inst 1): MUST fail!
        assert_eq!(
            verifier.verify(spill_slot, &[], &[1], &[(2, SelectedInstructionId(3))],),
            Err(PostAllocationInvariantError::ClobberedSpillReload {
                machine,
                slot: spill_slot,
                reload_instruction: SelectedInstructionId(3),
                clobbering_store: SelectedInstructionId(1),
            })
        );

        // Without the later clobber in Block 1, Block 1's block-start boundary cleanly
        // shields Block 2's reload from Block 0's earlier store.
        assert_eq!(
            SpillReloadVerifier::new(&mk_fn(false)).verify(
                spill_slot,
                &[],
                &[1],
                &[(2, SelectedInstructionId(3))],
            ),
            Ok(())
        );

        // Edge-binding propagation of a FrameAddress into a successor block's indirect store.
        let edge_addr_fn = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: spill_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(spill_slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        mk_inst(
                            0,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(spill_slot).into(),
                                byte_offset: 0,
                            },
                            vec![make_operand(
                                0,
                                0,
                                register_model::RegisterOperandAccess::Use,
                            )],
                        ),
                        mk_inst(
                            1,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(spill_slot).into(),
                                byte_offset: 0,
                            },
                            vec![make_operand(
                                0,
                                10,
                                register_model::RegisterOperandAccess::Def,
                            )],
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(10, SelectedInstructionKind::Jump, Vec::new()),
                        successor: mk_succ(
                            1,
                            1,
                            vec![SelectedValueBinding {
                                semantic: ValueBinding {
                                    argument: ValueId::new(1).unwrap(),
                                    parameter: ValueId::new(2).unwrap(),
                                    scalar_type: i64_ty,
                                },
                                transport: SelectedValueTransport::Registers {
                                    argument: VirtualRegisterId(10),
                                    parameter: VirtualRegisterId(11),
                                },
                            }],
                        ),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![
                        mk_inst(
                            2,
                            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                            vec![
                                make_operand(0, 11, register_model::RegisterOperandAccess::Use),
                                make_operand(1, 1, register_model::RegisterOperandAccess::Use),
                            ],
                        ),
                        mk_inst(
                            3,
                            SelectedInstructionKind::Load64Frame {
                                slot: FrameStorageSlotId::Local(spill_slot).into(),
                                byte_offset: 0,
                            },
                            vec![make_operand(
                                0,
                                2,
                                register_model::RegisterOperandAccess::Def,
                            )],
                        ),
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(11, SelectedInstructionKind::ReturnUnit, Vec::new()),
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ]),
        };

        assert_eq!(
            verify_spill_reload_not_clobbered(
                &edge_addr_fn,
                spill_slot,
                &[SelectedInstructionId(0)],
                &[(1, SelectedInstructionId(3))],
            ),
            Err(PostAllocationInvariantError::ClobberedSpillReload {
                machine,
                slot: spill_slot,
                reload_instruction: SelectedInstructionId(3),
                clobbering_store: SelectedInstructionId(2),
            })
        );
    }
}
