// Projects converged `ScopedValueRanges` into `SelectedValueRanges` for canonical single-def registers and verified CFG block refinements after post-selection passes finish.

use std::sync::Arc;

use legalized_operations::{LegalizedScalarFunction, LegalizedScalarTerminator};
use operation_evidence::value_ranges::{ProvedValueRanges, ValueRange};
use selected_instructions::{
    SelectedBlockId, SelectedBlockOrigin, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind, SelectedSuccessorRole,
    SelectedValueRanges, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, ScalarType, ValueId};

use super::ValueDefinitionTable;
use super::arithmetic::scoped_ranges::ScopedValueRanges;

#[derive(Default)]
pub(crate) struct FunctionSelectionTransport {
    pub(crate) selected_value_ranges: Option<Arc<SelectedValueRanges>>,
}

pub(crate) struct SelectedFunctionBundle {
    pub(crate) function: SelectedFunction,
    pub(crate) local_wide_features: Vec<target::X86FeatureSet>,
    pub(crate) transport: FunctionSelectionTransport,
}

#[derive(Default)]
pub(crate) struct SelectionFactTracking {
    pub(crate) canonical_registers: Vec<bool>, // Indexed by `VirtualRegisterId.0`; true only for finalized semantic defs, never raw pre-extension or scratch regs.
    pub(crate) disqualified_refinement_blocks: Vec<BlockId>, // Source blocks whose CFG origin was altered (e.g. promoted EdgeTransfer) and must not receive block refinements.
    pub(crate) folded_terminator_sources: Vec<(BlockId, BlockId)>, // Maps a host source block to the source block whose terminator was folded into it.
}

impl SelectionFactTracking {
    pub(crate) fn from_builder(
        definitions: &ValueDefinitionTable<(
            ValueId,
            VirtualRegisterId,
            operation_evidence::provenance::ValueDefinitionSite,
            semantic_vocabulary::ClosedScalarType,
        )>,
        selected: &SelectedFunction,
    ) -> Self {
        let register_count = selected.virtual_registers.len();
        let mut canonical_registers = vec![false; register_count];
        for (value_id, register_id, _, _) in definitions.iter() {
            let slot = register_id.0 as usize;
            if let Some(register) = selected.virtual_registers.get(slot)
                && register.id == register_id
                && register_semantic_source_value(register) == Some(value_id)
            {
                canonical_registers[slot] = true;
            }
        }
        // EntryParameter registers are canonical when entry normalization is
        // not required (or for 64-bit scalars); narrow/Boolean external ABI
        // entry parameters are filtered out transitively by the normalization
        // taint analysis in `project_function_selection_transport`.
        for (slot, register) in selected.virtual_registers.iter().enumerate() {
            if matches!(
                register.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
            ) {
                canonical_registers[slot] = true;
            }
        }
        Self {
            canonical_registers,
            disqualified_refinement_blocks: Vec::new(),
            folded_terminator_sources: Vec::new(),
        }
    }

    pub(crate) fn disqualify_refinement_block(&mut self, block_id: BlockId) {
        if !self.disqualified_refinement_blocks.contains(&block_id) {
            self.disqualified_refinement_blocks.push(block_id);
        }
    }

    pub(crate) fn record_folded_terminator_source(
        &mut self,
        host_source_block: BlockId,
        folded_source_block: BlockId,
    ) {
        let resolved_terminator_source = self.resolve_terminator_source(folded_source_block);
        if let Some((_, existing_target)) = self
            .folded_terminator_sources
            .iter_mut()
            .find(|(candidate_host, _)| *candidate_host == host_source_block)
        {
            *existing_target = resolved_terminator_source;
        } else {
            self.folded_terminator_sources
                .push((host_source_block, resolved_terminator_source));
        }
    }

    pub(crate) fn resolve_terminator_source(&self, block_id: BlockId) -> BlockId {
        self.folded_terminator_sources
            .iter()
            .find_map(|&(candidate_host, folded_target)| {
                (candidate_host == block_id).then_some(folded_target)
            })
            .unwrap_or(block_id)
    }
}

#[derive(Clone, Copy, Default)]
struct RegisterDefinitionSummary {
    entry_defined: bool, // True when defined at function entry or carrying a fixed entry view.
    instruction_def_count: u32, // Saturating count of instruction/terminator writes; must be 1 for InstructionResult regs.
    defining_instruction: Option<SelectedInstructionId>, // Last writing instruction; verified against `VirtualRegisterOrigin::InstructionResult`.
    edge_target_block: Option<SelectedBlockId>, // Target block of incoming edge writes; must match `BlockParameter.block`.
    multiple_edge_targets: bool, // Set if edge writes target more than one block, disqualifying single-def status.
}

#[derive(Clone, Copy)]
struct SelectedIncomingEdge {
    predecessor: SelectedBlockId,
    psi_edge: Option<EdgeId>,
    role: SelectedSuccessorRole,
    source_target: BlockId,
}

// Flat CSR of incoming edge arguments per virtual-register slot so canonical
// propagation can verify every predecessor binding without nested map lookups.
struct BlockParameterIncomingCsr {
    offsets: Vec<u32>, // Length `register_count + 1`; prefix sums into `arguments`.
    arguments: Vec<VirtualRegisterId>,
}

impl BlockParameterIncomingCsr {
    fn build(selected: &SelectedFunction, register_count: usize) -> Option<Self> {
        let mut offsets = vec![0u32; register_count + 1];
        for block in &selected.blocks {
            for successor in terminator_successors(&block.terminator) {
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        let slot = parameter.0 as usize;
                        if slot < register_count {
                            offsets[slot + 1] = offsets[slot + 1].checked_add(1)?;
                        }
                    }
                }
                if let Some(structural_case) = &successor.structural_case {
                    for payload in &structural_case.payloads {
                        if let SelectedCasePayloadTransport::Registers { parameter, .. } =
                            payload.transport
                        {
                            let slot = parameter.0 as usize;
                            if slot < register_count {
                                offsets[slot + 1] = offsets[slot + 1].checked_add(1)?;
                            }
                        }
                    }
                }
            }
        }
        let mut running = 0u32;
        for offset in &mut offsets[1..] {
            running = running.checked_add(*offset)?;
            *offset = running;
        }
        let mut cursors = offsets[..register_count].to_vec();
        let mut arguments = vec![VirtualRegisterId(0); running as usize];
        for block in &selected.blocks {
            for successor in terminator_successors(&block.terminator) {
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        let slot = parameter.0 as usize;
                        if slot < register_count {
                            let cursor = cursors[slot] as usize;
                            arguments[cursor] = argument;
                            cursors[slot] += 1;
                        }
                    }
                }
                if let Some(structural_case) = &successor.structural_case {
                    for payload in &structural_case.payloads {
                        if let SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } = payload.transport
                        {
                            let slot = parameter.0 as usize;
                            if slot < register_count {
                                let cursor = cursors[slot] as usize;
                                arguments[cursor] = argument;
                                cursors[slot] += 1;
                            }
                        }
                    }
                }
            }
        }
        Some(Self { offsets, arguments })
    }

    fn for_slot(&self, slot: usize) -> &[VirtualRegisterId] {
        let start = self.offsets[slot] as usize;
        let end = self.offsets[slot + 1] as usize;
        &self.arguments[start..end]
    }
}

struct SelectedPredecessorsCsr {
    offsets: Vec<u32>,
    edges: Vec<SelectedIncomingEdge>,
}

impl SelectedPredecessorsCsr {
    fn build(selected: &SelectedFunction, fallback_source_block: BlockId) -> Option<Self> {
        let block_count = selected.blocks.len();
        let mut offsets = vec![0u32; block_count + 1];
        for block in &selected.blocks {
            for successor in terminator_successors(&block.terminator) {
                let target = successor.block.0 as usize;
                if target < block_count {
                    offsets[target + 1] = offsets[target + 1].checked_add(1)?;
                }
            }
        }
        let mut running = 0u32;
        for offset in &mut offsets[1..] {
            running = running.checked_add(*offset)?;
            *offset = running;
        }
        if running == 0 {
            return Some(Self {
                offsets,
                edges: Vec::new(),
            });
        }
        let mut cursors = offsets[..block_count].to_vec();
        let placeholder = SelectedIncomingEdge {
            predecessor: SelectedBlockId(0),
            psi_edge: None,
            role: SelectedSuccessorRole::Semantic,
            source_target: fallback_source_block,
        };
        let mut edges = vec![placeholder; running as usize];
        for block in &selected.blocks {
            for successor in terminator_successors(&block.terminator) {
                let target = successor.block.0 as usize;
                if target < block_count {
                    let cursor = cursors[target] as usize;
                    edges[cursor] = SelectedIncomingEdge {
                        predecessor: block.id,
                        psi_edge: successor.psi_edge,
                        role: successor.role,
                        source_target: successor.source_target,
                    };
                    cursors[target] += 1;
                }
            }
        }
        Some(Self { offsets, edges })
    }

    fn get(&self, block_index: usize) -> Option<&[SelectedIncomingEdge]> {
        let start = *self.offsets.get(block_index)? as usize;
        let end = *self.offsets.get(block_index + 1)? as usize;
        Some(&self.edges[start..end])
    }
}

#[derive(Default)]
pub(crate) struct FactTransportScratch {
    definition_summaries: crate::graph_scratch::Slab<RegisterDefinitionSummary>,
    pre_trap_check_registers: crate::graph_scratch::Slab<bool>,
    trapping_reads: Vec<(VirtualRegisterId, ValueId, usize)>,
    unnormalized: crate::graph_scratch::Slab<bool>,
    taint_edges: crate::graph_scratch::Slab<(u32, u32)>,
    canonical: crate::graph_scratch::Slab<bool>,
    copy_edges: crate::graph_scratch::Slab<(u32, u32)>,
    param_edges: crate::graph_scratch::Slab<(u32, u32)>,
    remaining_incoming: crate::graph_scratch::Slab<u32>,
    immediate_ready: crate::graph_scratch::Slab<u32>,
    csr_offsets_a: crate::graph_scratch::Slab<u32>,
    csr_targets_a: crate::graph_scratch::Slab<u32>,
    csr_offsets_b: crate::graph_scratch::Slab<u32>,
    csr_targets_b: crate::graph_scratch::Slab<u32>,
    csr_cursors: crate::graph_scratch::Slab<u32>,
    worklist: crate::graph_scratch::Slab<u32>,
    single_def_registers: Vec<(VirtualRegisterId, ValueId)>,
    source_blocks: Vec<BlockId>,
    source_block_counts: Vec<(BlockId, u32)>,
    registers_by_value: Vec<(ValueId, VirtualRegisterId)>,
    block_slice_scratch: Vec<(VirtualRegisterId, ValueRange)>,
}

#[cfg(test)]
pub(crate) fn project_function_selection_transport(
    selected: &SelectedFunction,
    source: &crate::test_support::fixtures::FunctionFixture,
    scoped_ranges: &ScopedValueRanges,
    proved_value_ranges: &ProvedValueRanges,
    normalize_entry_integers: bool,
    tracking: &SelectionFactTracking,
) -> FunctionSelectionTransport {
    let mut scratch = FactTransportScratch::default();
    project_function_selection_transport_with_scratch(
        selected,
        crate::test_support::fixture_slab(source.clone()).header(),
        scoped_ranges,
        proved_value_ranges,
        normalize_entry_integers,
        tracking,
        &mut scratch,
    )
}

pub(crate) fn project_function_selection_transport_with_scratch(
    selected: &SelectedFunction,
    source: &LegalizedScalarFunction,
    scoped_ranges: &ScopedValueRanges,
    proved_value_ranges: &ProvedValueRanges,
    normalize_entry_integers: bool,
    tracking: &SelectionFactTracking,
    scratch: &mut FactTransportScratch,
) -> FunctionSelectionTransport {
    let register_count = selected.virtual_registers.len();
    let definition_summaries = scratch.definition_summaries.zeroed(register_count);
    let pre_trap_check_registers = scratch.pre_trap_check_registers.zeroed(register_count);

    for register in &selected.virtual_registers {
        let slot = register.id.0 as usize;
        if slot >= register_count {
            continue;
        }
        definition_summaries[slot].entry_defined =
            register.origin.is_entry_defined() || register.entry_fixed_view.is_some();
    }

    let trapping_reads = &mut scratch.trapping_reads;
    trapping_reads.clear();
    for block in &selected.blocks {
        let last_trapping_index = block
            .instructions
            .iter()
            .rposition(|inst| matches!(inst.kind, SelectedInstructionKind::TrappingInteger { .. }));
        trapping_reads.clear();
        if let Some(last_trapping) = last_trapping_index {
            for (later_index, later) in block.instructions[..=last_trapping].iter().enumerate() {
                if matches!(later.kind, SelectedInstructionKind::TrappingInteger { .. }) {
                    let values = later.provenance.values_slice();
                    if !values.is_empty() {
                        for operand in &later.operands {
                            if operand.access.reads() {
                                for &value in values {
                                    trapping_reads.push((
                                        operand.virtual_register,
                                        value,
                                        later_index,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            if trapping_reads.len() > 1 {
                trapping_reads
                    .sort_unstable_by_key(|&(reg, val, idx)| (reg, val, std::cmp::Reverse(idx)));
                trapping_reads.dedup_by_key(|entry| (entry.0, entry.1));
            }
        }
        for (instruction_index, instruction) in block.instructions.iter().enumerate() {
            for operand in &instruction.operands {
                if !operand.access.writes() {
                    continue;
                }
                let slot = operand.virtual_register.0 as usize;
                if slot < register_count {
                    definition_summaries[slot].instruction_def_count = definition_summaries[slot]
                        .instruction_def_count
                        .saturating_add(1);
                    definition_summaries[slot].defining_instruction = Some(instruction.id);

                    if !trapping_reads.is_empty()
                        && let Some(last_trapping) = last_trapping_index
                        && instruction_index < last_trapping
                        && let Some(register) = selected.virtual_register(operand.virtual_register)
                        && let VirtualRegisterOrigin::InstructionResult {
                            instruction: origin_instruction,
                            source_value,
                        } = register.origin
                        && origin_instruction == instruction.id
                        && trapping_reads
                            .binary_search_by_key(&(register.id, source_value), |&(reg, val, _)| {
                                (reg, val)
                            })
                            .ok()
                            .is_some_and(|pos| trapping_reads[pos].2 > instruction_index)
                    {
                        pre_trap_check_registers[slot] = true;
                    }
                }
            }
        }
        let terminator = terminator_instruction(&block.terminator);
        for operand in &terminator.operands {
            if !operand.access.writes() {
                continue;
            }
            let slot = operand.virtual_register.0 as usize;
            if slot < register_count {
                definition_summaries[slot].instruction_def_count = definition_summaries[slot]
                    .instruction_def_count
                    .saturating_add(1);
                definition_summaries[slot].defining_instruction = Some(terminator.id);
            }
        }
        for successor in terminator_successors(&block.terminator) {
            let target_block = successor.block;
            let mut record_edge_write = |parameter: VirtualRegisterId| {
                let slot = parameter.0 as usize;
                if slot < register_count {
                    let summary = &mut definition_summaries[slot];
                    match summary.edge_target_block {
                        None => summary.edge_target_block = Some(target_block),
                        Some(existing) if existing != target_block => {
                            summary.multiple_edge_targets = true;
                        }
                        Some(_) => {}
                    }
                }
            };
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                    record_edge_write(parameter);
                }
            }
            if let Some(structural_case) = &successor.structural_case {
                for payload in &structural_case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers { parameter, .. }
                        | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            record_edge_write(parameter);
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    let has_unnormalized = compute_unnormalized_entry_taint_into(
        selected,
        normalize_entry_integers,
        &mut scratch.unnormalized,
        &mut scratch.taint_edges,
        &mut scratch.csr_offsets_a,
        &mut scratch.csr_cursors,
        &mut scratch.csr_targets_a,
        &mut scratch.worklist,
    );

    propagate_canonical_registers_into(
        selected,
        definition_summaries,
        &tracking.canonical_registers,
        pre_trap_check_registers,
        &mut scratch.canonical,
        &mut scratch.copy_edges,
        &mut scratch.param_edges,
        &mut scratch.remaining_incoming,
        &mut scratch.immediate_ready,
        &mut scratch.csr_offsets_a,
        &mut scratch.csr_targets_a,
        &mut scratch.csr_offsets_b,
        &mut scratch.csr_targets_b,
        &mut scratch.csr_cursors,
        &mut scratch.worklist,
    );
    let unnormalized_registers: &[bool] = if has_unnormalized {
        &scratch.unnormalized
    } else {
        &[]
    };
    let canonical_registers: &[bool] = &scratch.canonical;

    let single_def_registers = &mut scratch.single_def_registers;
    single_def_registers.clear();
    let mut register_ranges: Vec<(VirtualRegisterId, ValueRange)> = Vec::new();

    for register in &selected.virtual_registers {
        let slot = register.id.0 as usize;
        if slot >= register_count {
            continue;
        }
        if !canonical_registers[slot] || pre_trap_check_registers[slot] {
            continue;
        }
        if has_unnormalized && unnormalized_registers[slot] {
            continue;
        }
        let summary = definition_summaries[slot];
        let Some(source_value) = verified_single_def_source_value(register, summary) else {
            continue;
        };
        single_def_registers.push((register.id, source_value));

        if !is_ranged_selected_scalar(register.scalar_type) {
            continue;
        }
        if let Some(proved_range) = scoped_ranges.def_range(source_value)
            && proved_range.min <= proved_range.max
        {
            register_ranges.push((register.id, proved_range));
        }
    }

    let selected_value_ranges = build_selected_value_ranges(
        selected,
        source,
        scoped_ranges,
        proved_value_ranges,
        register_ranges,
        single_def_registers,
        &tracking.disqualified_refinement_blocks,
        &mut scratch.source_blocks,
        &mut scratch.source_block_counts,
        &mut scratch.registers_by_value,
        &mut scratch.block_slice_scratch,
    );

    FunctionSelectionTransport {
        selected_value_ranges,
    }
}

fn register_semantic_source_value(register: &VirtualRegister) -> Option<ValueId> {
    match register.origin {
        VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. } => Some(source_value),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => None,
    }
}

fn build_u32_csr_into(
    node_count: usize,
    edges: &[(u32, u32)],
    offsets: &mut crate::graph_scratch::Slab<u32>,
    cursors: &mut crate::graph_scratch::Slab<u32>,
    targets: &mut crate::graph_scratch::Slab<u32>,
) {
    offsets.reset();
    targets.reset();
    if edges.is_empty() {
        return;
    }
    let offsets_slice = offsets.zeroed(node_count + 1);
    for &(source, _) in edges {
        offsets_slice[source as usize + 1] += 1;
    }
    let mut running = 0u32;
    for offset in &mut offsets_slice[1..] {
        running += *offset;
        *offset = running;
    }
    let cursors_slice = cursors.zeroed(node_count);
    cursors_slice.copy_from_slice(&offsets_slice[..node_count]);
    let targets_slice = targets.zeroed(edges.len());
    for &(source, destination) in edges {
        let slot = source as usize;
        let write_index = cursors_slice[slot] as usize;
        targets_slice[write_index] = destination;
        cursors_slice[slot] = (write_index + 1) as u32;
    }
}

fn compute_unnormalized_entry_taint_into(
    selected: &SelectedFunction,
    normalize_entry_integers: bool,
    unnormalized_slab: &mut crate::graph_scratch::Slab<bool>,
    edges: &mut crate::graph_scratch::Slab<(u32, u32)>,
    offsets: &mut crate::graph_scratch::Slab<u32>,
    cursors: &mut crate::graph_scratch::Slab<u32>,
    targets: &mut crate::graph_scratch::Slab<u32>,
    worklist: &mut crate::graph_scratch::Slab<u32>,
) -> bool {
    if !normalize_entry_integers {
        return false;
    }
    let register_count = selected.virtual_registers.len();
    let mut has_tainted_seed = false;
    for register in &selected.virtual_registers {
        let slot = register.id.0 as usize;
        if slot < register_count
            && matches!(
                register.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
            )
            && is_narrow_or_boolean_entry_scalar(register.scalar_type)
        {
            has_tainted_seed = true;
            break;
        }
    }
    if !has_tainted_seed {
        return false;
    }
    let unnormalized = unnormalized_slab.zeroed(register_count);
    for register in &selected.virtual_registers {
        let slot = register.id.0 as usize;
        if slot < register_count
            && matches!(
                register.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
            )
            && is_narrow_or_boolean_entry_scalar(register.scalar_type)
        {
            unnormalized[slot] = true;
        }
    }

    edges.reset();
    for block in &selected.blocks {
        let terminator = terminator_instruction(&block.terminator);
        for instruction in block.instructions.iter().chain(std::iter::once(terminator)) {
            if instruction_strictly_normalizes_narrow_scalar(instruction, selected) {
                continue;
            }
            for read_operand in &instruction.operands {
                if !read_operand.access.reads() {
                    continue;
                }
                let src_slot = read_operand.virtual_register.0 as usize;
                if src_slot >= register_count {
                    continue;
                }
                for write_operand in &instruction.operands {
                    if !write_operand.access.writes() {
                        continue;
                    }
                    let dst_slot = write_operand.virtual_register.0 as usize;
                    if dst_slot < register_count && src_slot != dst_slot && !unnormalized[dst_slot]
                    {
                        edges.push((src_slot as u32, dst_slot as u32));
                    }
                }
            }
        }
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    let arg_slot = argument.0 as usize;
                    let param_slot = parameter.0 as usize;
                    if arg_slot < register_count
                        && param_slot < register_count
                        && arg_slot != param_slot
                        && !unnormalized[param_slot]
                    {
                        edges.push((arg_slot as u32, param_slot as u32));
                    }
                }
            }
            if let Some(structural_case) = &successor.structural_case {
                for payload in &structural_case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        let arg_slot = argument.0 as usize;
                        let param_slot = parameter.0 as usize;
                        if arg_slot < register_count
                            && param_slot < register_count
                            && arg_slot != param_slot
                            && !unnormalized[param_slot]
                        {
                            edges.push((arg_slot as u32, param_slot as u32));
                        }
                    }
                }
            }
        }
    }

    build_u32_csr_into(register_count, edges, offsets, cursors, targets);
    if !targets.is_empty() {
        worklist.reset();
        for (slot, &is_tainted) in unnormalized.iter().enumerate() {
            if is_tainted && offsets[slot] < offsets[slot + 1] {
                worklist.push(slot as u32);
            }
        }
        while let Some(source_slot) = worklist.pop() {
            let start = offsets[source_slot as usize] as usize;
            let end = offsets[source_slot as usize + 1] as usize;
            for &destination_slot in &targets[start..end] {
                let dst_index = destination_slot as usize;
                if !unnormalized[dst_index] {
                    unnormalized[dst_index] = true;
                    if offsets[dst_index] < offsets[dst_index + 1] {
                        worklist.push(destination_slot);
                    }
                }
            }
        }
    }

    true
}

#[allow(clippy::too_many_arguments)]
fn propagate_canonical_registers_into(
    selected: &SelectedFunction,
    definition_summaries: &[RegisterDefinitionSummary],
    seeded_canonical: &[bool],
    pre_trap_check_registers: &[bool],
    canonical_slab: &mut crate::graph_scratch::Slab<bool>,
    copy_edges: &mut crate::graph_scratch::Slab<(u32, u32)>,
    param_edges: &mut crate::graph_scratch::Slab<(u32, u32)>,
    remaining_incoming: &mut crate::graph_scratch::Slab<u32>,
    immediate_ready: &mut crate::graph_scratch::Slab<u32>,
    copy_offsets: &mut crate::graph_scratch::Slab<u32>,
    copy_targets: &mut crate::graph_scratch::Slab<u32>,
    param_offsets: &mut crate::graph_scratch::Slab<u32>,
    param_targets: &mut crate::graph_scratch::Slab<u32>,
    csr_cursors: &mut crate::graph_scratch::Slab<u32>,
    worklist: &mut crate::graph_scratch::Slab<u32>,
) {
    let register_count = selected.virtual_registers.len();
    let canonical = canonical_slab.zeroed(register_count);
    for (slot, &is_canonical) in seeded_canonical.iter().enumerate().take(register_count) {
        if is_canonical && !pre_trap_check_registers[slot] {
            canonical[slot] = true;
        }
    }

    // Collect incoming edge arguments for BlockParameter registers that are not
    // yet canonical so we can verify whether every incoming argument is
    // canonical for the exact same semantic `source_value`.
    let has_non_canonical_block_parameter = selected.virtual_registers.iter().any(|register| {
        let slot = register.id.0 as usize;
        slot < register_count
            && !canonical[slot]
            && matches!(
                register.origin,
                VirtualRegisterOrigin::BlockParameter { .. }
            )
    });
    let block_parameter_incoming = if has_non_canonical_block_parameter {
        BlockParameterIncomingCsr::build(selected, register_count)
    } else {
        None
    };

    copy_edges.reset();
    for block in &selected.blocks {
        for instruction in &block.instructions {
            if instruction.kind != SelectedInstructionKind::CopyI64 {
                continue;
            }
            let [read, write] = &instruction.operands[..] else {
                continue;
            };
            if !read.access.reads()
                || read.access.writes()
                || !write.access.writes()
                || write.access.reads()
                || read.class != write.class
            {
                continue;
            }
            let source_slot = read.virtual_register.0 as usize;
            let destination_slot = write.virtual_register.0 as usize;
            if source_slot >= register_count
                || destination_slot >= register_count
                || canonical[destination_slot]
                || pre_trap_check_registers[destination_slot]
            {
                continue;
            }
            let Some(source_register) = selected.virtual_register(read.virtual_register) else {
                continue;
            };
            let Some(destination_register) = selected.virtual_register(write.virtual_register)
            else {
                continue;
            };
            if source_register.class != destination_register.class
                || source_register.scalar_type != destination_register.scalar_type
            {
                continue;
            }
            let Some(destination_value) = verified_single_def_source_value(
                destination_register,
                definition_summaries[destination_slot],
            ) else {
                continue;
            };
            if register_semantic_source_value(source_register) == Some(destination_value) {
                copy_edges.push((source_slot as u32, destination_slot as u32));
            }
        }
    }

    param_edges.reset();
    remaining_incoming.reset();
    immediate_ready.reset();
    if let Some(incoming_csr) = &block_parameter_incoming {
        for register in &selected.virtual_registers {
            let slot = register.id.0 as usize;
            if slot >= register_count || canonical[slot] {
                continue;
            }
            let VirtualRegisterOrigin::BlockParameter { source_value, .. } = register.origin else {
                continue;
            };
            if verified_single_def_source_value(register, definition_summaries[slot]).is_none() {
                continue;
            }
            let incoming = incoming_csr.for_slot(slot);
            if incoming.is_empty() {
                continue;
            }
            let all_incoming_match = incoming.iter().all(|&argument| {
                let argument_slot = argument.0 as usize;
                argument_slot < register_count
                    && selected
                        .virtual_register(argument)
                        .is_some_and(|argument_register| {
                            argument_register.scalar_type == register.scalar_type
                                && register_semantic_source_value(argument_register)
                                    == Some(source_value)
                        })
            });
            if !all_incoming_match {
                continue;
            }
            let mut missing = 0u32;
            for &argument in incoming {
                let argument_slot = argument.0 as usize;
                if !canonical[argument_slot] {
                    param_edges.push((argument_slot as u32, slot as u32));
                    missing += 1;
                }
            }
            if missing == 0 {
                immediate_ready.push(slot as u32);
            } else {
                if remaining_incoming.is_empty() {
                    remaining_incoming.resize(register_count, 0);
                }
                remaining_incoming[slot] = missing;
            }
        }
    }

    if copy_edges.is_empty() && param_edges.is_empty() && immediate_ready.is_empty() {
        return;
    }

    build_u32_csr_into(
        register_count,
        copy_edges,
        copy_offsets,
        csr_cursors,
        copy_targets,
    );
    build_u32_csr_into(
        register_count,
        param_edges,
        param_offsets,
        csr_cursors,
        param_targets,
    );
    worklist.reset();
    for (slot, &is_canonical) in canonical.iter().enumerate() {
        if is_canonical && !copy_targets.is_empty() && copy_offsets[slot] < copy_offsets[slot + 1] {
            worklist.push(slot as u32);
        }
    }
    for &slot in immediate_ready.iter() {
        let index = slot as usize;
        if !canonical[index] {
            canonical[index] = true;
            worklist.push(slot);
        }
    }
    while let Some(source_slot) = worklist.pop() {
        let src_index = source_slot as usize;
        if !copy_targets.is_empty() {
            let start = copy_offsets[src_index] as usize;
            let end = copy_offsets[src_index + 1] as usize;
            for &destination_slot in &copy_targets[start..end] {
                let dst_index = destination_slot as usize;
                if !canonical[dst_index] {
                    canonical[dst_index] = true;
                    worklist.push(destination_slot);
                }
            }
        }
        if !param_targets.is_empty() {
            let start = param_offsets[src_index] as usize;
            let end = param_offsets[src_index + 1] as usize;
            for &param_slot in &param_targets[start..end] {
                let param_index = param_slot as usize;
                if remaining_incoming[param_index] > 0 {
                    remaining_incoming[param_index] -= 1;
                    if remaining_incoming[param_index] == 0 && !canonical[param_index] {
                        canonical[param_index] = true;
                        worklist.push(param_slot);
                    }
                }
            }
        }
    }
}

// Fail closed on any non-64-bit scalar (including non-integer types) so raw
// external ABI inputs never inherit a range before an explicit extension runs.
fn is_narrow_or_boolean_entry_scalar(scalar_type: ScalarType) -> bool {
    match scalar_type {
        ScalarType::Integer(integer_type) => !matches!(integer_type.bits(), Some(64)),
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => true,
        ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => true,
    }
}

fn is_ranged_selected_scalar(scalar_type: ScalarType) -> bool {
    match scalar_type {
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => true,
        ScalarType::Integer(integer_type) => integer_type.bits().is_some_and(|bits| bits <= 64),
        ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => false,
    }
}

fn instruction_strictly_normalizes_narrow_scalar(
    instruction: &SelectedInstruction,
    selected: &SelectedFunction,
) -> bool {
    let [read, write] = &instruction.operands[..] else {
        return false;
    };
    if !read.access.reads()
        || read.access.writes()
        || !write.access.writes()
        || write.access.reads()
        || read.class != write.class
    {
        return false;
    }
    let Some(source_register) = selected.virtual_register(read.virtual_register) else {
        return false;
    };
    let Some(destination_register) = selected.virtual_register(write.virtual_register) else {
        return false;
    };
    if source_register.class != destination_register.class
        || source_register.scalar_type != destination_register.scalar_type
    {
        return false;
    }
    // A folded AND on an ABI input discards unspecified upper bits just
    // like an extension when the entire mask fits the nonnegative carrier.
    // Do not clear taint after arbitrary arithmetic (e.g. a right shift
    // could already have moved an unspecified bit into the low word).
    if matches!(
        source_register.origin,
        VirtualRegisterOrigin::EntryParameter { .. }
    ) && let ScalarType::Integer(integer) = source_register.scalar_type
        && let Some(bits) = integer.bits()
        && (1..64).contains(&bits)
    {
        let magnitude_bits = bits - u16::from(integer.sign() == IntegerSign::Signed);
        if let SelectedInstructionKind::BitwiseAndI64Mask { width } = instruction.kind {
            return width > 0 && u16::from(width) <= magnitude_bits;
        }
        if let SelectedInstructionKind::BitwiseAndI64Immediate { mask } = instruction.kind {
            return 64 - mask.leading_zeros() <= u32::from(magnitude_bits);
        }
    }
    instruction_normalizes_narrow_scalar(instruction, source_register.scalar_type)
}

fn instruction_normalizes_narrow_scalar(
    instruction: &SelectedInstruction,
    source_scalar_type: ScalarType,
) -> bool {
    match (source_scalar_type, &instruction.kind) {
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            SelectedInstructionKind::ZeroExtendU8,
        ) => true,
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            SelectedInstructionKind::ExtendIntegerWord(extension),
        ) => !extension.is_signed() && extension.bits() == 8,
        (ScalarType::Integer(integer_type), kind) => {
            match (integer_type.sign(), integer_type.bits(), kind) {
                (IntegerSign::Signed, Some(8), SelectedInstructionKind::SignExtendI8)
                | (IntegerSign::Signed, Some(16), SelectedInstructionKind::SignExtendI16)
                | (IntegerSign::Signed, Some(32), SelectedInstructionKind::SignExtendI32)
                | (IntegerSign::Unsigned, Some(8), SelectedInstructionKind::ZeroExtendU8)
                | (IntegerSign::Unsigned, Some(16), SelectedInstructionKind::ZeroExtendU16)
                | (IntegerSign::Unsigned, Some(32), SelectedInstructionKind::ZeroExtendU32) => true,
                (sign, Some(bits), SelectedInstructionKind::ExtendIntegerWord(extension)) => {
                    extension.is_signed() == (sign == IntegerSign::Signed)
                        && u16::from(extension.bits()) == bits
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn verified_single_def_source_value(
    register: &VirtualRegister,
    summary: RegisterDefinitionSummary,
) -> Option<ValueId> {
    match register.origin {
        VirtualRegisterOrigin::EntryParameter { source_value, .. } => {
            if !summary.entry_defined
                || summary.instruction_def_count != 0
                || summary.edge_target_block.is_some()
            {
                return None;
            }
            Some(source_value)
        }
        VirtualRegisterOrigin::BlockParameter {
            source_value,
            block,
            ..
        } => {
            if summary.entry_defined
                || summary.instruction_def_count != 0
                || summary.multiple_edge_targets
                || summary.edge_target_block != Some(block)
            {
                return None;
            }
            Some(source_value)
        }
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        } => {
            if summary.entry_defined
                || summary.instruction_def_count != 1
                || summary.defining_instruction != Some(instruction)
                || summary.edge_target_block.is_some()
            {
                return None;
            }
            Some(source_value)
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => None,
    }
}

fn collect_sorted_source_edges(
    source: &LegalizedScalarFunction,
) -> Vec<(BlockId, EdgeId, BlockId)> {
    let mut edges = Vec::new();
    for block in &source.blocks {
        match &block.terminator {
            LegalizedScalarTerminator::Jump { successor, .. } => {
                edges.push((block.id, successor.edge, successor.target));
            }
            LegalizedScalarTerminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                edges.push((block.id, when_true.edge, when_true.target));
                edges.push((block.id, when_false.edge, when_false.target));
            }
            LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                for case in cases.iter() {
                    edges.push((block.id, case.edge, case.target));
                }
            }
            LegalizedScalarTerminator::EliminateEmpty { .. }
            | LegalizedScalarTerminator::InvokeNoNormal { .. }
            | LegalizedScalarTerminator::ExternalCompletion { .. }
            | LegalizedScalarTerminator::Crash { .. }
            | LegalizedScalarTerminator::PrivilegeExit { .. }
            | LegalizedScalarTerminator::Return(_)
            | LegalizedScalarTerminator::ReturnCleanup { .. } => {}
        }
    }
    if edges.len() > 1 {
        edges.sort_unstable();
        edges.dedup();
    }
    edges
}

fn source_block_is_unique_and_undisqualified(
    source_block_id: BlockId,
    source_block_counts: &[(BlockId, u32)],
    disqualified_blocks: &[BlockId],
) -> bool {
    if disqualified_blocks.binary_search(&source_block_id).is_ok() {
        return false;
    }
    source_block_counts
        .binary_search_by_key(&source_block_id, |(candidate, _)| *candidate)
        .ok()
        .is_some_and(|position| source_block_counts[position].1 == 1)
}

// Block refinements proved on the source CFG only remain sound on a selected
// block when it is the unique, undisqualified image of `source_block_id` and
// every incoming selected edge (directly or through a single EdgeTransfer
// bridge) corresponds to an actual source edge into `source_block_id`.
fn block_refinement_cfg_is_sound(
    selected: &SelectedFunction,
    source: &LegalizedScalarFunction,
    block_id: SelectedBlockId,
    source_block_id: BlockId,
    source_block_counts: &[(BlockId, u32)],
    disqualified_blocks: &[BlockId],
    source_edges: &[(BlockId, EdgeId, BlockId)],
    selected_predecessors: &SelectedPredecessorsCsr,
) -> bool {
    if !source_block_is_unique_and_undisqualified(
        source_block_id,
        source_block_counts,
        disqualified_blocks,
    ) {
        return false;
    }
    let is_selected_entry = block_id == selected.entry_block;
    let is_source_entry = source_block_id == source.entry_block;
    if is_selected_entry != is_source_entry {
        return false;
    }
    let Some(incoming_edges) = selected_predecessors.get(block_id.0 as usize) else {
        return false;
    };
    if !is_selected_entry && incoming_edges.is_empty() {
        return false;
    }
    for &incoming in incoming_edges {
        if incoming.source_target != source_block_id {
            return false;
        }
        let Some(predecessor_block) = selected.blocks.get(incoming.predecessor.0 as usize) else {
            return false;
        };
        match predecessor_block.origin {
            SelectedBlockOrigin::Source(predecessor_source_block) => {
                if incoming.role != SelectedSuccessorRole::Semantic {
                    return false;
                }
                if !source_block_is_unique_and_undisqualified(
                    predecessor_source_block,
                    source_block_counts,
                    disqualified_blocks,
                ) {
                    return false;
                }
                let Some(edge_id) = incoming.psi_edge else {
                    return false;
                };
                if source_edges
                    .binary_search(&(predecessor_source_block, edge_id, source_block_id))
                    .is_err()
                {
                    return false;
                }
            }
            SelectedBlockOrigin::EdgeTransfer { edge, target } => {
                if target != source_block_id
                    || incoming.role != SelectedSuccessorRole::EdgeTransferContinuation
                {
                    return false;
                }
                let Some(transfer_predecessors) =
                    selected_predecessors.get(predecessor_block.id.0 as usize)
                else {
                    return false;
                };
                let [grandparent_incoming] = transfer_predecessors else {
                    return false;
                };
                if grandparent_incoming.role != SelectedSuccessorRole::Semantic
                    || grandparent_incoming.source_target != source_block_id
                    || grandparent_incoming.psi_edge != Some(edge)
                {
                    return false;
                }
                let Some(grandparent_block) = selected
                    .blocks
                    .get(grandparent_incoming.predecessor.0 as usize)
                else {
                    return false;
                };
                let SelectedBlockOrigin::Source(grandparent_source_block) =
                    grandparent_block.origin
                else {
                    return false;
                };
                if !source_block_is_unique_and_undisqualified(
                    grandparent_source_block,
                    source_block_counts,
                    disqualified_blocks,
                ) {
                    return false;
                }
                if source_edges
                    .binary_search(&(grandparent_source_block, edge, source_block_id))
                    .is_err()
                {
                    return false;
                }
            }
            SelectedBlockOrigin::Operation { .. } | SelectedBlockOrigin::CaseDispatch { .. } => {
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn build_selected_value_ranges(
    selected: &SelectedFunction,
    source: &LegalizedScalarFunction,
    scoped_ranges: &ScopedValueRanges,
    proved_value_ranges: &ProvedValueRanges,
    register_ranges: Vec<(VirtualRegisterId, ValueRange)>,
    single_def_registers: &[(VirtualRegisterId, ValueId)],
    disqualified_refinement_blocks: &[BlockId],
    source_blocks: &mut Vec<BlockId>,
    source_block_counts: &mut Vec<(BlockId, u32)>,
    registers_by_value: &mut Vec<(ValueId, VirtualRegisterId)>,
    block_slice_scratch: &mut Vec<(VirtualRegisterId, ValueRange)>,
) -> Option<Arc<SelectedValueRanges>> {
    let mut block_offsets = Vec::new();
    let mut block_entries = Vec::new();
    let mut orders = Vec::new();
    let source_orders = if source.machine == selected.machine && single_def_registers.len() >= 2 {
        scoped_ranges.block_orders(source.machine, proved_value_ranges)
    } else {
        Vec::new()
    };

    if (scoped_ranges.has_block_refinements() || !source_orders.is_empty())
        && !single_def_registers.is_empty()
        && let Some(selected_predecessors) =
            SelectedPredecessorsCsr::build(selected, source.entry_block)
    {
        source_blocks.clear();
        source_blocks.extend(
            selected
                .blocks
                .iter()
                .filter_map(|block| match block.origin {
                    SelectedBlockOrigin::Source(source_block_id) => Some(source_block_id),
                    SelectedBlockOrigin::Operation { .. }
                    | SelectedBlockOrigin::CaseDispatch { .. }
                    | SelectedBlockOrigin::EdgeTransfer { .. } => None,
                }),
        );
        source_blocks.sort_unstable();
        source_block_counts.clear();
        for &source_block_id in source_blocks.iter() {
            if let Some(last) = source_block_counts
                .last_mut()
                .filter(|(candidate, _)| *candidate == source_block_id)
            {
                last.1 = last.1.saturating_add(1);
            } else {
                source_block_counts.push((source_block_id, 1));
            }
        }

        let mut disqualified_blocks = disqualified_refinement_blocks.to_vec();
        if disqualified_blocks.len() > 1 {
            disqualified_blocks.sort_unstable();
            disqualified_blocks.dedup();
        }
        let source_edges = collect_sorted_source_edges(source);

        registers_by_value.clear();
        registers_by_value.extend(single_def_registers.iter().filter_map(
            |&(register_id, source_value)| {
                let register = selected.virtual_register(register_id)?;
                is_ranged_selected_scalar(register.scalar_type)
                    .then_some((source_value, register_id))
            },
        ));
        registers_by_value.sort_unstable();
        // A parameter can have both its ABI register and a working copy.
        // Both passed the canonical, single-definition and normalization
        // checks. Keep the relation when either survives copy removal, but
        // never expand arbitrary alias sets into a Cartesian product.
        let order_registers = |value| {
            let start = registers_by_value.partition_point(|row| row.0 < value);
            let tail = &registers_by_value[start..];
            let candidates = &tail[..tail.partition_point(|row| row.0 == value)];
            match candidates {
                [_] => candidates,
                [(_, first), (_, second)] => {
                    let first = &selected.virtual_registers[first.0 as usize];
                    let second = &selected.virtual_registers[second.0 as usize];
                    if first.scalar_type == second.scalar_type
                        && first.class == second.class
                        && matches!(first.origin, VirtualRegisterOrigin::EntryParameter { .. })
                        && matches!(
                            second.origin,
                            VirtualRegisterOrigin::InstructionResult { .. }
                        )
                    {
                        candidates
                    } else {
                        &[]
                    }
                }
                _ => &[],
            }
        };

        let mut offsets_scratch: Vec<u32> = Vec::with_capacity(selected.blocks.len() + 1);
        block_slice_scratch.clear();
        let mut overflowed_offsets = false;

        for block in &selected.blocks {
            let Ok(start_offset) = u32::try_from(block_entries.len()) else {
                overflowed_offsets = true;
                break;
            };
            offsets_scratch.push(start_offset);
            block_slice_scratch.clear();

            if let SelectedBlockOrigin::Source(source_block_id) = block.origin
                && block_refinement_cfg_is_sound(
                    selected,
                    source,
                    block.id,
                    source_block_id,
                    source_block_counts,
                    &disqualified_blocks,
                    &source_edges,
                    &selected_predecessors,
                )
                && let Some(source_block_index) = source.block_index(source_block_id)
            {
                let start = source_orders.partition_point(|row| row.0 < source_block_index);
                for &(_, left, right, order) in source_orders[start..]
                    .iter()
                    .take_while(|row| row.0 == source_block_index)
                {
                    let right_registers = order_registers(right);
                    for &(_, left_register) in order_registers(left) {
                        for &(_, right_register) in right_registers {
                            orders.push((block.id, left_register, right_register, order));
                        }
                    }
                }
                for &(source_value, refined_range) in
                    scoped_ranges.block_refinements(source_block_index)
                {
                    if refined_range.min > refined_range.max {
                        continue;
                    }
                    let start_index = registers_by_value
                        .partition_point(|(candidate, _)| *candidate < source_value);
                    for &(candidate_value, register_id) in &registers_by_value[start_index..] {
                        if candidate_value != source_value {
                            break;
                        }
                        let already_equal = register_ranges
                            .binary_search_by_key(&register_id, |(candidate, _)| *candidate)
                            .ok()
                            .is_some_and(|position| register_ranges[position].1 == refined_range);
                        if !already_equal {
                            block_slice_scratch.push((register_id, refined_range));
                        }
                    }
                }
            }

            if block_slice_scratch.len() > 1 {
                block_slice_scratch.sort_unstable_by_key(|(register_id, _)| *register_id);
                let mut write_index = 0usize;
                for read_index in 0..block_slice_scratch.len() {
                    let entry = block_slice_scratch[read_index];
                    if write_index > 0 && block_slice_scratch[write_index - 1].0 == entry.0 {
                        if let Some(intersected) =
                            block_slice_scratch[write_index - 1].1.intersect(entry.1)
                        {
                            block_slice_scratch[write_index - 1].1 = intersected;
                        }
                    } else {
                        block_slice_scratch[write_index] = entry;
                        write_index += 1;
                    }
                }
                block_slice_scratch.truncate(write_index);
            }
            block_entries.extend_from_slice(block_slice_scratch);
        }

        if !overflowed_offsets && (!block_entries.is_empty() || !orders.is_empty()) {
            if let Ok(end_offset) = u32::try_from(block_entries.len()) {
                offsets_scratch.push(end_offset);
                block_offsets = offsets_scratch;
            } else {
                block_entries.clear();
            }
        } else {
            block_entries.clear();
        }
    }

    if block_offsets.is_empty() {
        orders.clear();
    }
    if register_ranges.is_empty() && block_entries.is_empty() && orders.is_empty() {
        return None;
    }
    let mut ranges = SelectedValueRanges {
        register_ranges: register_ranges.into(),
        block_offsets: block_offsets.into(),
        block_entries: block_entries.into(),
    };
    if !orders.is_empty() {
        ranges.set_order(
            selected_instructions::value_ranges::SelectedValueOrder::from_entries(orders),
        );
    }
    (!ranges.is_empty()).then(|| Arc::new(ranges))
}

#[cfg(test)]
mod tests {
    use crate::test_support::fixtures::{BlockFixture, FunctionFixture};

    use super::*;
    use legalized_operations::{
        LegalizedScalarComparison, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
        LegalizedScalarReturn, LegalizedScalarReturnValue, LegalizedScalarSuccessor,
        LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::fact_transport::{
        EntryContractRangeProvenance, NativeFactTransportBuilder,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use operation_evidence::value_ranges::MachineValueRanges;
    use operation_operands::values::ValueBinding;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SaturatingCarrier, SelectedBlock, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedOperand, SelectedSuccessor, SelectedTerminator, SelectedValueBinding, TrappingForm,
        TrappingOperation, VirtualRegister, verify_selected_function_value_ranges,
    };
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, ContractId, EdgeId, IntegerType, IntegerValue,
        MachineId, ObligationId, OperationId,
    };
    use target_vocabulary::TerminalPsiProvenance;

    fn narrow_u8_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap())
    }

    fn narrow_i8_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap())
    }

    fn wide_u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn closed_u8_integer() -> ClosedIntegerType {
        ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap()
    }

    fn closed_u8_type() -> ClosedScalarType {
        ClosedScalarType::Integer(closed_u8_integer())
    }

    fn closed_i8_integer() -> ClosedIntegerType {
        ClosedIntegerType::new(IntegerSign::Signed, 8).unwrap()
    }

    fn closed_i8_type() -> ClosedScalarType {
        ClosedScalarType::Integer(closed_i8_integer())
    }

    fn closed_u64_integer() -> ClosedIntegerType {
        ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn closed_u64_type() -> ClosedScalarType {
        ClosedScalarType::Integer(closed_u64_integer())
    }

    fn tracking_with_canonical(
        register_count: usize,
        canonical_ids: &[u32],
    ) -> SelectionFactTracking {
        let mut canonical_registers = vec![false; register_count];
        for &register_id in canonical_ids {
            canonical_registers[register_id as usize] = true;
        }
        SelectionFactTracking {
            canonical_registers,
            disqualified_refinement_blocks: Vec::new(),
            folded_terminator_sources: Vec::new(),
        }
    }

    fn minimal_legalized_source(machine: MachineId, parameter_value: ValueId) -> FunctionFixture {
        integer_parameter_source(machine, parameter_value, closed_u8_integer())
    }

    fn integer_parameter_source(
        machine: MachineId,
        parameter_value: ValueId,
        integer: ClosedIntegerType,
    ) -> FunctionFixture {
        let parameter_shape = calling_conventions::ValueShape::for_closed_integer(integer).unwrap();
        let call_plan = calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::SystemVAMD64,
            &calling_conventions::CallSignature {
                parameters: vec![parameter_shape],
                result: None,
            },
        )
        .unwrap();
        let parameter_placement = call_plan.parameters[0].clone();
        FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: parameter_value,
                scalar_type: ClosedScalarType::Integer(integer),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: parameter_placement,
            }],
            structural: None,
            entry_block: BlockId::new(1).unwrap(),
            blocks: vec![BlockFixture {
                id: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: Vec::new(),
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        }
    }

    fn operand_use(operand: u16, register: VirtualRegisterId) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: register,
            access: RegisterOperandAccess::Use,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn operand_def(operand: u16, register: VirtualRegisterId) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: register,
            access: RegisterOperandAccess::Def,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn unit_return_instruction(id: u32) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: RegisterConstraintKey::instruction(2),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn build_selected_function(
        machine: MachineId,
        virtual_registers: Vec<VirtualRegister>,
        blocks: Vec<SelectedBlock>,
    ) -> SelectedFunction {
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine,
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(blocks),
        }
    }

    fn build_narrow_entry_selected_function(
        machine: MachineId,
        parameter_value: ValueId,
        extension_kind: SelectedInstructionKind,
        fused_provenance: SelectedInstructionProvenance,
    ) -> SelectedFunction {
        let u8_scalar = narrow_u8_type();
        let entry_register = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: u8_scalar,
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: parameter_value,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let derived_register = VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: u8_scalar,
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: parameter_value,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let conversion_instruction = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: extension_kind,
            constraint: RegisterConstraintKey::instruction(1),
            operands: (vec![
                operand_use(0, VirtualRegisterId(0)),
                operand_def(1, VirtualRegisterId(1)),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: fused_provenance,
        };
        build_selected_function(
            machine,
            vec![entry_register, derived_register],
            vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![conversion_instruction],
                terminator: SelectedTerminator::Return {
                    instruction: unit_return_instruction(1),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }],
        )
    }

    #[test]
    fn folded_bitwise_and_shift_inputs_keep_their_scoped_ranges_after_selection() {
        use LegalizedScalarInstructionKind as Scalar;
        use SelectedInstructionKind as Kind;
        let machine = MachineId::new(1).unwrap();
        let input = ValueId::new(1).unwrap();
        let literal = ValueId::new(2).unwrap();
        let result = ValueId::new(3).unwrap();
        let check = |integer: ClosedIntegerType,
                     bounds: Option<ValueRange>,
                     constant: u64,
                     operation,
                     selected_kind,
                     external,
                     expected| {
            let mut source = integer_parameter_source(machine, input, integer);
            let scalar_type = ClosedScalarType::Integer(integer);
            let constant = match integer.sign() {
                IntegerSign::Signed => IntegerValue::Signed(constant.into()),
                IntegerSign::Unsigned => IntegerValue::Unsigned(constant.into()),
            };
            let block = source.entry_block;
            let define = |node: u32, value, kind| LegalizedScalarInstruction {
                operation: OperationId::new(u64::from(node) + 1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value,
                    scalar_type,
                    definition_site: ValueDefinitionSite::Node { block, node },
                }),
                kind,
                work: Default::default(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: Default::default(),
            };
            source.blocks[0].instructions = vec![
                define(0, literal, Scalar::Constant(constant)),
                define(1, result, operation),
            ];
            let proved = ProvedValueRanges::from_entries(vec![(
                machine,
                MachineValueRanges {
                    parameters: bounds.map(|range| (input, range)).into_iter().collect(),
                    return_range: None,
                },
            )]);
            let scoped =
                ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));
            // The literal has been folded away, so there is no constant
            // register to recover it from in the next stage.
            let mut selected = build_narrow_entry_selected_function(
                machine,
                input,
                selected_kind,
                SelectedInstructionProvenance::default(),
            );
            for register in &mut selected.virtual_registers {
                register.scalar_type = scalar_type.as_checking();
            }
            selected.virtual_registers[1].origin = VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: result,
            };
            let mut definitions = ValueDefinitionTable::default();
            definitions.push((
                result,
                VirtualRegisterId(1),
                source.blocks[0].instructions[1]
                    .result
                    .unwrap()
                    .definition_site,
                scalar_type,
            ));
            let transport = project_function_selection_transport(
                &selected,
                &source,
                &scoped,
                &proved,
                external,
                &SelectionFactTracking::from_builder(&definitions, &selected),
            );
            let ranges = transport.selected_value_ranges.as_deref();
            if let Some(ranges) = ranges {
                verify_selected_function_value_ranges(&selected, ranges).unwrap();
                if external {
                    assert_eq!(ranges.register_range(VirtualRegisterId(0)), None);
                }
            }
            assert_eq!(
                ranges.and_then(
                    |facts| facts.range_at_block(VirtualRegisterId(1), selected.entry_block)
                ),
                expected,
                "{integer:?} {selected_kind:?}"
            );
        };
        let unsigned32 = ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let signed = ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap();
        for (left, right) in [(input, literal), (literal, input)] {
            let union = || Scalar::BitwiseOr { left, right };
            for integer in [unsigned32, closed_u64_integer()] {
                let maximum = (1_i128 << integer.bits()) - 1;
                for mask in [0, 1, 128] {
                    check(
                        integer,
                        None,
                        mask,
                        union(),
                        Kind::BitwiseOrI64Immediate { mask },
                        false,
                        ValueRange::new(mask.into(), maximum),
                    );
                }
                check(
                    integer,
                    None,
                    63,
                    Scalar::BitwiseAnd { left, right },
                    Kind::BitwiseAndI64Mask { width: 6 },
                    integer == unsigned32,
                    ValueRange::new(0, 63),
                );
            }
            check(
                signed,
                ValueRange::new(3, 8),
                4,
                union(),
                Kind::BitwiseOrI64Immediate { mask: 4 },
                false,
                ValueRange::new(4, 15),
            );
            check(
                signed,
                ValueRange::new(-10, -1),
                1,
                union(),
                Kind::BitwiseOrI64Immediate { mask: 1 },
                false,
                ValueRange::new(i64::MIN.into(), i64::MAX.into()),
            );
            check(
                signed,
                None,
                63,
                Scalar::BitwiseAnd { left, right },
                Kind::BitwiseAndI64Mask { width: 6 },
                false,
                ValueRange::new(0, 63),
            );
            check(
                unsigned32,
                None,
                42,
                Scalar::BitwiseAnd { left, right },
                Kind::BitwiseAndI64Immediate { mask: 42 },
                true,
                ValueRange::new(0, 42),
            );
        }
        check(
            closed_u64_integer(),
            ValueRange::new(128, 511),
            3,
            Scalar::WrappingShiftRight {
                value: input,
                count: literal,
            },
            Kind::ShiftRightU64Immediate { shift: 3 },
            false,
            ValueRange::new(16, 63),
        );
        // OR cannot normalize an external narrow input, even with bit zero set.
        check(
            unsigned32,
            None,
            1,
            Scalar::BitwiseOr {
                left: input,
                right: literal,
            },
            Kind::BitwiseOrI64Immediate { mask: 1 },
            true,
            None,
        );
    }

    #[test]
    fn narrow_external_entry_normalization_blocks_raw_and_copy_but_allows_zero_extend() {
        let machine = MachineId::new(1).unwrap();
        let parameter_value = ValueId::new(10).unwrap();
        let source = minimal_legalized_source(machine, parameter_value);
        let proved_interval = ValueRange::new(0, 63).unwrap();
        let proved = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, proved_interval)],
                return_range: None,
            },
        )]);
        let scoped = ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));
        let tracking = tracking_with_canonical(2, &[0, 1]);

        // Positive twin (external ABI with ZeroExtendU8): raw register 0 gets NO range;
        // normalized register 1 DOES get `[0, 63]`.
        let normalized_function = build_narrow_entry_selected_function(
            machine,
            parameter_value,
            SelectedInstructionKind::ZeroExtendU8,
            SelectedInstructionProvenance::default(),
        );
        let normalized_transport = project_function_selection_transport(
            &normalized_function,
            &source,
            &scoped,
            &proved,
            true,
            &tracking,
        );
        let normalized_ranges = normalized_transport
            .selected_value_ranges
            .as_deref()
            .unwrap();
        assert_eq!(
            verify_selected_function_value_ranges(&normalized_function, normalized_ranges),
            Ok(())
        );
        assert_eq!(normalized_ranges.register_range(VirtualRegisterId(0)), None);
        assert_eq!(
            normalized_ranges.register_range(VirtualRegisterId(1)),
            Some(proved_interval)
        );

        // Negative twin (`bad-raw` pattern: external ABI with CopyI64 instead of ZeroExtendU8):
        // NEITHER raw register 0 NOR copied register 1 may receive the narrow range.
        let bad_raw_function = build_narrow_entry_selected_function(
            machine,
            parameter_value,
            SelectedInstructionKind::CopyI64,
            SelectedInstructionProvenance::default(),
        );
        let bad_raw_transport = project_function_selection_transport(
            &bad_raw_function,
            &source,
            &scoped,
            &proved,
            true,
            &tracking,
        );
        assert!(bad_raw_transport.selected_value_ranges.is_none());

        // Direct internal caller (`normalize_entry_integers == false`): both registers
        // may carry the proved interval.
        let direct_transport = project_function_selection_transport(
            &bad_raw_function,
            &source,
            &scoped,
            &proved,
            false,
            &tracking,
        );
        let direct_ranges = direct_transport.selected_value_ranges.as_deref().unwrap();
        assert_eq!(
            direct_ranges.register_range(VirtualRegisterId(0)),
            Some(proved_interval)
        );
        assert_eq!(
            direct_ranges.register_range(VirtualRegisterId(1)),
            Some(proved_interval)
        );
    }

    #[test]
    fn unnormalized_entry_taint_blocks_two_hop_copy_block_parameter_and_mismatched_extend() {
        let machine = MachineId::new(1).unwrap();
        let parameter_value = ValueId::new(10).unwrap();
        let block_param_value = ValueId::new(11).unwrap();
        let block_one = BlockId::new(1).unwrap();
        let block_two = BlockId::new(2).unwrap();
        let edge_one = EdgeId::new(1).unwrap();
        let edge_two = EdgeId::new(2).unwrap();

        let parameter_shape =
            calling_conventions::ValueShape::for_closed_integer(closed_u8_integer()).unwrap();
        let call_plan = calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::SystemVAMD64,
            &calling_conventions::CallSignature {
                parameters: vec![parameter_shape],
                result: None,
            },
        )
        .unwrap();
        let parameter_placement = call_plan.parameters[0].clone();
        let source = FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: parameter_value,
                scalar_type: closed_u8_type(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: parameter_placement,
            }],
            structural: None,
            entry_block: block_one,
            blocks: vec![
                BlockFixture {
                    id: block_one,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: Vec::new(),
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: edge_one,
                            target: block_two,
                            bindings: vec![ValueBinding {
                                parameter: block_param_value,
                                argument: parameter_value,
                                scalar_type: narrow_u8_type(),
                            }],
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new().into(),
                            work: Vec::new().into(),
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                },
                BlockFixture {
                    id: block_two,
                    parameters: vec![LegalizedValueDefinition {
                        value: block_param_value,
                        scalar_type: closed_u8_type(),
                        definition_site: ValueDefinitionSite::BlockParameter {
                            block: block_two,
                            position: 0,
                        },
                    }],
                    structural_parameters: Arc::from([]),
                    instructions: Vec::new(),
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: edge_two,
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    }),
                },
            ],
        };

        let proved_interval = ValueRange::new(0, 63).unwrap();
        let mut proved = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, proved_interval)],
                return_range: None,
            },
        )]);
        let mut upstream_builder = NativeFactTransportBuilder::default();
        upstream_builder.push_entry_range_provenance(
            EntryContractRangeProvenance::for_declared_carrier(
                machine,
                ContractId::new(1).unwrap(),
                parameter_value,
                ValueRange::new(0, 255).unwrap(),
            ),
        );
        proved.set_fact_transport(upstream_builder.build());
        let scoped = ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));

        // 1. 2-hop CopyI64 -> CopyI64 AND mismatched SignExtendI8 on u8 AND EntryParameter -> BlockParameter forwarding.
        let u8_scalar = narrow_u8_type();
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: parameter_value,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: parameter_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: parameter_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: parameter_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: block_param_value,
                    block: SelectedBlockId(1),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let hop_one = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: RegisterConstraintKey::instruction(1),
            operands: (vec![
                operand_use(0, VirtualRegisterId(0)),
                operand_def(1, VirtualRegisterId(1)),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let hop_two = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::CopyI64,
            constraint: RegisterConstraintKey::instruction(1),
            operands: (vec![
                operand_use(0, VirtualRegisterId(1)),
                operand_def(1, VirtualRegisterId(2)),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mismatched_extend = SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::SignExtendI8,
            constraint: RegisterConstraintKey::instruction(1),
            operands: (vec![
                operand_use(0, VirtualRegisterId(0)),
                operand_def(1, VirtualRegisterId(3)),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let jump_instruction = SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::Jump,
            constraint: RegisterConstraintKey::instruction(3),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let selected_function = build_selected_function(
            machine,
            registers,
            vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(block_one),
                    instructions: vec![hop_one, hop_two, mismatched_extend],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_instruction,
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            source_target: block_two,
                            psi_edge: Some(edge_one),
                            role: SelectedSuccessorRole::Semantic,
                            bindings: vec![SelectedValueBinding {
                                semantic: ValueBinding {
                                    parameter: block_param_value,
                                    argument: parameter_value,
                                    scalar_type: narrow_u8_type(),
                                },
                                transport: SelectedValueTransport::Registers {
                                    argument: VirtualRegisterId(0),
                                    parameter: VirtualRegisterId(4),
                                },
                            }],
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(block_two),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: unit_return_instruction(4),
                        psi_return_edge: edge_two,
                    },
                },
            ],
        );

        let tracking = tracking_with_canonical(5, &[0, 1, 2, 3, 4]);
        let transport = project_function_selection_transport(
            &selected_function,
            &source,
            &scoped,
            &proved,
            true,
            &tracking,
        );
        // Every tainted register (raw 0, 1-hop copy 1, 2-hop copy 2, mismatched SignExtendI8 3,
        // and edge-forwarded BlockParameter 4) MUST be excluded from BOTH SelectedValueRanges
        // and VirtualRegister carrier provenance.
        assert!(transport.selected_value_ranges.is_none());
    }

    #[test]
    fn canonical_filter_excludes_raw_wrapping_bitwise_not_signed_load_and_pre_trap_registers() {
        let machine = MachineId::new(1).unwrap();
        let param_u8 = ValueId::new(10).unwrap();
        let wrap_value = ValueId::new(11).unwrap();
        let not_value = ValueId::new(12).unwrap();
        let signed_load_value = ValueId::new(13).unwrap();
        let trap_value = ValueId::new(14).unwrap();
        let const_value = ValueId::new(15).unwrap();
        let block_one = BlockId::new(1).unwrap();
        let edge_one = EdgeId::new(1).unwrap();

        let parameter_shape =
            calling_conventions::ValueShape::for_closed_integer(closed_u8_integer()).unwrap();
        let call_plan = calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::SystemVAMD64,
            &calling_conventions::CallSignature {
                parameters: vec![parameter_shape],
                result: None,
            },
        )
        .unwrap();
        let parameter_placement = call_plan.parameters[0].clone();
        let source = FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: param_u8,
                scalar_type: closed_u8_type(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: parameter_placement,
            }],
            structural: None,
            entry_block: block_one,
            blocks: vec![BlockFixture {
                id: block_one,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: const_value,
                            scalar_type: closed_u8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 0,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(100)),
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(2).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: wrap_value,
                            scalar_type: closed_u8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 1,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::WrappingAdd {
                            left: param_u8,
                            right: const_value,
                        },
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(3).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: not_value,
                            scalar_type: closed_u8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 2,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::BitwiseNot { operand: param_u8 },
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(4).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: signed_load_value,
                            scalar_type: closed_i8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 3,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-1)),
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(5).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: trap_value,
                            scalar_type: closed_u8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 4,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::TrappingBinary {
                            form: legalized_operations::TrappingForm {
                                operation: legalized_operations::TrappingOperation::Add,
                                carrier: legalized_operations::SaturatingCarrier::U64,
                            },
                            left: param_u8,
                            right: const_value,
                        },
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: edge_one,
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        };

        let proved = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(param_u8, ValueRange::new(0, 255).unwrap())],
                return_range: None,
            },
        )]);
        let scoped = ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));

        let u8_scalar = narrow_u8_type();
        let i8_scalar = narrow_i8_type();
        let u64_scalar = wide_u64_type();
        let registers = vec![
            // v0: entry param_u8
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: param_u8,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v1: raw WrappingAddI64 (NOT canonical)
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: wrap_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v2: normalized ZeroExtendU8 for wrap_value (canonical)
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: wrap_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v3: raw BitwiseNotI64 (NOT canonical)
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: not_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v4: normalized ZeroExtendU8 for not_value (canonical)
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: not_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v5: raw Load8 for signed i8 (NOT canonical)
            VirtualRegister {
                id: VirtualRegisterId(5),
                scalar_type: i8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: signed_load_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v6: SignExtendI8 for signed_load_value (canonical)
            VirtualRegister {
                id: VirtualRegisterId(6),
                scalar_type: i8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: signed_load_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v7: pre-trap-check raw TrappingInteger output (tested even if marked canonical!)
            VirtualRegister {
                id: VirtualRegisterId(7),
                scalar_type: u64_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: trap_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v8: scratch for range check
            VirtualRegister {
                id: VirtualRegisterId(8),
                scalar_type: u64_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(7),
                    operand: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            // v9: post-trap-check final copy for trap_value (canonical)
            VirtualRegister {
                id: VirtualRegisterId(9),
                scalar_type: u8_scalar,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(8),
                    source_value: trap_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let trap_provenance =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![OperationId::new(5).unwrap()],
                values: vec![trap_value],
                edges: Vec::new(),
                obligations: Vec::new(),
                work: Vec::new(),
            });
        let instructions = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(0)),
                    operand_use(1, VirtualRegisterId(0)),
                    operand_def(2, VirtualRegisterId(1)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::ZeroExtendU8,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(1)),
                    operand_def(1, VirtualRegisterId(2)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::BitwiseNotI64,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(0)),
                    operand_def(1, VirtualRegisterId(3)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::ZeroExtendU8,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(3)),
                    operand_def(1, VirtualRegisterId(4)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::Load8 { byte_offset: 0 },
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(0)),
                    operand_def(1, VirtualRegisterId(5)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::SignExtendI8,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(5)),
                    operand_def(1, VirtualRegisterId(6)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(6),
                kind: SelectedInstructionKind::TrappingInteger {
                    form: TrappingForm {
                        operation: TrappingOperation::Add,
                        carrier: SaturatingCarrier::U64,
                    },
                },
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(0)),
                    operand_use(1, VirtualRegisterId(0)),
                    operand_def(2, VirtualRegisterId(7)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: trap_provenance.clone(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(7),
                kind: SelectedInstructionKind::TrappingInteger {
                    form: TrappingForm {
                        operation: TrappingOperation::Add,
                        carrier: SaturatingCarrier::U64,
                    },
                },
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(7)),
                    operand_use(1, VirtualRegisterId(0)),
                    operand_def(2, VirtualRegisterId(8)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: trap_provenance,
            },
            SelectedInstruction {
                id: SelectedInstructionId(8),
                kind: SelectedInstructionKind::CopyI64,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(7)),
                    operand_def(1, VirtualRegisterId(9)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let selected_function = build_selected_function(
            machine,
            registers,
            vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_one),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: unit_return_instruction(9),
                    psi_return_edge: edge_one,
                },
            }],
        );

        // Even if pre-trap-check v7 were accidentally marked canonical, the same-block
        // post-def trapping range check guard MUST reject v7 while allowing post-check v9.
        let tracking = tracking_with_canonical(10, &[0, 2, 4, 6, 7, 9]);
        let transport = project_function_selection_transport(
            &selected_function,
            &source,
            &scoped,
            &proved,
            false,
            &tracking,
        );
        let ranges = transport.selected_value_ranges.as_deref().unwrap();
        assert_eq!(
            verify_selected_function_value_ranges(&selected_function, ranges),
            Ok(())
        );
        // Raw intermediate registers MUST be excluded:
        assert_eq!(ranges.register_range(VirtualRegisterId(1)), None);
        assert_eq!(ranges.register_range(VirtualRegisterId(3)), None);
        assert_eq!(ranges.register_range(VirtualRegisterId(5)), None);
        assert_eq!(ranges.register_range(VirtualRegisterId(7)), None);
        // Finalized canonical outputs MUST be included:
        assert_eq!(
            ranges.register_range(VirtualRegisterId(2)),
            Some(ValueRange::new(0, 255).unwrap())
        );
        assert_eq!(
            ranges.register_range(VirtualRegisterId(4)),
            Some(ValueRange::new(0, 255).unwrap())
        );
        assert_eq!(
            ranges.register_range(VirtualRegisterId(6)),
            Some(ValueRange::new(-1, -1).unwrap())
        );
        assert_eq!(
            ranges.register_range(VirtualRegisterId(9)),
            Some(ValueRange::new(0, 255).unwrap())
        );
    }

    #[test]
    fn block_refinements_include_valid_guarded_branch_and_exclude_duplicated_or_altered_blocks() {
        let machine = MachineId::new(1).unwrap();
        let parameter_value = ValueId::new(10).unwrap();
        let limit_value = ValueId::new(11).unwrap();
        let cond_value = ValueId::new(12).unwrap();
        let entry_block = BlockId::new(1).unwrap();
        let then_block = BlockId::new(2).unwrap();
        let else_block = BlockId::new(3).unwrap();
        let true_edge = EdgeId::new(1).unwrap();
        let false_edge = EdgeId::new(2).unwrap();
        let return_true_edge = EdgeId::new(3).unwrap();
        let return_false_edge = EdgeId::new(4).unwrap();

        let parameter_shape =
            calling_conventions::ValueShape::for_closed_integer(closed_u64_integer()).unwrap();
        let call_plan = calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::SystemVAMD64,
            &calling_conventions::CallSignature {
                parameters: vec![parameter_shape],
                result: None,
            },
        )
        .unwrap();
        let parameter_placement = call_plan.parameters[0].clone();
        let source = FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: parameter_value,
                scalar_type: closed_u64_type(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: parameter_placement,
            }],
            structural: None,
            entry_block,
            blocks: vec![
                BlockFixture {
                    id: entry_block,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![
                        LegalizedScalarInstruction {
                            operation: OperationId::new(1).unwrap(),
                            result: Some(LegalizedValueDefinition {
                                value: limit_value,
                                scalar_type: closed_u64_type(),
                                definition_site: ValueDefinitionSite::Node {
                                    block: entry_block,
                                    node: 0,
                                },
                            }),
                            kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(
                                10,
                            )),
                            work: Vec::new().into(),
                            effect: EffectLink {
                                input: 0,
                                output: 0,
                            },
                            ownership: Vec::new().into(),
                        },
                        LegalizedScalarInstruction {
                            operation: OperationId::new(2).unwrap(),
                            result: Some(LegalizedValueDefinition {
                                value: cond_value,
                                scalar_type: ClosedScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ),
                                definition_site: ValueDefinitionSite::Node {
                                    block: entry_block,
                                    node: 1,
                                },
                            }),
                            kind: LegalizedScalarInstructionKind::Compare {
                                predicate: LegalizedScalarComparison::LessThan,
                                operand_type: closed_u64_type(),
                                right_operand_type: closed_u64_type(),
                                left: parameter_value,
                                right: limit_value,
                            },
                            work: Vec::new().into(),
                            effect: EffectLink {
                                input: 0,
                                output: 0,
                            },
                            ownership: Vec::new().into(),
                        },
                    ],
                    terminator: LegalizedScalarTerminator::Conditional {
                        condition: cond_value,
                        when_true: LegalizedScalarSuccessor {
                            edge: true_edge,
                            target: then_block,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new().into(),
                            work: Vec::new().into(),
                        },
                        when_false: LegalizedScalarSuccessor {
                            edge: false_edge,
                            target: else_block,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_calls: Vec::new().into(),
                            work: Vec::new().into(),
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                },
                BlockFixture {
                    id: then_block,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: Vec::new(),
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: return_true_edge,
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    }),
                },
                BlockFixture {
                    id: else_block,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: Vec::new(),
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: return_false_edge,
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    }),
                },
            ],
        };

        let base_range = ValueRange::new(0, 100).unwrap();
        let proved = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, base_range)],
                return_range: None,
            },
        )]);
        let scoped = ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));
        assert!(scoped.has_block_refinements());

        let parameter_register = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: wide_u64_type(),
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: parameter_value,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let input = VirtualRegisterId(0);
        let limit = VirtualRegisterId(1);
        let limit_definition = SelectedInstruction {
            kind: SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(10),
            },
            operands: [operand_def(0, limit)].into(),
            ..unit_return_instruction(0)
        };
        let limit_register = VirtualRegister {
            id: limit,
            origin: VirtualRegisterOrigin::InstructionResult {
                source_value: limit_value,
                instruction: limit_definition.id,
            },
            ..parameter_register.clone()
        };
        let branch_instruction = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
            constraint: RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Positive case: genuine guarded branch `entry -> (true_edge -> then_block, false_edge -> else_block)`.
        let valid_selected = build_selected_function(
            machine,
            vec![parameter_register, limit_register],
            vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(entry_block),
                    instructions: vec![limit_definition],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: branch_instruction.clone(),
                        when_less: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            source_target: then_block,
                            psi_edge: Some(true_edge),
                            role: SelectedSuccessorRole::Semantic,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        when_not_less: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            source_target: else_block,
                            psi_edge: Some(false_edge),
                            role: SelectedSuccessorRole::Semantic,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(then_block),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: unit_return_instruction(2),
                        psi_return_edge: return_true_edge,
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(else_block),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: unit_return_instruction(3),
                        psi_return_edge: return_false_edge,
                    },
                },
            ],
        );
        let tracking = tracking_with_canonical(2, &[0, 1]);
        let valid_transport = project_function_selection_transport(
            &valid_selected,
            &source,
            &scoped,
            &proved,
            false,
            &tracking,
        );
        let valid_ranges = valid_transport.selected_value_ranges.as_deref().unwrap();
        assert_eq!(
            verify_selected_function_value_ranges(&valid_selected, valid_ranges),
            Ok(())
        );
        assert_eq!(
            valid_ranges.block_refinements(SelectedBlockId(1)),
            &[(VirtualRegisterId(0), ValueRange::new(0, 9).unwrap())]
        );
        assert_eq!(
            valid_ranges.range_at_block(VirtualRegisterId(0), SelectedBlockId(1)),
            Some(ValueRange::new(0, 9).unwrap())
        );
        assert_eq!(
            valid_ranges.range_at_block(VirtualRegisterId(0), SelectedBlockId(2)),
            Some(ValueRange::new(10, 100).unwrap())
        );

        use operation_evidence::value_ranges::ValueOrder;
        assert_eq!(
            valid_ranges.order_at_block(input, limit, SelectedBlockId(0)),
            None
        );
        assert_eq!(
            valid_ranges.order_at_block(input, limit, SelectedBlockId(1)),
            Some(ValueOrder::LESS)
        );
        assert_eq!(
            valid_ranges.order_at_block(limit, input, SelectedBlockId(2)),
            Some(ValueOrder::LESS_OR_EQUAL)
        );

        // Selection may retain the ABI parameter and its working copy. A
        // same-value copy must not make either direction of the order disappear.
        let mut copied = valid_selected.clone();
        let working = VirtualRegisterId(2);
        let copy = SelectedInstruction {
            kind: SelectedInstructionKind::CopyI64,
            operands: [operand_use(0, input), operand_def(1, working)].into(),
            ..unit_return_instruction(4)
        };
        let working_register = VirtualRegister {
            id: working,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: copy.id,
                source_value: parameter_value,
            },
            ..copied.virtual_registers[0].clone()
        };
        copied.virtual_registers.push(working_register);
        copied.blocks[0].instructions.push(copy);
        let copied_ranges = project_function_selection_transport(
            &copied, &source, &scoped, &proved, false, &tracking,
        )
        .selected_value_ranges
        .unwrap();
        verify_selected_function_value_ranges(&copied, &copied_ranges).unwrap();
        for register in [input, working] {
            assert_eq!(
                copied_ranges.order_at_block(register, limit, SelectedBlockId(1)),
                Some(ValueOrder::LESS)
            );
            assert_eq!(
                copied_ranges.order_at_block(register, limit, SelectedBlockId(0)),
                None
            );
        }

        // Negative case 1: duplicated `SelectedBlockOrigin::Source(then_block)` MUST be excluded.
        let mut duplicated_selected = valid_selected.clone();
        duplicated_selected.blocks[2].origin = SelectedBlockOrigin::Source(then_block);
        let duplicated_transport = project_function_selection_transport(
            &duplicated_selected,
            &source,
            &scoped,
            &proved,
            false,
            &tracking,
        );
        let duplicated_ranges = duplicated_transport
            .selected_value_ranges
            .as_deref()
            .unwrap();
        assert!(
            duplicated_ranges
                .block_refinements(SelectedBlockId(1))
                .is_empty()
        );
        assert!(
            duplicated_ranges
                .block_refinements(SelectedBlockId(2))
                .is_empty()
        );

        assert_eq!(
            duplicated_ranges.order_at_block(input, limit, SelectedBlockId(1)),
            None
        );

        // Negative case 2: promoted EdgeTransfer (disqualified block) MUST be excluded.
        let mut promoted_tracking = tracking_with_canonical(2, &[0, 1]);
        promoted_tracking.disqualify_refinement_block(then_block);
        let promoted_transport = project_function_selection_transport(
            &valid_selected,
            &source,
            &scoped,
            &proved,
            false,
            &promoted_tracking,
        );
        let promoted_ranges = promoted_transport.selected_value_ranges.as_deref().unwrap();
        assert!(
            promoted_ranges
                .block_refinements(SelectedBlockId(1))
                .is_empty()
        );
        assert_eq!(
            promoted_ranges.range_at_block(VirtualRegisterId(0), SelectedBlockId(2)),
            Some(ValueRange::new(10, 100).unwrap())
        );

        assert_eq!(
            promoted_ranges.order_at_block(input, limit, SelectedBlockId(1)),
            None
        );

        // Negative case 3: altered predecessor edge (`false_edge` retargeted to `then_block`) MUST fail closed.
        let mut altered_selected = valid_selected;
        if let SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. } =
            &mut altered_selected.blocks[0].terminator
        {
            when_not_less.block = SelectedBlockId(1);
            when_not_less.source_target = then_block;
        }
        let altered_transport = project_function_selection_transport(
            &altered_selected,
            &source,
            &scoped,
            &proved,
            false,
            &tracking,
        );
        let altered_ranges = altered_transport.selected_value_ranges.as_deref().unwrap();
        assert_eq!(
            altered_ranges.order_at_block(input, limit, SelectedBlockId(1)),
            None
        );
        assert!(
            altered_ranges
                .block_refinements(SelectedBlockId(1))
                .is_empty()
        );

        // A hole at 10 is invisible to intervals on the unequal arm.
        // The guard still proves a disequality until both paths join.
        let mut equality = source;
        let LegalizedScalarInstructionKind::Compare { predicate, .. } =
            &mut equality.blocks[0].instructions[1].kind
        else {
            panic!("missing guard comparison");
        };
        *predicate = LegalizedScalarComparison::Equal;
        let equal_paths =
            ScopedValueRanges::analyze(&equality, proved.machine(machine), Some(&proved));
        assert_eq!(
            equal_paths.block_orders(machine, &proved),
            [
                (1, parameter_value, limit_value, ValueOrder::EQUAL),
                (2, parameter_value, limit_value, ValueOrder::EQUAL.negated()),
            ]
        );
        let LegalizedScalarTerminator::Conditional { when_false, .. } =
            &mut equality.blocks[0].terminator
        else {
            panic!("missing guarded branch");
        };
        when_false.target = then_block;
        let joined = ScopedValueRanges::analyze(&equality, proved.machine(machine), Some(&proved));
        assert!(joined.block_orders(machine, &proved).is_empty());
    }

    #[test]
    fn multi_def_virtual_register_is_excluded_from_selected_value_ranges() {
        let machine = MachineId::new(1).unwrap();
        let parameter_value = ValueId::new(10).unwrap();
        let source = minimal_legalized_source(machine, parameter_value);
        let proved_interval = ValueRange::new(0, 63).unwrap();
        let proved = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, proved_interval)],
                return_range: None,
            },
        )]);
        let scoped = ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));

        let mut function = build_narrow_entry_selected_function(
            machine,
            parameter_value,
            SelectedInstructionKind::ZeroExtendU8,
            SelectedInstructionProvenance::default(),
        );
        // Add a second write to register 1 so it becomes multi-def and MUST be excluded.
        let second_write = SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::CopyI64,
            constraint: RegisterConstraintKey::instruction(3),
            operands: (vec![
                operand_use(0, VirtualRegisterId(1)),
                operand_def(1, VirtualRegisterId(1)),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        function.blocks[0].instructions.push(second_write);

        let tracking = tracking_with_canonical(2, &[0, 1]);
        let transport = project_function_selection_transport(
            &function, &source, &scoped, &proved, true, &tracking,
        );
        assert!(transport.selected_value_ranges.is_none());
    }

    #[test]
    fn dead_canonical_output_and_value_sequence_intermediates_never_receive_ranges_or_provenance() {
        let machine = MachineId::new(1).unwrap();
        let parameter_value = ValueId::new(10).unwrap();
        let saturating_value = ValueId::new(11).unwrap();
        let compare_value = ValueId::new(12).unwrap();
        let constant_value = ValueId::new(13).unwrap();
        let block_one = BlockId::new(1).unwrap();
        let edge_one = EdgeId::new(1).unwrap();
        let saturating_operation = OperationId::new(20).unwrap();
        let saturating_obligation = ObligationId::new(20).unwrap();

        let parameter_shape =
            calling_conventions::ValueShape::for_closed_integer(closed_u8_integer()).unwrap();
        let call_plan = calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::SystemVAMD64,
            &calling_conventions::CallSignature {
                parameters: vec![parameter_shape],
                result: None,
            },
        )
        .unwrap();
        let parameter_placement = call_plan.parameters[0].clone();
        let source = FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: parameter_value,
                scalar_type: closed_u8_type(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: parameter_placement,
            }],
            structural: None,
            entry_block: block_one,
            blocks: vec![BlockFixture {
                id: block_one,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: constant_value,
                            scalar_type: closed_u8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 0,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(200)),
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: saturating_operation,
                        result: Some(LegalizedValueDefinition {
                            value: saturating_value,
                            scalar_type: closed_u8_type(),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 1,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::WrappingAdd {
                            left: parameter_value,
                            right: constant_value,
                        },
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(21).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: compare_value,
                            scalar_type: ClosedScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                            definition_site: ValueDefinitionSite::Node {
                                block: block_one,
                                node: 2,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::Compare {
                            predicate: LegalizedScalarComparison::LessThan,
                            operand_type: closed_u8_type(),
                            right_operand_type: closed_u8_type(),
                            left: parameter_value,
                            right: constant_value,
                        },
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: Vec::new().into(),
                    },
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: edge_one,
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        };

        let proved = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, ValueRange::new(0, 255).unwrap())],
                return_range: None,
            },
        )]);
        let scoped = ScopedValueRanges::analyze(&source, proved.machine(machine), Some(&proved));

        // Simulate:
        // - v0: canonical entry parameter
        // - v1: sole surviving raw intermediate for `saturating_value` (its final canonical
        //   output was DCE'd, so v1 is the ONLY register carrying `saturating_value`, yet is
        //   NOT canonical!)
        // - v2: ValueSequence intermediate for `compare_value` (arbitrary 64-bit integer
        //   tagged with Boolean `compare_value`, NOT canonical)
        // - v3: final canonical Boolean output for `compare_value`
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: narrow_u8_type(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: parameter_value,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: narrow_u8_type(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: saturating_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: wide_u64_type(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: compare_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: compare_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let instructions = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(0)),
                    operand_use(1, VirtualRegisterId(0)),
                    operand_def(2, VirtualRegisterId(1)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::from_data(
                    SelectedInstructionProvenanceData {
                        operations: vec![saturating_operation],
                        values: vec![saturating_value],
                        edges: Vec::new(),
                        obligations: vec![saturating_obligation],
                        work: Vec::new(),
                    },
                ),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CopyI64,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(0)),
                    operand_def(1, VirtualRegisterId(2)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::ZeroExtendU8,
                constraint: RegisterConstraintKey::instruction(1),
                operands: (vec![
                    operand_use(0, VirtualRegisterId(2)),
                    operand_def(1, VirtualRegisterId(3)),
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let selected_function = build_selected_function(
            machine,
            registers,
            vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_one),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: unit_return_instruction(3),
                    psi_return_edge: edge_one,
                },
            }],
        );
        // Only v0 (entry param) and v3 (final canonical compare output) are canonical.
        let tracking = tracking_with_canonical(4, &[0, 3]);
        let transport = project_function_selection_transport(
            &selected_function,
            &source,
            &scoped,
            &proved,
            false,
            &tracking,
        );
        let ranges = transport.selected_value_ranges.as_deref().unwrap();
        assert_eq!(
            verify_selected_function_value_ranges(&selected_function, ranges),
            Ok(())
        );
        // Neither sole-surviving raw v1 nor ValueSequence intermediate v2 receives a range!
        assert_eq!(ranges.register_range(VirtualRegisterId(1)), None);
        assert_eq!(ranges.register_range(VirtualRegisterId(2)), None);
        // Final canonical outputs v0 and v3 DO receive their ranges.
        assert_eq!(
            ranges.register_range(VirtualRegisterId(0)),
            Some(ValueRange::new(0, 255).unwrap())
        );
        assert_eq!(
            ranges.register_range(VirtualRegisterId(3)),
            Some(ValueRange::new(0, 1).unwrap())
        );
    }
}
