// Plans call-boundary live-range retention, call-free natural-loop preheader
// reload hoisting, and single-definition spill-store LCD sinking for `runtime_spill`.

use crate::register_mask::UnitBitSet;
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlockId, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};

use super::super::{BlockDominance, StorageDefinition, StoragePosition, slot};

#[derive(Clone)]
pub(crate) struct HoistedLoopReload {
    pub preheader_block: usize, // Dominated call-free preheader where one reload is emitted at end-of-block.
    pub member_blocks: Vec<usize>, // Sorted natural-loop blocks whose unpinned uses read the hoisted reload.
}

pub(crate) struct CallBoundaryPlan {
    pub retained_end_of_block: Vec<bool>, // Empty when unused; otherwise indexed by block for retained unpinned end-of-block uses.
    pub hoisted_loop_reloads: Vec<HoistedLoopReload>,
    pub sunk_definition_block: Option<usize>, // Dominated block whose `BlockStart` receives the single spill store when all reloads lie under it.
}

impl CallBoundaryPlan {
    pub(crate) fn empty() -> Self {
        Self {
            retained_end_of_block: Vec::new(),
            hoisted_loop_reloads: Vec::new(),
            sunk_definition_block: None,
        }
    }
}

fn fixed_view_units(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Option<UnitBitSet> {
    let view = physical.model().view(view_id)?;
    let mut units = UnitBitSet::default();
    units.extend_slice(&view.units);
    units.extend_slice(&view.write_units);
    Some(units)
}

fn instruction_conflicts_with_units(
    instruction: &SelectedInstruction,
    register: VirtualRegisterId,
    fixed_units: &UnitBitSet,
    physical: &ValidatedPhysicalRegisterModel,
) -> bool {
    if instruction
        .clobbers
        .iter()
        .chain(&instruction.implicit_defs)
        .any(|&unit| fixed_units.contains(unit))
    {
        return true;
    }
    let mut mentions_register = false;
    for operand in &instruction.operands {
        if operand.virtual_register == register {
            mentions_register = true;
            continue;
        }
        if let Some(other_view_id) = operand.fixed_view {
            let Some(other_view) = physical.model().view(other_view_id) else {
                return true;
            };
            if other_view
                .units
                .iter()
                .chain(&other_view.write_units)
                .any(|&unit| fixed_units.contains(unit))
            {
                return true;
            }
        }
    }
    !mentions_register
        && instruction
            .implicit_uses
            .iter()
            .any(|&unit| fixed_units.contains(unit))
}

fn block_has_fixed_conflict(
    block: &selected_instructions::SelectedBlock,
    start_index: usize,
    register: VirtualRegisterId,
    fixed_units: &UnitBitSet,
    physical: &ValidatedPhysicalRegisterModel,
) -> bool {
    block.instructions[start_index..].iter().any(|instruction| {
        instruction_conflicts_with_units(instruction, register, fixed_units, physical)
    }) || instruction_conflicts_with_units(
        terminator_instruction(&block.terminator),
        register,
        fixed_units,
        physical,
    )
}

fn block_first_fixed_conflict(
    block: &selected_instructions::SelectedBlock,
    start_index: usize,
    register: VirtualRegisterId,
    fixed_units: &UnitBitSet,
    physical: &ValidatedPhysicalRegisterModel,
) -> (Option<usize>, bool) {
    let first_instruction = block.instructions[start_index..]
        .iter()
        .position(|instruction| {
            instruction_conflicts_with_units(instruction, register, fixed_units, physical)
        })
        .map(|relative| start_index + relative);
    let has_any = first_instruction.is_some()
        || instruction_conflicts_with_units(
            terminator_instruction(&block.terminator),
            register,
            fixed_units,
            physical,
        );
    (first_instruction, has_any)
}

#[inline]
fn is_call_or_heavy_clobber(instruction: &SelectedInstruction) -> bool {
    instruction.kind.call_target().is_some()
        || matches!(
            instruction.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        )
        || instruction.clobbers.len() >= 4
}

fn is_spill_slot_reload_def(function: &SelectedFunction, victim: &VirtualRegister) -> bool {
    let definition_id = match victim.origin {
        VirtualRegisterOrigin::InstructionResult { instruction, .. }
        | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. } => instruction,
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => return false,
    };
    let Some(block_idx) = function.blocks.instruction_block(definition_id) else {
        return false;
    };
    let Some(inst_idx) = function
        .blocks
        .instruction_index_in_block(block_idx, definition_id)
    else {
        return false;
    };
    let Some(inst) = function.blocks[block_idx].instructions.get(inst_idx) else {
        return false;
    };
    matches!(
        inst.kind,
        SelectedInstructionKind::Load64Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::LoadFloat64Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::PackedLoad128Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::PackedLoad256Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        } | SelectedInstructionKind::PackedLoad512Frame {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
            ..
        }
    )
}

fn block_has_fixed_or_structural_end_use(
    block: &selected_instructions::SelectedBlock,
    register: VirtualRegisterId,
) -> bool {
    let term = terminator_instruction(&block.terminator);
    if term.operands.iter().any(|op| {
        op.virtual_register == register
            && op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_some()
    }) {
        return true;
    }
    for succ in terminator_successors(&block.terminator) {
        if let Some(case) = &succ.structural_case
            && (matches!(
                case.source,
                selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                    if pointer == register
            ) || case.payloads.iter().any(|p| {
                matches!(
                    p.transport,
                    selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        ..
                    } if argument == register
                )
            }))
        {
            return true;
        }
        if succ.structural_bindings.iter().any(|b| match b.transport {
            selected_instructions::SelectedStructuralTransport::ScalarReference {
                base, ..
            }
            | selected_instructions::SelectedStructuralTransport::Address { base, .. } => {
                base == selected_instructions::SelectedAddressBase::Register(register)
            }
            selected_instructions::SelectedStructuralTransport::WholeValue { argument, .. } => {
                argument == register
            }
            _ => false,
        }) {
            return true;
        }
    }
    false
}

fn block_has_unpinned_end_use(
    block: &selected_instructions::SelectedBlock,
    register: VirtualRegisterId,
) -> bool {
    let term = terminator_instruction(&block.terminator);
    if term.operands.iter().any(|op| {
        op.virtual_register == register
            && op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_none()
    }) {
        return true;
    }
    for succ in terminator_successors(&block.terminator) {
        if succ.bindings.iter().any(|b| {
            matches!(
                b.transport,
                SelectedValueTransport::Registers { argument, .. } if argument == register
            )
        }) {
            return true;
        }
    }
    false
}

#[derive(Clone, Copy, Default)]
struct BlockBoundaryInfo {
    first_clobber: u32,
    has_clobber: bool,
    loop_depth: u32,
}

pub(crate) struct CallBoundarySnapshot {
    blocks: arena::CsrTable<BlockBoundaryInfo>,
    any_clobber: bool,
    succs: arena::CsrTable<u32>,
    preds: arena::CsrTable<u32>,
    latches: arena::CsrTable<u32>,
    total_backedges: usize,
}

const NO_CLOBBER: u32 = u32::MAX;

impl CallBoundarySnapshot {
    #[inline]
    fn block_info(&self) -> &[BlockBoundaryInfo] {
        self.blocks.items()
    }

    fn build(function: &SelectedFunction, dominance: &BlockDominance) -> Self {
        let block_count = function.blocks.len();
        let mut block_info = vec![
            BlockBoundaryInfo {
                first_clobber: NO_CLOBBER,
                has_clobber: false,
                loop_depth: 0,
            };
            block_count
        ];
        let mut any_clobber = false;
        for (b, block) in function.blocks.iter().enumerate() {
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                if is_call_or_heavy_clobber(instruction) {
                    block_info[b].first_clobber = u32::try_from(instruction_index)
                        .ok()
                        .filter(|&slot| slot != NO_CLOBBER)
                        .expect("instruction index fits in u32");
                    block_info[b].has_clobber = true;
                    any_clobber = true;
                    break;
                }
            }
            if !block_info[b].has_clobber
                && is_call_or_heavy_clobber(terminator_instruction(&block.terminator))
            {
                block_info[b].has_clobber = true;
                any_clobber = true;
            }
        }
        let position = |id: SelectedBlockId| -> Option<usize> {
            if function
                .blocks
                .get(id.0 as usize)
                .is_some_and(|block| block.id == id)
            {
                Some(id.0 as usize)
            } else {
                function.block_index(id)
            }
        };
        let mut succ_builder = arena::CsrBuilder::new(block_count as u32);
        let mut pred_builder = arena::CsrBuilder::new(block_count as u32);
        let mut latch_builder = arena::CsrBuilder::new(block_count as u32);
        let mut total_backedges = 0usize;
        let mut edge_buf: Vec<u32> = Vec::with_capacity(block_count.saturating_mul(2));
        let mut row_seen: Vec<u32> = Vec::new();
        for (source, block) in function.blocks.iter().enumerate() {
            row_seen.clear();
            for succ in terminator_successors(&block.terminator) {
                if let Some(tgt) = position(succ.block) {
                    let tgt_u32 = tgt as u32;
                    if !row_seen.contains(&tgt_u32) {
                        row_seen.push(tgt_u32);
                        edge_buf.push(tgt_u32);
                        succ_builder
                            .count(source as u32)
                            .expect("successor CSR count fits in u32");
                        pred_builder
                            .count(tgt_u32)
                            .expect("predecessor CSR count fits in u32");
                        if dominance.dominates(tgt, source) {
                            latch_builder
                                .count(tgt_u32)
                                .expect("latch CSR count fits in u32");
                            total_backedges += 1;
                        }
                    }
                }
            }
        }
        let mut succ_fill = succ_builder
            .start_fill::<u32>()
            .expect("successor CSR offsets fit in u32");
        let mut pred_fill = pred_builder
            .start_fill::<u32>()
            .expect("predecessor CSR offsets fit in u32");
        let mut edge_cursor = 0usize;
        for (source, block) in function.blocks.iter().enumerate() {
            row_seen.clear();
            for succ in terminator_successors(&block.terminator) {
                if let Some(tgt) = position(succ.block) {
                    let tgt_u32 = tgt as u32;
                    if !row_seen.contains(&tgt_u32) {
                        row_seen.push(tgt_u32);
                        let target = edge_buf[edge_cursor];
                        edge_cursor += 1;
                        succ_fill
                            .push(source as u32, target)
                            .expect("successor CSR scatter matches count pass");
                        pred_fill
                            .push(target, source as u32)
                            .expect("predecessor CSR scatter matches count pass");
                    }
                }
            }
        }
        let succs = succ_fill
            .finish()
            .expect("successor CSR fill matches count pass");
        let preds = pred_fill
            .finish()
            .expect("predecessor CSR fill matches count pass");
        let latches = if total_backedges == 0 {
            latch_builder
                .start_fill::<u32>()
                .expect("empty latch CSR")
                .finish()
                .expect("empty latch CSR")
        } else {
            let mut latch_fill = latch_builder
                .start_fill::<u32>()
                .expect("latch CSR offsets fit in u32");
            for latch in 0..block_count {
                for &header_u32 in succs.row(latch as u32) {
                    let header = header_u32 as usize;
                    if dominance.dominates(header, latch) {
                        latch_fill
                            .push(header_u32, latch as u32)
                            .expect("latch CSR scatter matches count pass");
                    }
                }
            }
            let latches = latch_fill
                .finish()
                .expect("latch CSR fill matches count pass");
            let mut seen = arena::EpochMarks::new(block_count);
            let mut stack: Vec<usize> = Vec::new();
            for header in 0..block_count {
                let header_latches = latches.row(header as u32);
                if header_latches.is_empty() {
                    continue;
                }
                seen.clear();
                seen.mark(header as u32);
                block_info[header].loop_depth += 1;
                for &latch in header_latches {
                    if seen.mark(latch) {
                        block_info[latch as usize].loop_depth += 1;
                        stack.push(latch as usize);
                    }
                }
                while let Some(node) = stack.pop() {
                    for &pred in preds.row(node as u32) {
                        if seen.mark(pred) {
                            block_info[pred as usize].loop_depth += 1;
                            stack.push(pred as usize);
                        }
                    }
                }
            }
            latches
        };
        let mut block_builder = arena::CsrBuilder::new(u32::from(!block_info.is_empty()));
        if !block_info.is_empty() {
            for _ in &block_info {
                block_builder
                    .count(0)
                    .expect("block info count fits in u32");
            }
        }
        let mut block_fill = block_builder
            .start_fill::<BlockBoundaryInfo>()
            .expect("block info CSR offsets");
        for info in block_info {
            block_fill
                .push(0, info)
                .expect("block info CSR scatter matches count pass");
        }
        let blocks = block_fill
            .finish()
            .expect("block info CSR fill matches count pass");
        Self {
            blocks,
            any_clobber,
            succs,
            preds,
            latches,
            total_backedges,
        }
    }
}

pub(super) struct CallBoundaryInputs<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) register: VirtualRegisterId,
    pub(super) victim: &'a VirtualRegister,
    pub(super) definitions: &'a [StorageDefinition],
    pub(super) redefinitions_empty: bool,
    pub(super) dedicated_tie_uses: &'a super::SparseBlockLists<(usize, u16)>,
    pub(super) dominance: &'a BlockDominance,
    pub(super) physical: &'a ValidatedPhysicalRegisterModel,
    pub(super) pressure_block: Option<SelectedBlockId>,
}

pub(super) fn plan_call_boundary_and_loop_hoists(
    inputs: &CallBoundaryInputs<'_>,
    use_positions: &mut [slot::BlockUsePositions],
    retained_uses: &mut Vec<(SelectedInstructionId, u16)>,
    snapshot_slot: Option<&mut Option<CallBoundarySnapshot>>,
) -> CallBoundaryPlan {
    let CallBoundaryInputs {
        function,
        register,
        victim,
        definitions,
        redefinitions_empty,
        dedicated_tie_uses,
        dominance,
        physical,
        pressure_block,
    } = *inputs;
    let block_count = function.blocks.len();
    if block_count == 0
        || definitions.len() != 1
        || !redefinitions_empty
        || is_spill_slot_reload_def(function, victim)
    {
        return CallBoundaryPlan::empty();
    }
    let def = &definitions[0];
    let def_block = def.block_index;
    let (def_start_index, def_fixed_view, is_entry_block_start_fixed) =
        match (def.position, super::decode_definition_anchor(def.anchor)) {
            (StoragePosition::AfterInstruction(_), Some(idx)) => {
                let def_instruction = &function.blocks[def_block].instructions[idx];
                let fixed = def_instruction.operands.iter().find_map(|op| {
                    (op.virtual_register == register && op.access != RegisterOperandAccess::Use)
                        .then_some(op.fixed_view)
                        .flatten()
                });
                (idx + 1, fixed.or(victim.entry_fixed_view), false)
            }
            (StoragePosition::BlockStart, _) => (
                0,
                victim.entry_fixed_view,
                victim.entry_fixed_view.is_some(),
            ),
            _ => return CallBoundaryPlan::empty(),
        };
    let effective_fixed_units = def_fixed_view.and_then(|view| fixed_view_units(physical, view));
    if def_fixed_view.is_some() && effective_fixed_units.is_none() {
        return CallBoundaryPlan::empty();
    }

    let mut local_snapshot = None;
    let snapshot = snapshot_slot
        .unwrap_or(&mut local_snapshot)
        .get_or_insert_with(|| CallBoundarySnapshot::build(function, dominance));
    let block_info = snapshot.block_info();
    let any_clobber = snapshot.any_clobber;
    if block_count == 1 && !any_clobber {
        return CallBoundaryPlan::empty();
    }
    let successors = &snapshot.succs;
    let predecessors = &snapshot.preds;
    let total_backedges = snapshot.total_backedges;
    let succs_of = |block_idx: usize| -> &[u32] { successors.row(block_idx as u32) };
    let preds_of = |block_idx: usize| -> &[u32] { predecessors.row(block_idx as u32) };

    // First clobber at or after `def_start_idx` in `def_block`.
    let def_block_first_clobber = function.blocks[def_block].instructions[def_start_index..]
        .iter()
        .position(is_call_or_heavy_clobber)
        .map(|rel| def_start_index + rel);
    let def_block_has_clobber_after_def = def_block_first_clobber.is_some()
        || is_call_or_heavy_clobber(terminator_instruction(
            &function.blocks[def_block].terminator,
        ));

    // Count total remaining reloaded uses (instruction sites + end_of_block sites).
    let count_reloaded_sites = |positions: &[slot::BlockUsePositions]| -> usize {
        positions
            .iter()
            .map(|p| {
                p.unpinned.len() + p.pinned.len() + p.dedicated.len() + usize::from(p.end_of_block)
            })
            .sum()
    };

    let mut retained_end_of_block: Vec<bool> = Vec::new();

    // --- Part A: Call-Boundary Split (Case 1) ---
    // Retain uses of `register` in strictly barrier-free blocks reachable from
    // `(def_block, def_start_idx)` without passing through any call/heavy-clobber
    // (or physical-unit conflict for a fixed entry parameter), whenever
    // `register` actually has at least one post-barrier reloaded use.
    let allow_part_a = any_clobber && (def_fixed_view.is_none() || is_entry_block_start_fixed);
    if allow_part_a {
        let mut block_first_barrier = vec![NO_CLOBBER; block_count];
        let mut block_has_barrier = vec![false; block_count];
        for b in 0..block_count {
            let mut first = if block_info[b].first_clobber != NO_CLOBBER {
                Some(block_info[b].first_clobber as usize)
            } else {
                None
            };
            let mut has_any = block_info[b].has_clobber;
            if let Some(fixed_units) = &effective_fixed_units {
                let (fixed_first, fixed_any) = block_first_fixed_conflict(
                    &function.blocks[b],
                    0,
                    register,
                    fixed_units,
                    physical,
                );
                if let Some(index) = fixed_first {
                    first = Some(first.map_or(index, |existing| existing.min(index)));
                }
                has_any |= fixed_any;
            }
            if let Some(index) = first {
                block_first_barrier[b] = index as u32;
            }
            block_has_barrier[b] = has_any;
        }
        let (def_first_barrier, def_has_barrier_after_def) =
            if let Some(fixed_units) = &effective_fixed_units {
                let (fixed_first, fixed_any) = block_first_fixed_conflict(
                    &function.blocks[def_block],
                    def_start_index,
                    register,
                    fixed_units,
                    physical,
                );
                let first = match (def_block_first_clobber, fixed_first) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                };
                (first, def_block_has_clobber_after_def || fixed_any)
            } else {
                (def_block_first_clobber, def_block_has_clobber_after_def)
            };

        let mut call_free_entry = vec![false; block_count];
        let mut via_clobber_entry = vec![false; block_count];
        let mut queue: Vec<usize> = Vec::new();

        if !def_has_barrier_after_def {
            for &succ_u32 in succs_of(def_block) {
                let succ = succ_u32 as usize;
                if !call_free_entry[succ] {
                    call_free_entry[succ] = true;
                    queue.push(succ);
                }
            }
        }
        let mut head = 0;
        while head < queue.len() {
            let b = queue[head];
            head += 1;
            if !block_has_barrier[b] {
                for &succ_u32 in succs_of(b) {
                    let succ = succ_u32 as usize;
                    if !call_free_entry[succ] {
                        call_free_entry[succ] = true;
                        queue.push(succ);
                    }
                }
            }
        }

        // Seed `via_clobber_entry` with successors of any reachable barrier.
        queue.clear();
        if def_has_barrier_after_def {
            for &succ_u32 in succs_of(def_block) {
                let succ = succ_u32 as usize;
                if !via_clobber_entry[succ] {
                    via_clobber_entry[succ] = true;
                    queue.push(succ);
                }
            }
        }
        for b in 0..block_count {
            if call_free_entry[b] && block_has_barrier[b] {
                for &succ_u32 in succs_of(b) {
                    let succ = succ_u32 as usize;
                    if !via_clobber_entry[succ] {
                        via_clobber_entry[succ] = true;
                        queue.push(succ);
                    }
                }
            }
        }
        head = 0;
        while head < queue.len() {
            let b = queue[head];
            head += 1;
            for &succ_u32 in succs_of(b) {
                let succ = succ_u32 as usize;
                if !via_clobber_entry[succ] {
                    via_clobber_entry[succ] = true;
                    queue.push(succ);
                }
            }
        }

        // Check whether at least one reloaded use lies AFTER a barrier (so
        // retaining strictly barrier-free uses strictly eliminates barrier crossing).
        let mut has_post_clobber_use = false;
        for (b, use_position_index) in use_positions.iter().enumerate() {
            let has_any = !use_position_index.unpinned.is_empty()
                || !use_position_index.pinned.is_empty()
                || !use_position_index.dedicated.is_empty()
                || use_position_index.end_of_block;
            if !has_any {
                continue;
            }
            if b == def_block {
                if let Some(clobber_idx) = def_first_barrier
                    && (use_position_index.unpinned.iter().any(|&i| i > clobber_idx)
                        || use_position_index.pinned.iter().any(|&i| i > clobber_idx)
                        || use_position_index
                            .dedicated
                            .iter()
                            .any(|&i| i > clobber_idx)
                        || use_position_index.end_of_block)
                {
                    has_post_clobber_use = true;
                    break;
                }
                if def_has_barrier_after_def && use_position_index.end_of_block {
                    has_post_clobber_use = true;
                    break;
                }
            } else if via_clobber_entry[b] {
                has_post_clobber_use = true;
                break;
            } else if call_free_entry[b] && block_first_barrier[b] != NO_CLOBBER {
                let clobber_idx = block_first_barrier[b] as usize;
                if use_position_index.unpinned.iter().any(|&i| i > clobber_idx)
                    || use_position_index.pinned.iter().any(|&i| i > clobber_idx)
                    || use_position_index
                        .dedicated
                        .iter()
                        .any(|&i| i > clobber_idx)
                    || use_position_index.end_of_block
                {
                    has_post_clobber_use = true;
                    break;
                }
            }
        }

        if has_post_clobber_use {
            let mut remaining = count_reloaded_sites(use_positions);
            let mut retained_indices = Vec::new();
            let mut ops: Vec<u16> = Vec::new();
            for b in 0..block_count {
                let (limit_index, can_retain_end) = if b == def_block {
                    (
                        def_first_barrier.unwrap_or(usize::MAX),
                        !def_has_barrier_after_def,
                    )
                } else if call_free_entry[b] && !via_clobber_entry[b] {
                    (
                        if block_first_barrier[b] != NO_CLOBBER {
                            block_first_barrier[b] as usize
                        } else {
                            usize::MAX
                        },
                        !block_has_barrier[b],
                    )
                } else {
                    continue;
                };
                if remaining <= 1 {
                    break;
                }
                let block = &function.blocks[b];
                let dedicated = dedicated_tie_uses.block_slice(b);
                retained_indices.clear();
                for &inst_idx in &use_positions[b].unpinned {
                    if remaining <= 1 {
                        break;
                    }
                    if b == def_block && inst_idx < def_start_index {
                        continue;
                    }
                    if inst_idx >= limit_index {
                        break;
                    }
                    let instruction = &block.instructions[inst_idx];
                    let mut all_ok = true;
                    ops.clear();
                    for op in &instruction.operands {
                        if op.virtual_register != register
                            || !matches!(
                                op.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            )
                        {
                            continue;
                        }
                        if op.fixed_view.is_some()
                            || op.access == RegisterOperandAccess::UseDef
                            || dedicated.binary_search(&(inst_idx, op.operand)).is_ok()
                        {
                            all_ok = false;
                            break;
                        }
                        ops.push(op.operand);
                    }
                    if all_ok && !ops.is_empty() {
                        for &op_idx in &ops {
                            retained_uses.push((instruction.id, op_idx));
                        }
                        retained_indices.push(inst_idx);
                        remaining -= 1;
                    }
                }
                if !retained_indices.is_empty() {
                    let mut cursor = 0;
                    use_positions[b].unpinned.retain(|&val| {
                        while cursor < retained_indices.len() && retained_indices[cursor] < val {
                            cursor += 1;
                        }
                        retained_indices.get(cursor).copied() != Some(val)
                    });
                }
                if can_retain_end
                    && remaining > 1
                    && use_positions[b].end_of_block
                    && block_has_unpinned_end_use(block, register)
                    && !block_has_fixed_or_structural_end_use(block, register)
                {
                    if retained_end_of_block.is_empty() {
                        retained_end_of_block.resize(block_count, false);
                    }
                    retained_end_of_block[b] = true;
                    use_positions[b].end_of_block = false;
                    remaining -= 1;
                }
            }
        }
    }
    if retained_uses.len() > 1 && !retained_uses.windows(2).all(|pair| pair[0] < pair[1]) {
        retained_uses.sort_unstable();
        retained_uses.dedup();
    }

    // --- Part B: Call-Free Natural-Loop Preheader Reload Hoisting (Case 2) ---
    let mut hoisted_loop_reloads: Vec<HoistedLoopReload> = Vec::new();
    if total_backedges != 0 {
        let latches_table = &snapshot.latches;
        let mut seen = arena::EpochMarks::new(block_count);
        let mut stack: Vec<usize> = Vec::new();

        let mut candidate_loops: Vec<(usize, Vec<usize>)> = Vec::new();
        let mut non_loop_preds: Vec<usize> = Vec::new();
        let mut walk_seen = arena::EpochMarks::new(0);
        for header in 0..block_count {
            let latches = latches_table.row(header as u32);
            if latches.is_empty() || block_info[header].has_clobber || header == def_block {
                continue;
            }
            seen.clear();
            seen.mark(header as u32);
            let mut members = vec![header];
            let mut loop_valid = true;
            for &latch_u32 in latches {
                let latch = latch_u32 as usize;
                if latch == def_block
                    || block_info[latch].has_clobber
                    || !dominance.dominates(header, latch)
                {
                    loop_valid = false;
                    break;
                }
                if seen.mark(latch_u32) {
                    stack.push(latch);
                }
            }
            while loop_valid && let Some(node) = stack.pop() {
                members.push(node);
                for &pred_u32 in preds_of(node) {
                    let pred = pred_u32 as usize;
                    if !seen.is_marked(pred_u32) {
                        if pred == def_block
                            || block_info[pred].has_clobber
                            || !dominance.dominates(header, pred)
                        {
                            loop_valid = false;
                            break;
                        }
                        seen.mark(pred_u32);
                        stack.push(pred);
                    }
                }
            }
            stack.clear();
            // Hoisting a reload across the failed definition recreates the
            // interference that this spill was selected to remove.
            if !loop_valid
                || pressure_block.is_some_and(|block| {
                    members
                        .iter()
                        .any(|&member| function.blocks[member].id == block)
                })
            {
                continue;
            }
            // Find a valid call-free hoisting preheader for `header`:
            // - If `header` has a unique non-loop predecessor `P`, use `P`.
            // - If `header` has multiple non-loop predecessors, use `idom(header)`
            //   when every intermediate block on paths from `idom(header)` to
            //   `header`'s non-loop predecessors is call-free (so the hoisted reload
            //   at the end of `idom(header)` never crosses a call before entering `L`).
            non_loop_preds.clear();
            for &pred_u32 in preds_of(header) {
                if !seen.is_marked(pred_u32) {
                    non_loop_preds.push(pred_u32 as usize);
                }
            }
            if non_loop_preds.is_empty() {
                continue;
            }
            let preheader = if non_loop_preds.len() == 1 {
                let p = non_loop_preds[0];
                if !dominance.dominates(def_block, p) {
                    continue;
                }
                p
            } else {
                // Find immediate dominator of `header` (deepest strict dominator).
                let mut idom: Option<usize> = None;
                for d in 0..block_count {
                    if d == header || seen.is_marked(d as u32) || !dominance.dominates(d, header) {
                        continue;
                    }
                    if idom.is_none_or(|cur| dominance.dominates(cur, d)) {
                        idom = Some(d);
                    }
                }
                let Some(idom) = idom else {
                    continue;
                };
                if !dominance.dominates(def_block, idom) {
                    continue;
                }
                // Verify every intermediate block between `idom` (exclusive) and
                // `non_loop_preds` (inclusive) is call-free using reused `EpochMarks`.
                walk_seen.clear_and_resize(block_count);
                stack.extend_from_slice(&non_loop_preds);
                let mut path_call_free = true;
                while let Some(b) = stack.pop() {
                    if b == idom || !walk_seen.mark(b as u32) {
                        continue;
                    }
                    if block_info[b].has_clobber || !dominance.dominates(idom, b) {
                        path_call_free = false;
                        break;
                    }
                    for &p_u32 in preds_of(b) {
                        let p = p_u32 as usize;
                        if p != idom && !walk_seen.is_marked(p_u32) {
                            stack.push(p);
                        }
                    }
                }
                stack.clear();
                if !path_call_free {
                    continue;
                }
                idom
            };
            if block_info[preheader].loop_depth >= block_info[header].loop_depth
                || is_call_or_heavy_clobber(terminator_instruction(
                    &function.blocks[preheader].terminator,
                ))
            {
                continue;
            }
            // Verify at least one hoistable reloaded use exists inside `members`.
            let has_hoistable_use = members.iter().any(|&b| {
                !use_positions[b].unpinned.is_empty()
                    || (use_positions[b].end_of_block
                        && block_has_unpinned_end_use(&function.blocks[b], register)
                        && !block_has_fixed_or_structural_end_use(&function.blocks[b], register))
            });
            if !has_hoistable_use {
                continue;
            }
            members.sort_unstable();
            candidate_loops.push((preheader, members));
        }

        if !candidate_loops.is_empty() {
            // Prefer outermost (largest) call-free loops first so nested call-free loops
            // hoist all the way to the outermost call-free loop's preheader.
            candidate_loops.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));

            let mut claimed = vec![false; block_count];
            let mut is_hoist_preheader = vec![false; block_count];
            for (preheader, members) in candidate_loops {
                if claimed[preheader] || members.iter().any(|&b| claimed[b]) {
                    continue;
                }
                // Re-check that at least one hoistable use remains in `members`.
                let mut hoisted_any = false;
                for &b in &members {
                    if !use_positions[b].unpinned.is_empty() {
                        use_positions[b].unpinned.clear();
                        hoisted_any = true;
                    }
                    if !is_hoist_preheader[b]
                        && use_positions[b].end_of_block
                        && block_has_unpinned_end_use(&function.blocks[b], register)
                        && !block_has_fixed_or_structural_end_use(&function.blocks[b], register)
                    {
                        use_positions[b].end_of_block = false;
                        hoisted_any = true;
                    }
                }
                if !hoisted_any {
                    continue;
                }
                for &b in &members {
                    claimed[b] = true;
                }
                // Mark `preheader` as reading the spill slot at end-of-block so
                // `slot::assign` and `unit_effects` account for the hoisted reload.
                use_positions[preheader].end_of_block = true;
                is_hoist_preheader[preheader] = true;
                hoisted_loop_reloads.push(HoistedLoopReload {
                    preheader_block: preheader,
                    member_blocks: members,
                });
            }
        }
    }

    // --- Part C: Single-Definition Spill-Store LCD Sinking ---
    // If every remaining reload lies inside a dominated post-branch subgraph
    // (for example, past an early-exit fast path or inside a cold call refill
    // block), sink the spill store from `def_block` to `BlockStart` of the
    // lowest common dominator of all reload blocks whenever every path from
    // `def_block` to `target` is acyclic, clobber-free, pressure-free, and
    // conflict-free with any fixed view on `register`.
    let sunk_definition_block = if def.register == register && !def_block_has_clobber_after_def {
        let mut reload_blocks: Vec<usize> = Vec::new();
        let mut all_reloads_reachable = true;
        for (block_index, positions) in use_positions.iter().enumerate() {
            let has_reload = !positions.unpinned.is_empty()
                || !positions.pinned.is_empty()
                || !positions.dedicated.is_empty()
                || positions.end_of_block;
            if has_reload {
                if !dominance.is_reachable(block_index) {
                    all_reloads_reachable = false;
                    break;
                }
                reload_blocks.push(block_index);
            }
        }
        let target = if all_reloads_reachable {
            dominance.lowest_common_dominator(&reload_blocks)
        } else {
            None
        };
        target.filter(|&target| {
            let def_depth = block_info[def_block].loop_depth;
            let target_depth = block_info[target].loop_depth;
            let sink_scope_allowed = (def_depth == 0 && target_depth == 0)
                || (block_info[target].has_clobber && target_depth <= def_depth);
            if target == def_block
                || !dominance.dominates(def_block, target)
                || !sink_scope_allowed
                || pressure_block == Some(function.blocks[def_block].id)
                || (pressure_block == Some(function.blocks[target].id)
                    && !block_info[target].has_clobber)
            {
                return false;
            }
            // Do not interfere with same-slot Store64 coalescing when a reload
            // directly feeds a compiler spill store to another local slot.
            let feeds_local_spill_store = reload_blocks.iter().any(|&block_index| {
                let positions = &use_positions[block_index];
                positions
                    .unpinned
                    .iter()
                    .chain(&positions.pinned)
                    .chain(&positions.dedicated)
                    .any(|&inst_idx| {
                        function.blocks[block_index]
                            .instructions
                            .get(inst_idx)
                            .is_some_and(|instruction| {
                                slot::is_compiler_spill_store64(instruction)
                                    .is_some_and(|(value_reg, _)| value_reg == register)
                            })
                    })
            });
            if feeds_local_spill_store {
                return false;
            }
            if terminator_successors(&function.blocks[def_block].terminator)
                .into_iter()
                .any(|successor| !successor.work.is_empty())
            {
                return false;
            }
            if let Some(fixed_units) = &effective_fixed_units
                && block_has_fixed_conflict(
                    &function.blocks[def_block],
                    def_start_index,
                    register,
                    fixed_units,
                    physical,
                )
            {
                return false;
            }
            let target_preds = preds_of(target);
            if target_preds.is_empty() {
                return false;
            }
            let mut visited = arena::EpochMarks::new(block_count);
            let mut stack: Vec<usize> = Vec::new();
            for &pred_u32 in target_preds {
                let pred = pred_u32 as usize;
                if visited.mark(pred_u32) {
                    stack.push(pred);
                }
            }
            while let Some(block_index) = stack.pop() {
                if block_index == def_block {
                    continue;
                }
                if !dominance.dominates(def_block, block_index)
                    || dominance.dominates(target, block_index)
                    || block_info[block_index].has_clobber
                    || pressure_block == Some(function.blocks[block_index].id)
                {
                    return false;
                }
                if terminator_successors(&function.blocks[block_index].terminator)
                    .into_iter()
                    .any(|successor| !successor.work.is_empty())
                {
                    return false;
                }
                if let Some(fixed_units) = &effective_fixed_units
                    && block_has_fixed_conflict(
                        &function.blocks[block_index],
                        0,
                        register,
                        fixed_units,
                        physical,
                    )
                {
                    return false;
                }
                let block_preds = preds_of(block_index);
                if block_preds.is_empty() {
                    return false;
                }
                for &pred_u32 in block_preds {
                    let pred = pred_u32 as usize;
                    if visited.mark(pred_u32) {
                        stack.push(pred);
                    }
                }
            }
            true
        })
    } else {
        None
    };

    CallBoundaryPlan {
        retained_end_of_block,
        hoisted_loop_reloads,
        sunk_definition_block,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType};
    use std::sync::Arc;

    #[test]
    fn loop_hoist_rejects_preheader_with_clobbering_terminator() {
        let machine = MachineId::new(1).unwrap();
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let gpr = register_model::RegisterClassId(0);
        let victim_register = VirtualRegisterId(0);
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: register_model::RegisterConstraintKey::instruction(1),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let op = |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            class: gpr,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let succ = |block: u32, edge: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block + 1)).unwrap(),
            psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let victim = VirtualRegister {
            id: victim_register,
            class: gpr,
            scalar_type: i64_ty,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        };
        let mut b1_term = mk_inst(11, SelectedInstructionKind::Jump, Vec::new());
        b1_term.clobbers = (vec![
            register_model::RegisterUnitId(0),
            register_model::RegisterUnitId(1),
            register_model::RegisterUnitId(2),
            register_model::RegisterUnitId(3),
        ])
        .into();
        // B0 (defines r0) -> B1 (preheader with clobbering terminator) -> B2 (self-loop reading r0) -> B3 (return).
        let clobbering_preheader_fn = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![victim.clone()],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            op(0, 99, RegisterOperandAccess::Use),
                            op(1, 0, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(10, SelectedInstructionKind::Jump, Vec::new()),
                        successor: succ(1, 1),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: b1_term,
                        successor: succ(2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_inst(
                        1,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            op(0, 0, RegisterOperandAccess::Use),
                            op(1, 1, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: mk_inst(
                            12,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![op(0, 1, RegisterOperandAccess::Use)],
                        ),
                        when_nonzero: succ(2, 4),
                        when_zero: succ(3, 5),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(13, SelectedInstructionKind::ReturnUnit, Vec::new()),
                        psi_return_edge: EdgeId::new(6).unwrap(),
                    },
                },
            ]),
        };

        let dominance = BlockDominance::of_function(0, &clobbering_preheader_fn).unwrap();
        let definitions = vec![StorageDefinition {
            block_index: 0,
            position: StoragePosition::AfterInstruction(SelectedInstructionId(0)),
            register: victim_register,
            anchor: super::super::encode_definition_anchor(Some(0)).unwrap(),
        }];
        let dedicated_tie_uses = super::super::SparseBlockLists::empty();
        let mut use_positions = vec![
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions {
                unpinned: vec![0],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
            slot::BlockUsePositions::default(),
        ];
        let mut retained_uses = Vec::new();
        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let physical = environment.physical();
        let plan = plan_call_boundary_and_loop_hoists(
            &CallBoundaryInputs {
                function: &clobbering_preheader_fn,
                register: victim_register,
                victim: &victim,
                definitions: &definitions,
                redefinitions_empty: true,
                dedicated_tie_uses: &dedicated_tie_uses,
                dominance: &dominance,
                physical,
                pressure_block: None,
            },
            &mut use_positions,
            &mut retained_uses,
            None,
        );
        assert!(
            plan.hoisted_loop_reloads.is_empty(),
            "must not hoist reload before a clobbering preheader terminator"
        );
        assert_eq!(use_positions[2].unpinned, vec![0]);

        // Control: clearing the terminator clobbers allows hoisting into preheader B1.
        let mut clean_blocks: Vec<SelectedBlock> =
            clobbering_preheader_fn.blocks.iter().cloned().collect();
        clean_blocks[1].terminator = SelectedTerminator::Jump {
            instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
            successor: succ(2, 3),
        };
        let mut clean_fn = clobbering_preheader_fn;
        clean_fn.blocks = SelectedBlocks::from(clean_blocks);
        // Pressure inside the loop must leave the reload at its use.
        let pressured = plan_call_boundary_and_loop_hoists(
            &CallBoundaryInputs {
                function: &clean_fn,
                register: victim_register,
                victim: &victim,
                definitions: &definitions,
                redefinitions_empty: true,
                dedicated_tie_uses: &dedicated_tie_uses,
                dominance: &dominance,
                physical,
                pressure_block: Some(SelectedBlockId(2)),
            },
            &mut use_positions,
            &mut retained_uses,
            None,
        );
        assert!(pressured.hoisted_loop_reloads.is_empty());
        assert_eq!(use_positions[2].unpinned, vec![0]);
        assert!(!use_positions[1].end_of_block);

        let clean_plan = plan_call_boundary_and_loop_hoists(
            &CallBoundaryInputs {
                function: &clean_fn,
                register: victim_register,
                victim: &victim,
                definitions: &definitions,
                redefinitions_empty: true,
                dedicated_tie_uses: &dedicated_tie_uses,
                dominance: &dominance,
                physical,
                pressure_block: None,
            },
            &mut use_positions,
            &mut retained_uses,
            None,
        );
        assert_eq!(clean_plan.hoisted_loop_reloads.len(), 1);
        assert_eq!(clean_plan.hoisted_loop_reloads[0].preheader_block, 1);
        assert!(use_positions[1].end_of_block);
    }

    #[test]
    fn fixed_entry_param_retains_fast_path_and_sinks_store_into_cold_branch() {
        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let physical = environment.physical();
        let rdx_view = physical.model().view_named("rdx").unwrap().id;
        let rcx_view = physical.model().view_named("rcx").unwrap().id;
        let gpr = physical.model().view(rdx_view).unwrap().class;
        let machine = MachineId::new(1).unwrap();
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let victim_register = VirtualRegisterId(0);
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: register_model::RegisterConstraintKey::instruction(1),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let op = |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            class: gpr,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let succ = |block: u32, edge: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block + 1)).unwrap(),
            psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let victim = VirtualRegister {
            id: victim_register,
            class: gpr,
            scalar_type: i64_ty,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                parameter_index: 2,
            },
            entry_fixed_view: Some(rdx_view),
            definition_site: None,
        };
        let mut call_inst = mk_inst(2, SelectedInstructionKind::CopyI64, Vec::new());
        call_inst.clobbers = (vec![
            register_model::RegisterUnitId(0),
            register_model::RegisterUnitId(1),
            register_model::RegisterUnitId(2),
            register_model::RegisterUnitId(3),
        ])
        .into();

        // B0 (entry branch) -> B1 (fast path using r0) | B2 (cold call + reload of r0).
        let build_fn = |b0_extra: Vec<SelectedInstruction>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![victim.clone()],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: b0_extra,
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: mk_inst(
                            10,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![op(0, 5, RegisterOperandAccess::Use)],
                        ),
                        when_nonzero: succ(1, 1),
                        when_zero: succ(2, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_inst(
                        1,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            op(0, 0, RegisterOperandAccess::Use),
                            op(1, 6, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(11, SelectedInstructionKind::ReturnUnit, Vec::new()),
                        psi_return_edge: EdgeId::new(3).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![
                        call_inst.clone(),
                        mk_inst(
                            3,
                            SelectedInstructionKind::CopyI64,
                            vec![
                                op(0, 0, RegisterOperandAccess::Use),
                                op(1, 7, RegisterOperandAccess::Def),
                            ],
                        ),
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(12, SelectedInstructionKind::ReturnUnit, Vec::new()),
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        };

        let clean_fn = build_fn(Vec::new());
        let dominance = BlockDominance::of_function(0, &clean_fn).unwrap();
        let definitions = vec![StorageDefinition {
            block_index: 0,
            position: StoragePosition::BlockStart,
            register: victim_register,
            anchor: super::super::NO_DEFINITION_ANCHOR,
        }];
        let dedicated_tie_uses = super::super::SparseBlockLists::empty();
        let mut use_positions = vec![
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions {
                unpinned: vec![0],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
            slot::BlockUsePositions {
                unpinned: vec![1],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
        ];
        let mut retained_uses = Vec::new();
        let plan = plan_call_boundary_and_loop_hoists(
            &CallBoundaryInputs {
                function: &clean_fn,
                register: victim_register,
                victim: &victim,
                definitions: &definitions,
                redefinitions_empty: true,
                dedicated_tie_uses: &dedicated_tie_uses,
                dominance: &dominance,
                physical,
                pressure_block: None,
            },
            &mut use_positions,
            &mut retained_uses,
            None,
        );
        assert_eq!(retained_uses, vec![(SelectedInstructionId(1), 0)]);
        assert!(use_positions[1].unpinned.is_empty());
        assert_eq!(use_positions[2].unpinned, vec![1]);
        assert_eq!(plan.sunk_definition_block, Some(2));

        // Negative: an entry-block instruction with a fixed operand on `rdx`
        // conflicts with `victim.entry_fixed_view` and must refuse both
        // fast-path retention and sinking out of B0.
        let mut conflicting_op = op(0, 9, RegisterOperandAccess::Def);
        conflicting_op.fixed_view = Some(rdx_view);
        let conflict_fn = build_fn(vec![mk_inst(
            20,
            SelectedInstructionKind::CopyI64,
            vec![conflicting_op],
        )]);
        let mut conflict_uses = vec![
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions {
                unpinned: vec![0],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
            slot::BlockUsePositions {
                unpinned: vec![1],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
        ];
        let mut conflict_retained = Vec::new();
        let conflict_plan = plan_call_boundary_and_loop_hoists(
            &CallBoundaryInputs {
                function: &conflict_fn,
                register: victim_register,
                victim: &victim,
                definitions: &definitions,
                redefinitions_empty: true,
                dedicated_tie_uses: &dedicated_tie_uses,
                dominance: &dominance,
                physical,
                pressure_block: None,
            },
            &mut conflict_uses,
            &mut conflict_retained,
            None,
        );
        assert!(conflict_retained.is_empty());
        assert_eq!(conflict_plan.sunk_definition_block, None);

        // Positive control: a disjoint fixed operand (`rcx`) does not block sinking.
        let mut disjoint_op = op(0, 9, RegisterOperandAccess::Def);
        disjoint_op.fixed_view = Some(rcx_view);
        let disjoint_fn = build_fn(vec![mk_inst(
            21,
            SelectedInstructionKind::CopyI64,
            vec![disjoint_op],
        )]);
        let mut disjoint_uses = vec![
            slot::BlockUsePositions::default(),
            slot::BlockUsePositions {
                unpinned: vec![0],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
            slot::BlockUsePositions {
                unpinned: vec![1],
                pinned: Vec::new(),
                dedicated: Vec::new(),
                end_of_block: false,
                flexible: false,
            },
        ];
        let mut disjoint_retained = Vec::new();
        let disjoint_plan = plan_call_boundary_and_loop_hoists(
            &CallBoundaryInputs {
                function: &disjoint_fn,
                register: victim_register,
                victim: &victim,
                definitions: &definitions,
                redefinitions_empty: true,
                dedicated_tie_uses: &dedicated_tie_uses,
                dominance: &dominance,
                physical,
                pressure_block: None,
            },
            &mut disjoint_uses,
            &mut disjoint_retained,
            None,
        );
        assert_eq!(disjoint_retained, vec![(SelectedInstructionId(1), 0)]);
        assert_eq!(disjoint_plan.sunk_definition_block, Some(2));
    }
}
