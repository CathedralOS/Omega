// Keep call clobbers and temporary pressure on conditional loop paths local to those paths.

use std::sync::Arc;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    FrameStorageSlotId, FunctionLiveRanges, LiveRangePoint, LocalStorageSlotId, SelectedBlockId,
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedLocalStorageSlot, SelectedProgram, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_successors,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

use super::runtime_spill::derivation::{
    SpillAccessConstraints, SpillTransferKind, verify_spill_constraints,
};
use super::runtime_spill::{
    BlockDominance, SpillWidth, StorageDefinition, StoragePosition, next_instruction_id,
    next_register_id, slot::BlockUsePositions, unit_effects,
};
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::assignment::same_home::SameHomeComponents;
use crate::allocation::rewrites::settlement_gaps;

use crate::register_mask::UnitBitSet;

fn is_body_call_with_clobbers(instruction: &SelectedInstruction) -> bool {
    !instruction.clobbers.is_empty()
        && (instruction.kind.call_target().is_some()
            || matches!(
                instruction.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            ))
}

const BLOCK_FLAG_COLD: u8 = 1 << 0;
const BLOCK_FLAG_IN_LOOP: u8 = 1 << 1;
const BLOCK_FLAG_PGO_HOT: u8 = 1 << 2;

/// Classify each basic block with packed bitflags (`BLOCK_FLAG_COLD`,
/// `BLOCK_FLAG_IN_LOOP`, `BLOCK_FLAG_PGO_HOT`) plus whether the function has
/// any natural loops.
fn analyze_loop_block_flags(
    body: &SelectedFunction,
    dominance: &BlockDominance,
    pgo_profile: &optimization_core::PgoProfile,
) -> (Box<[u8]>, bool) {
    let block_count = body.blocks.len();
    let mut flags = vec![0u8; block_count];
    if block_count < 2 {
        return (flags.into_boxed_slice(), false);
    }
    let mut latches: Vec<usize> = Vec::new();
    let mut backedges: Vec<(usize, usize)> = Vec::new();
    let mut pred_builder = arena::CsrBuilder::new(block_count as u32);
    let mut seen = arena::EpochMarks::new(block_count);
    for (source_index, block) in body.blocks.iter().enumerate() {
        seen.clear();
        let mut is_latch = false;
        for succ in terminator_successors(&block.terminator) {
            if let Some(dst_idx) = body.block_index(succ.block)
                && seen.mark(dst_idx as u32)
            {
                pred_builder
                    .count(dst_idx as u32)
                    .expect("predecessor CSR count fits in u32");
                if dominance.dominates(dst_idx, source_index) {
                    backedges.push((dst_idx, source_index));
                    is_latch = true;
                }
            }
        }
        if is_latch {
            latches.push(source_index);
        }
    }
    let has_natural_loops = !backedges.is_empty();
    if has_natural_loops {
        // Build flat CSR predecessor list using `arena::CsrBuilder`.
        let mut pred_fill = pred_builder
            .start_fill::<u32>()
            .expect("predecessor CSR offsets fit in u32");
        for (source_index, block) in body.blocks.iter().enumerate() {
            seen.clear();
            for succ in terminator_successors(&block.terminator) {
                if let Some(dst_idx) = body.block_index(succ.block)
                    && seen.mark(dst_idx as u32)
                {
                    pred_fill
                        .push(dst_idx as u32, source_index as u32)
                        .expect("predecessor CSR scatter matches count pass");
                }
            }
        }
        let predecessors = pred_fill
            .finish()
            .expect("predecessor CSR fill matches count pass");

        if backedges.len() > 1 && !backedges.is_sorted() {
            backedges.sort_unstable();
        }

        let mut stack: Vec<usize> = Vec::new();
        let mut edge_cursor = 0usize;
        while edge_cursor < backedges.len() {
            let header = backedges[edge_cursor].0;
            seen.clear();
            seen.mark(header as u32);
            flags[header] |= BLOCK_FLAG_IN_LOOP;
            while edge_cursor < backedges.len() && backedges[edge_cursor].0 == header {
                let latch = backedges[edge_cursor].1;
                edge_cursor += 1;
                if seen.mark(latch as u32) {
                    flags[latch] |= BLOCK_FLAG_IN_LOOP;
                    stack.push(latch);
                }
            }
            while let Some(node) = stack.pop() {
                for &pred in predecessors.row(node as u32) {
                    if seen.mark(pred) {
                        flags[pred as usize] |= BLOCK_FLAG_IN_LOOP;
                        stack.push(pred as usize);
                    }
                }
            }
        }

        for (block_position, block) in body.blocks.iter().enumerate() {
            if block.instructions.is_empty() {
                continue;
            }
            let in_loop = (flags[block_position] & BLOCK_FLAG_IN_LOOP) != 0;
            // A conditional error exit can consume loop values after a call
            // without reaching the latch. Require a private exit directly from
            // the loop so a shared continuation cannot be mistaken for cold code.
            let private_exit = || {
                let &[predecessor] = predecessors.row(block_position as u32) else {
                    return false;
                };
                let predecessor = predecessor as usize;
                (flags[predecessor] & BLOCK_FLAG_IN_LOOP) != 0
                    && terminator_successors(&block.terminator).is_empty()
                    && terminator_successors(&body.blocks[predecessor].terminator)
                        .into_iter()
                        .any(|edge| {
                            body.block_index(edge.block)
                                .is_some_and(|index| (flags[index] & BLOCK_FLAG_IN_LOOP) != 0)
                        })
            };
            if !in_loop && !private_exit() {
                continue;
            }
            if latches
                .iter()
                .any(|&latch| dominance.dominates(block_position, latch))
            {
                continue;
            }
            flags[block_position] |= BLOCK_FLAG_COLD;
        }
    }

    // Empirical PGO overrides structural guesses when edge counts cover this function.
    let machine_id = body.machine.get();
    if let Some(machine_max) = pgo_profile
        .machine_max_count(machine_id)
        .filter(|&count| count > 0)
    {
        let entry_index = body.block_index(body.entry_block).unwrap_or(0);
        for (block_position, block) in body.blocks.iter().enumerate() {
            if block_position == entry_index || block.instructions.is_empty() {
                continue;
            }
            let Some(sample_count) = pgo_profile.block_execution_count(machine_id, block.id.0)
            else {
                continue;
            };
            if sample_count == 0 || sample_count.saturating_mul(20) < machine_max {
                flags[block_position] |= BLOCK_FLAG_COLD;
                flags[block_position] &= !BLOCK_FLAG_PGO_HOT;
            } else if sample_count >= 16 && sample_count.saturating_mul(5) >= machine_max {
                flags[block_position] &= !BLOCK_FLAG_COLD;
                flags[block_position] |= BLOCK_FLAG_PGO_HOT;
            }
        }
    }
    (flags.into_boxed_slice(), has_natural_loops)
}

/// Identify cold call blocks combining structural conditional-loop analysis
/// with optional empirical `PgoProfile` block execution frequencies.
#[cfg(test)]
fn conditional_loop_blocks(
    body: &SelectedFunction,
    dominance: &BlockDominance,
    pgo_profile: &optimization_core::PgoProfile,
) -> Vec<bool> {
    let (flags, _) = analyze_loop_block_flags(body, dominance, pgo_profile);
    flags
        .iter()
        .map(|&flag| (flag & BLOCK_FLAG_COLD) != 0)
        .collect()
}

#[derive(Clone, Copy)]
struct IndexedCallSite {
    block_idx: usize,
    block_id: SelectedBlockId,
    inst_idx: usize,
    after_point: LiveRangePoint, // Point immediately after the call (`block_start + 2*inst_idx + 1`).
    is_cold: bool, // True when `block_idx` is a conditional cold call block in a natural loop.
    outside_loop: bool, // True when the function has natural loops and `block_idx` is an outer non-PGO-hot block.
}

#[derive(Clone, Copy)]
struct ColdCallRegSlot {
    range_index: u32, // `u32::MAX` when unmapped.
    rejected: bool,
    component_used_in_loop: u8, // 0 = unknown, 1 = not referenced in any loop, 2 = referenced in a loop.
    component_non_cold: u8, // 0 = unknown, 1 = no unsplittable call crossed, 2 = crosses unsplittable call.
}

impl Default for ColdCallRegSlot {
    fn default() -> Self {
        Self {
            range_index: u32::MAX,
            rejected: false,
            component_used_in_loop: 0,
            component_non_cold: 0,
        }
    }
}

/// Reusable per-function state for [`ColdCallSplitState::plan_split`].
///
/// `block_flags` depends only on CFG edges and dominance (invariant across the
/// entire function recovery loop). The round state (`call_sites`, `pressure`,
/// and `regs`) depends only on the immutable `(SelectedFunction,
/// FunctionLiveRanges)` snapshot and is reused across every iteration within a
/// round until a rewrite changes either `Arc`.
#[derive(Default)]
pub(crate) struct ColdCallSplitState {
    block_flags: Option<Box<[u8]>>,
    has_cold_blocks: bool,
    has_natural_loops: bool,
    snapshot_function: Option<Arc<SelectedFunction>>,
    snapshot_ranges: Option<Arc<FunctionLiveRanges>>,
    round_valid: bool,
    has_work: bool,
    word_class: Option<register_model::RegisterClassId>,
    call_sites: Vec<IndexedCallSite>,
    pressure: Vec<bool>,
    regs: Vec<ColdCallRegSlot>,
    class_units: Vec<Option<UnitBitSet>>,
    pressure_scratch: Vec<isize>,
    block_call_indices: Vec<usize>,
}

pub(crate) struct ColdCallSplitInputs<'a, 'env> {
    pub(crate) function_index: usize,
    pub(crate) ranges: &'a Arc<FunctionLiveRanges>,
    pub(crate) same_home: &'a SameHomeComponents,
    pub(crate) environment: &'env ValidatedTargetRegisterEnvironment,
    pub(crate) dominance: &'a BlockDominance,
}

impl ColdCallSplitState {
    /// Plan one split without mutating `source` so callers can batch disjoint
    /// cold-call splits in a single rewrite pass per round.
    pub(crate) fn plan_split<'env>(
        &mut self,
        source: &impl ValidatedSelectedAnalysis,
        inputs: &ColdCallSplitInputs<'_, 'env>,
        candidates: impl FnOnce() -> Vec<VirtualRegisterId>,
    ) -> Option<PlannedColdCallSplit<'env>> {
        plan_cold_call_split(self, source, inputs, candidates)
    }

    pub(crate) fn clear_for_next_function(&mut self) {
        self.block_flags = None;
        self.has_cold_blocks = false;
        self.has_natural_loops = false;
        self.snapshot_function = None;
        self.snapshot_ranges = None;
        self.round_valid = false;
        self.has_work = false;
        self.word_class = None;
        self.call_sites.clear();
        self.pressure.clear();
        self.regs.clear();
        self.class_units.clear();
        self.pressure_scratch.clear();
        self.block_call_indices.clear();
    }
}

/// Planned cold-call split for one virtual register on the current immutable
/// `SelectedFunction` snapshot, ready to be applied alone or in a batch.
pub(crate) struct PlannedColdCallSplit<'env> {
    pub(crate) candidate: VirtualRegisterId,
    slot_id: LocalStorageSlotId,
    descriptor: selected_instructions::SelectedLocalStorageSlot,
    constraints: SpillAccessConstraints<'env>,
    intervals: Vec<(usize, usize, usize)>, // `(block_idx, start_inst_idx, end_inst_idx)`.
}

fn clobbers_intersect_class(clobbers: &[RegisterUnitId], class_units: &UnitBitSet) -> bool {
    clobbers.iter().any(|&unit| class_units.contains(unit))
}

// Block domains and disjoint live fragments follow program point order.
// Visit only calls inside the half-open fragments, preserving instruction order,
// using a monotonic cursor over `sites` instead of re-searching from index 0.
struct CrossedCallsIter<'a> {
    func: &'a SelectedFunction,
    sites: &'a [IndexedCallSite],
    fragments: &'a [selected_instructions::LiveRangeFragment],
    register: VirtualRegisterId,
    frag_idx: usize,
    site_idx: usize,
}

impl<'a> Iterator for CrossedCallsIter<'a> {
    type Item = (IndexedCallSite, &'a [RegisterUnitId]);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let fragment = self.fragments.get(self.frag_idx)?;
            if self.site_idx >= self.sites.len() {
                return None;
            }
            if self.sites[self.site_idx].after_point < fragment.start {
                let remaining = &self.sites[self.site_idx..];
                self.site_idx +=
                    remaining.partition_point(|site| site.after_point < fragment.start);
                if self.site_idx >= self.sites.len() {
                    return None;
                }
            }
            let site = self.sites[self.site_idx];
            if site.after_point >= fragment.end {
                self.frag_idx += 1;
                continue;
            }
            self.site_idx += 1;
            if site.block_id != fragment.block {
                continue;
            }
            let instruction = &self.func.blocks[site.block_idx].instructions[site.inst_idx];
            if instruction.operands.iter().any(|operand| {
                operand.virtual_register == self.register
                    && matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    )
            }) {
                continue;
            }
            return Some((site, instruction.clobbers.as_slice()));
        }
    }
}

fn crossed_calls<'a>(
    func: &'a SelectedFunction,
    sites: &'a [IndexedCallSite],
    ranges: &'a selected_instructions::FunctionLiveRanges,
    range: &selected_instructions::VirtualLiveRange,
    register: VirtualRegisterId,
) -> CrossedCallsIter<'a> {
    let range_fragments = ranges.fragments(range);
    let fragments = if sites.is_empty()
        || range_fragments.is_empty()
        || range_fragments.last().unwrap().end <= sites[0].after_point
        || range_fragments[0].start > sites.last().unwrap().after_point
    {
        &[][..]
    } else {
        range_fragments
    };
    CrossedCallsIter {
        func,
        sites,
        fragments,
        register,
        frag_idx: 0,
        site_idx: 0,
    }
}

fn append_block_call_intervals(
    block_index: usize,
    block: &selected_instructions::SelectedBlock,
    call_indices: &[usize],
    virtual_register_id: VirtualRegisterId,
    out: &mut Vec<(usize, usize, usize)>,
) -> bool {
    let start_len = out.len();
    for &call_idx in call_indices {
        let call_instruction = &block.instructions[call_idx];
        // Never split around a call that defines `reg` or pins `reg` to a fixed view.
        if call_instruction.operands.iter().any(|operand| {
            operand.virtual_register == virtual_register_id
                && (operand.fixed_view.is_some()
                    || matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ))
        }) {
            out.truncate(start_len);
            return false;
        }
        if out.len() > start_len
            && let Some(last) = out.last_mut()
        {
            // Merge adjacent calls in the same cold block if no instruction
            // strictly between `last.2` and `call_idx` (nor `call_idx` itself)
            // touches `reg`.
            let touched_between = block.instructions[(last.2 + 1)..=call_idx]
                .iter()
                .any(|inst| {
                    inst.operands
                        .iter()
                        .any(|operand| operand.virtual_register == virtual_register_id)
                });
            if !touched_between {
                last.2 = call_idx;
                continue;
            }
        }
        out.push((block_index, call_idx, call_idx));
    }
    out.len() > start_len
}

fn spill_width_for_register(virtual_register: &VirtualRegister) -> Option<SpillWidth> {
    match virtual_register.scalar_type {
        ScalarType::Integer(int) => match int.bits() {
            Some(8 | 16 | 32 | 64) => Some(SpillWidth::Word),
            Some(128) => Some(SpillWidth::Packed128),
            Some(256) => Some(SpillWidth::Packed256),
            Some(512) => Some(SpillWidth::Packed512),
            _ => None,
        },
        ScalarType::IeeeFloat(_) | ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
            Some(SpillWidth::Word)
        }
        ScalarType::Callable(_) => None,
    }
}

fn address_scalar_type() -> ScalarType {
    ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 address scalar type is valid"),
    )
}

fn direct_frame_operands(
    instruction_id: SelectedInstructionId,
    victim: VirtualRegisterId,
    row: &register_model::RegisterInstructionConstraint,
    address_type: ScalarType,
    next_register: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
) -> Option<([VirtualRegisterId; 2], usize)> {
    let mut virtual_registers = [victim, victim];
    let mut len = 1usize;
    if let Some(scratch_op) = row.operands.get(1) {
        let scratch_id = VirtualRegisterId(*next_register);
        *next_register = next_register.checked_add(1)?;
        new_vregs.push(VirtualRegister {
            id: scratch_id,
            scalar_type: address_type,
            class: scratch_op.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: instruction_id,
                operand: scratch_op.operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        virtual_registers[1] = scratch_id;
        len = 2;
    }
    Some((virtual_registers, len))
}

fn emit_cold_transfer(
    is_store: bool,
    constraints: &SpillAccessConstraints<'_>,
    slot: LocalStorageSlotId,
    victim: VirtualRegisterId,
    next_instruction: &mut u32,
    next_register: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    out_insts: &mut Vec<SelectedInstruction>,
) -> Option<()> {
    let frame_slot = FrameStorageSlotId::Local(slot);
    let address_type = address_scalar_type();
    let row = if is_store {
        constraints.store
    } else {
        constraints.load
    };
    let direct_kind = match (is_store, constraints.transfer_kind) {
        (true, SpillTransferKind::GprWordDirectFrame | SpillTransferKind::GprWordIndirectLoad) => {
            Some(SelectedInstructionKind::Store64 {
                slot: frame_slot.into(),
                byte_offset: 0,
            })
        }
        (false, SpillTransferKind::GprWordDirectFrame) => {
            Some(SelectedInstructionKind::Load64Frame {
                slot: frame_slot.into(),
                byte_offset: 0,
            })
        }
        (true, SpillTransferKind::FloatWordDirectFrame) => {
            Some(SelectedInstructionKind::StoreFloat64Frame {
                slot: frame_slot.into(),
                byte_offset: 0,
            })
        }
        (false, SpillTransferKind::FloatWordDirectFrame) => {
            Some(SelectedInstructionKind::LoadFloat64Frame {
                slot: frame_slot.into(),
                byte_offset: 0,
            })
        }
        (true, SpillTransferKind::PackedDirectFrame(width)) => Some(width.frame_store(frame_slot)),
        (false, SpillTransferKind::PackedDirectFrame(width)) => Some(width.frame_load(frame_slot)),
        _ => None,
    };
    if let Some(kind) = direct_kind {
        let instruction_id = SelectedInstructionId(*next_instruction);
        *next_instruction = next_instruction.checked_add(1)?;
        let (virtual_registers, vreg_len) = direct_frame_operands(
            instruction_id,
            victim,
            row,
            address_type,
            next_register,
            new_vregs,
        )?;
        out_insts.push(crate::allocation::rewrites::instruction(
            instruction_id,
            kind,
            row,
            &virtual_registers[..vreg_len],
        ));
        return Some(());
    }
    let indirect_kind = match (is_store, constraints.transfer_kind) {
        (false, SpillTransferKind::GprWordIndirectLoad) => {
            SelectedInstructionKind::Load64 { byte_offset: 0 }
        }
        (true, SpillTransferKind::PackedIndirect(width)) => width.indirect_store(),
        (false, SpillTransferKind::PackedIndirect(width)) => width.indirect_load(),
        _ => return None,
    };
    let address_instruction_id = SelectedInstructionId(*next_instruction);
    *next_instruction = next_instruction.checked_add(1)?;
    let transfer_id = SelectedInstructionId(*next_instruction);
    *next_instruction = next_instruction.checked_add(1)?;
    let address_register_id = VirtualRegisterId(*next_register);
    *next_register = next_register.checked_add(1)?;
    new_vregs.push(VirtualRegister {
        id: address_register_id,
        scalar_type: address_type,
        class: constraints.carrier_class,
        origin: VirtualRegisterOrigin::SpillAddress {
            instruction: address_instruction_id,
            register: victim,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    out_insts.push(crate::allocation::rewrites::instruction(
        address_instruction_id,
        SelectedInstructionKind::FrameAddress {
            slot: frame_slot.into(),
            byte_offset: 0,
        },
        constraints.address,
        &[address_register_id],
    ));
    out_insts.push(crate::allocation::rewrites::instruction(
        transfer_id,
        indirect_kind,
        row,
        &[address_register_id, victim],
    ));
    Some(())
}

fn emit_cold_store(
    constraints: &SpillAccessConstraints<'_>,
    slot: LocalStorageSlotId,
    victim: VirtualRegisterId,
    next_instruction: &mut u32,
    next_register: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    out_insts: &mut Vec<SelectedInstruction>,
) -> Option<()> {
    emit_cold_transfer(
        true,
        constraints,
        slot,
        victim,
        next_instruction,
        next_register,
        new_vregs,
        out_insts,
    )
}

fn emit_cold_reload(
    constraints: &SpillAccessConstraints<'_>,
    slot: LocalStorageSlotId,
    victim: VirtualRegisterId,
    next_instruction: &mut u32,
    next_register: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    out_insts: &mut Vec<SelectedInstruction>,
) -> Option<()> {
    emit_cold_transfer(
        false,
        constraints,
        slot,
        victim,
        next_instruction,
        next_register,
        new_vregs,
        out_insts,
    )
}

pub(crate) mod regions;

fn class_capacity(
    environment: &ValidatedTargetRegisterEnvironment,
    class_id: register_model::RegisterClassId,
) -> Option<usize> {
    let model = environment.physical().model();
    let reserved = environment.reservations().reserved_units();
    let class = model.class(class_id)?;
    let capacity = class
        .views
        .iter()
        .filter_map(|id| model.view(*id))
        .filter(|view| {
            view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|unit| reserved.binary_search(unit).is_err())
        })
        .count();
    Some(capacity)
}

fn word_capacity(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<(register_model::RegisterClassId, usize)> {
    let word = environment
        .constraint(environment.selected_keys_ref().materialize_i64)?
        .operands
        .first()?
        .class;
    Some((word, class_capacity(environment, word)?))
}

/// Half-open fragments let a dying operand and its replacement share a home.
fn peak_pressure_for_classes(
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    active: &[bool],
    matches_class: impl Fn(register_model::RegisterClassId) -> bool,
) -> Vec<usize> {
    let block_count = active.len();
    let mut peaks = vec![0usize; block_count];
    let mut block_offsets = vec![u32::MAX; block_count];
    let mut total_slots = 0usize;
    for block_index in 0..block_count {
        if active[block_index] {
            let domain = &ranges.block_domains[block_index];
            let len = (domain.end.0 - domain.start.0) as usize + 1;
            block_offsets[block_index] = total_slots as u32;
            total_slots += len;
        }
    }
    if total_slots == 0 {
        return peaks;
    }
    let mut scratch = vec![0isize; total_slots];
    let fast_block_index = |block_id: SelectedBlockId| -> Option<usize> {
        let direct = block_id.0 as usize;
        if function
            .blocks
            .get(direct)
            .is_some_and(|block| block.id == block_id)
        {
            Some(direct)
        } else {
            function.block_index(block_id)
        }
    };
    for range in ranges
        .virtual_registers
        .iter()
        .filter(|range| matches_class(range.class))
    {
        for fragment in ranges.fragments(range) {
            let Some(index) = fast_block_index(fragment.block) else {
                continue;
            };
            let base = block_offsets[index];
            if base == u32::MAX {
                continue;
            }
            let domain = &ranges.block_domains[index];
            let base = base as usize;
            scratch[base + (fragment.start.0 - domain.start.0) as usize] += 1;
            scratch[base + (fragment.end.0 - domain.start.0) as usize] -= 1;
        }
    }
    for block_index in 0..block_count {
        let base = block_offsets[block_index];
        if base == u32::MAX {
            continue;
        }
        let domain = &ranges.block_domains[block_index];
        let len = (domain.end.0 - domain.start.0) as usize + 1;
        let base = base as usize;
        let mut live = 0isize;
        let mut max_live = 0usize;
        for &delta in &scratch[base..base + len] {
            live += delta;
            if live > 0 {
                max_live = max_live.max(live as usize);
            }
        }
        peaks[block_index] = max_live;
    }
    peaks
}

/// Half-open fragments let a dying operand and its replacement share a home.
fn peak_pressure_into(
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    block_flags: &[u8],
    class: register_model::RegisterClassId,
    capacity: usize,
    scratch: &mut Vec<isize>,
    out_over_capacity: &mut Vec<bool>,
) {
    let block_count = block_flags.len();
    out_over_capacity.clear();
    out_over_capacity.resize(block_count, false);
    // Pack only cold blocks into one flat difference-array scratch buffer to
    // avoid allocating one `Vec<isize>` per block.
    let mut block_offsets = vec![u32::MAX; block_count];
    let mut total_slots = 0usize;
    for block_index in 0..block_count {
        if (block_flags[block_index] & BLOCK_FLAG_COLD) != 0 {
            let domain = &ranges.block_domains[block_index];
            let len = (domain.end.0 - domain.start.0) as usize + 1;
            block_offsets[block_index] = total_slots as u32;
            total_slots += len;
        }
    }
    if total_slots == 0 {
        return;
    }
    if scratch.len() < total_slots {
        scratch.resize(total_slots, 0);
    }
    scratch[..total_slots].fill(0);
    let fast_block_index = |block_id: SelectedBlockId| -> Option<usize> {
        let direct = block_id.0 as usize;
        if function
            .blocks
            .get(direct)
            .is_some_and(|block| block.id == block_id)
        {
            Some(direct)
        } else {
            function.block_index(block_id)
        }
    };
    for range in ranges
        .virtual_registers
        .iter()
        .filter(|range| range.class == class)
    {
        for fragment in ranges.fragments(range) {
            let Some(index) = fast_block_index(fragment.block) else {
                continue;
            };
            let base = block_offsets[index];
            if base == u32::MAX {
                continue;
            }
            let domain = &ranges.block_domains[index];
            let base = base as usize;
            scratch[base + (fragment.start.0 - domain.start.0) as usize] += 1;
            scratch[base + (fragment.end.0 - domain.start.0) as usize] -= 1;
        }
    }
    for block_index in 0..block_count {
        let base = block_offsets[block_index];
        if base == u32::MAX {
            continue;
        }
        let domain = &ranges.block_domains[block_index];
        let len = (domain.end.0 - domain.start.0) as usize + 1;
        let base = base as usize;
        let mut live = 0isize;
        for &delta in &scratch[base..base + len] {
            live += delta;
            if live > capacity as isize {
                out_over_capacity[block_index] = true;
                break;
            }
        }
    }
}

/// Split one candidate around conditional calls or an over-capacity block
/// body. Both forms share the same unit-effect and settlement checks.
#[cfg(test)]
pub(crate) fn try_split_cold_call_register(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    ranges: &FunctionLiveRanges,
    candidates: impl FnOnce() -> Vec<VirtualRegisterId>,
    same_home: &SameHomeComponents,
    environment: &ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
) -> Option<(VirtualRegisterId, SelectedProgram)> {
    let mut state = ColdCallSplitState::default();
    let ranges_arc = Arc::new(ranges.clone());
    let planned = state.plan_split(
        source,
        &ColdCallSplitInputs {
            function_index,
            ranges: &ranges_arc,
            same_home,
            environment,
            dominance,
        },
        candidates,
    )?;
    let candidate = planned.candidate;
    let transformed = apply_cold_call_splits_batch(
        source.selected_plan().clone(),
        function_index,
        vec![planned],
    )?;
    Some((
        candidate,
        SelectedProgram {
            plan: Arc::new(transformed),
            optimization_unit: source.optimization_unit_identity(),
            work_schedule: source.work_schedule_identity(),
        },
    ))
}

fn plan_cold_call_split<'env>(
    state: &mut ColdCallSplitState,
    source: &impl ValidatedSelectedAnalysis,
    inputs: &ColdCallSplitInputs<'_, 'env>,
    candidates: impl FnOnce() -> Vec<VirtualRegisterId>,
) -> Option<PlannedColdCallSplit<'env>> {
    let ColdCallSplitInputs {
        function_index,
        ranges: ranges_arc,
        same_home,
        environment,
        dominance,
    } = *inputs;
    let plan = source.selected_plan();
    let function_arc = plan.functions.shared_at(function_index)?;
    let function = function_arc.as_ref();
    let ranges = ranges_arc.as_ref();
    if state.block_flags.is_none() {
        let (flags, has_natural_loops) =
            analyze_loop_block_flags(function, dominance, plan.contracts.pgo_profile());
        state.has_cold_blocks = flags.iter().any(|&flag| (flag & BLOCK_FLAG_COLD) != 0);
        state.has_natural_loops = has_natural_loops;
        state.block_flags = Some(flags);
    }
    if !state.has_cold_blocks && !state.has_natural_loops {
        return None;
    }

    let snapshot_matches = state
        .snapshot_function
        .as_ref()
        .is_some_and(|existing| Arc::ptr_eq(existing, &function_arc))
        && state
            .snapshot_ranges
            .as_ref()
            .is_some_and(|existing| Arc::ptr_eq(existing, ranges_arc));

    let model = environment.physical().model();
    let reserved = environment.reservations().reserved_units();
    if state.class_units.len() < model.classes.len() {
        state.class_units.resize(model.classes.len(), None);
    }

    if !snapshot_matches {
        state.snapshot_function = Some(Arc::clone(&function_arc));
        state.snapshot_ranges = Some(Arc::clone(ranges_arc));
        state.round_valid = false;
        state.has_work = false;
        state.call_sites.clear();
        let block_flags = state.block_flags.as_deref().unwrap();
        let has_natural_loops = state.has_natural_loops;
        let mut domain_ok = true;
        for (block_idx, sb) in function.blocks.iter().enumerate() {
            let Some(domain) = ranges.block_domains.get(block_idx) else {
                domain_ok = false;
                break;
            };
            if domain.block != sb.id {
                domain_ok = false;
                break;
            }
            let expected_len = (sb.instructions.len() as u32)
                .checked_add(1)
                .and_then(|count| count.checked_mul(2));
            if expected_len.and_then(|count| domain.start.0.checked_add(count))
                != Some(domain.end.0)
            {
                domain_ok = false;
                break;
            }
            let flag = block_flags[block_idx];
            let is_cold = (flag & BLOCK_FLAG_COLD) != 0;
            let outside_loop =
                has_natural_loops && (flag & (BLOCK_FLAG_IN_LOOP | BLOCK_FLAG_PGO_HOT)) == 0;
            for (inst_idx, inst) in sb.instructions.iter().enumerate() {
                if is_body_call_with_clobbers(inst) {
                    let after_point = LiveRangePoint(domain.start.0 + (inst_idx as u32) * 2 + 1);
                    state.call_sites.push(IndexedCallSite {
                        block_idx,
                        block_id: sb.id,
                        inst_idx,
                        after_point,
                        is_cold,
                        outside_loop,
                    });
                }
            }
        }
        if !domain_ok {
            return None;
        }
        let (word_class, capacity) = word_capacity(environment)?;
        state.word_class = Some(word_class);
        peak_pressure_into(
            function,
            ranges,
            block_flags,
            word_class,
            capacity,
            &mut state.pressure_scratch,
            &mut state.pressure,
        );
        state.round_valid = true;
        state.has_work = state.pressure.iter().any(|&over| over)
            || state
                .call_sites
                .iter()
                .any(|site| site.is_cold || site.outside_loop);
        if !state.has_work {
            return None;
        }
        let max_reg_id = function
            .virtual_registers
            .iter()
            .map(|range| range.id.0 as usize)
            .max()
            .unwrap_or(0);
        state.regs.clear();
        state
            .regs
            .resize(max_reg_id + 1, ColdCallRegSlot::default());
        for (range_index, range) in ranges.virtual_registers.iter().enumerate() {
            if let Some(slot) = state.regs.get_mut(range.virtual_register.0 as usize) {
                slot.range_index = range_index as u32;
            }
        }
    }

    if !state.round_valid || !state.has_work {
        return None;
    }
    let word_class = state.word_class?;
    let block_flags = state.block_flags.as_deref().unwrap();
    let has_natural_loops = state.has_natural_loops;

    for candidate in candidates() {
        let candidate_slot = candidate.0 as usize;
        if state
            .regs
            .get(candidate_slot)
            .is_some_and(|slot| slot.rejected)
        {
            continue;
        }
        let mark_rejected = |regs: &mut [ColdCallRegSlot]| {
            if let Some(slot) = regs.get_mut(candidate_slot) {
                slot.rejected = true;
            }
        };
        let Some(vreg) = function.virtual_register(candidate) else {
            mark_rejected(&mut state.regs);
            continue;
        };
        if vreg.entry_fixed_view.is_some()
            || vreg.origin == VirtualRegisterOrigin::ActivationOwner
            || super::runtime_spill::is_foreign_call_return_transport(function, vreg)
        {
            mark_rejected(&mut state.regs);
            continue;
        }
        let Some(class) = model.class(vreg.class) else {
            mark_rejected(&mut state.regs);
            continue;
        };
        let units = state.class_units[usize::from(vreg.class.0)].get_or_insert_with(|| {
            let mut units = UnitBitSet::default();
            for &view_id in &class.views {
                if let Some(view) = model.view(view_id)
                    && view.allocatable
                    && view
                        .units
                        .iter()
                        .chain(&view.write_units)
                        .all(|unit| reserved.binary_search(unit).is_err())
                {
                    units.extend_slice(&view.units);
                    units.extend_slice(&view.write_units);
                }
            }
            units
        });
        let Some(width) = spill_width_for_register(vreg) else {
            mark_rejected(&mut state.regs);
            continue;
        };
        let Ok(constraints) = verify_spill_constraints(environment, vreg, width, false) else {
            mark_rejected(&mut state.regs);
            continue;
        };
        if constraints.bits_conversion.is_some() {
            mark_rejected(&mut state.regs);
            continue;
        }

        // Check whether any member of `candidate`'s same-home component is
        // referenced inside a natural loop. Values actively used in a loop may
        // also split around outer depth-0 calls (e.g. setup/teardown calls) so
        // they unlock caller-saved GPRs throughout the hot loop body.
        let leader_slot = same_home.leader(candidate).0 as usize;
        let used_in_loop = if !has_natural_loops {
            false
        } else {
            match state
                .regs
                .get(leader_slot)
                .map(|slot| slot.component_used_in_loop)
            {
                Some(1) => false,
                Some(2) => true,
                _ => {
                    let component_members = same_home.members_slice(candidate);
                    let result = component_members.iter().any(|&member| {
                        let Some(slot) = state.regs.get(member.0 as usize) else {
                            return false;
                        };
                        if slot.range_index == u32::MAX {
                            return false;
                        }
                        let range = &ranges.virtual_registers[slot.range_index as usize];
                        ranges.fragments(range).iter().any(|fragment| {
                            let block_index = {
                                let direct = fragment.block.0 as usize;
                                if function
                                    .blocks
                                    .get(direct)
                                    .is_some_and(|block| block.id == fragment.block)
                                {
                                    direct
                                } else if let Some(found) = function.block_index(fragment.block) {
                                    found
                                } else {
                                    return false;
                                }
                            };
                            (block_flags[block_index] & BLOCK_FLAG_IN_LOOP) != 0
                                && function
                                    .blocks
                                    .block_references_register(block_index, member)
                        })
                    });
                    if let Some(slot) = state.regs.get_mut(leader_slot) {
                        slot.component_used_in_loop = if result { 2 } else { 1 };
                    }
                    result
                }
            }
        };

        let site_is_splittable =
            |site: IndexedCallSite| site.is_cold || (site.outside_loop && used_in_loop);

        // Verify no member of `candidate`'s same-home component crosses an
        // unsplittable call (otherwise splitting only around cold/outer calls
        // cannot unlock caller-saved registers for this component). Memoize by
        // component leader so multi-member components are scanned at most once
        // per round.
        let crosses_non_cold = match state
            .regs
            .get(leader_slot)
            .map(|slot| slot.component_non_cold)
        {
            Some(1) => false,
            Some(2) => true,
            _ => {
                let component_members = same_home.members_slice(candidate);
                let result = component_members.iter().any(|&member| {
                    let Some(slot) = state.regs.get(member.0 as usize) else {
                        return false;
                    };
                    if slot.range_index == u32::MAX {
                        return false;
                    }
                    let range = &ranges.virtual_registers[slot.range_index as usize];
                    crossed_calls(function, &state.call_sites, ranges, range, member).any(
                        |(site, clobbers)| {
                            !site_is_splittable(site) && clobbers_intersect_class(clobbers, units)
                        },
                    )
                });
                if let Some(slot) = state.regs.get_mut(leader_slot) {
                    slot.component_non_cold = if result { 2 } else { 1 };
                }
                result
            }
        };
        if crosses_non_cold {
            mark_rejected(&mut state.regs);
            continue;
        }

        let Some(cand_r_idx) = state
            .regs
            .get(candidate.0 as usize)
            .map(|slot| slot.range_index)
        else {
            mark_rejected(&mut state.regs);
            continue;
        };
        if cand_r_idx == u32::MAX {
            mark_rejected(&mut state.regs);
            continue;
        }
        let cand_range = &ranges.virtual_registers[cand_r_idx as usize];

        // Stream splittable calls crossed by `candidate` directly into flat
        // `(block_idx, start, end)` save/reload intervals (`call_sites` is
        // strictly ascending by `(block_idx, inst_idx)`).
        let mut intervals: Vec<(usize, usize, usize)> = Vec::new();
        let mut current_block_index: Option<usize> = None;
        state.block_call_indices.clear();
        let mut valid = true;
        for (site, clobbers) in
            crossed_calls(function, &state.call_sites, ranges, cand_range, candidate)
        {
            if site_is_splittable(site) && clobbers_intersect_class(clobbers, units) {
                if let Some(prev_block) = current_block_index
                    && prev_block != site.block_idx
                {
                    if !append_block_call_intervals(
                        prev_block,
                        &function.blocks[prev_block],
                        &state.block_call_indices,
                        candidate,
                        &mut intervals,
                    ) {
                        valid = false;
                        break;
                    }
                    state.block_call_indices.clear();
                }
                current_block_index = Some(site.block_idx);
                state.block_call_indices.push(site.inst_idx);
            }
        }
        if valid
            && let Some(last_block) = current_block_index
            && !append_block_call_intervals(
                last_block,
                &function.blocks[last_block],
                &state.block_call_indices,
                candidate,
                &mut intervals,
            )
        {
            valid = false;
        }
        // A full-body split also covers any calls in that body. Never hide
        // an operand or overwrite a definition with the saved entry value.
        if valid && vreg.class == word_class {
            for fragment in ranges.fragments(cand_range) {
                let block_index = {
                    let direct = fragment.block.0 as usize;
                    if function
                        .blocks
                        .get(direct)
                        .is_some_and(|block| block.id == fragment.block)
                    {
                        direct
                    } else {
                        function.block_index(fragment.block)?
                    }
                };
                if !state.pressure[block_index] {
                    continue;
                }
                let domain = &ranges.block_domains[block_index];
                let block = &function.blocks[block_index];
                // A rewrite can empty a block after its cold flag was cached.
                // The terminator alone cannot anchor a store and reload.
                let Some(last_instruction) = block.instructions.len().checked_sub(1) else {
                    continue;
                };
                if fragment.start != domain.start
                    || fragment.end != domain.end
                    || (function
                        .blocks
                        .block_references_register(block_index, candidate)
                        && block.instructions.iter().any(|instruction| {
                            instruction
                                .operands
                                .iter()
                                .any(|operand| operand.virtual_register == candidate)
                        }))
                {
                    continue;
                }
                intervals.retain(|&(index, _, _)| index != block_index);
                intervals.push((block_index, 0, last_instruction));
            }
        }
        if !valid || intervals.is_empty() {
            mark_rejected(&mut state.regs);
            continue;
        }

        // Verify that inserted spill stores (before each interval's `start`) and
        // reloads (after each interval's `end`) never clobber live physical
        // register units such as x86-64 condition flags.
        let store_uses_address = matches!(
            constraints.transfer_kind,
            SpillTransferKind::PackedIndirect(_)
        );
        let reload_uses_address = matches!(
            constraints.transfer_kind,
            SpillTransferKind::GprWordIndirectLoad | SpillTransferKind::PackedIndirect(_)
        );
        let mut before_call_clobbers: Vec<RegisterUnitId> = constraints
            .store
            .clobbers
            .iter()
            .chain(&constraints.store.implicit_defs)
            .copied()
            .collect();
        if store_uses_address {
            before_call_clobbers.extend(
                constraints
                    .address
                    .clobbers
                    .iter()
                    .chain(&constraints.address.implicit_defs)
                    .copied(),
            );
        }
        let mut after_call_clobbers: Vec<RegisterUnitId> = constraints
            .load
            .clobbers
            .iter()
            .chain(&constraints.load.implicit_defs)
            .copied()
            .collect();
        if reload_uses_address {
            after_call_clobbers.extend(
                constraints
                    .address
                    .clobbers
                    .iter()
                    .chain(&constraints.address.implicit_defs)
                    .copied(),
            );
        }
        if !before_call_clobbers.is_empty() || !after_call_clobbers.is_empty() {
            let mut before_call_positions = Vec::new();
            before_call_positions.resize_with(function.blocks.len(), BlockUsePositions::default);
            let mut after_call_positions = Vec::new();
            for &(block_idx, start, end) in &intervals {
                before_call_positions[block_idx].unpinned.push(start);
                after_call_positions.push(StorageDefinition {
                    block_index: block_idx,
                    position: StoragePosition::AfterInstruction(
                        function.blocks[block_idx].instructions[end].id,
                    ),
                    register: candidate,
                    anchor: super::runtime_spill::derivation::NO_DEFINITION_ANCHOR,
                });
            }
            if unit_effects::preserve_live_units(
                function_index,
                function,
                &after_call_positions,
                &before_call_positions,
                &before_call_clobbers,
                &after_call_clobbers,
            )
            .is_err()
            {
                mark_rejected(&mut state.regs);
                continue;
            }
        }

        let slot_id = LocalStorageSlotId::Spill {
            register: candidate,
        };
        if function
            .local_storage_slots
            .iter()
            .any(|slot| slot.id == slot_id)
        {
            mark_rejected(&mut state.regs);
            continue;
        }
        // Mark candidate as handled for this snapshot so a batched round will
        // never plan two cold-call splits for the same virtual register.
        mark_rejected(&mut state.regs);
        let descriptor = constraints.transfer_kind.descriptor();
        return Some(PlannedColdCallSplit {
            candidate,
            slot_id,
            descriptor: SelectedLocalStorageSlot {
                id: slot_id,
                byte_size: descriptor.byte_size,
                alignment: descriptor.alignment,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot_id),
            },
            constraints,
            intervals,
        });
    }

    None
}

/// Apply one or more disjoint `PlannedColdCallSplit` rewrites to `plan` in a
/// single pass over each touched block.
pub(crate) fn apply_cold_call_splits_batch(
    mut plan: selected_instructions::SelectedInstructionPlan,
    function_index: usize,
    batch: Vec<PlannedColdCallSplit<'_>>,
) -> Option<selected_instructions::SelectedInstructionPlan> {
    if batch.is_empty() {
        return Some(plan);
    }
    let function = plan.functions.get(function_index)?;
    let mut next_inst = next_instruction_id(function)?;
    let mut next_reg = next_register_id(function)?;

    // Collect per-block start/end events across all planned splits in batch order.
    let mut touched_blocks: Vec<usize> = Vec::new();
    let mut start_events: Vec<(usize, usize, usize)> = Vec::new(); // (block_idx, inst_idx, batch_idx)
    let mut end_events: Vec<(usize, usize, usize)> = Vec::new(); // (block_idx, inst_idx, batch_idx)
    for (batch_index, planned) in batch.iter().enumerate() {
        for &(block_idx, start, end) in &planned.intervals {
            touched_blocks.push(block_idx);
            start_events.push((block_idx, start, batch_index));
            end_events.push((block_idx, end, batch_index));
        }
    }
    touched_blocks.sort_unstable();
    touched_blocks.dedup();
    start_events.sort_unstable();
    end_events.sort_unstable();

    plan.functions.function_parts_mut(
        function_index,
        |local_storage_slots, virtual_registers, boundary_settlements, blocks| -> Option<()> {
            for planned in &batch {
                local_storage_slots.push(planned.descriptor.clone());
            }
            let mut added_vregs = Vec::new();
            let mut start_cursor = 0usize;
            let mut end_cursor = 0usize;
            for block_idx in touched_blocks {
                let block = &blocks[block_idx];
                let block_id = block.id;
                let carries_settlements = boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == block_id);
                let (mut boundaries, mut positions) =
                    settlement_gaps::gap_tables(carries_settlements, block);
                let block_start_begin = start_cursor;
                while start_cursor < start_events.len() && start_events[start_cursor].0 == block_idx
                {
                    start_cursor += 1;
                }
                let block_starts = &start_events[block_start_begin..start_cursor];
                let block_end_begin = end_cursor;
                while end_cursor < end_events.len() && end_events[end_cursor].0 == block_idx {
                    end_cursor += 1;
                }
                let block_ends = &end_events[block_end_begin..end_cursor];
                let mut new_insts = Vec::with_capacity(
                    block.instructions.len() + (block_starts.len() + block_ends.len()) * 2,
                );
                let mut s_pos = 0usize;
                let mut e_pos = 0usize;
                for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                    settlement_gaps::push_position(
                        &mut boundaries,
                        carries_settlements,
                        new_insts.len(),
                    )?;
                    while s_pos < block_starts.len() && block_starts[s_pos].1 == instruction_index {
                        let planned = &batch[block_starts[s_pos].2];
                        emit_cold_store(
                            &planned.constraints,
                            planned.slot_id,
                            planned.candidate,
                            &mut next_inst,
                            &mut next_reg,
                            &mut added_vregs,
                            &mut new_insts,
                        )?;
                        s_pos += 1;
                    }
                    settlement_gaps::push_position(
                        &mut positions,
                        carries_settlements,
                        new_insts.len(),
                    )?;
                    new_insts.push(instruction.clone());
                    while e_pos < block_ends.len() && block_ends[e_pos].1 == instruction_index {
                        let planned = &batch[block_ends[e_pos].2];
                        emit_cold_reload(
                            &planned.constraints,
                            planned.slot_id,
                            planned.candidate,
                            &mut next_inst,
                            &mut next_reg,
                            &mut added_vregs,
                            &mut new_insts,
                        )?;
                        e_pos += 1;
                    }
                }
                settlement_gaps::push_position(
                    &mut boundaries,
                    carries_settlements,
                    new_insts.len(),
                )?;
                settlement_gaps::push_position(
                    &mut positions,
                    carries_settlements,
                    new_insts.len(),
                )?;
                if carries_settlements {
                    settlement_gaps::remap(
                        boundary_settlements,
                        &boundaries,
                        &positions,
                        block_id,
                    )?;
                }
                let terminator = block.terminator.clone();
                blocks.replace_block_contents(block_idx, new_insts, terminator);
            }
            virtual_registers.extend(added_vregs);
            Some(())
        },
    )?;
    Some(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::allocation::assignment::runtime_spill::recovery::recover_single_function;
    use crate::allocation::home_assignment::compute::compute_function;
    use crate::allocation::verify_post_allocation_invariants;
    use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
    use register_environment::{baseline_target_register_environment, selected_abi_preservation};
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instruction_analyses::{
        UnsealedRecoveryFacts, analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
        materialize_allocator_availability,
    };
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedCallTarget, SelectedFunctionContracts,
        SelectedInstructionPlan, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{
        BlockId, CallableContractId, EdgeId, MachineId, ValueId, WorkScheduleIdentity,
    };
    use target::NativeTarget;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    #[test]
    fn wide_cold_call_transfers_allocate_no_address_registers() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        for (width, key) in [
            (SpillWidth::Packed256, keys.packed_load_256_frame),
            (SpillWidth::Packed512, keys.packed_load_512_frame),
        ] {
            let class = environment.constraint(key.unwrap()).unwrap().operands[0].class;
            let mut victim = make_vreg(0, class, 0);
            let bytes = width.slot_shape().0;
            victim.scalar_type = ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, (bytes * 8) as u16).unwrap(),
            );
            let constraints =
                verify_spill_constraints(&environment, &victim, width, false).unwrap();
            let slot = LocalStorageSlotId::Spill {
                register: victim.id,
            };
            let mut next_register = 1;
            let mut next_instruction = 1;
            let mut registers = Vec::new();
            let mut instructions = Vec::new();
            emit_cold_store(
                &constraints,
                slot,
                victim.id,
                &mut next_instruction,
                &mut next_register,
                &mut registers,
                &mut instructions,
            )
            .unwrap();
            emit_cold_reload(
                &constraints,
                slot,
                victim.id,
                &mut next_instruction,
                &mut next_register,
                &mut registers,
                &mut instructions,
            )
            .unwrap();
            assert!(registers.is_empty());
            assert_eq!((next_register, next_instruction), (1, 3));
            assert_eq!(instructions.len(), 2);
            for (index, instruction) in instructions.iter().enumerate() {
                assert_eq!(
                    instruction.kind.direct_frame_access(),
                    Some((
                        FrameStorageSlotId::Local(slot),
                        index == 0,
                        0,
                        bytes as usize
                    ))
                );
                assert_eq!(instruction.operands.len(), 1);
                assert_eq!(instruction.operands[0].virtual_register, victim.id);
            }
        }
    }

    mod phases;

    fn unsigned64() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn make_vreg(
        id: u32,
        class: register_model::RegisterClassId,
        instruction: u32,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(instruction),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn make_inst(
        id: u32,
        env: &ValidatedTargetRegisterEnvironment,
        key: register_model::RegisterConstraintKey,
        kind: SelectedInstructionKind,
        virtual_registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        let row = env.constraint(key).unwrap();
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            kind,
            row,
            virtual_registers,
        )
    }

    #[derive(Clone, Copy)]
    enum LoopPath {
        Pressure,
        Rejoin,
        Exit,
        Unconditional,
    }

    /// Keep the same values live across a call or a burst of temporaries.
    fn build_loop(
        target: NativeTarget,
        env: &ValidatedTargetRegisterEnvironment,
        live_count: u32,
        path: LoopPath,
    ) -> SelectedProgram {
        let keys = env.selected_keys();
        let mat_key = keys.materialize_i64;
        let add_key = keys.add_i64;
        let jump_key = keys.jump;
        let branch_key = keys.conditional_branch;
        let call_unit_key = keys.call_unit[0];
        let gpr_class = env.constraint(mat_key).unwrap().operands[0].class;

        let make_succ = |edge_id: u64, block_id: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge_id).unwrap()),
            block: SelectedBlockId(block_id),
            source_target: BlockId::new(u64::from(block_id) + 1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let mut next_inst = 0u32;
        let mut next_register = 0u32;
        let mut virtual_registers = Vec::new();

        // Block 0 (entry): derive `live_count` non-rematerializable runtime
        // loop-carried values from an entry parameter via WrappingAddI64.
        let arg0_view = env.constraint(keys.call_unit[1]).unwrap().operands[0]
            .fixed_view
            .unwrap();
        let seed_id = VirtualRegisterId(next_register);
        next_register += 1;
        virtual_registers.push(VirtualRegister {
            id: seed_id,
            class: gpr_class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1000).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(arg0_view),
        });
        let copy_key = keys.copy_i64;
        let mut copy_add =
            |insts: &mut Vec<SelectedInstruction>, next_inst: &mut u32, src_copy, src_add| {
                let copy_id = VirtualRegisterId(next_register);
                next_register += 1;
                let copy_inst_id = *next_inst;
                *next_inst += 1;
                virtual_registers.push(make_vreg(copy_id.0, gpr_class, copy_inst_id));
                insts.push(make_inst(
                    copy_inst_id,
                    env,
                    copy_key,
                    SelectedInstructionKind::CopyI64,
                    &[src_copy, copy_id],
                ));
                let res_id = VirtualRegisterId(next_register);
                next_register += 1;
                let res_inst_id = *next_inst;
                *next_inst += 1;
                virtual_registers.push(make_vreg(res_id.0, gpr_class, res_inst_id));
                insts.push(make_inst(
                    res_inst_id,
                    env,
                    add_key,
                    SelectedInstructionKind::WrappingAddI64,
                    &[copy_id, src_add, res_id],
                ));
                res_id
            };
        let mut entry_insts = Vec::new();
        let mut live_ids = Vec::new();
        let mut prev_id = seed_id;
        for _ in 0..live_count {
            prev_id = copy_add(&mut entry_insts, &mut next_inst, prev_id, seed_id);
            live_ids.push(prev_id);
        }
        let entry_jmp = make_inst(next_inst, env, jump_key, SelectedInstructionKind::Jump, &[]);
        next_inst += 1;

        // Block 1 (header / hot loop body): uses all `live_ids`, then branches
        // either conditionally to cold_block (2) vs merge_block (3), or
        // unconditionally to call_block (2).
        let mut header_insts = Vec::new();
        for live_index in 0..live_count {
            copy_add(
                &mut header_insts,
                &mut next_inst,
                live_ids[live_index as usize],
                live_ids[0],
            );
        }
        let header_term = if !matches!(path, LoopPath::Unconditional) {
            let cmp = make_inst(
                next_inst,
                env,
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[live_ids[0]],
            );
            next_inst += 1;
            header_insts.push(cmp);
            let br = make_inst(
                next_inst,
                env,
                branch_key,
                SelectedInstructionKind::ConditionalBranchZero,
                &[],
            );
            next_inst += 1;
            SelectedTerminator::ConditionalBranchZero {
                instruction: br,
                when_zero: make_succ(2, 3),
                when_nonzero: make_succ(3, 2),
            }
        } else {
            let jmp = make_inst(next_inst, env, jump_key, SelectedInstructionKind::Jump, &[]);
            next_inst += 1;
            SelectedTerminator::Jump {
                instruction: jmp,
                successor: make_succ(2, 2),
            }
        };

        // Block 2 (cold_block): indirect call that clobbers all caller-saved GPRs,
        // then either returns or jumps to merge_block (3).
        let call_instruction = make_inst(
            next_inst,
            env,
            call_unit_key,
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Callable {
                    contract: CallableContractId::new(1).unwrap(),
                },
            },
            &[],
        );
        next_inst += 1;

        let cold_jump_id = next_inst;
        if !matches!(path, LoopPath::Exit) {
            next_inst += 1;
        }
        // Use every live value after the call, on the exit or at the latch.
        let mut merge_insts = Vec::new();
        for live_index in 0..live_count {
            copy_add(
                &mut merge_insts,
                &mut next_inst,
                live_ids[live_index as usize],
                live_ids[(live_index as usize + 1) % (live_count as usize)],
            );
        }
        let mut cold_instructions = Vec::new();
        if matches!(path, LoopPath::Pressure) {
            // Five simultaneous arithmetic results in addition to the live-through GPRs.
            let results: Vec<_> = (0..5)
                .map(|_| {
                    copy_add(
                        &mut cold_instructions,
                        &mut next_inst,
                        live_ids[0],
                        live_ids[1],
                    )
                })
                .collect();
            for result in results {
                cold_instructions.push(make_inst(
                    next_inst,
                    env,
                    keys.compare_i64_zero,
                    SelectedInstructionKind::CompareI64Zero,
                    &[result],
                ));
                next_inst += 1;
            }
        } else {
            cold_instructions.push(call_instruction);
        }
        let cold_terminator = if matches!(path, LoopPath::Exit) {
            // The error handler consumes the same loop values after the call,
            // but returns directly instead of continuing to the latch.
            cold_instructions.append(&mut merge_insts);
            let return_id = next_inst;
            next_inst += 1;
            SelectedTerminator::Return {
                instruction: make_inst(
                    return_id,
                    env,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    &[],
                ),
                psi_return_edge: EdgeId::new(4).unwrap(),
            }
        } else {
            SelectedTerminator::Jump {
                instruction: make_inst(
                    cold_jump_id,
                    env,
                    jump_key,
                    SelectedInstructionKind::Jump,
                    &[],
                ),
                successor: make_succ(4, 3),
            }
        };
        let latch_cmp = make_inst(
            next_inst,
            env,
            keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Zero,
            &[live_ids[0]],
        );
        next_inst += 1;
        merge_insts.push(latch_cmp);
        let latch_br = make_inst(
            next_inst,
            env,
            branch_key,
            SelectedInstructionKind::ConditionalBranchZero,
            &[],
        );
        next_inst += 1;

        // Block 4 (exit): return unit.
        let return_instruction = make_inst(
            next_inst,
            env,
            keys.return_unit,
            SelectedInstructionKind::ReturnUnit,
            &[],
        );

        let block = |id: u32, instructions, terminator| SelectedBlock {
            id: SelectedBlockId(id),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
            instructions,
            terminator,
        };
        let blocks = vec![
            block(
                0,
                entry_insts,
                SelectedTerminator::Jump {
                    instruction: entry_jmp,
                    successor: make_succ(1, 1),
                },
            ),
            block(1, header_insts, header_term),
            block(2, cold_instructions, cold_terminator),
            block(
                3,
                merge_insts,
                SelectedTerminator::ConditionalBranchZero {
                    instruction: latch_br,
                    when_zero: make_succ(5, 4),
                    when_nonzero: make_succ(6, 1),
                },
            ),
            block(
                4,
                Vec::new(),
                SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: EdgeId::new(7).unwrap(),
                },
            ),
        ];

        let machine = MachineId::new(1).unwrap();
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };

        SelectedProgram {
            plan: Arc::new(SelectedInstructionPlan {
                contracts: Default::default(),
                psi: TerminalPsiIdentity {
                    vocabulary_marker: VocabularyMarker::CURRENT,
                    program_fingerprint: SemanticFingerprint::from_bytes([9; 32]),
                },
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                target,
                entry: machine,
                functions: vec![function].into(),
            }),
            optimization_unit: OptimizationUnitIdentity::from_bytes([5; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        }
    }

    fn is_spill_instruction(instruction: &SelectedInstruction) -> bool {
        matches!(
            instruction.kind,
            SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::FrameAddress { .. }
        )
    }

    fn analyze_and_fail(
        program: &SelectedProgram,
        env: &ValidatedTargetRegisterEnvironment,
    ) -> (
        crate::allocation::ValidatedAllocatorAvailability,
        UnsealedRecoveryFacts,
        crate::allocation::RegisterHomeError,
        Vec<crate::allocation::RegisterHomeError>,
        OptimizationWorkBudget,
    ) {
        let liveness = analyze_liveness(program).unwrap();
        let ranges = analyze_live_ranges(program, &liveness).unwrap();
        let availability = materialize_allocator_availability(
            env.identity(),
            env.target(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            env.identity(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
        )
        .unwrap();
        let mut pressure = Vec::new();
        let initial_err = compute_function(
            0,
            &legality.plan().functions[0],
            &ranges.plan().functions[0],
            Some(&program.plan.functions[0]),
            env.physical(),
            Some(&mut pressure),
        )
        .expect_err("fixture must exceed register capacity");
        pressure.reverse();
        pressure.pop();
        let facts = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
        let budget =
            OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap();
        (availability, facts, initial_err, pressure, budget)
    }

    fn verify_recovered_invariants(
        program: &SelectedProgram,
        env: &ValidatedTargetRegisterEnvironment,
        availability: &crate::allocation::ValidatedAllocatorAvailability,
        recovered: crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecovered,
        msg: &str,
    ) {
        let mut final_plan = (*program.plan).clone();
        final_plan.functions = selected_instructions::SelectedFunctions::from_single_shared(
            Arc::clone(&recovered.function),
        );
        let range_plan = selected_instructions::LiveRangePlan {
            selected: Arc::new(final_plan.clone()),
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            target: program.plan.target,
            functions: vec![Arc::clone(&recovered.ranges)],
        };
        let home_plan = register_homes::RegisterHomePlan {
            selected: Arc::new(final_plan.clone()),
            register_environment: env.identity(),
            allocator_availability: availability.receipt().identity(),
            functions: vec![recovered.homes],
        };
        verify_post_allocation_invariants(&final_plan, &range_plan, &home_plan, env).expect(msg);
    }

    #[test]
    fn cached_cold_block_emptied_by_recovery_has_no_spill_interval() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        // Sixteen live-through values exceed x64 capacity even after the body is removed.
        let mut program = build_loop(target, &environment, 16, LoopPath::Pressure);
        let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
        let mut state = ColdCallSplitState::default();
        let mut can_split = |program: &SelectedProgram| {
            let liveness = analyze_liveness(program).unwrap();
            let ranges = analyze_live_ranges(program, &liveness).unwrap();
            let function: &FunctionLiveRanges = &ranges.plan().functions[0];
            let inputs = ColdCallSplitInputs {
                function_index: 0,
                ranges: &Arc::new(function.clone()),
                same_home: &SameHomeComponents::from_ranges(function),
                environment: &environment,
                dominance: &dominance,
            };
            state
                .plan_split(program, &inputs, || vec![VirtualRegisterId(6)])
                .is_some()
        };
        assert!(can_split(&program));

        // Recovery preserves the CFG and cached flags while dropping all instructions.
        let function = &mut Arc::make_mut(&mut program.plan).functions[0];
        let terminator = function.blocks[2].terminator.clone();
        function
            .blocks
            .replace_block_contents(2, Vec::new(), terminator);
        assert!(!can_split(&program));
    }

    #[test]
    fn x64_pressure_split_requires_excess_live_values_and_an_untouched_victim() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        // Five results plus ten live-through values fill all 15 baseline x64 views.
        // Register 2 is read by the burst, while register 6 passes through.
        for (live_count, victim, expected) in
            [(9, 6, false), (10, 6, false), (11, 6, true), (11, 2, false)]
        {
            let program = build_loop(target, &environment, live_count, LoopPath::Pressure);
            let liveness = analyze_liveness(&program).unwrap();
            let ranges = analyze_live_ranges(&program, &liveness).unwrap();
            let function = &ranges.plan().functions[0];
            let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
            let split = try_split_cold_call_register(
                &program,
                0,
                function,
                || vec![VirtualRegisterId(victim)],
                &SameHomeComponents::from_ranges(function),
                &environment,
                &dominance,
            );
            assert_eq!(
                split.is_some(),
                expected,
                "live_count={live_count} victim={victim}"
            );
        }
    }

    #[test]
    fn cold_calls_and_temporary_pressure_keep_hot_loop_spill_free() {
        for (target, live_count, path) in [
            (NativeTarget::macos_arm64(), 12u32, LoopPath::Rejoin),
            (NativeTarget::linux_x64(), 8u32, LoopPath::Rejoin),
            (NativeTarget::macos_arm64(), 12u32, LoopPath::Exit),
            (NativeTarget::linux_x64(), 8u32, LoopPath::Exit),
            (NativeTarget::linux_x64(), 12u32, LoopPath::Pressure),
        ] {
            let env = baseline_target_register_environment(target).unwrap();
            let program = build_loop(target, &env, live_count, path);
            let (availability, facts, initial_err, pressure, budget) =
                analyze_and_fail(&program, &env);
            let make_input = |facts, initial_err, pressure| {
                crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                    function_index: 0,
                    initial_program: program.clone(),
                    initial_facts: facts,
                    initial_failure: initial_err,
                    pending_pressure: pressure,
                    environment: &env,
                    availability: &availability,
                    budget,
                }
            };

            // Rejoining paths force baseline recovery to spill on the
            // hot path. An exit can also be handled by ordinary splitting.
            if matches!(path, LoopPath::Rejoin | LoopPath::Pressure) {
                let baseline = recover_single_function(make_input(
                    facts.clone(),
                    initial_err.clone(),
                    pressure.clone(),
                ))
                .unwrap();
                let baseline_hot_spills: usize = [1usize, 3usize]
                    .into_iter()
                    .map(|block_idx| {
                        baseline.function.blocks[block_idx]
                            .instructions
                            .iter()
                            .filter(|inst| is_spill_instruction(inst))
                            .count()
                    })
                    .sum();
                assert!(
                    baseline_hot_spills > 0,
                    "{target:?}: empty selection should not run cold-call splitting"
                );
            }
            // Positive twin: explicit ColdCallLiveRangeSplitting keeps hot loop blocks spill-free.
            let recovered =
                crate::allocation::assignment::runtime_spill::recovery::recover_single_function_with_search(
                    make_input(facts, initial_err, pressure),
                    selected_instruction_analyses::RecoverySearch {
                        cold_call_split: true,
                        ..Default::default()
                    },
                )
                .unwrap();

            // 1. Hot loop blocks (header=1 and merge/latch=3) MUST have ZERO
            //    spill/reload instructions!
            for hot_block_idx in [0usize, 1, 3, 4] {
                let spill_count = recovered.function.blocks[hot_block_idx]
                    .instructions
                    .iter()
                    .filter(|inst| is_spill_instruction(inst))
                    .count();
                assert_eq!(
                    spill_count, 0,
                    "{target:?}: hot loop block {hot_block_idx} must have 0 spills/reloads after cold-call splitting"
                );
            }

            // The cold block must bracket the call or the entire temporary burst.
            let cold_insts = &recovered.function.blocks[2].instructions;
            if matches!(path, LoopPath::Pressure) {
                let original = &program.plan.functions[0].blocks[2].instructions;
                let saves = cold_insts
                    .iter()
                    .take_while(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. }))
                    .count();
                assert!(saves > 0);
                assert_eq!(cold_insts.len(), original.len() + 2 * saves);
                assert_eq!(&cold_insts[saves..saves + original.len()], &original[..]);
                assert!(
                    cold_insts[saves + original.len()..]
                        .iter()
                        .all(|inst| matches!(
                            inst.kind,
                            SelectedInstructionKind::Load64Frame { .. }
                        ))
                );
            } else {
                let call_pos = cold_insts
                    .iter()
                    .position(|inst| matches!(inst.kind, SelectedInstructionKind::CallUnit { .. }))
                    .expect("cold block retains CallUnit");
                assert!(
                    cold_insts[..call_pos]
                        .iter()
                        .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. })),
                    "{target:?}: cold block must save split register before the call"
                );
                assert!(
                    cold_insts[call_pos + 1..].iter().any(|inst| matches!(
                        inst.kind,
                        SelectedInstructionKind::Load64Frame { .. }
                    )),
                    "{target:?}: cold block must reload split register after the call"
                );
            }
            // Every emitted Store64/Load64Frame must match its constraint operand count
            // (including AArch64's optional second address-scratch operand).
            for inst in cold_insts {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::Store64 { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                ) {
                    let row = env
                        .constraint(inst.constraint)
                        .expect("spill instruction constraint exists");
                    assert_eq!(
                        inst.operands.len(),
                        row.operands.len(),
                        "{target:?}: {:?} operand count must match constraint",
                        inst.kind
                    );
                }
            }

            // 3. At least one of the `live_count` hot loop-carried registers
            //    must now live in a caller-saved register!
            let callee_saved: Vec<RegisterUnitId> = selected_abi_preservation(&env)
                .unwrap()
                .convention
                .callee_saved
                .clone();
            let any_caller_saved = (0..live_count).any(|live_index| {
                let id = 2 + live_index * 2;
                let view_id = recovered
                    .homes
                    .assignments
                    .iter()
                    .find(|assignment| assignment.virtual_register == VirtualRegisterId(id))
                    .unwrap()
                    .view;
                let view = &env.physical().model().views[usize::from(view_id.0)];
                !view.units.iter().all(|unit| callee_saved.contains(unit))
            });
            assert!(
                any_caller_saved,
                "{target:?}: cold-call split must unlock caller-saved registers for hot loop values"
            );

            // 4. Every cold-split spill/reload instruction must match its
            //    constraint row's operand count and register declarations
            //    (e.g. AArch64 Store64 requires both value and scratch operands).
            for inst in cold_insts.iter().filter(|inst| is_spill_instruction(inst)) {
                let row = env
                    .constraint(inst.constraint)
                    .expect("spill/reload constraint row must exist");
                assert_eq!(
                    inst.operands.len(),
                    row.operands.len(),
                    "{target:?}: {:?} operand count mismatch against constraint row {:?}",
                    inst.kind,
                    inst.constraint
                );
                for (operand, expected) in inst.operands.iter().zip(&row.operands) {
                    assert_eq!(operand.operand, expected.operand);
                    assert_eq!(operand.access, expected.access);
                    assert_eq!(operand.class, expected.class);
                    assert_eq!(operand.early_clobber, expected.early_clobber);
                    assert!(
                        recovered.function.virtual_registers.iter().any(|vreg| {
                            vreg.id == operand.virtual_register && vreg.class == expected.class
                        }),
                        "{target:?}: operand vreg {:?} must be declared with matching class",
                        operand.virtual_register
                    );
                }
            }

            // 5. Full post-allocation invariants must pass cleanly.
            verify_recovered_invariants(
                &program,
                &env,
                &availability,
                recovered,
                "cold-call split must preserve all post-allocation invariants",
            );
        }
    }
    #[test]
    fn conditional_loop_exit_with_call_is_cold_but_shared_exit_is_not() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let mut program = build_loop(target, &environment, 8, LoopPath::Exit);
        let function = &mut Arc::make_mut(&mut program.plan).functions[0];
        let dominance = BlockDominance::of_function(0, function).unwrap();
        let empty_pgo = optimization_core::PgoProfile::empty();
        assert_eq!(
            conditional_loop_blocks(function, &dominance, &empty_pgo),
            [false, false, true, false, false]
        );
        // Empirical PGO promoting block 2 to hot overrides the structural guess.
        let machine_id = function.machine.get();
        let hot_pgo = optimization_core::PgoProfile::parse(&format!(
            "{machine_id} 1 2 10000\n{machine_id} 1 3 100\n"
        ))
        .unwrap();
        assert!(!conditional_loop_blocks(function, &dominance, &hot_pgo)[2]);
        let SelectedTerminator::ConditionalBranchZero { when_zero, .. } =
            &mut function.blocks[3].terminator
        else {
            panic!("expected ConditionalBranchZero");
        };
        when_zero.block = SelectedBlockId(2);
        let dominance = BlockDominance::of_function(0, function).unwrap();
        assert!(!conditional_loop_blocks(function, &dominance, &empty_pgo)[2]);
        // Empirical PGO demoting shared block 2 to cold enables cold-call splitting.
        let cold_pgo = optimization_core::PgoProfile::parse(&format!(
            "{machine_id} 1 3 10000\n{machine_id} 3 2 1\n"
        ))
        .unwrap();
        assert!(conditional_loop_blocks(function, &dominance, &cold_pgo)[2]);
    }

    #[test]
    fn unconditional_call_dominating_latch_is_not_cold_split_on_arm64_and_x86_64() {
        let empty_pgo = optimization_core::PgoProfile::empty();
        for (target, live_count) in [
            (NativeTarget::macos_arm64(), 12u32),
            (NativeTarget::linux_x64(), 8u32),
        ] {
            let env = baseline_target_register_environment(target).unwrap();
            let program = build_loop(target, &env, live_count, LoopPath::Unconditional);
            let dom = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
            let cold = conditional_loop_blocks(&program.plan.functions[0], &dom, &empty_pgo);
            assert!(
                cold.iter().all(|&is_cold| !is_cold),
                "{target:?}: unconditional call block dominating loop latch must NOT be classified as cold"
            );
        }
    }

    #[test]
    fn cold_call_split_falls_back_to_per_use_spill_when_loop_remains_saturated() {
        // When a loop carries more live GPRs than the entire hardware register
        // file (30 > 27 on AArch64), cold-call splitting on the optimistic pass
        // cannot relieve pressure alone and claims `LocalStorageSlotId::Spill`
        // for split registers. `recover_single_function` must fall back cleanly
        // to the conservative `allow_shared = false` pass without re-running
        // `cold_call_split`, recovering via whole-function `PerUse` spilling.
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let program = build_loop(target, &env, 30, LoopPath::Rejoin);
        recover_and_verify(program, env);
    }

    fn recover_and_verify(
        program: SelectedProgram,
        env: ValidatedTargetRegisterEnvironment,
    ) -> Arc<SelectedFunction> {
        let (availability, facts, initial_err, pressure, budget) = analyze_and_fail(&program, &env);
        let recovered = recover_single_function(
            crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                function_index: 0,
                initial_program: program.clone(),
                initial_facts: facts,
                initial_failure: initial_err,
                pending_pressure: pressure,
                environment: &env,
                availability: &availability,
                budget,
            },
        )
        .expect("pressure must recover");
        let function = Arc::clone(&recovered.function);
        verify_recovered_invariants(
            &program,
            &env,
            &availability,
            recovered,
            "recovery must preserve all post-allocation invariants",
        );
        function
    }

    #[test]
    fn cold_call_split_refuses_when_spill_clobbers_flags_live_across_cold_call() {
        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mut program = build_loop(target, &env, 4, LoopPath::Rejoin);

        // Locate the cold call block (block 2) and attach a live flag span across
        // its call by stripping condition flags from the call's clobbers and adding
        // a Compare before + MaterializeBooleanEqual after the call.
        let flags_units = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units
            .clone();
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

        let plan = Arc::make_mut(&mut program.plan);
        let func = &mut plan.functions[0];
        let next_instruction = next_instruction_id(func).unwrap();
        let next_register = next_register_id(func).unwrap();
        let flag_vreg = VirtualRegisterId(next_register);
        Arc::make_mut(&mut func.contracts)
            .virtual_registers
            .push(make_vreg(next_register, gpr_class, next_instruction + 1));
        let comparison_instruction = make_inst(
            next_instruction,
            &env,
            keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Zero,
            &[VirtualRegisterId(0)],
        );
        let mut call_instruction = func.blocks[2].instructions[0].clone();
        call_instruction
            .clobbers
            .retain(|unit| !flags_units.contains(unit));
        assert!(
            !call_instruction.clobbers.is_empty(),
            "call must still clobber GPRs"
        );
        let mat_bool_instruction = crate::allocation::rewrites::instruction(
            SelectedInstructionId(next_instruction + 1),
            SelectedInstructionKind::MaterializeBooleanEqual,
            mat_bool_row,
            &[flag_vreg],
        );
        assert!(
            cmp_row
                .implicit_defs
                .iter()
                .any(|unit| flags_units.contains(unit))
                && mat_bool_row
                    .implicit_uses
                    .iter()
                    .any(|unit| flags_units.contains(unit)),
            "x86-64 CompareI64Zero -> MaterializeBooleanEqual must carry live flags"
        );
        let term = func.blocks[2].terminator.clone();
        func.blocks.replace_block_contents(
            2,
            vec![
                comparison_instruction,
                call_instruction,
                mat_bool_instruction,
            ],
            term,
        );

        let liveness = analyze_liveness(&program).unwrap();
        let ranges = analyze_live_ranges(&program, &liveness).unwrap();
        let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
        let same_home = SameHomeComponents::from_ranges(&ranges.plan().functions[0]);

        assert!(
            try_split_cold_call_register(
                &program,
                0,
                &ranges.plan().functions[0],
                || vec![VirtualRegisterId(0)],
                &same_home,
                &env,
                &dominance,
            )
            .is_none(),
            "x86-64 cold-call split must refuse when Store64/Load64Frame would clobber live condition flags"
        );
    }

    #[test]
    fn outer_depth_zero_call_splits_hot_loop_values_but_not_non_loop_values() {
        for (target, live_count) in [
            (NativeTarget::linux_x64(), 8u32),
            (NativeTarget::macos_arm64(), 12u32),
        ] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            // Start from a loop with NO in-loop calls (`Pressure` with an empty
            // cold block turned into a clean loop), and place an outer depth-0
            // setup call in block 0 after defining `live_count` hot loop values
            // plus one extra non-loop value used only in the exit block.
            let mut program = build_loop(target, &env, live_count, LoopPath::Pressure);
            let plan = Arc::make_mut(&mut program.plan);
            let func = &mut plan.functions[0];
            let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

            // Create one non-loop value in block 0 before the outer call, used
            // only in block 4 (outside the loop).
            let mut next_inst = next_instruction_id(func).unwrap();
            let mut next_reg = next_register_id(func).unwrap();
            let copy_id = VirtualRegisterId(next_reg);
            next_reg += 1;
            let outer_only_id = VirtualRegisterId(next_reg);
            let copy_inst_id = next_inst;
            next_inst += 1;
            let add_inst_id = next_inst;
            next_inst += 1;
            let outer_call_id = next_inst;
            next_inst += 1;
            let exit_use_id = next_inst;

            let vregs = &mut Arc::make_mut(&mut func.contracts).virtual_registers;
            vregs.push(make_vreg(copy_id.0, gpr_class, copy_inst_id));
            vregs.push(make_vreg(outer_only_id.0, gpr_class, add_inst_id));

            let mut entry_insts = func.blocks[0].instructions.clone();
            entry_insts.push(make_inst(
                copy_inst_id,
                &env,
                keys.copy_i64,
                SelectedInstructionKind::CopyI64,
                &[VirtualRegisterId(0), copy_id],
            ));
            entry_insts.push(make_inst(
                add_inst_id,
                &env,
                keys.add_i64,
                SelectedInstructionKind::WrappingAddI64,
                &[copy_id, VirtualRegisterId(0), outer_only_id],
            ));
            entry_insts.push(make_inst(
                outer_call_id,
                &env,
                keys.call_unit[0],
                SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Callable {
                        contract: CallableContractId::new(1).unwrap(),
                    },
                },
                &[],
            ));
            let entry_term = func.blocks[0].terminator.clone();
            func.blocks
                .replace_block_contents(0, entry_insts, entry_term);

            // Empty block 2 so there is zero in-loop cold-block pressure or calls.
            let block2_term = func.blocks[2].terminator.clone();
            func.blocks
                .replace_block_contents(2, Vec::new(), block2_term);

            // Consume `outer_only_id` strictly outside the loop in block 4.
            let exit_term = func.blocks[4].terminator.clone();
            func.blocks.replace_block_contents(
                4,
                vec![make_inst(
                    exit_use_id,
                    &env,
                    keys.compare_i64_zero,
                    SelectedInstructionKind::CompareI64Zero,
                    &[outer_only_id],
                )],
                exit_term,
            );

            // Negative twin: `outer_only_id` is NOT referenced in the loop, so
            // it must NOT be split around the outer depth-0 call.
            let liveness = analyze_liveness(&program).unwrap();
            let ranges = analyze_live_ranges(&program, &liveness).unwrap();
            let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
            let same_home = SameHomeComponents::from_ranges(&ranges.plan().functions[0]);
            assert!(
                try_split_cold_call_register(
                    &program,
                    0,
                    &ranges.plan().functions[0],
                    || vec![outer_only_id],
                    &same_home,
                    &env,
                    &dominance,
                )
                .is_none(),
                "{target:?}: non-loop value crossing outer depth-0 call must not be split"
            );

            // Positive twin: hot loop values crossing the outer depth-0 call
            // split around the setup call in block 0, keeping hot loop blocks
            // (1 and 3) 100% spill-free and unlocking caller-saved GPRs.
            let (availability, facts, initial_err, pressure, budget) =
                analyze_and_fail(&program, &env);
            let recovered =
                crate::allocation::assignment::runtime_spill::recovery::recover_single_function_with_search(
                    crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                        function_index: 0,
                        initial_program: program.clone(),
                        initial_facts: facts,
                        initial_failure: initial_err,
                        pending_pressure: pressure,
                        environment: &env,
                        availability: &availability,
                        budget,
                    },
                    selected_instruction_analyses::RecoverySearch {
                        cold_call_split: true,
                        ..Default::default()
                    },
                )
                .unwrap();

            for loop_block in [1usize, 3] {
                assert_eq!(
                    recovered.function.blocks[loop_block]
                        .instructions
                        .iter()
                        .filter(|inst| is_spill_instruction(inst))
                        .count(),
                    0,
                    "{target:?}: hot loop block {loop_block} must stay spill-free after outer depth-0 call split"
                );
            }
            let entry_after = &recovered.function.blocks[0].instructions;
            let call_pos = entry_after
                .iter()
                .position(|inst| matches!(inst.kind, SelectedInstructionKind::CallUnit { .. }))
                .expect("outer setup call preserved in entry block");
            assert!(
                entry_after[..call_pos]
                    .iter()
                    .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. })),
                "{target:?}: outer setup call must be preceded by Store64"
            );
            assert!(
                entry_after[call_pos + 1..]
                    .iter()
                    .any(|inst| matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. })),
                "{target:?}: outer setup call must be followed by Load64Frame"
            );
            verify_recovered_invariants(
                &program,
                &env,
                &availability,
                recovered,
                "outer depth-0 call split must preserve all post-allocation invariants",
            );
        }
    }
}
