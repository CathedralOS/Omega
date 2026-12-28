// Scalar strength reduction, range-check folding, and shifted-ALU fusion over
// selected instructions. We run three independent passes:
// - `strength_reduce_constant_multiplies` lowers constant-factor multiplies,
//   multiply-adds, and unsigned/signed constant divisions and remainders into
//   shift/add/mask sequences (`AddShiftedLeftI64`, `ShiftLeftI64Immediate`,
//   `BitwiseAndI64Mask`) or Granlund-Montgomery `MultiplyHigh*` sequences from
//   `div_rem_magic`, respecting each target's shift-add scale ceiling (`63` on
//   AArch64 `add`, `3` on x86-64 `lea`).
// - `fold_range_checks` collapses two-block single-predecessor range-guard
//   chains and single-block compare-select range checks into a single unsigned
//   `WrappingSubtractI64Immediate` + `CompareI64Immediate` check when both
//   `lo` and `hi - lo` fit in `1..=4095`, verifying layout fallthrough
//   invariants before deleting the second block.
// - `fuse_shifted_alu_and_adds` folds single-use immediate shifts into AArch64
//   shifted-ALU/compare/bitfield-extract (`ExtractBitsU64`) instructions and
//   x86-64 `lea` additions, delegating AArch64 32-bit `W`-form folding and
//   flag-liveness checks to `shifted_word` and `shifted_flags`.
//
// All three passes target AArch64 and x86-64 only and fail closed on other
// architectures. We skip instructions with memory-access metadata, pinned or
// tied operands, proof obligations, or live downstream condition flags when
// replacing flag-defining ops, and in multi-step division/remainder expansions
// we clear work settlements on intermediate instructions so work is settled
// once on the final instruction.
//
// Focused unit tests at the bottom of this file cover entry-def/spill-pinning
// counts, cross-block flag liveness, and branch range-check settlement guards.

use super::cleanup;
use crate::selected_rewrites::successors::terminator_successors;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId,
};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    SelectI64Condition, SelectedBlockId, SelectedBlocks, SelectedConstraintKeys, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
    SelectedTerminator, SelectedValueBinding, ShiftDirection, ShiftedAluOp, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};

use super::cleanup::{make_operands, merge_provenance_into};

mod constant_multiplies;
mod div_rem_magic;
mod range_checks;
mod shifted_alu;
mod shifted_flags;
mod shifted_word;

#[cfg(test)]
mod tests;

pub(crate) use constant_multiplies::reduce_products_with_ranges;
#[cfg(test)]
pub(crate) use constant_multiplies::strength_reduce_constant_multiplies;
pub(crate) use range_checks::fold_range_checks;
#[cfg(test)]
use range_checks::*;
pub(crate) use shifted_alu::fuse_shifted_alu_and_adds;
use shifted_alu::{immediate_shift_kind, shifted_and};

#[derive(Clone, Copy, PartialEq, Eq)]
enum MulDecomp {
    Zero,
    One,
    Shift(u8),
    AddShifted { a: u8, b: u8 },
}

const fn magic_unsigned_u64(divisor: u64) -> (u64, u8, bool) {
    debug_assert!(divisor >= 3 && !divisor.is_power_of_two());
    let two63: u64 = 1u64 << 63;
    let nc: u64 = u64::MAX - (0u64.wrapping_sub(divisor) % divisor);
    let mut exponent: u8 = 63;
    let mut q1: u64 = two63 / nc;
    let mut r1: u64 = two63 - q1 * nc;
    let mut q2: u64 = (two63 - 1) / divisor;
    let mut r2: u64 = (two63 - 1) - q2 * divisor;
    let mut add = false;
    loop {
        exponent += 1;
        if r1 >= nc - r1 {
            q1 = q1.wrapping_mul(2).wrapping_add(1);
            r1 = r1.wrapping_mul(2).wrapping_sub(nc);
        } else {
            q1 = q1.wrapping_mul(2);
            r1 = r1.wrapping_mul(2);
        }
        if r2 + 1 >= divisor - r2 {
            if q2 >= two63 - 1 {
                add = true;
            }
            q2 = q2.wrapping_mul(2).wrapping_add(1);
            r2 = r2.wrapping_mul(2).wrapping_add(1).wrapping_sub(divisor);
        } else {
            if q2 >= two63 {
                add = true;
            }
            q2 = q2.wrapping_mul(2);
            r2 = r2.wrapping_mul(2).wrapping_add(1);
        }
        let delta = divisor - 1 - r2;
        if !(exponent < 128 && (q1 < delta || (q1 == delta && r1 == 0))) {
            break;
        }
    }
    (q2.wrapping_add(1), exponent - 64, add)
}

const fn magic_signed_i64(divisor: u64) -> (i64, u8, bool) {
    debug_assert!(divisor >= 3 && divisor <= i64::MAX as u64 && !divisor.is_power_of_two());
    let two63: u64 = 1u64 << 63;
    let nc: u64 = (two63 - 1) - (two63 % divisor);
    let mut exponent: u8 = 63;
    let mut q1: u64 = two63 / nc;
    let mut r1: u64 = two63 - q1 * nc;
    let mut q2: u64 = two63 / divisor;
    let mut r2: u64 = two63 - q2 * divisor;
    loop {
        exponent += 1;
        q1 = q1.wrapping_mul(2);
        r1 = r1.wrapping_mul(2);
        if r1 >= nc {
            q1 = q1.wrapping_add(1);
            r1 = r1.wrapping_sub(nc);
        }
        q2 = q2.wrapping_mul(2);
        r2 = r2.wrapping_mul(2);
        if r2 >= divisor {
            q2 = q2.wrapping_add(1);
            r2 = r2.wrapping_sub(divisor);
        }
        let delta = divisor - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let magic_s = q2.wrapping_add(1) as i64;
    let add = magic_s < 0;
    (magic_s, exponent - 64, add)
}

const fn decompose_mul_constant(
    constant: u64,
    max_add_shift: u8,
    max_final_shift: u8,
) -> Option<MulDecomp> {
    if constant == 0 {
        return Some(MulDecomp::Zero);
    }
    if constant == 1 {
        return Some(MulDecomp::One);
    }
    if constant.is_power_of_two() {
        let shift_bits = constant.trailing_zeros() as u8;
        return if shift_bits <= max_final_shift {
            Some(MulDecomp::Shift(shift_bits))
        } else {
            None
        };
    }
    let final_shift = constant.trailing_zeros() as u8;
    if final_shift > max_final_shift {
        return None;
    }
    let odd = constant >> final_shift;
    let Some(delta) = odd.checked_sub(1) else {
        return None;
    };
    if delta.is_power_of_two() {
        let add_shift = delta.trailing_zeros() as u8;
        if add_shift >= 1 && add_shift <= max_add_shift {
            return Some(MulDecomp::AddShifted {
                a: add_shift,
                b: final_shift,
            });
        }
    }
    None
}

const fn is_strength_reduce_candidate_kind(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MultiplyAddI64
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::WrappingMultiplyI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::ExactDivideU64 { .. }
            | SelectedInstructionKind::ExactRemainderU64 { .. }
            | SelectedInstructionKind::ExactDivideI64 { .. }
            | SelectedInstructionKind::WrappingDivideI64 { .. }
            | SelectedInstructionKind::ExactRemainderI64 { .. }
            | SelectedInstructionKind::WrappingRemainderI64 { .. }
    )
}

fn is_untied_row(row: &RegisterInstructionConstraint, arity: usize) -> bool {
    row.operands.len() == arity
        && row
            .operands
            .iter()
            .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
}

fn row_clobbers_beyond(row: &RegisterInstructionConstraint, existing: &[RegisterUnitId]) -> bool {
    row.clobbers.iter().any(|unit| !existing.contains(unit))
        || row
            .implicit_defs
            .iter()
            .any(|unit| !existing.contains(unit))
}

const fn integer_value_to_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(value) => {
            if value <= u64::MAX as u128 {
                Some(value as u64)
            } else {
                None
            }
        }
        IntegerValue::Signed(value) => {
            if value >= i64::MIN as i128 && value <= i64::MAX as i128 {
                Some((value as i64) as u64)
            } else {
                None
            }
        }
    }
}

const fn integer_value_to_i64(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Unsigned(value) => {
            if value <= i64::MAX as u128 {
                Some(value as i64)
            } else {
                None
            }
        }
        IntegerValue::Signed(value) => {
            if value >= i64::MIN as i128 && value <= i64::MAX as i128 {
                Some(value as i64)
            } else {
                None
            }
        }
    }
}

fn alloc_ids(function: &SelectedFunction) -> (u32, u32) {
    let mut max_instruction = 0u32;
    for block in &function.blocks {
        for inst in &block.instructions {
            max_instruction = max_instruction.max(inst.id.0);
        }
        max_instruction = max_instruction.max(terminator_instruction(&block.terminator).id.0);
    }
    let mut max_vreg = 0u32;
    for vr in &function.virtual_registers {
        max_vreg = max_vreg.max(vr.id.0);
    }
    (max_instruction + 1, max_vreg + 1)
}

fn alloc_scratch_vreg(
    function: &mut SelectedFunction,
    next_vreg: &mut u32,
    instruction_id: SelectedInstructionId,
    operand: u16,
    gpr64_class: RegisterClassId,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg);
    *next_vreg += 1;
    function.virtual_registers.push(VirtualRegister {
        id,
        class: gpr64_class,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
        ),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: instruction_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn next_instruction_id(next_instruction: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_instruction);
    *next_instruction += 1;
    id
}

fn collect_single_def_constants(function: &SelectedFunction) -> Vec<Option<u64>> {
    let mut max_vreg = 0usize;
    for vr in &function.virtual_registers {
        max_vreg = max_vreg.max(vr.id.0 as usize);
    }
    let len = max_vreg + 1;
    let mut def_counts = vec![0u8; len];
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            let register_index = reg.id.0 as usize;
            def_counts[register_index] = def_counts[register_index].saturating_add(1);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    let register_index = register.0 as usize;
                    if register_index < len {
                        def_counts[register_index] = def_counts[register_index].saturating_add(1);
                    }
                }
            });
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let register_index = operand.virtual_register.0 as usize;
                    if register_index < len {
                        def_counts[register_index] = def_counts[register_index].saturating_add(1);
                    }
                }
            }
        }
    }

    let mut consts = vec![None; len];
    let mut worklist: Vec<usize> = Vec::new();
    let mut copy_edges: Vec<(usize, usize)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && let Some(constant) = integer_value_to_u64(value)
            {
                let destination_index = inst.operands[0].virtual_register.0 as usize;
                if destination_index < len
                    && def_counts[destination_index] <= 1
                    && consts[destination_index].is_none()
                {
                    consts[destination_index] = Some(constant);
                    worklist.push(destination_index);
                }
            } else if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                && inst.operands.len() == 2
            {
                let source_index = inst.operands[0].virtual_register.0 as usize;
                let destination_index = inst.operands[1].virtual_register.0 as usize;
                if source_index < len
                    && destination_index < len
                    && def_counts[destination_index] <= 1
                {
                    copy_edges.push((source_index, destination_index));
                }
            }
        }
    }
    // Propagate through single-def CopyI64 chains in O(V + E_copy) via CSR BFS
    // without rescanning the function's instruction stream.
    if !copy_edges.is_empty() && !worklist.is_empty() {
        let mut copy_counts = vec![0usize; len];
        for &(source_index, _) in &copy_edges {
            copy_counts[source_index] += 1;
        }
        let mut copy_offsets = Vec::with_capacity(len + 1);
        let mut copy_cursors = Vec::with_capacity(len);
        let mut running = 0usize;
        copy_offsets.push(0);
        for &count in &copy_counts {
            copy_cursors.push(running);
            running += count;
            copy_offsets.push(running);
        }
        let mut copy_targets = vec![0usize; copy_edges.len()];
        for &(source_index, destination_index) in &copy_edges {
            let write_pos = copy_cursors[source_index];
            copy_targets[write_pos] = destination_index;
            copy_cursors[source_index] = write_pos + 1;
        }
        while let Some(source_index) = worklist.pop() {
            let Some(constant) = consts[source_index] else {
                continue;
            };
            for &destination_index in
                &copy_targets[copy_offsets[source_index]..copy_offsets[source_index + 1]]
            {
                if consts[destination_index].is_none() {
                    consts[destination_index] = Some(constant);
                    worklist.push(destination_index);
                }
            }
        }
    }
    consts
}

pub(super) fn spill_register_of_memory_access(
    role: selected_instructions::SelectedMemoryAccessRole,
) -> Option<VirtualRegisterId> {
    use selected_instructions::{LocalStorageSlotId, SelectedMemoryAccessRole as R};
    match role {
        R::ReadLocal {
            slot: LocalStorageSlotId::Spill { register },
        }
        | R::WriteLocal {
            slot: LocalStorageSlotId::Spill { register },
        }
        | R::AddressLocal {
            slot: LocalStorageSlotId::Spill { register },
        } => Some(register),
        R::ReadLocal { .. }
        | R::WriteLocal { .. }
        | R::AddressLocal { .. }
        | R::ReadReturnedView { .. }
        | R::ReadByteSpan { .. }
        | R::WriteByteSpan { .. }
        | R::WriteByteSequence { .. }
        | R::ReadByteSequence { .. }
        | R::ReadMeasuredSpan { .. }
        | R::WriteIndexedPrimitive { .. }
        | R::WriteIndexedStructural { .. }
        | R::ReadIndexedPrimitive { .. }
        | R::ReadElementView { .. }
        | R::WriteElementView { .. }
        | R::ReadPlace
        | R::WritePlace
        | R::ReadBacking
        | R::WriteBacking
        | R::ReadBackingSpan
        | R::WriteBackingSpan
        | R::WriteOutgoing { .. }
        | R::AddressOutgoing { .. } => None,
    }
}

fn collect_vreg_gpr_and_uses(
    function: &SelectedFunction,
    gpr64_class: RegisterClassId,
) -> (Vec<bool>, Vec<u32>, Vec<u32>, Vec<bool>) {
    let vreg_count = function
        .virtual_registers
        .iter()
        .map(|vr| vr.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut is_gpr64 = vec![false; vreg_count];
    let mut pinned_or_tied = vec![false; vreg_count];
    let mut defs = vec![0u32; vreg_count];
    let mut uses = vec![0u32; vreg_count];
    for vr in &function.virtual_registers {
        let register_index = vr.id.0 as usize;
        if vr.class == gpr64_class {
            is_gpr64[register_index] = true;
        }
        if vr.origin.is_entry_defined()
            || vr.entry_fixed_view.is_some()
            || matches!(vr.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            defs[register_index] = defs[register_index].saturating_add(1);
        }
        if vr.entry_fixed_view.is_some() {
            pinned_or_tied[register_index] = true;
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vr.origin {
            uses[register_index] = uses[register_index].saturating_add(1);
            pinned_or_tied[register_index] = true;
            let target = register.0 as usize;
            if target < vreg_count {
                uses[target] = uses[target].saturating_add(1);
                pinned_or_tied[target] = true;
            }
        }
    }
    for slot in &function.local_storage_slots {
        if let selected_instructions::LocalStorageSlotId::Spill { register } = slot.id {
            let register_index = register.0 as usize;
            if register_index < vreg_count {
                uses[register_index] = uses[register_index].saturating_add(1);
                pinned_or_tied[register_index] = true;
            }
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            let register_index = register.0 as usize;
            if register_index < vreg_count {
                uses[register_index] = uses[register_index].saturating_add(1);
                pinned_or_tied[register_index] = true;
            }
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for operand in &inst.operands {
                let register_index = operand.virtual_register.0 as usize;
                if register_index >= vreg_count {
                    continue;
                }
                if operand.fixed_view.is_some() || operand.tied_to.is_some() {
                    pinned_or_tied[register_index] = true;
                }
                match operand.access {
                    RegisterOperandAccess::Use => {
                        uses[register_index] = uses[register_index].saturating_add(1)
                    }
                    RegisterOperandAccess::Def => {
                        defs[register_index] = defs[register_index].saturating_add(1)
                    }
                    RegisterOperandAccess::UseDef => {
                        uses[register_index] = uses[register_index].saturating_add(1);
                        defs[register_index] = defs[register_index].saturating_add(1);
                    }
                }
            }
        }
        for operand in &terminator_instruction(&block.terminator).operands {
            let register_index = operand.virtual_register.0 as usize;
            if register_index >= vreg_count {
                continue;
            }
            if operand.fixed_view.is_some() || operand.tied_to.is_some() {
                pinned_or_tied[register_index] = true;
            }
            match operand.access {
                RegisterOperandAccess::Use => {
                    uses[register_index] = uses[register_index].saturating_add(1)
                }
                RegisterOperandAccess::Def => {
                    defs[register_index] = defs[register_index].saturating_add(1)
                }
                RegisterOperandAccess::UseDef => {
                    uses[register_index] = uses[register_index].saturating_add(1);
                    defs[register_index] = defs[register_index].saturating_add(1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                let register_index = register.0 as usize;
                if register_index >= vreg_count {
                    return;
                }
                match role {
                    EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                        defs[register_index] = defs[register_index].saturating_add(1);
                    }
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                        uses[register_index] = uses[register_index].saturating_add(1);
                    }
                }
            });
        }
    }
    (is_gpr64, defs, uses, pinned_or_tied)
}

fn inst_reads_flags(instruction: &SelectedInstruction, flag_units: &[RegisterUnitId]) -> bool {
    instruction
        .implicit_uses
        .iter()
        .any(|unit| flag_units.contains(unit))
}

fn inst_writes_flags(instruction: &SelectedInstruction, flag_units: &[RegisterUnitId]) -> bool {
    instruction
        .implicit_defs
        .iter()
        .any(|unit| flag_units.contains(unit))
        || instruction
            .clobbers
            .iter()
            .any(|unit| flag_units.contains(unit))
}

/// Returns a per-block table where `live_in[b]` is `true` if any path from the
/// entry of block `b` may read a flag unit in `flag_units` before overwriting
/// or clobbering it. Fails closed (`true`) when block IDs are sparse or
/// out-of-order.
pub(super) fn compute_flags_live_on_entry(
    blocks: &SelectedBlocks,
    flag_units: &[RegisterUnitId],
) -> Vec<bool> {
    let mut scratch = FlagLivenessScratch::default();
    scratch.compute(blocks, flag_units);
    scratch.live_in.into_entries()
}

#[derive(Default)]
pub(super) struct FlagLivenessScratch {
    live_in: super::ScratchArena<bool>,
    passes: super::ScratchArena<bool>,
    pending: super::ScratchArena<u32>,
    pred_head: super::ScratchArena<u32>,
    pred_nodes: super::ScratchArena<(u32, u32)>,
}

impl FlagLivenessScratch {
    pub(super) fn compute(
        &mut self,
        blocks: &SelectedBlocks,
        flag_units: &[RegisterUnitId],
    ) -> &[bool] {
        let block_count = blocks.len();
        if flag_units.is_empty() {
            return self.live_in.filled(block_count, false);
        }
        if blocks
            .iter()
            .enumerate()
            .any(|(block_index, block)| block_index != block.id.0 as usize)
        {
            return self.live_in.filled(block_count, true);
        }
        let live_in = self.live_in.filled(block_count, false);
        let passes = self.passes.filled(block_count, false);
        let pending = self.pending.reset();
        for (block_index, block) in blocks.iter().enumerate() {
            let mut reads_before_write = false;
            let mut block_passes = true;
            for instruction in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                if inst_reads_flags(instruction, flag_units) {
                    reads_before_write = true;
                    block_passes = false;
                    break;
                }
                if inst_writes_flags(instruction, flag_units) {
                    block_passes = false;
                    break;
                }
            }
            if block_passes {
                for succ in terminator_successors(&block.terminator) {
                    if (succ.block.0 as usize) >= block_count {
                        reads_before_write = true;
                        block_passes = false;
                        break;
                    }
                }
            }
            live_in[block_index] = reads_before_write;
            passes[block_index] = block_passes;
            if reads_before_write {
                pending.push(block_index as u32);
            }
        }
        if !pending.is_empty() {
            const NONE_PRED: u32 = u32::MAX;
            let pred_head = self.pred_head.filled(block_count, NONE_PRED);
            let pred_nodes = self.pred_nodes.reset();
            for (block_index, block) in blocks.iter().enumerate() {
                if !passes[block_index] {
                    continue;
                }
                for succ in terminator_successors(&block.terminator) {
                    let target = succ.block.0 as usize;
                    if target < block_count {
                        let node_index = pred_nodes.len() as u32;
                        pred_nodes.push((block_index as u32, pred_head[target]));
                        pred_head[target] = node_index;
                    }
                }
            }
            while let Some(block_index) = pending.pop() {
                let mut edge_index = pred_head[block_index as usize];
                while edge_index != NONE_PRED {
                    let (pred_u32, next) = pred_nodes[edge_index as usize];
                    let pred = pred_u32 as usize;
                    if !live_in[pred] {
                        live_in[pred] = true;
                        pending.push(pred_u32);
                    }
                    edge_index = next;
                }
            }
        }
        live_in
    }
}

pub(super) fn flags_dead_into_successors(
    terminator: &SelectedTerminator,
    flags_live_on_entry: &[bool],
) -> bool {
    terminator_successors(terminator)
        .into_iter()
        .all(|succ| flags_live_on_entry.get(succ.block.0 as usize) == Some(&false))
}

fn flags_dead_after(
    instructions: &[SelectedInstruction],
    terminator: &SelectedTerminator,
    instruction_index: usize,
    flag_units: &[RegisterUnitId],
    flags_live_on_entry: &[bool],
) -> bool {
    for instruction in &instructions[instruction_index + 1..] {
        if inst_reads_flags(instruction, flag_units) {
            return false;
        }
        if inst_writes_flags(instruction, flag_units) {
            return true;
        }
    }
    let term_instruction = terminator_instruction(terminator);
    if inst_reads_flags(term_instruction, flag_units) {
        return false;
    }
    if inst_writes_flags(term_instruction, flag_units) {
        return true;
    }
    flags_dead_into_successors(terminator, flags_live_on_entry)
}
