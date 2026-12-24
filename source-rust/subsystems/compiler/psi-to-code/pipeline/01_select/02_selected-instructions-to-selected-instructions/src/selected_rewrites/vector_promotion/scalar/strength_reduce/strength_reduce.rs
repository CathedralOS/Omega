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
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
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

const fn magic_unsigned_u64(d: u64) -> (u64, u8, bool) {
    debug_assert!(d >= 3 && !d.is_power_of_two());
    let two63: u64 = 1u64 << 63;
    let nc: u64 = u64::MAX - (0u64.wrapping_sub(d) % d);
    let mut p: u8 = 63;
    let mut q1: u64 = two63 / nc;
    let mut r1: u64 = two63 - q1 * nc;
    let mut q2: u64 = (two63 - 1) / d;
    let mut r2: u64 = (two63 - 1) - q2 * d;
    let mut add = false;
    loop {
        p += 1;
        if r1 >= nc - r1 {
            q1 = q1.wrapping_mul(2).wrapping_add(1);
            r1 = r1.wrapping_mul(2).wrapping_sub(nc);
        } else {
            q1 = q1.wrapping_mul(2);
            r1 = r1.wrapping_mul(2);
        }
        if r2 + 1 >= d - r2 {
            if q2 >= two63 - 1 {
                add = true;
            }
            q2 = q2.wrapping_mul(2).wrapping_add(1);
            r2 = r2.wrapping_mul(2).wrapping_add(1).wrapping_sub(d);
        } else {
            if q2 >= two63 {
                add = true;
            }
            q2 = q2.wrapping_mul(2);
            r2 = r2.wrapping_mul(2).wrapping_add(1);
        }
        let delta = d - 1 - r2;
        if !(p < 128 && (q1 < delta || (q1 == delta && r1 == 0))) {
            break;
        }
    }
    (q2.wrapping_add(1), p - 64, add)
}

const fn magic_signed_i64(d: u64) -> (i64, u8, bool) {
    debug_assert!(d >= 3 && d <= i64::MAX as u64 && !d.is_power_of_two());
    let two63: u64 = 1u64 << 63;
    let nc: u64 = (two63 - 1) - (two63 % d);
    let mut p: u8 = 63;
    let mut q1: u64 = two63 / nc;
    let mut r1: u64 = two63 - q1 * nc;
    let mut q2: u64 = two63 / d;
    let mut r2: u64 = two63 - q2 * d;
    loop {
        p += 1;
        q1 = q1.wrapping_mul(2);
        r1 = r1.wrapping_mul(2);
        if r1 >= nc {
            q1 = q1.wrapping_add(1);
            r1 = r1.wrapping_sub(nc);
        }
        q2 = q2.wrapping_mul(2);
        r2 = r2.wrapping_mul(2);
        if r2 >= d {
            q2 = q2.wrapping_add(1);
            r2 = r2.wrapping_sub(d);
        }
        let delta = d - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let magic_s = q2.wrapping_add(1) as i64;
    let add = magic_s < 0;
    (magic_s, p - 64, add)
}

const fn decompose_mul_constant(
    c: u64,
    max_add_shift: u8,
    max_final_shift: u8,
) -> Option<MulDecomp> {
    if c == 0 {
        return Some(MulDecomp::Zero);
    }
    if c == 1 {
        return Some(MulDecomp::One);
    }
    if c.is_power_of_two() {
        let b = c.trailing_zeros() as u8;
        return if b <= max_final_shift {
            Some(MulDecomp::Shift(b))
        } else {
            None
        };
    }
    let b = c.trailing_zeros() as u8;
    if b > max_final_shift {
        return None;
    }
    let odd = c >> b;
    let Some(delta) = odd.checked_sub(1) else {
        return None;
    };
    if delta.is_power_of_two() {
        let a = delta.trailing_zeros() as u8;
        if a >= 1 && a <= max_add_shift {
            return Some(MulDecomp::AddShifted { a, b });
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
            .all(|op| op.tied_to.is_none() && op.fixed_view.is_none())
}

fn row_clobbers_beyond(row: &RegisterInstructionConstraint, existing: &[RegisterUnitId]) -> bool {
    row.clobbers.iter().any(|u| !existing.contains(u))
        || row.implicit_defs.iter().any(|u| !existing.contains(u))
}

const fn integer_value_to_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(v) => {
            if v <= u64::MAX as u128 {
                Some(v as u64)
            } else {
                None
            }
        }
        IntegerValue::Signed(v) => {
            if v >= i64::MIN as i128 && v <= i64::MAX as i128 {
                Some((v as i64) as u64)
            } else {
                None
            }
        }
    }
}

const fn integer_value_to_i64(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Unsigned(v) => {
            if v <= i64::MAX as u128 {
                Some(v as i64)
            } else {
                None
            }
        }
        IntegerValue::Signed(v) => {
            if v >= i64::MIN as i128 && v <= i64::MAX as i128 {
                Some(v as i64)
            } else {
                None
            }
        }
    }
}

fn alloc_ids(function: &SelectedFunction) -> (u32, u32) {
    let mut max_inst = 0u32;
    for block in &function.blocks {
        for inst in &block.instructions {
            max_inst = max_inst.max(inst.id.0);
        }
        max_inst = max_inst.max(terminator_instruction(&block.terminator).id.0);
    }
    let mut max_vreg = 0u32;
    for vr in &function.virtual_registers {
        max_vreg = max_vreg.max(vr.id.0);
    }
    (max_inst + 1, max_vreg + 1)
}

fn alloc_scratch_vreg(
    function: &mut SelectedFunction,
    next_vreg: &mut u32,
    inst_id: SelectedInstructionId,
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
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn next_instruction_id(next_inst: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_inst);
    *next_inst += 1;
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
            let idx = reg.id.0 as usize;
            def_counts[idx] = def_counts[idx].saturating_add(1);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    let idx = register.0 as usize;
                    if idx < len {
                        def_counts[idx] = def_counts[idx].saturating_add(1);
                    }
                }
            });
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let idx = op.virtual_register.0 as usize;
                    if idx < len {
                        def_counts[idx] = def_counts[idx].saturating_add(1);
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
                && let Some(c) = integer_value_to_u64(value)
            {
                let dst = inst.operands[0].virtual_register.0 as usize;
                if dst < len && def_counts[dst] <= 1 && consts[dst].is_none() {
                    consts[dst] = Some(c);
                    worklist.push(dst);
                }
            } else if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                && inst.operands.len() == 2
            {
                let src = inst.operands[0].virtual_register.0 as usize;
                let dst = inst.operands[1].virtual_register.0 as usize;
                if src < len && dst < len && def_counts[dst] <= 1 {
                    copy_edges.push((src, dst));
                }
            }
        }
    }
    // Propagate through single-def CopyI64 chains in O(V + E_copy) via CSR BFS
    // without rescanning the function's instruction stream.
    if !copy_edges.is_empty() && !worklist.is_empty() {
        let mut copy_counts = vec![0usize; len];
        for &(src, _) in &copy_edges {
            copy_counts[src] += 1;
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
        for &(src, dst) in &copy_edges {
            let write_pos = copy_cursors[src];
            copy_targets[write_pos] = dst;
            copy_cursors[src] = write_pos + 1;
        }
        while let Some(src) = worklist.pop() {
            let Some(c) = consts[src] else {
                continue;
            };
            for &dst in &copy_targets[copy_offsets[src]..copy_offsets[src + 1]] {
                if consts[dst].is_none() {
                    consts[dst] = Some(c);
                    worklist.push(dst);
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
        let idx = vr.id.0 as usize;
        if vr.class == gpr64_class {
            is_gpr64[idx] = true;
        }
        if vr.origin.is_entry_defined()
            || vr.entry_fixed_view.is_some()
            || matches!(vr.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            defs[idx] = defs[idx].saturating_add(1);
        }
        if vr.entry_fixed_view.is_some() {
            pinned_or_tied[idx] = true;
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vr.origin {
            uses[idx] = uses[idx].saturating_add(1);
            pinned_or_tied[idx] = true;
            let target = register.0 as usize;
            if target < vreg_count {
                uses[target] = uses[target].saturating_add(1);
                pinned_or_tied[target] = true;
            }
        }
    }
    for slot in &function.local_storage_slots {
        if let selected_instructions::LocalStorageSlotId::Spill { register } = slot.id {
            let idx = register.0 as usize;
            if idx < vreg_count {
                uses[idx] = uses[idx].saturating_add(1);
                pinned_or_tied[idx] = true;
            }
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            let idx = register.0 as usize;
            if idx < vreg_count {
                uses[idx] = uses[idx].saturating_add(1);
                pinned_or_tied[idx] = true;
            }
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                let idx = op.virtual_register.0 as usize;
                if idx >= vreg_count {
                    continue;
                }
                if op.fixed_view.is_some() || op.tied_to.is_some() {
                    pinned_or_tied[idx] = true;
                }
                match op.access {
                    RegisterOperandAccess::Use => uses[idx] = uses[idx].saturating_add(1),
                    RegisterOperandAccess::Def => defs[idx] = defs[idx].saturating_add(1),
                    RegisterOperandAccess::UseDef => {
                        uses[idx] = uses[idx].saturating_add(1);
                        defs[idx] = defs[idx].saturating_add(1);
                    }
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            let idx = op.virtual_register.0 as usize;
            if idx >= vreg_count {
                continue;
            }
            if op.fixed_view.is_some() || op.tied_to.is_some() {
                pinned_or_tied[idx] = true;
            }
            match op.access {
                RegisterOperandAccess::Use => uses[idx] = uses[idx].saturating_add(1),
                RegisterOperandAccess::Def => defs[idx] = defs[idx].saturating_add(1),
                RegisterOperandAccess::UseDef => {
                    uses[idx] = uses[idx].saturating_add(1);
                    defs[idx] = defs[idx].saturating_add(1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, v| {
                let idx = v.0 as usize;
                if idx >= vreg_count {
                    return;
                }
                match role {
                    EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                        defs[idx] = defs[idx].saturating_add(1);
                    }
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                        uses[idx] = uses[idx].saturating_add(1);
                    }
                }
            });
        }
    }
    (is_gpr64, defs, uses, pinned_or_tied)
}

fn inst_reads_flags(inst: &SelectedInstruction, flag_units: &[RegisterUnitId]) -> bool {
    inst.implicit_uses.iter().any(|u| flag_units.contains(u))
}

fn inst_writes_flags(inst: &SelectedInstruction, flag_units: &[RegisterUnitId]) -> bool {
    inst.implicit_defs.iter().any(|u| flag_units.contains(u))
        || inst.clobbers.iter().any(|u| flag_units.contains(u))
}

/// Returns a per-block table where `live_in[b]` is `true` if any path from the
/// entry of block `b` may read a flag unit in `flag_units` before overwriting
/// or clobbering it. Fails closed (`true`) when block IDs are sparse or
/// out-of-order.
pub(super) fn compute_flags_live_on_entry(
    blocks: &SelectedBlocks,
    flag_units: &[RegisterUnitId],
) -> Vec<bool> {
    let n = blocks.len();
    if flag_units.is_empty() {
        return vec![false; n];
    }
    if blocks.iter().enumerate().any(|(i, b)| i != b.id.0 as usize) {
        return vec![true; n];
    }
    let mut live_in = vec![false; n];
    let mut passes = vec![false; n];
    let mut pending: Vec<u32> = Vec::new();
    for (idx, block) in blocks.iter().enumerate() {
        let mut reads_before_write = false;
        let mut block_passes = true;
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if inst_reads_flags(inst, flag_units) {
                reads_before_write = true;
                block_passes = false;
                break;
            }
            if inst_writes_flags(inst, flag_units) {
                block_passes = false;
                break;
            }
        }
        if block_passes {
            for succ in terminator_successors(&block.terminator) {
                if (succ.block.0 as usize) >= n {
                    reads_before_write = true;
                    block_passes = false;
                    break;
                }
            }
        }
        live_in[idx] = reads_before_write;
        passes[idx] = block_passes;
        if reads_before_write {
            pending.push(idx as u32);
        }
    }
    if !pending.is_empty() {
        const NONE_PRED: u32 = u32::MAX;
        let mut pred_head = vec![NONE_PRED; n];
        let mut pred_nodes: Vec<(u32, u32)> = Vec::new();
        for (idx, block) in blocks.iter().enumerate() {
            if !passes[idx] {
                continue;
            }
            for succ in terminator_successors(&block.terminator) {
                let target = succ.block.0 as usize;
                if target < n {
                    let node_idx = pred_nodes.len() as u32;
                    pred_nodes.push((idx as u32, pred_head[target]));
                    pred_head[target] = node_idx;
                }
            }
        }
        while let Some(idx) = pending.pop() {
            let mut cur = pred_head[idx as usize];
            while cur != NONE_PRED {
                let (pred_u32, next) = pred_nodes[cur as usize];
                let pred = pred_u32 as usize;
                if !live_in[pred] {
                    live_in[pred] = true;
                    pending.push(pred_u32);
                }
                cur = next;
            }
        }
    }
    live_in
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
    idx: usize,
    flag_units: &[RegisterUnitId],
    flags_live_on_entry: &[bool],
) -> bool {
    for inst in &instructions[idx + 1..] {
        if inst_reads_flags(inst, flag_units) {
            return false;
        }
        if inst_writes_flags(inst, flag_units) {
            return true;
        }
    }
    let term_inst = terminator_instruction(terminator);
    if inst_reads_flags(term_inst, flag_units) {
        return false;
    }
    if inst_writes_flags(term_inst, flag_units) {
        return true;
    }
    flags_dead_into_successors(terminator, flags_live_on_entry)
}
