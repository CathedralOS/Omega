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

#[path = "div_rem_magic.rs"]
mod div_rem_magic;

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

pub(crate) fn strength_reduce_constant_multiplies(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    let arch = environment.physical().model().architecture;
    let (max_add_shift, max_mask_width): (u8, u8) = match arch {
        target::Architecture::Aarch64 => (63, 63),
        target::Architecture::X86_64 => (3, 31),
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => return false,
    };
    let Some(add_row) = environment.constraint(keys.add_i64) else {
        return false;
    };
    if !is_untied_row(add_row, 3) {
        return false;
    }
    // Zero-allocation early exit when no block contains any mul/div/rem candidate.
    if !function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|inst| is_strength_reduce_candidate_kind(&inst.kind))
    }) {
        return false;
    }
    let shift_row = environment
        .constraint(keys.extend_integer_word)
        .filter(|row| is_untied_row(row, 2));
    let copy_row = environment
        .constraint(keys.copy_i64)
        .filter(|row| is_untied_row(row, 2));
    let mat_row = environment
        .constraint(keys.materialize_i64)
        .filter(|row| is_untied_row(row, 1));
    let mulhi_row = environment
        .constraint(keys.remainder_u64)
        .filter(|row| matches!(row.operands.len(), 3 | 4));
    let sub_row = environment
        .constraint(keys.subtract_i64)
        .filter(|row| row.operands.len() == 3);
    let immediate_product = keys
        .multiply_i64_immediate
        .and_then(|key| environment.constraint(key))
        .filter(|row| is_untied_row(row, 2));
    let mul_row = environment
        .constraint(keys.multiply_i64)
        .filter(|row| row.operands.len() == 3);

    use selected_instructions::scratch::{StampMap, StampSet};

    let global_consts = collect_single_def_constants(function);
    let (is_gpr64, vreg_defs, vreg_uses, vreg_pinned) =
        collect_vreg_gpr_and_uses(function, gpr64_class);
    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let (mut next_inst, mut next_vreg) = alloc_ids(function);

    let mut any_changed = arch == target::Architecture::Aarch64
        && div_rem_magic::fold(
            function,
            environment,
            keys,
            gpr64_class,
            &global_consts,
            &vreg_defs,
            &vreg_uses,
            &vreg_pinned,
            &mem_access_insts,
            &mut next_inst,
            &mut next_vreg,
        );
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut local_consts: StampMap<u64> = StampMap::new();
    let block_count = function.blocks.len();
    for block_idx in 0..block_count {
        if (has_settlements && settled_blocks.contains(function.blocks[block_idx].id.0))
            || !function.blocks[block_idx]
                .instructions
                .iter()
                .any(|inst| is_strength_reduce_candidate_kind(&inst.kind))
        {
            continue;
        }
        local_consts.clear();
        let old_insts = std::mem::take(&mut function.blocks[block_idx].instructions);
        let mut new_insts = Vec::with_capacity(old_insts.len());
        let mut block_changed = false;

        for mut inst in old_insts {
            let lookup_const = |v: VirtualRegisterId, local: &StampMap<u64>| {
                local
                    .get(v.0)
                    .copied()
                    .or_else(|| global_consts.get(v.0 as usize).copied().flatten())
            };

            let simple = (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.operands.iter().all(|op| {
                    op.fixed_view.is_none()
                        && op.tied_to.is_none()
                        && (op.access == RegisterOperandAccess::Def || !op.early_clobber)
                });

            let mut handled = false;
            if simple
                && matches!(inst.kind, SelectedInstructionKind::MultiplyAddI64)
                && inst.operands.len() == 4
                && !row_clobbers_beyond(add_row, &inst.clobbers)
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let addend = inst.operands[2].virtual_register;
                let dst = inst.operands[3].virtual_register;
                let pair = lookup_const(rhs, &local_consts)
                    .map(|c| (lhs, c))
                    .or_else(|| lookup_const(lhs, &local_consts).map(|c| (rhs, c)));
                if let Some((idx, c)) = pair
                    && let Some(decomp) = decompose_mul_constant(c, max_add_shift, max_add_shift)
                {
                    match decomp {
                        MulDecomp::Zero => {
                            if let Some(crow) = copy_row
                                && !row_clobbers_beyond(crow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::CopyI64,
                                    constraint: keys.copy_i64,
                                    operands: make_operands(crow, &[addend, dst]).into(),
                                    implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                    clobbers: (crow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::One => {
                            new_insts.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::WrappingAddI64,
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[addend, idx, dst]).into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: std::mem::take(&mut inst.provenance),
                            });
                            handled = true;
                        }
                        MulDecomp::Shift(b) => {
                            new_insts.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::AddShiftedLeftI64 { shift: b },
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[addend, idx, dst]).into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: std::mem::take(&mut inst.provenance),
                            });
                            handled = true;
                        }
                        MulDecomp::AddShifted { a, b } => {
                            let tmp_id = next_instruction_id(&mut next_inst);
                            let tmp_vreg = alloc_scratch_vreg(
                                function,
                                &mut next_vreg,
                                tmp_id,
                                2,
                                gpr64_class,
                            );
                            new_insts.push(SelectedInstruction {
                                id: tmp_id,
                                kind: SelectedInstructionKind::AddShiftedLeftI64 { shift: a },
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[idx, idx, tmp_vreg]).into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            });
                            let final_kind = if b == 0 {
                                SelectedInstructionKind::WrappingAddI64
                            } else {
                                SelectedInstructionKind::AddShiftedLeftI64 { shift: b }
                            };
                            new_insts.push(SelectedInstruction {
                                id: inst.id,
                                kind: final_kind,
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[addend, tmp_vreg, dst]).into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: std::mem::take(&mut inst.provenance),
                            });
                            handled = true;
                        }
                    }
                }
            } else if simple
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::WrappingMultiplyI64
                        | SelectedInstructionKind::ExactMultiplyI64 { .. }
                )
                && inst.operands.len() == 3
                && !row_clobbers_beyond(add_row, &inst.clobbers)
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                let pair = lookup_const(rhs, &local_consts)
                    .map(|factor| (lhs, factor))
                    .or_else(|| lookup_const(lhs, &local_consts).map(|factor| (rhs, factor)));
                let decomposition =
                    pair.and_then(|(_, factor)| decompose_mul_constant(factor, max_add_shift, 63));
                // Keep one-instruction shifts and scaled adds. For a remaining
                // product, use a single IMUL when its sign-extended immediate
                // reproduces the full 64-bit bit pattern. This runs after DAG
                // extraction so the original product remains available there.
                if let Some((source, factor)) = pair
                    && !matches!(
                        decomposition,
                        Some(
                            MulDecomp::Zero
                                | MulDecomp::One
                                | MulDecomp::Shift(_)
                                | MulDecomp::AddShifted { b: 0, .. }
                        )
                    )
                    && let Some(row) = immediate_product
                    && !row_clobbers_beyond(row, &inst.clobbers)
                    && let Ok(immediate) = i32::try_from(factor as i64)
                {
                    let kind = if let SelectedInstructionKind::ExactMultiplyI64 {
                        obligation,
                        accepted_fact,
                    } = inst.kind
                    {
                        SelectedInstructionKind::ExactMultiplyI64Immediate {
                            immediate,
                            obligation,
                            accepted_fact,
                        }
                    } else {
                        SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate }
                    };
                    new_insts.push(SelectedInstruction {
                        id: inst.id,
                        kind,
                        constraint: row.key,
                        operands: make_operands(row, &[source, dst]).into(),
                        implicit_uses: (row.implicit_uses.as_slice()).into(),
                        implicit_defs: (row.implicit_defs.as_slice()).into(),
                        clobbers: (row.clobbers.as_slice()).into(),
                        provenance: std::mem::take(&mut inst.provenance),
                    });
                    handled = true;
                } else if let (Some((idx, _)), Some(decomp)) = (pair, decomposition) {
                    match decomp {
                        MulDecomp::Zero => {
                            if let Some(mrow) = mat_row
                                && !row_clobbers_beyond(mrow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::MaterializeI64 {
                                        value: IntegerValue::Unsigned(0),
                                    },
                                    constraint: keys.materialize_i64,
                                    operands: make_operands(mrow, &[dst]).into(),
                                    implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                                    clobbers: (mrow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::One => {
                            if let Some(crow) = copy_row
                                && !row_clobbers_beyond(crow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::CopyI64,
                                    constraint: keys.copy_i64,
                                    operands: make_operands(crow, &[idx, dst]).into(),
                                    implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                    clobbers: (crow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::Shift(b) => {
                            if let Some(srow) = shift_row
                                && !row_clobbers_beyond(srow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: b,
                                    },
                                    constraint: keys.extend_integer_word,
                                    operands: make_operands(srow, &[idx, dst]).into(),
                                    implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                    clobbers: (srow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        MulDecomp::AddShifted { a, b } => {
                            if b == 0 {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::AddShiftedLeftI64 { shift: a },
                                    constraint: keys.add_i64,
                                    operands: make_operands(add_row, &[idx, idx, dst]).into(),
                                    implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                    implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                    clobbers: (add_row.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            } else if let Some(srow) = shift_row
                                && !row_clobbers_beyond(srow, &inst.clobbers)
                            {
                                let tmp_id = next_instruction_id(&mut next_inst);
                                let tmp_vreg = alloc_scratch_vreg(
                                    function,
                                    &mut next_vreg,
                                    tmp_id,
                                    2,
                                    gpr64_class,
                                );
                                new_insts.push(SelectedInstruction {
                                    id: tmp_id,
                                    kind: SelectedInstructionKind::AddShiftedLeftI64 { shift: a },
                                    constraint: keys.add_i64,
                                    operands: make_operands(add_row, &[idx, idx, tmp_vreg]).into(),
                                    implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                    implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                    clobbers: (add_row.clobbers.as_slice()).into(),
                                    provenance: SelectedInstructionProvenance::default(),
                                });
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: b,
                                    },
                                    constraint: keys.extend_integer_word,
                                    operands: make_operands(srow, &[tmp_vreg, dst]).into(),
                                    implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                    clobbers: (srow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                    }
                }
            } else if simple
                && let SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate } =
                    inst.kind
                && inst.operands.len() == 2
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                if immediate == 0 {
                    if let Some(materialize_row) = mat_row
                        && !row_clobbers_beyond(materialize_row, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(materialize_row, &[destination]).into(),
                            implicit_uses: (materialize_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (materialize_row.implicit_defs.as_slice()).into(),
                            clobbers: (materialize_row.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate == 1 {
                    if let Some(copy_constraint) = copy_row
                        && !row_clobbers_beyond(copy_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::CopyI64,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_constraint, &[source, destination]).into(),
                            implicit_uses: (copy_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (copy_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate > 1 && (immediate as u32).is_power_of_two() {
                    let shift = immediate.trailing_zeros() as u8;
                    if let Some(shift_constraint) = shift_row
                        && !row_clobbers_beyond(shift_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(shift_constraint, &[source, destination])
                                .into(),
                            implicit_uses: (shift_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (shift_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (shift_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                }
            } else if (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactDivideU64 { .. }
                        | SelectedInstructionKind::ExactRemainderU64 { .. }
                )
                && matches!(inst.operands.len(), 3 | 4)
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && (inst.operands.len() == 3
                    || inst.operands[3].access == RegisterOperandAccess::Use
                    || (inst.operands[3].access == RegisterOperandAccess::Def
                        && vreg_uses
                            .get(inst.operands[3].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(1)
                            == 0))
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                let lhs_gpr = is_gpr64.get(lhs.0 as usize).copied().unwrap_or(false);
                let dst_gpr = is_gpr64.get(dst.0 as usize).copied().unwrap_or(false);
                if lhs_gpr
                    && dst_gpr
                    && let Some(c) = lookup_const(rhs, &local_consts)
                    && c.is_power_of_two()
                {
                    let k = c.trailing_zeros() as u8;
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Targeted constant multiply/divide/rem strength-reduction match; other instructions are left unchanged.
                    match inst.kind {
                        SelectedInstructionKind::ExactDivideU64 { .. } => {
                            if k == 0 {
                                if let Some(crow) = copy_row
                                    && !row_clobbers_beyond(crow, &inst.clobbers)
                                {
                                    new_insts.push(SelectedInstruction {
                                        id: inst.id,
                                        kind: SelectedInstructionKind::CopyI64,
                                        constraint: keys.copy_i64,
                                        operands: make_operands(crow, &[lhs, dst]).into(),
                                        implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                        implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                        clobbers: (crow.clobbers.as_slice()).into(),
                                        provenance: std::mem::take(&mut inst.provenance),
                                    });
                                    handled = true;
                                }
                            } else if let Some(srow) = shift_row
                                && !row_clobbers_beyond(srow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ShiftRightU64Immediate {
                                        shift: k,
                                    },
                                    constraint: keys.extend_integer_word,
                                    operands: make_operands(srow, &[lhs, dst]).into(),
                                    implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                    clobbers: (srow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        SelectedInstructionKind::ExactRemainderU64 { .. } => {
                            if k == 0 {
                                if let Some(mrow) = mat_row
                                    && !row_clobbers_beyond(mrow, &inst.clobbers)
                                {
                                    new_insts.push(SelectedInstruction {
                                        id: inst.id,
                                        kind: SelectedInstructionKind::MaterializeI64 {
                                            value: IntegerValue::Unsigned(0),
                                        },
                                        constraint: keys.materialize_i64,
                                        operands: make_operands(mrow, &[dst]).into(),
                                        implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                                        implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                                        clobbers: (mrow.clobbers.as_slice()).into(),
                                        provenance: std::mem::take(&mut inst.provenance),
                                    });
                                    handled = true;
                                }
                            } else if k <= max_mask_width {
                                if let Some(srow) = shift_row
                                    && !row_clobbers_beyond(srow, &inst.clobbers)
                                {
                                    new_insts.push(SelectedInstruction {
                                        id: inst.id,
                                        kind: SelectedInstructionKind::BitwiseAndI64Mask {
                                            width: k,
                                        },
                                        constraint: keys.extend_integer_word,
                                        operands: make_operands(srow, &[lhs, dst]).into(),
                                        implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                        implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                        clobbers: (srow.clobbers.as_slice()).into(),
                                        provenance: std::mem::take(&mut inst.provenance),
                                    });
                                    handled = true;
                                }
                            } else if k == 32
                                && let Some(crow) = copy_row
                                && !row_clobbers_beyond(crow, &inst.clobbers)
                            {
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::ZeroExtendU32,
                                    constraint: keys.copy_i64,
                                    operands: make_operands(crow, &[lhs, dst]).into(),
                                    implicit_uses: (crow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (crow.implicit_defs.as_slice()).into(),
                                    clobbers: (crow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            } else if k <= 63
                                && let (Some(mrow), Some(arow)) = (mat_row, sub_row)
                                && !row_clobbers_beyond(mrow, &inst.clobbers)
                                && !row_clobbers_beyond(arow, &inst.clobbers)
                            {
                                let mask = (1u64 << k) - 1;
                                let mask_inst_id = next_instruction_id(&mut next_inst);
                                let mask_vreg = alloc_scratch_vreg(
                                    function,
                                    &mut next_vreg,
                                    mask_inst_id,
                                    0,
                                    gpr64_class,
                                );
                                let mut mask_prov = inst.provenance.clone();
                                mask_prov.work.clear();
                                new_insts.push(SelectedInstruction {
                                    id: mask_inst_id,
                                    kind: SelectedInstructionKind::MaterializeI64 {
                                        value: IntegerValue::Unsigned(u128::from(mask)),
                                    },
                                    constraint: keys.materialize_i64,
                                    operands: make_operands(mrow, &[mask_vreg]).into(),
                                    implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                                    clobbers: (mrow.clobbers.as_slice()).into(),
                                    provenance: mask_prov,
                                });
                                new_insts.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::BitwiseAndI64,
                                    constraint: keys.subtract_i64,
                                    operands: make_operands(arow, &[lhs, mask_vreg, dst]).into(),
                                    implicit_uses: (arow.implicit_uses.as_slice()).into(),
                                    implicit_defs: (arow.implicit_defs.as_slice()).into(),
                                    clobbers: (arow.clobbers.as_slice()).into(),
                                    provenance: std::mem::take(&mut inst.provenance),
                                });
                                handled = true;
                            }
                        }
                        _ => {}
                    }
                } else if lhs_gpr
                    && dst_gpr
                    && let Some(c) = lookup_const(rhs, &local_consts)
                    && c >= 3
                    && !c.is_power_of_two()
                    && let (Some(mrow), Some(mhrow), Some(srow), Some(subrow), Some(mulrow)) =
                        (mat_row, mulhi_row, shift_row, sub_row, mul_row)
                    && !row_clobbers_beyond(mrow, &inst.clobbers)
                    && !row_clobbers_beyond(mhrow, &inst.clobbers)
                    && !row_clobbers_beyond(srow, &inst.clobbers)
                    && !row_clobbers_beyond(subrow, &inst.clobbers)
                    && !row_clobbers_beyond(mulrow, &inst.clobbers)
                    && !row_clobbers_beyond(add_row, &inst.clobbers)
                {
                    let is_rem =
                        matches!(inst.kind, SelectedInstructionKind::ExactRemainderU64 { .. });
                    let (magic, shift, add) = magic_unsigned_u64(c);
                    // Only the final instruction keeps `inst.provenance` (including work
                    // settlements); intermediate steps clear work so work is settled once
                    // and AArch64 shifted-ALU fusion never merges duplicate work sites.
                    let mut prov = inst.provenance.clone();
                    prov.clear_work();

                    // 1. Materialize magic multiplier constant.
                    let mat_id = next_instruction_id(&mut next_inst);
                    let magic_vreg =
                        alloc_scratch_vreg(function, &mut next_vreg, mat_id, 0, gpr64_class);
                    new_insts.push(SelectedInstruction {
                        id: mat_id,
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(magic)),
                        },
                        constraint: keys.materialize_i64,
                        operands: make_operands(mrow, &[magic_vreg]).into(),
                        implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                        implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                        clobbers: (mrow.clobbers.as_slice()).into(),
                        provenance: prov.clone(),
                    });

                    // 2. High 64 bits of unsigned product: hi = mulhi_u64(lhs, magic).
                    // x86 defines low in RAX and high in RDX. AArch64 defines only high.
                    let hi_is_final = !is_rem && !add && shift == 0;
                    let hi_id = if hi_is_final {
                        inst.id
                    } else {
                        next_instruction_id(&mut next_inst)
                    };
                    let high_index = if mhrow.operands.len() == 4 { 3 } else { 2 };
                    let hi_vreg = if hi_is_final {
                        dst
                    } else {
                        alloc_scratch_vreg(function, &mut next_vreg, hi_id, high_index, gpr64_class)
                    };
                    let hi_ops = if mhrow.operands.len() == 4 {
                        let low =
                            alloc_scratch_vreg(function, &mut next_vreg, hi_id, 2, gpr64_class);
                        make_operands(mhrow, &[lhs, magic_vreg, low, hi_vreg])
                    } else {
                        make_operands(mhrow, &[lhs, magic_vreg, hi_vreg])
                    };
                    new_insts.push(SelectedInstruction {
                        id: hi_id,
                        kind: SelectedInstructionKind::MultiplyHighU64,
                        constraint: keys.remainder_u64,
                        operands: (hi_ops).into(),
                        implicit_uses: (mhrow.implicit_uses.as_slice()).into(),
                        implicit_defs: (mhrow.implicit_defs.as_slice()).into(),
                        clobbers: (mhrow.clobbers.as_slice()).into(),
                        provenance: if hi_is_final {
                            std::mem::take(&mut inst.provenance)
                        } else {
                            prov.clone()
                        },
                    });

                    // 3. Finish quotient q.
                    let q_vreg = if !add {
                        if shift == 0 {
                            hi_vreg
                        } else {
                            let q_is_final = !is_rem;
                            let sh_id = if q_is_final {
                                inst.id
                            } else {
                                next_instruction_id(&mut next_inst)
                            };
                            let q = if q_is_final {
                                dst
                            } else {
                                alloc_scratch_vreg(function, &mut next_vreg, sh_id, 1, gpr64_class)
                            };
                            new_insts.push(SelectedInstruction {
                                id: sh_id,
                                kind: SelectedInstructionKind::ShiftRightU64Immediate { shift },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[hi_vreg, q]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: if q_is_final {
                                    std::mem::take(&mut inst.provenance)
                                } else {
                                    prov.clone()
                                },
                            });
                            q
                        }
                    } else {
                        // t1 = lhs - hi
                        let sub1_id = next_instruction_id(&mut next_inst);
                        let t1 =
                            alloc_scratch_vreg(function, &mut next_vreg, sub1_id, 2, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: sub1_id,
                            kind: SelectedInstructionKind::WrappingSubtractI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(subrow, &[lhs, hi_vreg, t1]).into(),
                            implicit_uses: (subrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (subrow.implicit_defs.as_slice()).into(),
                            clobbers: (subrow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // t2 = t1 >> 1
                        let sh1_id = next_instruction_id(&mut next_inst);
                        let t2 =
                            alloc_scratch_vreg(function, &mut next_vreg, sh1_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: sh1_id,
                            kind: SelectedInstructionKind::ShiftRightU64Immediate { shift: 1 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[t1, t2]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // t3 = t2 + hi
                        let t3_is_final = !is_rem && shift == 1;
                        let add1_id = if t3_is_final {
                            inst.id
                        } else {
                            next_instruction_id(&mut next_inst)
                        };
                        let t3 = if t3_is_final {
                            dst
                        } else {
                            alloc_scratch_vreg(function, &mut next_vreg, add1_id, 2, gpr64_class)
                        };
                        new_insts.push(SelectedInstruction {
                            id: add1_id,
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[t2, hi_vreg, t3]).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_row.clobbers.as_slice()).into(),
                            provenance: if t3_is_final {
                                std::mem::take(&mut inst.provenance)
                            } else {
                                prov.clone()
                            },
                        });
                        if shift == 1 {
                            t3
                        } else {
                            let q_is_final = !is_rem;
                            let sh2_id = if q_is_final {
                                inst.id
                            } else {
                                next_instruction_id(&mut next_inst)
                            };
                            let q = if q_is_final {
                                dst
                            } else {
                                alloc_scratch_vreg(function, &mut next_vreg, sh2_id, 1, gpr64_class)
                            };
                            new_insts.push(SelectedInstruction {
                                id: sh2_id,
                                kind: SelectedInstructionKind::ShiftRightU64Immediate {
                                    shift: shift - 1,
                                },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[t3, q]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: if q_is_final {
                                    std::mem::take(&mut inst.provenance)
                                } else {
                                    prov.clone()
                                },
                            });
                            q
                        }
                    };

                    // 4. For remainder: dst = lhs - q * rhs.
                    if is_rem {
                        let prod_id = next_instruction_id(&mut next_inst);
                        let prod =
                            alloc_scratch_vreg(function, &mut next_vreg, prod_id, 2, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: prod_id,
                            kind: SelectedInstructionKind::WrappingMultiplyI64,
                            constraint: keys.multiply_i64,
                            operands: make_operands(mulrow, &[q_vreg, rhs, prod]).into(),
                            implicit_uses: (mulrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (mulrow.implicit_defs.as_slice()).into(),
                            clobbers: (mulrow.clobbers.as_slice()).into(),
                            provenance: prov,
                        });
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::WrappingSubtractI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(subrow, &[lhs, prod, dst]).into(),
                            implicit_uses: (subrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (subrow.implicit_defs.as_slice()).into(),
                            clobbers: (subrow.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                    }
                    handled = true;
                }
            } else if simple
                && let SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate } =
                    inst.kind
                && inst.operands.len() == 2
            {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                if immediate == 0 {
                    if let Some(materialize_row) = mat_row
                        && !row_clobbers_beyond(materialize_row, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(materialize_row, &[destination]).into(),
                            implicit_uses: (materialize_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (materialize_row.implicit_defs.as_slice()).into(),
                            clobbers: (materialize_row.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate == 1 {
                    if let Some(copy_constraint) = copy_row
                        && !row_clobbers_beyond(copy_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::CopyI64,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_constraint, &[source, destination]).into(),
                            implicit_uses: (copy_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (copy_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                } else if immediate > 1 && (immediate as u32).is_power_of_two() {
                    let shift = immediate.trailing_zeros() as u8;
                    if let Some(shift_constraint) = shift_row
                        && !row_clobbers_beyond(shift_constraint, &inst.clobbers)
                    {
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(shift_constraint, &[source, destination])
                                .into(),
                            implicit_uses: (shift_constraint.implicit_uses.as_slice()).into(),
                            implicit_defs: (shift_constraint.implicit_defs.as_slice()).into(),
                            clobbers: (shift_constraint.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                        handled = true;
                    }
                }
            } else if (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactDivideI64 { .. }
                        | SelectedInstructionKind::WrappingDivideI64 { .. }
                        | SelectedInstructionKind::ExactRemainderI64 { .. }
                        | SelectedInstructionKind::WrappingRemainderI64 { .. }
                )
                && matches!(inst.operands.len(), 3 | 4)
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && (inst.operands.len() == 3
                    || inst.operands[3].access == RegisterOperandAccess::Use
                    || (inst.operands[3].access == RegisterOperandAccess::Def
                        && vreg_uses
                            .get(inst.operands[3].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(1)
                            == 0))
            {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                let lhs_gpr = is_gpr64.get(lhs.0 as usize).copied().unwrap_or(false);
                let dst_gpr = is_gpr64.get(dst.0 as usize).copied().unwrap_or(false);
                let is_rem = matches!(
                    inst.kind,
                    SelectedInstructionKind::ExactRemainderI64 { .. }
                        | SelectedInstructionKind::WrappingRemainderI64 { .. }
                );
                if lhs_gpr
                    && dst_gpr
                    && let Some(c) = lookup_const(rhs, &local_consts)
                    && c >= 2
                    && c <= i64::MAX as u64
                    && let (Some(mrow), Some(mhrow), Some(srow), Some(subrow), Some(mulrow)) =
                        (mat_row, mulhi_row, shift_row, sub_row, mul_row)
                    && !row_clobbers_beyond(mrow, &inst.clobbers)
                    && !row_clobbers_beyond(mhrow, &inst.clobbers)
                    && !row_clobbers_beyond(srow, &inst.clobbers)
                    && !row_clobbers_beyond(subrow, &inst.clobbers)
                    && !row_clobbers_beyond(mulrow, &inst.clobbers)
                    && !row_clobbers_beyond(add_row, &inst.clobbers)
                {
                    // Only the final instruction keeps `inst.provenance` (including work
                    // settlements); intermediate steps clear work so work is settled once
                    // and AArch64 shifted-ALU fusion never merges duplicate work sites.
                    let mut prov = inst.provenance.clone();
                    prov.clear_work();
                    let q_vreg = if c.is_power_of_two() {
                        let k = c.trailing_zeros() as u8;
                        // sign = lhs >>s 63
                        let s1_id = next_instruction_id(&mut next_inst);
                        let s1 =
                            alloc_scratch_vreg(function, &mut next_vreg, s1_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: s1_id,
                            kind: SelectedInstructionKind::ShiftRightI64Immediate { shift: 63 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[lhs, s1]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // bias = sign >>u (64 - k)
                        let b_id = next_instruction_id(&mut next_inst);
                        let bias =
                            alloc_scratch_vreg(function, &mut next_vreg, b_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: b_id,
                            kind: SelectedInstructionKind::ShiftRightU64Immediate { shift: 64 - k },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[s1, bias]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // adj = lhs + bias
                        let a_id = next_instruction_id(&mut next_inst);
                        let adj =
                            alloc_scratch_vreg(function, &mut next_vreg, a_id, 2, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: a_id,
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[lhs, bias, adj]).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_row.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // q = adj >>s k
                        let q_is_final = !is_rem;
                        let q_id = if q_is_final {
                            inst.id
                        } else {
                            next_instruction_id(&mut next_inst)
                        };
                        let q = if q_is_final {
                            dst
                        } else {
                            alloc_scratch_vreg(function, &mut next_vreg, q_id, 1, gpr64_class)
                        };
                        new_insts.push(SelectedInstruction {
                            id: q_id,
                            kind: SelectedInstructionKind::ShiftRightI64Immediate { shift: k },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[adj, q]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: if q_is_final {
                                std::mem::take(&mut inst.provenance)
                            } else {
                                prov.clone()
                            },
                        });
                        q
                    } else {
                        let (magic_s, shift, add) = magic_signed_i64(c);
                        let mat_id = next_instruction_id(&mut next_inst);
                        let magic_vreg =
                            alloc_scratch_vreg(function, &mut next_vreg, mat_id, 0, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: mat_id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Signed(i128::from(magic_s)),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(mrow, &[magic_vreg]).into(),
                            implicit_uses: (mrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (mrow.implicit_defs.as_slice()).into(),
                            clobbers: (mrow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        let hi_id = next_instruction_id(&mut next_inst);
                        let high_index = if mhrow.operands.len() == 4 { 3 } else { 2 };
                        let hi0 = alloc_scratch_vreg(
                            function,
                            &mut next_vreg,
                            hi_id,
                            high_index,
                            gpr64_class,
                        );
                        let hi_ops = if mhrow.operands.len() == 4 {
                            let low =
                                alloc_scratch_vreg(function, &mut next_vreg, hi_id, 2, gpr64_class);
                            make_operands(mhrow, &[lhs, magic_vreg, low, hi0])
                        } else {
                            make_operands(mhrow, &[lhs, magic_vreg, hi0])
                        };
                        new_insts.push(SelectedInstruction {
                            id: hi_id,
                            kind: SelectedInstructionKind::MultiplyHighI64,
                            constraint: keys.remainder_u64,
                            operands: (hi_ops).into(),
                            implicit_uses: (mhrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (mhrow.implicit_defs.as_slice()).into(),
                            clobbers: (mhrow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        let hi1 = if add {
                            let add_id = next_instruction_id(&mut next_inst);
                            let t = alloc_scratch_vreg(
                                function,
                                &mut next_vreg,
                                add_id,
                                2,
                                gpr64_class,
                            );
                            new_insts.push(SelectedInstruction {
                                id: add_id,
                                kind: SelectedInstructionKind::WrappingAddI64,
                                constraint: keys.add_i64,
                                operands: make_operands(add_row, &[hi0, lhs, t]).into(),
                                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_row.clobbers.as_slice()).into(),
                                provenance: prov.clone(),
                            });
                            t
                        } else {
                            hi0
                        };
                        let hi2 = if shift > 0 {
                            let sh_id = next_instruction_id(&mut next_inst);
                            let t =
                                alloc_scratch_vreg(function, &mut next_vreg, sh_id, 1, gpr64_class);
                            new_insts.push(SelectedInstruction {
                                id: sh_id,
                                kind: SelectedInstructionKind::ShiftRightI64Immediate { shift },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[hi1, t]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: prov.clone(),
                            });
                            t
                        } else {
                            hi1
                        };
                        // sign = lhs >>u 63 (1 if lhs < 0 else 0)
                        let sgn_id = next_instruction_id(&mut next_inst);
                        let sgn =
                            alloc_scratch_vreg(function, &mut next_vreg, sgn_id, 1, gpr64_class);
                        new_insts.push(SelectedInstruction {
                            id: sgn_id,
                            kind: SelectedInstructionKind::ShiftRightU64Immediate { shift: 63 },
                            constraint: keys.extend_integer_word,
                            operands: make_operands(srow, &[lhs, sgn]).into(),
                            implicit_uses: (srow.implicit_uses.as_slice()).into(),
                            implicit_defs: (srow.implicit_defs.as_slice()).into(),
                            clobbers: (srow.clobbers.as_slice()).into(),
                            provenance: prov.clone(),
                        });
                        // q = hi2 + sign
                        let q_is_final = !is_rem;
                        let q_id = if q_is_final {
                            inst.id
                        } else {
                            next_instruction_id(&mut next_inst)
                        };
                        let q = if q_is_final {
                            dst
                        } else {
                            alloc_scratch_vreg(function, &mut next_vreg, q_id, 2, gpr64_class)
                        };
                        new_insts.push(SelectedInstruction {
                            id: q_id,
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[hi2, sgn, q]).into(),
                            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_row.clobbers.as_slice()).into(),
                            provenance: if q_is_final {
                                std::mem::take(&mut inst.provenance)
                            } else {
                                prov.clone()
                            },
                        });
                        q
                    };

                    if is_rem {
                        let prod_id = next_instruction_id(&mut next_inst);
                        let prod_operand = if c.is_power_of_two() { 1 } else { 2 };
                        let prod = alloc_scratch_vreg(
                            function,
                            &mut next_vreg,
                            prod_id,
                            prod_operand,
                            gpr64_class,
                        );
                        if c.is_power_of_two() {
                            let k = c.trailing_zeros() as u8;
                            new_insts.push(SelectedInstruction {
                                id: prod_id,
                                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: k },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(srow, &[q_vreg, prod]).into(),
                                implicit_uses: (srow.implicit_uses.as_slice()).into(),
                                implicit_defs: (srow.implicit_defs.as_slice()).into(),
                                clobbers: (srow.clobbers.as_slice()).into(),
                                provenance: prov,
                            });
                        } else {
                            new_insts.push(SelectedInstruction {
                                id: prod_id,
                                kind: SelectedInstructionKind::WrappingMultiplyI64,
                                constraint: keys.multiply_i64,
                                operands: make_operands(mulrow, &[q_vreg, rhs, prod]).into(),
                                implicit_uses: (mulrow.implicit_uses.as_slice()).into(),
                                implicit_defs: (mulrow.implicit_defs.as_slice()).into(),
                                clobbers: (mulrow.clobbers.as_slice()).into(),
                                provenance: prov,
                            });
                        }
                        new_insts.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::WrappingSubtractI64,
                            constraint: keys.subtract_i64,
                            operands: make_operands(subrow, &[lhs, prod, dst]).into(),
                            implicit_uses: (subrow.implicit_uses.as_slice()).into(),
                            implicit_defs: (subrow.implicit_defs.as_slice()).into(),
                            clobbers: (subrow.clobbers.as_slice()).into(),
                            provenance: std::mem::take(&mut inst.provenance),
                        });
                    }
                    handled = true;
                }
            }

            if handled {
                block_changed = true;
                // Invalidate any local constant entry for the overwritten dst.
                if let Some(last) = new_insts.last() {
                    for op in &last.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            local_consts.remove(op.virtual_register.0);
                        }
                    }
                }
            } else {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        local_consts.remove(op.virtual_register.0);
                    }
                }
                if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                    && inst.operands.len() == 1
                    && let Some(c) = integer_value_to_u64(value)
                {
                    local_consts.insert(inst.operands[0].virtual_register.0, c);
                } else if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && let Some(c) = lookup_const(inst.operands[0].virtual_register, &local_consts)
                {
                    local_consts.insert(inst.operands[1].virtual_register.0, c);
                }
                new_insts.push(inst);
            }
        }
        function.blocks[block_idx].instructions = new_insts;
        if block_changed {
            any_changed = true;
        }
    }

    any_changed
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundKind {
    UnsignedLo(u64),
    UnsignedHiExcl(u64),
    SignedLo(i64),
    SignedHiExcl(i64),
}

#[derive(Clone, Copy)]
struct CmpBranchView<'a> {
    instruction: &'a SelectedInstruction,
    when_less: &'a SelectedSuccessor,
    when_not_less: &'a SelectedSuccessor,
    signed: bool,
    prefer_ge: bool,
}

fn decompose_cmp_branch(term: &SelectedTerminator) -> Option<CmpBranchView<'_>> {
    match term {
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some(CmpBranchView {
            instruction,
            when_less,
            when_not_less,
            signed: false,
            prefer_ge: false,
        }),
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some(CmpBranchView {
            instruction,
            when_less,
            when_not_less,
            signed: false,
            prefer_ge: true,
        }),
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some(CmpBranchView {
            instruction,
            when_less,
            when_not_less,
            signed: true,
            prefer_ge: false,
        }),
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some(CmpBranchView {
            instruction,
            when_less,
            when_not_less,
            signed: true,
            prefer_ge: true,
        }),
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    }
}

/// Returns the bound that holds when the edge NOT going to `shared` is taken.
const fn stay_bound_for_cmp_branch(
    signed: bool,
    shared_is_less: bool,
    immediate: IntegerValue,
) -> Option<BoundKind> {
    match (signed, shared_is_less) {
        (false, true) => match integer_value_to_u64(immediate) {
            Some(v) => Some(BoundKind::UnsignedLo(v)),
            None => None,
        },
        (false, false) => match integer_value_to_u64(immediate) {
            Some(v) => Some(BoundKind::UnsignedHiExcl(v)),
            None => None,
        },
        (true, true) => match integer_value_to_i64(immediate) {
            Some(v) => Some(BoundKind::SignedLo(v)),
            None => None,
        },
        (true, false) => match integer_value_to_i64(immediate) {
            Some(v) => Some(BoundKind::SignedHiExcl(v)),
            None => None,
        },
    }
}

fn same_edge_bindings(a: &[SelectedValueBinding], b: &[SelectedValueBinding]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(x, y)| {
            x.transport == y.transport
                && x.semantic.parameter == y.semantic.parameter
                && x.semantic.scalar_type == y.semantic.scalar_type
        })
}

/// Combines two range bounds into `(lo, width)` representing `lo <= x < lo + width`,
/// verifiable as `(x.wrapping_sub(lo)) < width` unsigned, when `lo` and `width`
/// both fit in `1..=4095`.
const fn combine_half_open_range(a: BoundKind, b: BoundKind) -> Option<(u64, u64)> {
    match (a, b) {
        (BoundKind::UnsignedLo(lo), BoundKind::UnsignedHiExcl(hi))
        | (BoundKind::UnsignedHiExcl(hi), BoundKind::UnsignedLo(lo)) => {
            if lo >= 1 && lo <= 4095 && hi > lo {
                let width = hi - lo;
                if width >= 1 && width <= 4095 {
                    return Some((lo, width));
                }
            }
            None
        }
        (BoundKind::SignedLo(lo), BoundKind::SignedHiExcl(hi))
        | (BoundKind::SignedHiExcl(hi), BoundKind::SignedLo(lo)) => {
            if lo >= 1 && lo <= 4095 && hi > lo {
                let width = (hi as u64) - (lo as u64);
                if width >= 1 && width <= 4095 {
                    return Some((lo as u64, width));
                }
            }
            None
        }
        _ => None,
    }
}

fn conditional_fallthrough_block(term: &SelectedTerminator) -> Option<SelectedBlockId> {
    match term {
        SelectedTerminator::ConditionalBranch { when_zero, .. } => Some(when_zero.block),
        SelectedTerminator::ConditionalBranchZero { when_nonzero, .. } => Some(when_nonzero.block),
        SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { when_not_less, .. } => {
            Some(when_not_less.block)
        }
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_less, .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { when_less, .. } => {
            Some(when_less.block)
        }
        SelectedTerminator::ConditionalBranchU64LessOrEqual { when_greater, .. } => {
            Some(when_greater.block)
        }
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_less_or_equal, ..
        } => Some(when_less_or_equal.block),
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    }
}

/// Checks whether rewriting `b1_idx` to fall through to `target_idx` while
/// deleting `b2_idx` preserves the layout fallthrough invariants checked by
/// `encoding-and-layout::ordinary::derive_order` (no self-loop, no fallthrough
/// into `entry_block`, unique fallthrough predecessor per block, and acyclic
/// fallthrough chains).
const NO_FALLTHROUGH: u32 = u32::MAX;

fn can_assign_folded_fallthrough(
    b1_idx: usize,
    b2_idx: usize,
    target_idx: usize,
    entry_idx: Option<usize>,
    dead_blocks: &[bool],
    fallthrough_next: &[u32],
    fallthrough_pred_counts: &[usize],
) -> bool {
    if target_idx == b1_idx
        || target_idx == b2_idx
        || Some(target_idx) == entry_idx
        || dead_blocks[target_idx]
    {
        return false;
    }
    let Ok(target_u32) = u32::try_from(target_idx) else {
        return false;
    };
    if target_u32 == NO_FALLTHROUGH {
        return false;
    }
    let released = usize::from(fallthrough_next[b1_idx] == target_u32)
        + usize::from(fallthrough_next[b2_idx] == target_u32);
    if fallthrough_pred_counts[target_idx].saturating_sub(released) != 0 {
        return false;
    }
    let mut cursor = target_u32;
    for _ in 0..fallthrough_next.len() {
        if cursor == NO_FALLTHROUGH {
            return true;
        }
        let cur = cursor as usize;
        if cur == b1_idx {
            return false;
        }
        if cur == b2_idx {
            return true;
        }
        cursor = fallthrough_next[cur];
    }
    false
}

fn fold_branch_range_checks(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    let Some(sub_row) = environment.constraint(keys.subtract_i64_immediate) else {
        return false;
    };
    let Some(cmp_row) = environment.constraint(keys.compare_i64_immediate) else {
        return false;
    };
    let Some(br_row) = environment.constraint(keys.conditional_branch) else {
        return false;
    };
    if !is_untied_row(sub_row, 2)
        || !sub_row.implicit_uses.is_empty()
        || !sub_row.implicit_defs.is_empty()
        || !sub_row.clobbers.is_empty()
        || !is_untied_row(cmp_row, 1)
        || !br_row.operands.is_empty()
    {
        return false;
    }
    // Zero-allocation early exit when fewer than 2 blocks exist or no block
    // ends with a CompareI64Immediate + eligible compare-branch terminator.
    if function.blocks.len() < 2
        || !function.blocks.iter().any(|block| {
            matches!(
                block.instructions.last().map(|i| &i.kind),
                Some(SelectedInstructionKind::CompareI64Immediate { .. })
            ) && decompose_cmp_branch(&block.terminator).is_some()
        })
    {
        return false;
    }

    let flag_units = cmp_row.implicit_defs.as_slice();
    if flag_units.is_empty() {
        return false;
    }

    use selected_instructions::scratch::StampSet;

    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();

    let (mut next_inst, mut next_vreg) = alloc_ids(function);
    let mut any_changed = false;

    loop {
        let block_count = function.blocks.len();
        let sorted_positions =
            (!function.blocks.iter().is_sorted_by_key(|block| block.id)).then(|| {
                let mut positions: Vec<(SelectedBlockId, usize)> = function
                    .blocks
                    .iter()
                    .enumerate()
                    .map(|(block_index, block)| (block.id, block_index))
                    .collect();
                positions.sort_unstable_by_key(|(id, _)| *id);
                positions
            });
        fn lookup_block_pos(
            blocks: &selected_instructions::SelectedBlocks,
            sorted_positions: Option<&[(SelectedBlockId, usize)]>,
            id: SelectedBlockId,
        ) -> Option<usize> {
            let direct = id.0 as usize;
            if direct < blocks.len() && blocks[direct].id == id {
                return Some(direct);
            }
            if let Some(positions) = sorted_positions {
                positions
                    .binary_search_by_key(&id, |(block_id, _)| *block_id)
                    .ok()
                    .map(|pos| positions[pos].1)
            } else {
                let mut low = 0usize;
                let mut high = blocks.len();
                while low < high {
                    let mid = low + (high - low) / 2;
                    match blocks[mid].id.cmp(&id) {
                        std::cmp::Ordering::Equal => return Some(mid),
                        std::cmp::Ordering::Less => low = mid + 1,
                        std::cmp::Ordering::Greater => high = mid,
                    }
                }
                None
            }
        }
        let entry_idx = lookup_block_pos(
            &function.blocks,
            sorted_positions.as_deref(),
            function.entry_block,
        );
        let mut pred_counts = vec![0usize; block_count];
        let mut fallthrough_next: Vec<u32> = vec![NO_FALLTHROUGH; block_count];
        let mut fallthrough_pred_counts = vec![0usize; block_count];
        for (idx, block) in function.blocks.iter().enumerate() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(succ_idx) =
                    lookup_block_pos(&function.blocks, sorted_positions.as_deref(), succ.block)
                {
                    pred_counts[succ_idx] += 1;
                }
            }
            if let Some(ft_block) = conditional_fallthrough_block(&block.terminator)
                && let Some(ft_idx) =
                    lookup_block_pos(&function.blocks, sorted_positions.as_deref(), ft_block)
                && let Ok(ft_u32) = u32::try_from(ft_idx)
                && ft_u32 != NO_FALLTHROUGH
            {
                fallthrough_next[idx] = ft_u32;
                fallthrough_pred_counts[ft_idx] += 1;
            }
        }

        let mut folded_one = false;
        let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, flag_units);
        let origin_index =
            selected_instructions::compaction::OriginInstructionIndex::from_function(function);
        let mut dead_blocks = vec![false; block_count];
        for b1_idx in 0..block_count {
            if dead_blocks[b1_idx]
                || (has_settlements && settled_blocks.contains(function.blocks[b1_idx].id.0))
            {
                continue;
            }
            let Some(cmp1) = function.blocks[b1_idx].instructions.last() else {
                continue;
            };
            let SelectedInstructionKind::CompareI64Immediate { immediate: imm1 } = cmp1.kind else {
                continue;
            };
            if cmp1.operands.len() != 1
                || cmp1.operands[0].access != RegisterOperandAccess::Use
                || !cmp1.implicit_uses.is_empty()
                || cmp1.implicit_defs != cmp_row.implicit_defs
                || cmp1.provenance.has_any_obligations()
                || (has_mem_accesses && mem_access_insts.contains(cmp1.id.0))
                || cmp1.operands[0].fixed_view.is_some()
                || cmp1.operands[0].tied_to.is_some()
                || cmp1.operands[0].early_clobber
            {
                continue;
            }
            let x = cmp1.operands[0].virtual_register;
            let Some(v1) = decompose_cmp_branch(&function.blocks[b1_idx].terminator) else {
                continue;
            };
            if v1.instruction.provenance.has_any_obligations() {
                continue;
            }

            // Try both orientations: `when_not_less` -> b2 (shared = when_less)
            // and `when_less` -> b2 (shared = when_not_less).
            let mut match_plan = None;
            for shared_is_less_1 in [true, false] {
                let (shared1, fall1) = if shared_is_less_1 {
                    (v1.when_less, v1.when_not_less)
                } else {
                    (v1.when_not_less, v1.when_less)
                };
                if fall1.role != SelectedSuccessorRole::Semantic
                    || !fall1.bindings.is_empty()
                    || !fall1.structural_bindings.is_empty()
                    || fall1.structural_case.is_some()
                {
                    continue;
                }
                let Some(b2_idx) =
                    lookup_block_pos(&function.blocks, sorted_positions.as_deref(), fall1.block)
                else {
                    continue;
                };
                if b2_idx == b1_idx
                    || dead_blocks[b2_idx]
                    || pred_counts[b2_idx] != 1
                    || function.blocks[b2_idx].id == function.entry_block
                    || (has_settlements && settled_blocks.contains(function.blocks[b2_idx].id.0))
                    || function.blocks[b2_idx].instructions.len() != 1
                {
                    continue;
                }
                let cmp2 = &function.blocks[b2_idx].instructions[0];
                let SelectedInstructionKind::CompareI64Immediate { immediate: imm2 } = cmp2.kind
                else {
                    continue;
                };
                if cmp2.operands.len() != 1
                    || cmp2.operands[0].access != RegisterOperandAccess::Use
                    || cmp2.operands[0].virtual_register != x
                    || cmp2.operands[0].fixed_view.is_some()
                    || cmp2.operands[0].tied_to.is_some()
                    || cmp2.operands[0].early_clobber
                    || !cmp2.implicit_uses.is_empty()
                    || cmp2.implicit_defs != cmp_row.implicit_defs
                    || cmp2.provenance.has_any_obligations()
                    || (has_mem_accesses && mem_access_insts.contains(cmp2.id.0))
                    || origin_index.has_any(cmp2.id)
                {
                    continue;
                }
                let Some(v2) = decompose_cmp_branch(&function.blocks[b2_idx].terminator) else {
                    continue;
                };
                if v2.instruction.provenance.has_any_obligations()
                    || origin_index.has_any(v2.instruction.id)
                {
                    continue;
                }

                for shared_is_less_2 in [true, false] {
                    let (shared2, other2) = if shared_is_less_2 {
                        (v2.when_less, v2.when_not_less)
                    } else {
                        (v2.when_not_less, v2.when_less)
                    };
                    if shared1.role != SelectedSuccessorRole::Semantic
                        || other2.role != SelectedSuccessorRole::Semantic
                        || shared2.block != shared1.block
                        || shared2.source_target != shared1.source_target
                        || shared2.role != shared1.role
                        || !same_edge_bindings(&shared1.bindings, &shared2.bindings)
                        || shared2.structural_bindings != shared1.structural_bindings
                        || shared2.structural_case != shared1.structural_case
                        || flags_live_on_entry
                            .get(shared1.block.0 as usize)
                            .copied()
                            .unwrap_or(true)
                        || flags_live_on_entry
                            .get(other2.block.0 as usize)
                            .copied()
                            .unwrap_or(true)
                    {
                        continue;
                    }
                    let Some(bound1) = stay_bound_for_cmp_branch(v1.signed, shared_is_less_1, imm1)
                    else {
                        continue;
                    };
                    let Some(bound2) = stay_bound_for_cmp_branch(v2.signed, shared_is_less_2, imm2)
                    else {
                        continue;
                    };
                    let Some((lo, width)) = combine_half_open_range(bound1, bound2) else {
                        continue;
                    };
                    let mut candidate_cmp_prov = cmp1.provenance.clone();
                    merge_provenance_into(&mut candidate_cmp_prov, cmp2.provenance.clone());
                    if !candidate_cmp_prov.work_settles_only_claimed_sites() {
                        continue;
                    }
                    let mut candidate_br_prov = v1.instruction.provenance.clone();
                    merge_provenance_into(
                        &mut candidate_br_prov,
                        v2.instruction.provenance.clone(),
                    );
                    if fall1.psi_edge.is_some()
                        || shared2.psi_edge.is_some()
                        || !fall1.work.is_empty()
                        || !shared2.work.is_empty()
                    {
                        let data = &mut *candidate_br_prov;
                        for edge in [fall1.psi_edge, shared2.psi_edge].into_iter().flatten() {
                            if !data.edges.contains(&edge) {
                                data.edges.push(edge);
                            }
                        }
                        for w in fall1.work.iter().chain(shared2.work.iter()) {
                            if !data.work.iter().any(|existing| existing.site == w.site) {
                                data.work.push(*w);
                            }
                        }
                        data.edges.sort();
                        data.edges.dedup();
                    }
                    if !candidate_br_prov.work_settles_only_claimed_sites() {
                        continue;
                    }
                    // Preserve the existing fallthrough chain when choosing branch polarity:
                    // - `b1 -> shared` keeps `shared` as fallthrough (`shared_is_taken = false`),
                    // - `b1 -> b2 -> other2` contracts to `b1 -> other2` (`shared_is_taken = true`),
                    // - `b1 -> b2 -> shared` contracts to `b1 -> shared` (`shared_is_taken = false`).
                    // Validate against the live fallthrough forest before accepting either polarity.
                    let shared_was_taken_1 = shared_is_less_1 ^ v1.prefer_ge;
                    let shared_was_taken_2 = shared_is_less_2 ^ v2.prefer_ge;
                    let preferred_shared_is_taken = shared_was_taken_1 && shared_was_taken_2;
                    let Some((shared_was_taken, new_ft_idx)) =
                        [preferred_shared_is_taken, !preferred_shared_is_taken]
                            .into_iter()
                            .find_map(|candidate_shared_is_taken| {
                                let ft_block = if candidate_shared_is_taken {
                                    other2.block
                                } else {
                                    shared1.block
                                };
                                let ft_idx = lookup_block_pos(
                                    &function.blocks,
                                    sorted_positions.as_deref(),
                                    ft_block,
                                )?;
                                can_assign_folded_fallthrough(
                                    b1_idx,
                                    b2_idx,
                                    ft_idx,
                                    entry_idx,
                                    &dead_blocks,
                                    &fallthrough_next,
                                    &fallthrough_pred_counts,
                                )
                                .then_some((candidate_shared_is_taken, ft_idx))
                            })
                    else {
                        continue;
                    };
                    match_plan = Some((
                        b2_idx,
                        shared_was_taken,
                        new_ft_idx,
                        lo,
                        width,
                        shared1.clone(),
                        other2.clone(),
                        candidate_cmp_prov,
                        candidate_br_prov,
                    ));
                    break;
                }
                if match_plan.is_some() {
                    break;
                }
            }

            let Some((
                b2_idx,
                shared_was_taken,
                new_ft_idx,
                lo,
                width,
                shared_succ,
                other_succ,
                merged_cmp_prov,
                merged_br_prov,
            )) = match_plan
            else {
                continue;
            };

            let sub_id = next_instruction_id(&mut next_inst);
            let tmp_vreg = alloc_scratch_vreg(function, &mut next_vreg, sub_id, 1, gpr64_class);
            let old_cmp1 = function.blocks[b1_idx]
                .instructions
                .pop()
                .expect("checked last instruction");

            function.blocks[b1_idx]
                .instructions
                .push(SelectedInstruction {
                    id: sub_id,
                    kind: SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(lo)),
                    },
                    constraint: keys.subtract_i64_immediate,
                    operands: make_operands(sub_row, &[x, tmp_vreg]).into(),
                    implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                    clobbers: (sub_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            function.blocks[b1_idx]
                .instructions
                .push(SelectedInstruction {
                    id: old_cmp1.id,
                    kind: SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(width)),
                    },
                    constraint: keys.compare_i64_immediate,
                    operands: make_operands(cmp_row, &[tmp_vreg]).into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: merged_cmp_prov,
                });

            let mut new_br_inst =
                terminator_instruction(&function.blocks[b1_idx].terminator).clone();
            new_br_inst.kind = if shared_was_taken {
                SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
            } else {
                SelectedInstructionKind::ConditionalBranchU64LessThan
            };
            new_br_inst.constraint = keys.conditional_branch;
            new_br_inst.operands.clear();
            new_br_inst.implicit_uses = (br_row.implicit_uses.as_slice()).into();
            new_br_inst.implicit_defs = (br_row.implicit_defs.as_slice()).into();
            new_br_inst.clobbers = (br_row.clobbers.as_slice()).into();
            new_br_inst.provenance = merged_br_prov;
            function.blocks[b1_idx].terminator = if shared_was_taken {
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: new_br_inst,
                    when_not_less: shared_succ,
                    when_less: other_succ,
                }
            } else {
                SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: new_br_inst,
                    when_less: other_succ,
                    when_not_less: shared_succ,
                }
            };
            let old_ft1 = std::mem::replace(&mut fallthrough_next[b1_idx], NO_FALLTHROUGH);
            if old_ft1 != NO_FALLTHROUGH {
                fallthrough_pred_counts[old_ft1 as usize] =
                    fallthrough_pred_counts[old_ft1 as usize].saturating_sub(1);
            }
            let old_ft2 = std::mem::replace(&mut fallthrough_next[b2_idx], NO_FALLTHROUGH);
            if old_ft2 != NO_FALLTHROUGH {
                fallthrough_pred_counts[old_ft2 as usize] =
                    fallthrough_pred_counts[old_ft2 as usize].saturating_sub(1);
            }
            fallthrough_next[b1_idx] = new_ft_idx as u32;
            fallthrough_pred_counts[new_ft_idx] += 1;
            dead_blocks[b2_idx] = true;
            folded_one = true;
            any_changed = true;
        }

        if !folded_one {
            break;
        }
        let kept: Vec<_> = function
            .blocks
            .iter()
            .enumerate()
            .filter(|&(idx, _)| !dead_blocks[idx])
            .map(|(_, block)| block.clone())
            .collect();
        function.blocks = SelectedBlocks::from(kept);
    }

    any_changed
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
    terminator_successors(terminator).into_iter().all(|succ| {
        !flags_live_on_entry
            .get(succ.block.0 as usize)
            .copied()
            .unwrap_or(true)
    })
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

/// Converts a single comparison `(cond, imm)` into a half-open stay bound
/// representing the values where the comparison is TRUE.
fn true_bound_for_select_cond(
    cond: SelectI64Condition,
    immediate: IntegerValue,
) -> Option<BoundKind> {
    match cond {
        SelectI64Condition::U64GreaterOrEqual => {
            Some(BoundKind::UnsignedLo(integer_value_to_u64(immediate)?))
        }
        SelectI64Condition::U64GreaterThan => {
            let v = integer_value_to_u64(immediate)?.checked_add(1)?;
            Some(BoundKind::UnsignedLo(v))
        }
        SelectI64Condition::U64LessThan => {
            Some(BoundKind::UnsignedHiExcl(integer_value_to_u64(immediate)?))
        }
        SelectI64Condition::U64LessOrEqual => {
            let v = integer_value_to_u64(immediate)?.checked_add(1)?;
            Some(BoundKind::UnsignedHiExcl(v))
        }
        SelectI64Condition::I64GreaterOrEqual => {
            Some(BoundKind::SignedLo(integer_value_to_i64(immediate)?))
        }
        SelectI64Condition::I64GreaterThan => {
            let v = integer_value_to_i64(immediate)?.checked_add(1)?;
            Some(BoundKind::SignedLo(v))
        }
        SelectI64Condition::I64LessThan => {
            Some(BoundKind::SignedHiExcl(integer_value_to_i64(immediate)?))
        }
        SelectI64Condition::I64LessOrEqual => {
            let v = integer_value_to_i64(immediate)?.checked_add(1)?;
            Some(BoundKind::SignedHiExcl(v))
        }
        SelectI64Condition::Equal | SelectI64Condition::NotEqual => None,
    }
}

fn fold_select_range_checks(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    let Some(sub_row) = environment.constraint(keys.subtract_i64_immediate) else {
        return false;
    };
    let Some(cmp_row) = environment.constraint(keys.compare_i64_immediate) else {
        return false;
    };
    let Some(mat_bool_row) = environment.constraint(keys.materialize_boolean) else {
        return false;
    };
    if !is_untied_row(sub_row, 2)
        || !sub_row.implicit_uses.is_empty()
        || !sub_row.implicit_defs.is_empty()
        || !sub_row.clobbers.is_empty()
        || !is_untied_row(cmp_row, 1)
        || !is_untied_row(mat_bool_row, 1)
    {
        return false;
    }
    let flag_units = &cmp_row.implicit_defs;
    if flag_units.is_empty() {
        return false;
    }
    // Zero-allocation early exit when no block with len >= 4 has both a SelectI64
    // and a CompareI64Immediate.
    if !function.blocks.iter().any(|block| {
        if block.instructions.len() < 4 {
            return false;
        }
        let mut has_sel = false;
        let mut has_cmp = false;
        for inst in &block.instructions {
            if matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }) {
                has_sel = true;
            } else if matches!(
                inst.kind,
                SelectedInstructionKind::CompareI64Immediate { .. }
            ) {
                has_cmp = true;
            }
            if has_sel && has_cmp {
                return true;
            }
        }
        false
    }) {
        return false;
    }

    let mut max_vreg = 0usize;
    for vr in &function.virtual_registers {
        max_vreg = max_vreg.max(vr.id.0 as usize);
    }
    let mut use_counts = vec![0usize; max_vreg + 1];
    for vr in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vr.origin {
            if (vr.id.0 as usize) < use_counts.len() {
                use_counts[vr.id.0 as usize] += 1;
            }
            if (register.0 as usize) < use_counts.len() {
                use_counts[register.0 as usize] += 1;
            }
        }
    }
    for slot in &function.local_storage_slots {
        if let selected_instructions::LocalStorageSlotId::Spill { register } = slot.id
            && (register.0 as usize) < use_counts.len()
        {
            use_counts[register.0 as usize] += 1;
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role)
            && (register.0 as usize) < use_counts.len()
        {
            use_counts[register.0 as usize] += 1;
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) && (op.virtual_register.0 as usize) < use_counts.len()
                {
                    use_counts[op.virtual_register.0 as usize] += 1;
                }
            }
        }
        let term_inst = terminator_instruction(&block.terminator);
        for op in &term_inst.operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            ) && (op.virtual_register.0 as usize) < use_counts.len()
            {
                use_counts[op.virtual_register.0 as usize] += 1;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, v| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) && (v.0 as usize) < use_counts.len()
                {
                    use_counts[v.0 as usize] += 1;
                }
            });
        }
    }

    use selected_instructions::scratch::{StampMap, StampSet};

    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, flag_units);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let global_consts = collect_single_def_constants(function);
    let (mut next_inst, mut next_vreg) = alloc_ids(function);
    let mut rehomed_to_op0: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut any_changed = false;
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut local_consts: StampMap<u64> = StampMap::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut insertions: Vec<(usize, SelectedInstruction)> = Vec::new();

    for block_idx in 0..function.blocks.len() {
        let len = function.blocks[block_idx].instructions.len();
        if len < 4
            || (has_settlements && settled_blocks.contains(function.blocks[block_idx].id.0))
            || !function.blocks[block_idx]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }))
        {
            continue;
        }
        local_consts.clear();
        deleted.clear();
        deleted.resize(len, false);
        insertions.clear();
        let mut block_changed = false;

        // Track the immediately preceding compare instruction and any active
        // single-use MaterializeBoolean result from a CompareI64Immediate.
        let mut last_cmp: Option<(usize, VirtualRegisterId, IntegerValue)> = None;
        let mut active_bool: Option<(
            usize,
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            BoundKind,
        )> = None;

        for i in 0..len {
            let inst = &function.blocks[block_idx].instructions[i];
            let simple = (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && !inst.provenance.has_any_obligations()
                && inst
                    .operands
                    .iter()
                    .all(|op| op.fixed_view.is_none() && op.tied_to.is_none() && !op.early_clobber);

            if let SelectedInstructionKind::CompareI64Immediate { immediate } = inst.kind
                && simple
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs == cmp_row.implicit_defs
                && cmp_row.clobbers.iter().all(|u| inst.clobbers.contains(u))
                && inst.provenance.edges.is_empty()
            {
                last_cmp = Some((i, inst.operands[0].virtual_register, immediate));
                continue;
            }

            if simple
                && let Some(cond) = SelectI64Condition::from_materialize_boolean(inst.kind)
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && inst_reads_flags(inst, flag_units)
                && inst.implicit_defs.is_empty()
                && inst.clobbers.is_empty()
                && let Some((cmp_idx, x, imm)) = last_cmp
                && let Some(bound) = true_bound_for_select_cond(cond, imm)
            {
                let b_reg = inst.operands[0].virtual_register;
                local_consts.remove(b_reg.0);
                if b_reg == x || inst_writes_flags(inst, flag_units) {
                    last_cmp = None;
                }
                if use_counts.get(b_reg.0 as usize).copied().unwrap_or(0) == 1
                    && inst.provenance.edges.is_empty()
                {
                    active_bool = Some((cmp_idx, i, b_reg, x, bound));
                } else {
                    active_bool = None;
                }
                continue;
            }

            if simple
                && let SelectedInstructionKind::SelectI64 { condition } = inst.kind
                && inst.operands.len() == 3
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && inst_reads_flags(inst, flag_units)
                && !inst_writes_flags(inst, flag_units)
                && inst.implicit_defs.is_empty()
                && mat_bool_row.implicit_uses == inst.implicit_uses
                && !row_clobbers_beyond(mat_bool_row, &inst.clobbers)
                && !origin_index.has_other(inst.id, inst.operands[2].virtual_register)
                && let Some((cmp2_idx, x2, imm2)) = last_cmp
                && let Some((cmp1_idx, mat1_idx, b1_reg, x1, bound1)) = active_bool
                && x1 == x2
                && cmp1_idx < mat1_idx
                && mat1_idx < cmp2_idx
                && cmp2_idx < i
                && flags_dead_after(
                    &function.blocks[block_idx].instructions,
                    &function.blocks[block_idx].terminator,
                    i,
                    flag_units,
                    &flags_live_on_entry,
                )
                && !origin_index.has_any(function.blocks[block_idx].instructions[cmp1_idx].id)
                && !origin_index
                    .has_other(function.blocks[block_idx].instructions[mat1_idx].id, b1_reg)
            {
                // Verify no instruction between `cmp1_idx` and `i` redefines `x1`
                // or `b1_reg` (after `mat1_idx`), no other instruction reads
                // `cmp1`'s or `cmp2`'s flags, and work settlements do not cross calls/barriers.
                let cmp1_has_work = !function.blocks[block_idx].instructions[cmp1_idx]
                    .provenance
                    .work
                    .is_empty();
                let mat1_has_work = !function.blocks[block_idx].instructions[mat1_idx]
                    .provenance
                    .work
                    .is_empty();
                let x_unchanged = (cmp1_idx + 1..i).all(|k| {
                    let mid = &function.blocks[block_idx].instructions[k];
                    let bad_flag_read =
                        k != mat1_idx && k != cmp2_idx && inst_reads_flags(mid, flag_units);
                    let bad_work_barrier = ((cmp1_has_work && k < cmp2_idx)
                        || (mat1_has_work && k > mat1_idx))
                        && (mid.kind.is_call_or_barrier()
                            || mid.kind.effect().may_trap
                            || mid.provenance.has_any_obligations());
                    let bad_def = mid.operands.iter().any(|op| {
                        matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) && (op.virtual_register == x1
                            || (k > mat1_idx && op.virtual_register == b1_reg))
                    });
                    !bad_flag_read && !bad_work_barrier && !bad_def
                });
                if x_unchanged {
                    let t_val = inst.operands[0].virtual_register;
                    let f_val = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    let lookup_const = |v: VirtualRegisterId| {
                        local_consts
                            .get(v.0)
                            .copied()
                            .or_else(|| global_consts.get(v.0 as usize).copied().flatten())
                    };
                    // AND forms returning 1 iff (cond2_for_b1 && bound1):
                    //   Select(cond, b1, 0) -> cond && b1
                    //   Select(cond, 0, b1) -> !cond && b1
                    let cond2_for_b1 = if t_val == b1_reg && lookup_const(f_val) == Some(0) {
                        Some(condition)
                    } else if f_val == b1_reg && lookup_const(t_val) == Some(0) {
                        Some(condition.invert())
                    } else {
                        None
                    };
                    if let Some(c2) = cond2_for_b1
                        && let Some(bound2) = true_bound_for_select_cond(c2, imm2)
                        && let Some((lo, width)) = combine_half_open_range(bound1, bound2)
                    {
                        let mut merged_cmp2_prov = function.blocks[block_idx].instructions
                            [cmp2_idx]
                            .provenance
                            .clone();
                        merge_provenance_into(
                            &mut merged_cmp2_prov,
                            function.blocks[block_idx].instructions[cmp1_idx]
                                .provenance
                                .clone(),
                        );
                        let mut merged_sel_prov = function.blocks[block_idx].instructions[i]
                            .provenance
                            .clone();
                        merge_provenance_into(
                            &mut merged_sel_prov,
                            function.blocks[block_idx].instructions[mat1_idx]
                                .provenance
                                .clone(),
                        );
                        if merged_cmp2_prov.work_settles_only_claimed_sites()
                            && merged_sel_prov.work_settles_only_claimed_sites()
                        {
                            let _ = std::mem::take(
                                &mut function.blocks[block_idx].instructions[cmp1_idx].provenance,
                            );
                            let _ = std::mem::take(
                                &mut function.blocks[block_idx].instructions[mat1_idx].provenance,
                            );
                            let sub_id = next_instruction_id(&mut next_inst);
                            let tmp_vreg = alloc_scratch_vreg(
                                function,
                                &mut next_vreg,
                                sub_id,
                                1,
                                gpr64_class,
                            );
                            let sub_inst = SelectedInstruction {
                                id: sub_id,
                                kind: SelectedInstructionKind::WrappingSubtractI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(lo)),
                                },
                                constraint: keys.subtract_i64_immediate,
                                operands: make_operands(sub_row, &[x1, tmp_vreg]).into(),
                                implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                                clobbers: (sub_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            };

                            let cmp2_inst = &mut function.blocks[block_idx].instructions[cmp2_idx];
                            cmp2_inst.kind = SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(u128::from(width - 1)),
                            };
                            cmp2_inst.constraint = keys.compare_i64_immediate;
                            cmp2_inst.operands = make_operands(cmp_row, &[tmp_vreg]).into();
                            cmp2_inst.implicit_uses = (cmp_row.implicit_uses.as_slice()).into();
                            cmp2_inst.implicit_defs = (cmp_row.implicit_defs.as_slice()).into();
                            cmp2_inst.clobbers = (cmp_row.clobbers.as_slice()).into();
                            cmp2_inst.provenance = merged_cmp2_prov;

                            let sel_inst = &mut function.blocks[block_idx].instructions[i];
                            let sel_id = sel_inst.id;
                            sel_inst.kind =
                                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual;
                            sel_inst.constraint = keys.materialize_boolean;
                            sel_inst.operands = make_operands(mat_bool_row, &[dst]).into();
                            sel_inst.implicit_uses = (mat_bool_row.implicit_uses.as_slice()).into();
                            sel_inst.implicit_defs = (mat_bool_row.implicit_defs.as_slice()).into();
                            sel_inst.clobbers = (mat_bool_row.clobbers.as_slice()).into();
                            sel_inst.provenance = merged_sel_prov;

                            deleted[cmp1_idx] = true;
                            deleted[mat1_idx] = true;
                            insertions.push((cmp2_idx, sub_inst));
                            rehomed_to_op0.push((sel_id, dst));
                            local_consts.remove(dst.0);
                            last_cmp = None;
                            active_bool = None;
                            block_changed = true;
                            any_changed = true;
                            continue;
                        }
                    }
                }
            }

            if inst_writes_flags(inst, flag_units) {
                last_cmp = None;
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let def = op.virtual_register;
                    local_consts.remove(def.0);
                    if let Some((_, _, _, x, _)) = active_bool
                        && def == x
                    {
                        active_bool = None;
                    }
                    if let Some((_, x, _)) = last_cmp
                        && def == x
                    {
                        last_cmp = None;
                    }
                }
            }
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && let Some(c) = integer_value_to_u64(value)
            {
                local_consts.insert(inst.operands[0].virtual_register.0, c);
            }
        }

        if block_changed {
            let old = std::mem::take(&mut function.blocks[block_idx].instructions);
            let mut out = Vec::with_capacity(old.len() + insertions.len());
            let mut ins_iter = insertions.drain(..).peekable();
            for (idx, inst) in old.into_iter().enumerate() {
                while ins_iter.peek().is_some_and(|(at, _)| *at == idx) {
                    out.push(ins_iter.next().expect("peeked").1);
                }
                if !deleted[idx] {
                    out.push(inst);
                }
            }
            function.blocks[block_idx].instructions = out;
        }
    }

    if !rehomed_to_op0.is_empty() {
        if !rehomed_to_op0.is_sorted() {
            rehomed_to_op0.sort_unstable();
        }
        rehomed_to_op0.dedup();
        for reg in &mut function.virtual_registers {
            let reg_id = reg.id;
            if let VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } = &mut reg.origin
                && rehomed_to_op0
                    .binary_search(&(*instruction, reg_id))
                    .is_ok()
            {
                *operand = 0;
            }
        }
    }

    any_changed
}

pub(crate) fn fold_range_checks(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    let a = fold_branch_range_checks(function, environment, keys, gpr64_class);
    let b = fold_select_range_checks(function, environment, keys, gpr64_class);
    a || b
}

const fn immediate_shift_kind(kind: SelectedInstructionKind) -> Option<(ShiftDirection, u8)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Recognizes only 64-bit immediate shifts; all other kinds return None.
    match kind {
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } if shift < 64 => {
            Some((ShiftDirection::Left, shift))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } if shift < 64 => {
            Some((ShiftDirection::RightUnsigned, shift))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } if shift < 64 => {
            Some((ShiftDirection::RightSigned, shift))
        }
        _ => None,
    }
}

mod shifted_word;
use shifted_word::WordFolder;

mod shifted_flags;
use shifted_flags::FlagUsers;

fn shifted_and(kind: SelectedInstructionKind) -> Option<(ShiftDirection, u8, bool)> {
    if let SelectedInstructionKind::ShiftedAluI64 {
        op: ShiftedAluOp::BitwiseAnd,
        shift_kind,
        shift,
    } = kind
        && shift < 64
    {
        Some((shift_kind, shift, false))
    } else if let SelectedInstructionKind::ShiftedAluI32 {
        op: ShiftedAluOp::BitwiseAnd,
        shift_kind,
        shift,
    } = kind
        && shift < 32
    {
        Some((shift_kind, shift, true))
    } else {
        None
    }
}

fn shifted_flag_consumer(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Signed(0) | IntegerValue::Unsigned(0)
            }
    )
}

/// Fold a single-use immediate shift into an ALU instruction or flag setter.
/// AArch64 W forms require a proof of carrier normalization. On x86-64 only
/// left shifts representable by an LEA scale can become an addition.
pub(crate) fn fuse_shifted_alu_and_adds(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    let arch = environment.physical().model().architecture;
    let is_aarch64 = arch == target::Architecture::Aarch64;
    let max_add_shift: u8 = match arch {
        target::Architecture::Aarch64 => 63,
        target::Architecture::X86_64 => 3,
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => return false,
    };
    let Some(add_row) = environment.constraint(keys.add_i64) else {
        return false;
    };
    if !is_untied_row(add_row, 3) {
        return false;
    }
    let candidate = |inst: &SelectedInstruction| {
        immediate_shift_kind(inst.kind).is_some()
            || (is_aarch64
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ShiftedAluI64 { .. }
                        | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                        | SelectedInstructionKind::ShiftedAluI32 {
                            op: ShiftedAluOp::BitwiseAnd,
                            ..
                        }
                        | SelectedInstructionKind::ExtractBitsU64 { width: 32, .. }
                ))
    };
    if !function
        .blocks
        .iter()
        .any(|b| b.instructions.len() >= 2 && b.instructions.iter().any(candidate))
    {
        return false;
    }
    let ext_row = environment
        .constraint(keys.extend_integer_word)
        .filter(|row| is_untied_row(row, 2));

    let (is_gpr64, defs, mut uses, pinned_or_tied) =
        collect_vreg_gpr_and_uses(function, gpr64_class);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let vreg_count = is_gpr64.len();
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|a| a.instruction)
        .collect();
    if !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }

    let settlement_positions: Vec<(SelectedBlockId, usize)> = function
        .boundary_settlements
        .iter()
        .map(|s| (s.block, s.instruction_index as usize))
        .collect();
    let has_settlements = !settlement_positions.is_empty();
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut any_fused = false;

    let cmp_row = environment
        .constraint(keys.compare_i64)
        .filter(|r| is_untied_row(r, 2) && !r.implicit_defs.is_empty());
    let flag_users = cmp_row
        .filter(|_| {
            is_aarch64
                && function.blocks.iter().any(|b| {
                    b.instructions.len() >= 2
                        && b.instructions.iter().any(|i| shifted_flag_consumer(i.kind))
                })
        })
        .map(|row| FlagUsers::new(&function.blocks, &row.implicit_defs));

    for block in &mut function.blocks {
        let len = block.instructions.len();
        if len < 2 || !block.instructions.iter().any(candidate) {
            continue;
        }
        deleted.clear();
        deleted.resize(len, false);
        let mut block_changed = false;

        for k in 1..len {
            if is_aarch64
                && (shifted_flag_consumer(block.instructions[k].kind)
                    || block.instructions[k].kind == SelectedInstructionKind::ZeroExtendU32)
            {
                let folder = WordFolder {
                    instructions: &block.instructions,
                    deleted: &deleted,
                    defs: &defs,
                    uses: &uses,
                    pinned: &pinned_or_tied,
                    memory: &mem_inst_ids,
                    class: gpr64_class,
                };
                let fold = if block.instructions[k].kind == SelectedInstructionKind::ZeroExtendU32 {
                    folder.fold(k)
                } else if let (Some(row), Some(users)) = (cmp_row, flag_users.as_ref()) {
                    if block.instructions[k].kind == SelectedInstructionKind::CompareI64 {
                        folder
                            .compare(k)
                            .filter(|(_, signed)| {
                                users.allows_compare(block, k, &row.implicit_defs, *signed)
                            })
                            .map(|(fold, _)| fold)
                    } else {
                        folder
                            .test(k)
                            .filter(|(_, narrow)| {
                                users.allows_test(block, k, &row.implicit_defs, *narrow)
                            })
                            .map(|(fold, _)| fold)
                    }
                } else {
                    None
                };
                if let Some(fold) = fold
                    && folder.can_move(&fold, k)
                    && fold.removed.iter().flatten().all(|&pos| {
                        let removed_inst = &block.instructions[pos];
                        let defined_vreg = removed_inst
                            .operands
                            .iter()
                            .find(|op| op.access == RegisterOperandAccess::Def)
                            .map(|op| op.virtual_register);
                        match defined_vreg {
                            Some(def_reg) => !origin_index.has_other(removed_inst.id, def_reg),
                            None => !origin_index.has_any(removed_inst.id),
                        }
                    })
                    && (!has_settlements
                        || !settlement_positions
                            .iter()
                            .any(|&(id, pos)| id == block.id && (fold.first()..=k).contains(&pos)))
                {
                    let (key, row, operands, is_zero_extend) =
                        if block.instructions[k].kind == SelectedInstructionKind::ZeroExtendU32 {
                            (
                                keys.add_i64,
                                add_row,
                                make_operands(
                                    add_row,
                                    &[
                                        fold.lhs,
                                        fold.rhs,
                                        block.instructions[k].operands[1].virtual_register,
                                    ],
                                ),
                                true,
                            )
                        } else {
                            let row = cmp_row.expect("flag folds require a compare row");
                            (
                                keys.compare_i64,
                                row,
                                make_operands(row, &[fold.lhs, fold.rhs]),
                                false,
                            )
                        };
                    let clobbers_incompatible = if is_zero_extend {
                        row_clobbers_beyond(row, &block.instructions[k].clobbers)
                    } else {
                        row.clobbers
                            .iter()
                            .any(|u| !block.instructions[k].clobbers.contains(u))
                            || block.instructions[k].implicit_defs != row.implicit_defs
                    };
                    if clobbers_incompatible {
                        continue;
                    }
                    for pos in fold.removed.into_iter().flatten() {
                        if let Some(def_op) = block.instructions[pos]
                            .operands
                            .iter()
                            .find(|op| op.access == RegisterOperandAccess::Def)
                            && let Some(slot) = uses.get_mut(def_op.virtual_register.0 as usize)
                        {
                            *slot = 0;
                        }
                        let prov = std::mem::take(&mut block.instructions[pos].provenance);
                        merge_provenance_into(&mut block.instructions[k].provenance, prov);
                        deleted[pos] = true;
                    }
                    let inst = &mut block.instructions[k];
                    inst.kind = fold.kind;
                    inst.constraint = key;
                    inst.operands = operands.into();
                    inst.implicit_defs = (row.implicit_defs).as_slice().into();
                    inst.implicit_uses = (row.implicit_uses).as_slice().into();
                    inst.clobbers = (row.clobbers).as_slice().into();
                    block_changed = true;
                    any_fused = true;
                    continue;
                }
            }
            if is_aarch64 && let Some(erow) = ext_row {
                let mask_match = {
                    let inst = &block.instructions[k];
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Targeted bit-mask recognizer for ubfx fusion; other instructions return None.
                    let width = match inst.kind {
                        SelectedInstructionKind::BitwiseAndI64Mask { width }
                            if (1..=63).contains(&width) =>
                        {
                            Some(width)
                        }
                        SelectedInstructionKind::ZeroExtendU8 => Some(8),
                        SelectedInstructionKind::ZeroExtendU16 => Some(16),
                        SelectedInstructionKind::ZeroExtendU32 => Some(32),
                        SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                            if mask > 0 && mask < u64::MAX && (mask & (mask + 1)) == 0 =>
                        {
                            Some((mask + 1).trailing_zeros() as u8)
                        }
                        _ => None,
                    };
                    if let Some(width) = width
                        && inst.operands.len() == 2
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && mem_inst_ids.binary_search(&inst.id).is_err()
                        && !row_clobbers_beyond(erow, &inst.clobbers)
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands.iter().all(|op| {
                            op.fixed_view.is_none()
                                && op.tied_to.is_none()
                                && (op.access == RegisterOperandAccess::Def || !op.early_clobber)
                        })
                        && is_gpr64
                            .get(inst.operands[0].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(false)
                        && is_gpr64
                            .get(inst.operands[1].virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(false)
                    {
                        Some((width, inst.operands[0], inst.operands[1]))
                    } else {
                        None
                    }
                };
                if let Some((width, sh_op, dst_op)) = mask_match {
                    let sh_reg = sh_op.virtual_register;
                    let sh_idx = sh_reg.0 as usize;
                    if sh_idx < vreg_count
                        && defs[sh_idx] == 1
                        && uses[sh_idx] == 1
                        && !pinned_or_tied[sh_idx]
                    {
                        let mut found: Option<(usize, u8, SelectedOperand, bool, bool)> = None;
                        for p in (0..k).rev() {
                            if deleted[p] {
                                continue;
                            }
                            let inst = &block.instructions[p];
                            if inst.operands.len() == 2
                                && inst.operands[1].access == RegisterOperandAccess::Def
                                && inst.operands[1].virtual_register == sh_reg
                            {
                                // The field ends at or below bit 63 of the input, so
                                // an arithmetic shift contributes no sign-fill bits.
                                if let SelectedInstructionKind::ShiftRightU64Immediate { shift }
                                | SelectedInstructionKind::ShiftRightI64Immediate { shift } =
                                    inst.kind
                                    && shift >= 1
                                    && u16::from(shift) + u16::from(width) <= 64
                                    && inst.implicit_uses.is_empty()
                                    && inst.implicit_defs.is_empty()
                                    && inst.provenance.edges.is_empty()
                                    && inst.operands[0].access == RegisterOperandAccess::Use
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && !inst.operands[0].early_clobber
                                    && inst.operands[1].fixed_view.is_none()
                                    && inst.operands[1].tied_to.is_none()
                                    && is_gpr64
                                        .get(inst.operands[0].virtual_register.0 as usize)
                                        .copied()
                                        .unwrap_or(false)
                                    && mem_inst_ids.binary_search(&inst.id).is_err()
                                    && !origin_index.has_other(inst.id, sh_reg)
                                {
                                    let sh_has_work = !inst.provenance.work.is_empty();
                                    let sh_has_obl = inst.provenance.has_any_obligations();
                                    found =
                                        Some((p, shift, inst.operands[0], sh_has_work, sh_has_obl));
                                }
                                break;
                            }
                        }
                        if let Some((sh_pos, shift, src_op, sh_has_work, sh_has_obl)) = found {
                            let sh_has_work_or_obl = sh_has_work || sh_has_obl;
                            let settlement_blocked = has_settlements
                                && settlement_positions.iter().any(|&(blk, idx)| {
                                    blk == block.id
                                        && (idx == sh_pos
                                            || (sh_has_work_or_obl && idx > sh_pos && idx <= k))
                                });
                            if !settlement_blocked {
                                let src_reg = src_op.virtual_register;
                                let mut blocked = false;
                                for m in (sh_pos + 1)..k {
                                    if deleted[m] {
                                        continue;
                                    }
                                    let mid = &block.instructions[m];
                                    if mid.operands.iter().any(|op| {
                                        matches!(
                                            op.access,
                                            RegisterOperandAccess::Def
                                                | RegisterOperandAccess::UseDef
                                        ) && op.virtual_register == src_reg
                                    }) {
                                        blocked = true;
                                        break;
                                    }
                                    if sh_has_work_or_obl
                                        && (mid.kind.is_call_or_barrier()
                                            || mid.kind.effect().may_trap
                                            || mid.provenance.has_any_obligations()
                                            || (sh_has_obl && !mid.provenance.work.is_empty()))
                                    {
                                        blocked = true;
                                        break;
                                    }
                                }
                                if !blocked {
                                    let mut merged_prov = block.instructions[k].provenance.clone();
                                    merge_provenance_into(
                                        &mut merged_prov,
                                        block.instructions[sh_pos].provenance.clone(),
                                    );
                                    if merged_prov.work_settles_only_claimed_sites() {
                                        let _ = std::mem::take(
                                            &mut block.instructions[sh_pos].provenance,
                                        );
                                        let dst_inst = &mut block.instructions[k];
                                        dst_inst.kind = SelectedInstructionKind::ExtractBitsU64 {
                                            shift,
                                            width,
                                        };
                                        dst_inst.constraint = keys.extend_integer_word;
                                        dst_inst.operands = make_operands(
                                            erow,
                                            &[src_op.virtual_register, dst_op.virtual_register],
                                        )
                                        .into();
                                        dst_inst.implicit_uses =
                                            (erow.implicit_uses).as_slice().into();
                                        dst_inst.implicit_defs =
                                            (erow.implicit_defs).as_slice().into();
                                        dst_inst.clobbers = (erow.clobbers).as_slice().into();
                                        dst_inst.provenance = merged_prov;
                                        deleted[sh_pos] = true;
                                        uses[sh_idx] = 0;
                                        block_changed = true;
                                        any_fused = true;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            let (target_kind_spec, o0, o1) = {
                let inst = &block.instructions[k];
                let compare = is_aarch64 && inst.kind == SelectedInstructionKind::CompareI64;
                if inst.operands.len() != if compare { 2 } else { 3 }
                    || !inst.implicit_uses.is_empty()
                    || (!compare && !inst.implicit_defs.is_empty())
                    || mem_inst_ids.binary_search(&inst.id).is_ok()
                    || (!compare && row_clobbers_beyond(add_row, &inst.clobbers))
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Use
                    || inst
                        .operands
                        .get(2)
                        .is_some_and(|op| op.access != RegisterOperandAccess::Def)
                    || inst.operands.iter().any(|op| {
                        op.fixed_view.is_some()
                            || op.tied_to.is_some()
                            || (op.access != RegisterOperandAccess::Def && op.early_clobber)
                            || !is_gpr64
                                .get(op.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                    })
                {
                    continue;
                }
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted shifted-ALU fusion consumer recognizer; other instructions are skipped.
                let spec: Option<(Option<ShiftedAluOp>, bool)> = match inst.kind {
                    SelectedInstructionKind::CompareI64 if compare => Some((None, false)),
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress => Some((None, true)),
                    SelectedInstructionKind::BitwiseOrI64 if is_aarch64 => {
                        Some((Some(ShiftedAluOp::BitwiseOr), true))
                    }
                    SelectedInstructionKind::BitwiseXorI64 if is_aarch64 => {
                        Some((Some(ShiftedAluOp::BitwiseXor), true))
                    }
                    SelectedInstructionKind::BitwiseAndI64 if is_aarch64 => {
                        Some((Some(ShiftedAluOp::BitwiseAnd), true))
                    }
                    SelectedInstructionKind::WrappingSubtractI64
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                        if is_aarch64 =>
                    {
                        Some((Some(ShiftedAluOp::Subtract), false))
                    }
                    _ => None,
                };
                let Some(spec) = spec else {
                    continue;
                };
                (spec, inst.operands[0], inst.operands[1])
            };

            let (alu_op, commutative) = target_kind_spec;
            let candidates: [(SelectedOperand, SelectedOperand); 2] = [(o1, o0), (o0, o1)];
            let limit = if commutative { 2 } else { 1 };
            for &(sh_op, other_op) in &candidates[..limit] {
                let sh_reg = sh_op.virtual_register;
                let sh_idx = sh_reg.0 as usize;
                if sh_idx >= vreg_count
                    || defs[sh_idx] != 1
                    || uses[sh_idx] != 1
                    || pinned_or_tied[sh_idx]
                {
                    continue;
                }

                let mut found: Option<(usize, ShiftDirection, u8, SelectedOperand, bool, bool)> =
                    None;
                for p in (0..k).rev() {
                    if deleted[p] {
                        continue;
                    }
                    let inst = &block.instructions[p];
                    if inst.operands.len() == 2
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[1].virtual_register == sh_reg
                    {
                        if let Some((dir, shift)) = immediate_shift_kind(inst.kind)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.provenance.edges.is_empty()
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && is_gpr64
                                .get(inst.operands[0].virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            && mem_inst_ids.binary_search(&inst.id).is_err()
                            && !origin_index.has_other(inst.id, sh_reg)
                        {
                            let valid_for_target = match alu_op {
                                None if is_aarch64 => true,
                                None => {
                                    dir == ShiftDirection::Left
                                        && (1..=max_add_shift).contains(&shift)
                                }
                                Some(_) => is_aarch64,
                            };
                            if valid_for_target {
                                let sh_has_work = !inst.provenance.work.is_empty();
                                let sh_has_obl = inst.provenance.has_any_obligations();
                                found = Some((
                                    p,
                                    dir,
                                    shift,
                                    inst.operands[0],
                                    sh_has_work,
                                    sh_has_obl,
                                ));
                            }
                        }
                        break;
                    }
                }
                let Some((sh_pos, dir, shift, src_op, sh_has_work, sh_has_obl)) = found else {
                    continue;
                };
                let sh_has_work_or_obl = sh_has_work || sh_has_obl;

                if has_settlements
                    && settlement_positions.iter().any(|&(blk, idx)| {
                        blk == block.id
                            && (idx == sh_pos || (sh_has_work_or_obl && idx > sh_pos && idx <= k))
                    })
                {
                    continue;
                }

                let src_reg = src_op.virtual_register;
                let mut blocked = false;
                for m in (sh_pos + 1)..k {
                    if deleted[m] {
                        continue;
                    }
                    let mid = &block.instructions[m];
                    if mid.operands.iter().any(|op| {
                        matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) && op.virtual_register == src_reg
                    }) {
                        blocked = true;
                        break;
                    }
                    if sh_has_work_or_obl
                        && (mid.kind.is_call_or_barrier()
                            || mid.kind.effect().may_trap
                            || mid.provenance.has_any_obligations()
                            || (sh_has_obl && !mid.provenance.work.is_empty()))
                    {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    continue;
                }

                let mut merged_prov = block.instructions[k].provenance.clone();
                merge_provenance_into(
                    &mut merged_prov,
                    block.instructions[sh_pos].provenance.clone(),
                );
                if !merged_prov.work_settles_only_claimed_sites() {
                    continue;
                }

                let _ = std::mem::take(&mut block.instructions[sh_pos].provenance);
                let dst_inst = &mut block.instructions[k];
                if dst_inst.kind == SelectedInstructionKind::CompareI64 {
                    dst_inst.kind = SelectedInstructionKind::CompareShiftedI64 {
                        shift_kind: dir,
                        shift,
                    };
                    dst_inst.operands[1].virtual_register = src_op.virtual_register;
                } else {
                    dst_inst.kind = match alu_op {
                        None if dir == ShiftDirection::Left && shift != 0 => {
                            SelectedInstructionKind::AddShiftedLeftI64 { shift }
                        }
                        op => SelectedInstructionKind::ShiftedAluI64 {
                            op: op.unwrap_or(ShiftedAluOp::Add),
                            shift_kind: dir,
                            shift,
                        },
                    };
                    dst_inst.constraint = keys.add_i64;
                    dst_inst.operands = make_operands(
                        add_row,
                        &[
                            other_op.virtual_register,
                            src_op.virtual_register,
                            dst_inst.operands[2].virtual_register,
                        ],
                    )
                    .into();
                    dst_inst.implicit_uses = (add_row.implicit_uses.as_slice()).into();
                    dst_inst.implicit_defs = (add_row.implicit_defs.as_slice()).into();
                    dst_inst.clobbers = (add_row.clobbers.as_slice()).into();
                }
                dst_inst.provenance = merged_prov;
                deleted[sh_pos] = true;
                uses[sh_idx] = 0;
                block_changed = true;
                any_fused = true;
                break;
            }
        }

        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(len + 1);
                let mut kept = 0u32;
                for &is_del in &deleted {
                    prefix.push(kept);
                    if !is_del {
                        kept += 1;
                    }
                }
                prefix.push(kept);
                settlement_remaps.push((block.id, prefix));
            }
            let mut idx = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[idx];
                idx += 1;
                keep
            });
        }
    }

    if any_fused && !settlement_remaps.is_empty() {
        for settlement in &mut function.boundary_settlements {
            if let Some((_, prefix)) = settlement_remaps
                .iter()
                .find(|(block_id, _)| *block_id == settlement.block)
                && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = mapped;
            }
        }
    }

    any_fused
}

#[cfg(test)]
mod tests {
    use super::collect_vreg_gpr_and_uses;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterOperandAccess;
    use selected_instructions::*;
    use semantic_vocabulary::{BlockId, EdgeId, MachineId};
    use target::NativeTarget;

    #[test]
    fn collect_vreg_gpr_and_uses_counts_entry_defined_vregs() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

        let def_op = |vreg: u32| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(vreg),
            access: RegisterOperandAccess::Def,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32,
                       key: register_model::RegisterConstraintKey,
                       kind: SelectedInstructionKind,
                       operands: Vec<SelectedOperand>| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let u64_ty = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: vec![],
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::ActivationOwner,
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        0,
                        keys.materialize_i64,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1),
                        },
                        vec![def_op(0)],
                    ),
                    mk_inst(
                        1,
                        keys.materialize_i64,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(2),
                        },
                        vec![def_op(1)],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        2,
                        keys.return_unit,
                        SelectedInstructionKind::ReturnUnit,
                        vec![],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let (_is_gpr, defs, _uses, _pinned) = collect_vreg_gpr_and_uses(&func, gpr_class);
        assert_eq!(defs[0], 2, "ActivationOwner written once must have 2 defs");
        assert_eq!(
            defs[1], 1,
            "plain InstructionScratch written once has 1 def"
        );
    }

    #[test]
    fn collect_vreg_gpr_and_uses_marks_spill_address_and_spill_slots_used_and_pinned() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let u64_ty = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let mk_inst = |id: u32,
                       key: register_model::RegisterConstraintKey,
                       kind: SelectedInstructionKind,
                       operands: Vec<SelectedOperand>| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: vec![],
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(2),
                    },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(2),
                        },
                    ),
                }],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::SpillAddress {
                            instruction: SelectedInstructionId(0),
                            register: VirtualRegisterId(0),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        0,
                        keys.return_unit,
                        SelectedInstructionKind::ReturnUnit,
                        vec![],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let (_is_gpr, _defs, uses, pinned) = collect_vreg_gpr_and_uses(&func, gpr_class);
        assert!(
            uses[0] >= 1 && pinned[0],
            "SpillAddress target must be used and pinned"
        );
        assert!(
            uses[1] >= 1 && pinned[1],
            "SpillAddress vreg must be used and pinned"
        );
        assert!(
            uses[2] >= 1 && pinned[2],
            "Spill local slot register must be used and pinned"
        );
    }

    #[test]
    fn flags_dead_after_respects_cross_block_flag_readers() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let flag_units = &cmp_row.implicit_defs;
        assert!(!flag_units.is_empty(), "AArch64 compare must define flags");

        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let def_op = |vreg: u32| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(vreg),
            access: RegisterOperandAccess::Def,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32,
                       key: register_model::RegisterConstraintKey,
                       kind: SelectedInstructionKind,
                       operands: Vec<SelectedOperand>,
                       implicit_uses: Vec<register_model::RegisterUnitId>,
                       implicit_defs: Vec<register_model::RegisterUnitId>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: operands.into(),
                implicit_uses: implicit_uses.into(),
                implicit_defs: implicit_defs.into(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let jump_to = |target: u32| SelectedTerminator::Jump {
            instruction: mk_inst(
                10,
                keys.jump,
                SelectedInstructionKind::Jump,
                vec![],
                vec![],
                vec![],
            ),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(1).unwrap()),
                block: SelectedBlockId(target),
                source_target: BlockId::new(u64::from(target) + 1).unwrap(),
                bindings: vec![],
                structural_bindings: vec![],
                structural_case: None,
                work: vec![],
            },
        };

        let reader_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                2,
                keys.materialize_boolean,
                SelectedInstructionKind::MaterializeBooleanEqual,
                vec![def_op(0)],
                flag_units.clone(),
                vec![],
            )],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    3,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    vec![],
                    vec![],
                    vec![],
                ),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };
        let clobber_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                2,
                keys.compare_i64,
                SelectedInstructionKind::CompareI64Zero,
                vec![],
                vec![],
                flag_units.clone(),
            )],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    3,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    vec![],
                    vec![],
                    vec![],
                ),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let entry_block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                0,
                keys.materialize_i64,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(0),
                },
                vec![def_op(0)],
                vec![],
                vec![],
            )],
            terminator: jump_to(1),
        };

        let blocks_live: SelectedBlocks = vec![entry_block.clone(), reader_block].into();
        let live_table = super::compute_flags_live_on_entry(&blocks_live, flag_units);
        assert!(
            live_table[1],
            "successor reading flags must mark entry live"
        );
        assert!(
            !super::flags_dead_after(
                &blocks_live[0].instructions,
                &blocks_live[0].terminator,
                0,
                flag_units,
                &live_table,
            ),
            "flags must not be considered dead when Jump successor reads them"
        );

        let blocks_dead: SelectedBlocks = vec![entry_block, clobber_block].into();
        let dead_table = super::compute_flags_live_on_entry(&blocks_dead, flag_units);
        assert!(
            !dead_table[1],
            "successor overwriting flags first must mark entry dead"
        );
        assert!(
            super::flags_dead_after(
                &blocks_dead[0].instructions,
                &blocks_dead[0].terminator,
                0,
                flag_units,
                &dead_table,
            ),
            "flags are dead when every successor overwrites flags before any read"
        );
    }

    #[test]
    fn fold_branch_range_checks_guards_cross_block_flags_and_settlements() {
        use super::*;
        use semantic_vocabulary::ValueId;
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let gpr_class = cmp_row.operands[0].class;
        let flag_units = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units
            .clone();
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_succ = |b: u32, edge: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
            block: SelectedBlockId(b),
            source_target: BlockId::new(u64::from(b + 1)).unwrap(),
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
            work: vec![],
        };
        let make_settlement =
            |block: SelectedBlockId| selected_instructions::SelectedBoundarySettlement {
                block,
                instruction_index: 1,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            };
        let make_flag_reader = |inst_id: u32| SelectedInstruction {
            id: SelectedInstructionId(inst_id),
            kind: SelectedInstructionKind::MaterializeBooleanEqual,
            constraint: keys.materialize_boolean,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: (flag_units.clone()).into(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let make_func =
            |flag_reader_block: Option<u32>, settled_block: Option<u32>| SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: settled_block
                        .into_iter()
                        .map(|b| make_settlement(SelectedBlockId(b)))
                        .collect(),
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr_class,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr_class,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(20),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(10),
                            },
                            constraint: keys.compare_i64_immediate,
                            operands: make_operands(cmp_row, &[VirtualRegisterId(0)]).into(),
                            implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                            clobbers: (cmp_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        }],
                        terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
                                constraint: keys.conditional_branch,
                                operands: Default::default(),
                                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                                clobbers: (br_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_less: make_succ(2, 1),
                            when_not_less: make_succ(1, 2),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(20),
                            },
                            constraint: keys.compare_i64_immediate,
                            operands: make_operands(cmp_row, &[VirtualRegisterId(0)]).into(),
                            implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                            clobbers: (cmp_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        }],
                        terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(4),
                                kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
                                constraint: keys.conditional_branch,
                                operands: Default::default(),
                                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                                clobbers: (br_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_less: make_succ(3, 3),
                            when_not_less: make_succ(2, 4),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: if flag_reader_block == Some(2) {
                            vec![make_flag_reader(20)]
                        } else {
                            vec![]
                        },
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(5),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(5).unwrap(),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(3),
                        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                        instructions: if flag_reader_block == Some(3) {
                            vec![make_flag_reader(20)]
                        } else {
                            vec![]
                        },
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(6),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(6).unwrap(),
                        },
                    },
                ]
                .into(),
            };

        let mut plain = make_func(None, None);
        assert!(
            super::fold_branch_range_checks(&mut plain, &env, &keys, gpr_class),
            "should fold two-block range check when flags are dead and blocks are unsettled"
        );
        assert_eq!(plain.blocks.len(), 3);

        for (label, flag_block, settled_block) in [
            ("shared successor reads flags", Some(2), None),
            ("other successor reads flags", Some(3), None),
            ("first block has settlement", None, Some(0)),
            ("second block has settlement", None, Some(1)),
        ] {
            let mut func = make_func(flag_block, settled_block);
            assert!(
                !super::fold_branch_range_checks(&mut func, &env, &keys, gpr_class),
                "must not fold range check when {label}"
            );
            assert_eq!(func.blocks.len(), 4);
        }

        // Negative twin: non-Semantic successor role on `other2` must refuse folding.
        let mut non_semantic = make_func(None, None);
        if let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
            &mut non_semantic.blocks[1].terminator
        {
            when_less.role = SelectedSuccessorRole::CaseDispatchContinuation;
        }
        assert!(
            !super::fold_branch_range_checks(&mut non_semantic, &env, &keys, gpr_class),
            "must not fold range check when other2 has a non-Semantic successor role"
        );
        assert_eq!(non_semantic.blocks.len(), 4);
    }

    #[test]
    fn fold_select_range_checks_preserves_intervening_cmp2_flag_reader() {
        use super::*;
        use semantic_vocabulary::ValueId;
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let select_key = keys.select_i64.unwrap();
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
        let sel_row = env.constraint(select_key).unwrap();
        let gpr_class = cmp_row.operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_vreg = |id: u32, entry: bool| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: ty,
            origin: if entry {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(id + 100),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       kind: SelectedInstructionKind,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: make_operands(row, regs).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let build = |with_intervening_reader: bool| {
            let mut instructions = vec![
                mk_inst(
                    1,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    &[VirtualRegisterId(2)],
                ),
                mk_inst(
                    2,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(20),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    3,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(1)],
                ),
                mk_inst(
                    4,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(10),
                    },
                    &[VirtualRegisterId(0)],
                ),
            ];
            if with_intervening_reader {
                instructions.push(mk_inst(
                    5,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(4)],
                ));
            }
            instructions.push(mk_inst(
                6,
                select_key,
                sel_row,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual,
                },
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
            ));

            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        mk_vreg(0, true),
                        mk_vreg(1, false),
                        mk_vreg(2, false),
                        mk_vreg(3, false),
                        mk_vreg(4, false),
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(9),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut plain = build(false);
        assert!(
            super::fold_select_range_checks(&mut plain, &env, &keys, gpr_class),
            "plain select range check should fold"
        );
        assert!(
            plain.blocks[0].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            )),
            "folded select range check should materialize u64 <= (width - 1)"
        );

        let mut blocked = build(true);
        let original_len = blocked.blocks[0].instructions.len();
        assert!(
            !super::fold_select_range_checks(&mut blocked, &env, &keys, gpr_class),
            "must not overwrite cmp2 when an instruction between cmp2 and select reads flags"
        );
        assert_eq!(blocked.blocks[0].instructions.len(), original_len);

        // Positive: dst anchored as InstructionScratch { instruction: 6, operand: 2 } is rehomed to operand 0.
        let mut rehomed = build(false);
        std::sync::Arc::make_mut(&mut rehomed.contracts).virtual_registers[3].origin =
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 2,
            };
        assert!(super::fold_select_range_checks(
            &mut rehomed,
            &env,
            &keys,
            gpr_class
        ));
        assert_eq!(
            rehomed.virtual_registers[3].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 0,
            },
            "rewritten SelectI64 dst scratch origin must be rehomed from operand 2 to operand 0"
        );

        // Negative 1: another referenced vreg anchored to the SelectI64 instruction blocks folding.
        let mut anchored_other = build(false);
        std::sync::Arc::make_mut(&mut anchored_other.contracts).virtual_registers[2].origin =
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 1,
            };
        assert!(
            !super::fold_select_range_checks(&mut anchored_other, &env, &keys, gpr_class),
            "must not rewrite SelectI64 when another virtual register anchors its origin to it"
        );

        // Negative 2: early_clobber operand on SelectI64 blocks folding.
        let mut early_clobber_sel = build(false);
        early_clobber_sel.blocks[0].instructions[4].operands[2].early_clobber = true;
        assert!(
            !super::fold_select_range_checks(&mut early_clobber_sel, &env, &keys, gpr_class),
            "must not fold SelectI64 carrying an early_clobber operand"
        );
    }

    #[test]
    fn fold_select_range_checks_invalidates_local_consts_on_overwrite() {
        use super::*;
        use semantic_vocabulary::ValueId;
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let select_key = keys.select_i64.unwrap();
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
        let sel_row = env.constraint(select_key).unwrap();
        let gpr_class = cmp_row.operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_vreg = |id: u32, entry: bool| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: ty,
            origin: if entry {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(id + 200),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       kind: SelectedInstructionKind,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: make_operands(row, regs).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let wrap = |instructions: Vec<SelectedInstruction>, num_vregs: u32| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: (0..num_vregs).map(|id| mk_vreg(id, id == 0)).collect(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(99),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        // Case 1: v2 starts as MaterializeI64(0), is overwritten by MaterializeBoolean,
        // and is then passed as the false arm of SelectI64. It must NOT be treated as 0.
        let mut overwritten_by_mat_bool = wrap(
            vec![
                mk_inst(
                    1,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    &[VirtualRegisterId(2)],
                ),
                mk_inst(
                    2,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(5),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    3,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(2)],
                ),
                mk_inst(
                    4,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(20),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    5,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(1)],
                ),
                mk_inst(
                    6,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(10),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    7,
                    select_key,
                    sel_row,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::U64GreaterOrEqual,
                    },
                    &[
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
            ],
            4,
        );
        assert!(
            !super::fold_select_range_checks(&mut overwritten_by_mat_bool, &env, &keys, gpr_class),
            "MaterializeBoolean overwrite must invalidate prior local constant 0"
        );

        // Case 2: v3 starts as MaterializeI64(0), is overwritten by a folded SelectI64,
        // and is then passed as the false arm of a second SelectI64. Only the first folds.
        let mut overwritten_by_select = wrap(
            vec![
                mk_inst(
                    1,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    &[VirtualRegisterId(2)],
                ),
                mk_inst(
                    2,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    &[VirtualRegisterId(3)],
                ),
                mk_inst(
                    3,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(20),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    4,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(1)],
                ),
                mk_inst(
                    5,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(10),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    6,
                    select_key,
                    sel_row,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::U64GreaterOrEqual,
                    },
                    &[
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
                mk_inst(
                    7,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(40),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    8,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(4)],
                ),
                mk_inst(
                    9,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(30),
                    },
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    10,
                    select_key,
                    sel_row,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::U64GreaterOrEqual,
                    },
                    &[
                        VirtualRegisterId(4),
                        VirtualRegisterId(3),
                        VirtualRegisterId(5),
                    ],
                ),
            ],
            6,
        );
        assert!(
            super::fold_select_range_checks(&mut overwritten_by_select, &env, &keys, gpr_class),
            "first select range check should fold"
        );
        assert!(
            overwritten_by_select.blocks[0]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })),
            "second select range check must not fold using stale local constant 0 for v3"
        );
    }

    #[test]
    fn shifted_alu_and_select_range_respect_inlined_obligations_traps_and_unclaimed_work() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, ObligationId, OperationId, ScalarType, ValueId,
        };

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();
        let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let select_key = keys.for_semantic(MachineSemanticKind::SelectI64).unwrap();
        let sel_row = env.constraint(select_key).unwrap();
        let gpr_class = add_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_vreg = |id: u32, entry: bool| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin: if entry {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    parameter_index: id as usize,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(id + 50),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst =
            |id: u32,
             constraint: register_model::RegisterConstraintKey,
             row: &register_model::RegisterInstructionConstraint,
             kind: SelectedInstructionKind,
             vregs: &[VirtualRegisterId],
             provenance: SelectedInstructionProvenance| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: (super::make_operands(row, vregs)).into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance,
            };
        let wrap = |insts: Vec<SelectedInstruction>, vreg_count: u32| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: (0..vreg_count).map(|id| mk_vreg(id, id < 2)).collect(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(99),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let claimed_work_prov = || {
            let op_id = OperationId::new(1).unwrap();
            let mut p = SelectedInstructionProvenance::default();
            p.operations.push(op_id);
            p.work.push(WorkSettlement {
                site: PsiProvenance::Operation(op_id),
                units: 1,
            });
            p
        };

        // 1. Shifted-ALU fusion: work-bearing shift must not cross trapping ExactRemainderI64,
        //    must not cross intervening inlined_obligations, and must not merge unclaimed work.
        let build_shift_add = |sh_prov: SelectedInstructionProvenance,
                               mid: Option<SelectedInstruction>| {
            let mut insts = vec![mk_inst(
                1,
                keys.extend_integer_word,
                ext_row,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
                sh_prov,
            )];
            if let Some(m) = mid {
                insts.push(m);
            }
            insts.push(mk_inst(
                3,
                keys.add_i64,
                add_row,
                SelectedInstructionKind::WrappingAddI64,
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
                SelectedInstructionProvenance::default(),
            ));
            wrap(insts, 5)
        };

        let mut plain_shift = build_shift_add(claimed_work_prov(), None);
        assert!(
            super::fuse_shifted_alu_and_adds(&mut plain_shift, &env, &keys, gpr_class),
            "work-bearing shift without intervening barriers should fuse"
        );

        let trap_mid = mk_inst(
            2,
            keys.add_i64,
            add_row,
            SelectedInstructionKind::ExactRemainderI64 {
                obligation: ObligationId::new(2).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(4),
            ],
            SelectedInstructionProvenance::default(),
        );
        let mut trap_shift = build_shift_add(claimed_work_prov(), Some(trap_mid));
        assert!(
            !super::fuse_shifted_alu_and_adds(&mut trap_shift, &env, &keys, gpr_class),
            "work-bearing shift must not fuse across trapping ExactRemainderI64"
        );

        let mut obl_prov = SelectedInstructionProvenance::default();
        obl_prov.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
        let obl_mid = mk_inst(
            2,
            keys.add_i64,
            add_row,
            SelectedInstructionKind::WrappingAddI64,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(4),
            ],
            obl_prov,
        );
        let mut obl_shift = build_shift_add(claimed_work_prov(), Some(obl_mid));
        assert!(
            !super::fuse_shifted_alu_and_adds(&mut obl_shift, &env, &keys, gpr_class),
            "work-bearing shift must not fuse across intervening inlined_obligations"
        );

        let mut unclaimed_work = SelectedInstructionProvenance::default();
        unclaimed_work.work.push(WorkSettlement {
            site: PsiProvenance::Operation(OperationId::new(7).unwrap()),
            units: 1,
        });
        let mut unclaimed_shift = build_shift_add(unclaimed_work, None);
        assert!(
            !super::fuse_shifted_alu_and_adds(&mut unclaimed_shift, &env, &keys, gpr_class),
            "shift with unclaimed work site must not fuse"
        );

        // 2. Select range check folding: inlined_obligations on compare or intervening trap
        //    with work-bearing compare must block folding.
        let build_select_range = |cmp1_prov: SelectedInstructionProvenance, mid_trap: bool| {
            let mut insts = vec![
                mk_inst(
                    1,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    &[VirtualRegisterId(2)],
                    SelectedInstructionProvenance::default(),
                ),
                mk_inst(
                    2,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(20),
                    },
                    &[VirtualRegisterId(0)],
                    cmp1_prov,
                ),
                mk_inst(
                    3,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(3)],
                    SelectedInstructionProvenance::default(),
                ),
            ];
            if mid_trap {
                insts.push(mk_inst(
                    4,
                    keys.add_i64,
                    add_row,
                    SelectedInstructionKind::ExactRemainderI64 {
                        obligation: ObligationId::new(3).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                        VirtualRegisterId(5),
                    ],
                    SelectedInstructionProvenance::default(),
                ));
            }
            insts.push(mk_inst(
                5,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(10),
                },
                &[VirtualRegisterId(0)],
                SelectedInstructionProvenance::default(),
            ));
            insts.push(mk_inst(
                6,
                select_key,
                sel_row,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual,
                },
                &[
                    VirtualRegisterId(3),
                    VirtualRegisterId(2),
                    VirtualRegisterId(4),
                ],
                SelectedInstructionProvenance::default(),
            ));
            wrap(insts, 6)
        };

        let mut ok_sel = build_select_range(claimed_work_prov(), false);
        assert!(
            super::fold_select_range_checks(&mut ok_sel, &env, &keys, gpr_class),
            "work-bearing select range check without barriers should fold"
        );

        let mut inlined_obl_cmp = SelectedInstructionProvenance::default();
        inlined_obl_cmp
            .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
        let mut obl_sel = build_select_range(inlined_obl_cmp, false);
        assert!(
            !super::fold_select_range_checks(&mut obl_sel, &env, &keys, gpr_class),
            "select range check with inlined_obligations must not fold"
        );

        let mut trap_sel = build_select_range(claimed_work_prov(), true);
        assert!(
            !super::fold_select_range_checks(&mut trap_sel, &env, &keys, gpr_class),
            "work-bearing select range check must not move work across trapping ExactRemainderI64"
        );
    }

    #[test]
    fn signed_remainder_by_power_of_two_preserves_scratch_operand_invariants() {
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId,
            ScalarType, ValueId,
        };

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let rem_row = env.constraint(keys.remainder_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Signed(8),
                        },
                        constraint: keys.materialize_i64,
                        operands: (super::make_operands(mat_row, &[VirtualRegisterId(1)])).into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ExactRemainderI64 {
                            obligation: ObligationId::new(1).unwrap(),
                            accepted_fact:
                                optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                    [7; 32],
                                ),
                        },
                        constraint: keys.remainder_i64,
                        operands: (super::make_operands(
                            rem_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                        ))
                        .into(),
                        implicit_uses: (rem_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (rem_row.implicit_defs.as_slice()).into(),
                        clobbers: (rem_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (super::make_operands(ret_row, &[VirtualRegisterId(2)])).into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        assert!(
            super::strength_reduce_constant_multiplies(&mut function, &env, &keys, gpr_class),
            "signed remainder by power of two should strength-reduce"
        );
        assert!(
            function.blocks[0].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 }
            )),
            "expected ShiftLeftI64Immediate shift=3 in lowered signed remainder"
        );
        selected_instructions::verify_selected_function_invariants(&function)
            .expect("lowered signed remainder must preserve all InstructionScratch operand bounds");
    }

    #[test]
    fn fuse_shifted_alu_guards_implicit_defs_and_use_early_clobber() {
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        };

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr_class = add_row.operands[0].class;
        let flag_unit = env.constraint(keys.compare_i64).unwrap().implicit_defs[0];
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let build = |add_implicit_def: bool, shift_use_early_clobber: bool| {
            let mut sh_ops =
                super::make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]);
            if shift_use_early_clobber {
                sh_ops[0].early_clobber = true;
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr_class,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr_class,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            class: gpr_class,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(3),
                            class: gpr_class,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                            constraint: keys.extend_integer_word,
                            operands: (sh_ops).into(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: (super::make_operands(
                                add_row,
                                &[
                                    VirtualRegisterId(1),
                                    VirtualRegisterId(2),
                                    VirtualRegisterId(3),
                                ],
                            ))
                            .into(),
                            implicit_uses: Default::default(),
                            implicit_defs: (if add_implicit_def {
                                vec![flag_unit]
                            } else {
                                vec![]
                            })
                            .into(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnScalar,
                            constraint: keys.return_i64,
                            operands: (super::make_operands(ret_row, &[VirtualRegisterId(3)]))
                                .into(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut clean = build(false, false);
        assert!(super::fuse_shifted_alu_and_adds(
            &mut clean, &env, &keys, gpr_class
        ));
        let mut implicit_def_add = build(true, false);
        assert!(
            !super::fuse_shifted_alu_and_adds(&mut implicit_def_add, &env, &keys, gpr_class),
            "must not overwrite an add instruction with non-empty implicit_defs"
        );
        let mut early_clobber_shift = build(false, true);
        assert!(
            !super::fuse_shifted_alu_and_adds(&mut early_clobber_shift, &env, &keys, gpr_class),
            "must not fuse across an early_clobber shift Use operand"
        );
    }

    #[test]
    fn strength_reduce_power_of_two_multiplies_to_shift_on_x86_and_aarch64() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
            VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
        };

        let i64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
            let env = register_environment::baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let gpr_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
            let mat_row = env.constraint(keys.materialize_i64).unwrap();
            let mul_row = env.constraint(keys.multiply_i64).unwrap();
            let ret_row = env.constraint(keys.return_i64).unwrap();

            let build_function =
                |virtual_registers: Vec<VirtualRegister>,
                 instructions: Vec<SelectedInstruction>,
                 return_vreg: VirtualRegisterId,
                 return_id: SelectedInstructionId| {
                    SelectedFunction {
                        contracts: std::sync::Arc::new(SelectedFunctionContracts {
                            machine: MachineId::new(1).unwrap(),
                            attachment: None,
                            provenance: target_vocabulary::TerminalPsiProvenance::default(),
                            structural: None,
                            local_storage_slots: vec![],
                            outgoing_arguments: vec![],
                            calls: vec![],
                            normalized_foreign_calls: vec![],
                            memory_accesses: vec![],
                            boundary_settlements: vec![],
                            structural_block_parameters: vec![],
                            virtual_registers,
                        }),
                        entry_block: SelectedBlockId(0),
                        blocks: vec![SelectedBlock {
                            id: SelectedBlockId(0),
                            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                            instructions,
                            terminator: SelectedTerminator::Return {
                                instruction: SelectedInstruction {
                                    id: return_id,
                                    kind: SelectedInstructionKind::ReturnScalar,
                                    constraint: keys.return_i64,
                                    operands: (super::make_operands(ret_row, &[return_vreg]))
                                        .into(),
                                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                                    clobbers: (ret_row.clobbers.as_slice()).into(),
                                    provenance: SelectedInstructionProvenance::default(),
                                },
                                psi_return_edge: EdgeId::new(1).unwrap(),
                            },
                        }]
                        .into(),
                    }
                };

            let make_mul_vregs = || {
                vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: i64_type,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr_class,
                        scalar_type: i64_type,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: i64_type,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ]
            };

            // Positive twins: WrappingMultiplyI64 by 2, 4, 8, 64 lowers to ShiftLeftI64Immediate.
            for (factor, expected_shift) in [(2u64, 1u8), (4, 2), (8, 3), (64, 6)] {
                let mut function = build_function(
                    make_mul_vregs(),
                    vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(0),
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(u128::from(factor)),
                            },
                            constraint: keys.materialize_i64,
                            operands: (super::make_operands(mat_row, &[VirtualRegisterId(1)]))
                                .into(),
                            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                            clobbers: (mat_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::WrappingMultiplyI64,
                            constraint: keys.multiply_i64,
                            operands: (super::make_operands(
                                mul_row,
                                &[
                                    VirtualRegisterId(0),
                                    VirtualRegisterId(1),
                                    VirtualRegisterId(2),
                                ],
                            ))
                            .into(),
                            implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
                            clobbers: (mul_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    VirtualRegisterId(2),
                    SelectedInstructionId(2),
                );

                assert!(
                    super::strength_reduce_constant_multiplies(
                        &mut function,
                        &env,
                        &keys,
                        gpr_class,
                    ),
                    "expected strength reduction for factor {factor} on {target:?}"
                );
                assert_eq!(
                    function.blocks[0].instructions[1].kind,
                    SelectedInstructionKind::ShiftLeftI64Immediate {
                        shift: expected_shift,
                    },
                    "expected shift {expected_shift} for factor {factor} on {target:?}"
                );
            }

            // Negative twin: non-power-of-2 factor (7) does not lower to ShiftLeftI64Immediate.
            let mut non_pow2_function = build_function(
                make_mul_vregs(),
                vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(7),
                        },
                        constraint: keys.materialize_i64,
                        operands: (super::make_operands(mat_row, &[VirtualRegisterId(1)])).into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::WrappingMultiplyI64,
                        constraint: keys.multiply_i64,
                        operands: (super::make_operands(
                            mul_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                        ))
                        .into(),
                        implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
                        clobbers: (mul_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                VirtualRegisterId(2),
                SelectedInstructionId(2),
            );
            super::strength_reduce_constant_multiplies(
                &mut non_pow2_function,
                &env,
                &keys,
                gpr_class,
            );
            assert!(
                matches!(
                    non_pow2_function.blocks[0].instructions[1].kind,
                    SelectedInstructionKind::WrappingMultiplyI64
                        | SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate: 7 }
                ),
                "non-power-of-2 multiply must remain a multiply on {target:?}"
            );

            // WrappingMultiplyI64Immediate: power-of-2/0/1 reduces, non-power-of-2 (3, 5, 6, -4) stays multiply.
            if let Some(mul_imm_key) = keys.multiply_i64_immediate
                && let Some(mul_imm_row) = env.constraint(mul_imm_key)
            {
                let build_imm = |immediate: i32| {
                    build_function(
                        vec![
                            VirtualRegister {
                                id: VirtualRegisterId(0),
                                class: gpr_class,
                                scalar_type: i64_type,
                                origin: VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(1).unwrap(),
                                    parameter_index: 0,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                            VirtualRegister {
                                id: VirtualRegisterId(1),
                                class: gpr_class,
                                scalar_type: i64_type,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(0),
                                    operand: 1,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                        ],
                        vec![SelectedInstruction {
                            id: SelectedInstructionId(0),
                            kind: SelectedInstructionKind::WrappingMultiplyI64Immediate {
                                immediate,
                            },
                            constraint: mul_imm_key,
                            operands: (super::make_operands(
                                mul_imm_row,
                                &[VirtualRegisterId(0), VirtualRegisterId(1)],
                            ))
                            .into(),
                            implicit_uses: (mul_imm_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (mul_imm_row.implicit_defs.as_slice()).into(),
                            clobbers: (mul_imm_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        }],
                        VirtualRegisterId(1),
                        SelectedInstructionId(1),
                    )
                };

                for (immediate, expected_kind) in [
                    (
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(0),
                        },
                    ),
                    (1, SelectedInstructionKind::CopyI64),
                    (
                        2,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 },
                    ),
                    (
                        4,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                    ),
                    (
                        8,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                    ),
                    (
                        64,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 6 },
                    ),
                ] {
                    let mut function = build_imm(immediate);
                    assert!(super::strength_reduce_constant_multiplies(
                        &mut function,
                        &env,
                        &keys,
                        gpr_class,
                    ));
                    assert_eq!(function.blocks[0].instructions[0].kind, expected_kind);
                }

                for non_pow2 in [3, 5, 6, -4] {
                    let mut function = build_imm(non_pow2);
                    assert!(!super::strength_reduce_constant_multiplies(
                        &mut function,
                        &env,
                        &keys,
                        gpr_class,
                    ));
                    assert_eq!(
                        function.blocks[0].instructions[0].kind,
                        SelectedInstructionKind::WrappingMultiplyI64Immediate {
                            immediate: non_pow2,
                        }
                    );
                }
            }
        }
    }
}
