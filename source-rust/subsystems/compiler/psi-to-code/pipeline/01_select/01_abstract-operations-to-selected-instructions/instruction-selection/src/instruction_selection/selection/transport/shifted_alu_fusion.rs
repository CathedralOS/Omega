// Fuses same-block single-use 64-bit immediate shifts into following 64-bit
// ALU instructions on AArch64 (`add`/`sub`/`and`/`orr`/`eor` with shifted RHS).

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::constraints::row;
use register_model::{PreparedRegisterConstraintCatalog, RegisterOperandAccess};
use selected_instructions::{
    SelectedBlockId, SelectedConstraintKeys, SelectedFunction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand, ShiftDirection,
    ShiftedAluOp, terminator_instruction,
};

fn merge_provenance(
    target: &mut SelectedInstructionProvenance,
    extra: &SelectedInstructionProvenance,
) {
    if extra.operations.is_empty()
        && extra.values.is_empty()
        && extra.edges.is_empty()
        && extra.work.is_empty()
        && !extra.has_any_obligations()
    {
        return;
    }
    if !extra.operations.is_empty() {
        target.operations.extend(extra.operations.iter().copied());
        if target.operations.len() > 1 {
            if !target.operations.is_sorted() {
                target.operations.sort_unstable();
            }
            target.operations.dedup();
        }
    }
    if !extra.values.is_empty() {
        target.values.extend(extra.values.iter().copied());
        if target.values.len() > 1 {
            if !target.values.is_sorted() {
                target.values.sort_unstable();
            }
            target.values.dedup();
        }
    }
    if !extra.edges.is_empty() {
        target.edges.extend(extra.edges.iter().copied());
        if target.edges.len() > 1 {
            if !target.edges.is_sorted() {
                target.edges.sort_unstable();
            }
            target.edges.dedup();
        }
    }
    if !extra.work.is_empty() {
        for &item in &extra.work {
            if let Some(existing) = target
                .work
                .iter_mut()
                .find(|work_item| work_item.site == item.site)
            {
                existing.units = existing.units.saturating_add(item.units);
            } else {
                target.work.push(item);
            }
        }
    }
    if !extra.obligations.is_empty() {
        target.obligations.extend(extra.obligations.iter().copied());
        if target.obligations.len() > 1 {
            if !target.obligations.is_sorted() {
                target.obligations.sort_unstable();
            }
            target.obligations.dedup();
        }
    }
    if !extra.inlined_obligations().is_empty() {
        target.extend_inlined_obligations(extra.inlined_obligations().iter().copied());
    }
}

fn alu_kind(kind: SelectedInstructionKind) -> Option<(ShiftedAluOp, bool)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ByteViewAddress => Some((ShiftedAluOp::Add, true)),
        SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactSubtractI64 { .. } => Some((ShiftedAluOp::Subtract, false)),
        SelectedInstructionKind::BitwiseAndI64 => Some((ShiftedAluOp::BitwiseAnd, true)),
        SelectedInstructionKind::BitwiseOrI64 => Some((ShiftedAluOp::BitwiseOr, true)),
        SelectedInstructionKind::BitwiseXorI64 => Some((ShiftedAluOp::BitwiseXor, true)),
        _ => None,
    }
}

fn shift_kind(kind: SelectedInstructionKind) -> Option<(ShiftDirection, u8)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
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

fn block_has_shift_before_alu(instructions: &[selected_instructions::SelectedInstruction]) -> bool {
    if instructions.len() < 2 {
        return false;
    }
    let mut seen_shift = false;
    for instruction in instructions {
        if seen_shift && alu_kind(instruction.kind).is_some() {
            return true;
        }
        if shift_kind(instruction.kind).is_some() {
            seen_shift = true;
        }
    }
    false
}

/// Fuse same-block single-use `Shift{Left,RightU,RightI}64Immediate` instructions
/// into a following `Add`/`Subtract`/`Bitwise{And,Or,Xor}` on AArch64 (gated on
/// `constraints.multiply_add_i64.is_some()` so x86-64 is never rewritten).
/// Runs after `fuse_rotate_right` so complementary shift pairs still collapse
/// into `RotateRightI64Immediate` first.
pub(crate) fn fuse_shifted_alu(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: Option<&mut Vec<bool>>,
) -> Result<(), SelectedInstructionError> {
    if constraints.multiply_add_i64.is_none() {
        return Ok(());
    }
    let add_key = constraints.add_i64;
    let add_row = row(catalog, add_key)?;
    if add_row.operands.len() != 3
        || add_row.operands[0].access != RegisterOperandAccess::Use
        || add_row.operands[1].access != RegisterOperandAccess::Use
        || add_row.operands[2].access != RegisterOperandAccess::Def
        || add_row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
        || !add_row.implicit_uses.is_empty()
        || !add_row.implicit_defs.is_empty()
    {
        return Ok(());
    }
    let expected_class = add_row.operands[0].class;
    if add_row
        .operands
        .iter()
        .any(|operand| operand.class != expected_class)
    {
        return Ok(());
    }
    let implicit_uses = add_row.implicit_uses.clone();
    let implicit_defs = add_row.implicit_defs.clone();
    let clobbers = add_row.clobbers.clone();

    let has_shift_before_alu = function
        .blocks
        .iter()
        .any(|block| block_has_shift_before_alu(&block.instructions));
    if !has_shift_before_alu {
        return Ok(());
    }

    let vreg_count = function.virtual_registers.len();
    let mut defs = vec![0u32; vreg_count];
    let mut uses = vec![0u32; vreg_count];
    let mut pinned_or_tied = vec![false; vreg_count];
    for reg in &function.virtual_registers {
        let reg_index = reg.id.0 as usize;
        if reg_index < vreg_count {
            if reg.entry_fixed_view.is_some() {
                pinned_or_tied[reg_index] = true;
            }
            if reg.origin.is_entry_defined() || reg.entry_fixed_view.is_some() {
                defs[reg_index] = defs[reg_index].saturating_add(1);
            }
        }
        if let selected_instructions::VirtualRegisterOrigin::SpillAddress { register, .. } =
            reg.origin
        {
            if (register.0 as usize) < vreg_count {
                uses[register.0 as usize] = uses[register.0 as usize].saturating_add(1);
                pinned_or_tied[register.0 as usize] = true;
            }
            if reg_index < vreg_count {
                uses[reg_index] = uses[reg_index].saturating_add(1);
                pinned_or_tied[reg_index] = true;
            }
        }
    }
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();

    let record_ops = |ops: &[SelectedOperand],
                      defs: &mut [u32],
                      uses: &mut [u32],
                      pinned_or_tied: &mut [bool]| {
        for operand in ops {
            let reg_index = operand.virtual_register.0 as usize;
            if reg_index >= defs.len() {
                continue;
            }
            if operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber {
                pinned_or_tied[reg_index] = true;
            }
            match operand.access {
                RegisterOperandAccess::Use => {
                    uses[reg_index] = uses[reg_index].saturating_add(1);
                }
                RegisterOperandAccess::Def => {
                    defs[reg_index] = defs[reg_index].saturating_add(1);
                }
                RegisterOperandAccess::UseDef => {
                    defs[reg_index] = defs[reg_index].saturating_add(1);
                    uses[reg_index] = uses[reg_index].saturating_add(1);
                    pinned_or_tied[reg_index] = true;
                }
            }
        }
    };

    for block in &function.blocks {
        for inst in &block.instructions {
            record_ops(&inst.operands, &mut defs, &mut uses, &mut pinned_or_tied);
        }
        record_ops(
            &terminator_instruction(&block.terminator).operands,
            &mut defs,
            &mut uses,
            &mut pinned_or_tied,
        );
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if (argument.0 as usize) < vreg_count {
                        uses[argument.0 as usize] = uses[argument.0 as usize].saturating_add(1);
                    }
                    if (parameter.0 as usize) < vreg_count {
                        defs[parameter.0 as usize] = defs[parameter.0 as usize].saturating_add(1);
                    }
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        ..
                    } if (argument.0 as usize) < vreg_count => {
                        uses[argument.0 as usize] = uses[argument.0 as usize].saturating_add(1);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    } if (reg.0 as usize) < vreg_count => {
                        uses[reg.0 as usize] = uses[reg.0 as usize].saturating_add(1);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue { .. }
                    | selected_instructions::SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                    && (pointer.0 as usize) < vreg_count
                {
                    uses[pointer.0 as usize] = uses[pointer.0 as usize].saturating_add(1);
                }
                for payload in &case.payloads {
                    match payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if (argument.0 as usize) < vreg_count {
                                uses[argument.0 as usize] =
                                    uses[argument.0 as usize].saturating_add(1);
                            }
                            if (parameter.0 as usize) < vreg_count {
                                defs[parameter.0 as usize] =
                                    defs[parameter.0 as usize].saturating_add(1);
                            }
                        }
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } if (parameter.0 as usize) < vreg_count => {
                            defs[parameter.0 as usize] =
                                defs[parameter.0 as usize].saturating_add(1);
                        }
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            ..
                        }
                        | selected_instructions::SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let has_settlements = !function.boundary_settlements.is_empty();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut any_fused = false;

    const NO_POS: u32 = u32::MAX;
    let mut eligible_shift_pos = vec![NO_POS; vreg_count];
    let mut last_write_pos = vec![NO_POS; vreg_count];
    let mut touched_shifts: Vec<usize> = Vec::new();
    let mut touched_writes: Vec<usize> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut block_settlement_indices: Vec<usize> = Vec::new();
    let mut shl_masks = vec![0u64; vreg_count];
    let mut shr_masks = vec![0u64; vreg_count];
    let mut touched_shift_sources: Vec<usize> = Vec::new();

    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    for block in function.blocks.iter_mut() {
        if !block_has_shift_before_alu(&block.instructions) {
            continue;
        }
        let mut block_has_complementary_shifts = false;
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                    if (1..64).contains(&shift) && inst.operands.len() == 2 =>
                {
                    let source_index = inst.operands[0].virtual_register.0 as usize;
                    if source_index < vreg_count {
                        if shl_masks[source_index] == 0 && shr_masks[source_index] == 0 {
                            touched_shift_sources.push(source_index);
                        }
                        shl_masks[source_index] |= 1u64 << shift;
                    }
                }
                SelectedInstructionKind::ShiftRightU64Immediate { shift }
                    if (1..64).contains(&shift) && inst.operands.len() == 2 =>
                {
                    let source_index = inst.operands[0].virtual_register.0 as usize;
                    if source_index < vreg_count {
                        if shl_masks[source_index] == 0 && shr_masks[source_index] == 0 {
                            touched_shift_sources.push(source_index);
                        }
                        shr_masks[source_index] |= 1u64 << shift;
                    }
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(packed_width_changes)
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }
        }
        for &source_index in &touched_shift_sources {
            let shl = shl_masks[source_index];
            let shr = shr_masks[source_index];
            if !block_has_complementary_shifts && shl != 0 && shr != 0 {
                for right_shift in 1u32..64 {
                    if ((shr >> right_shift) & 1) != 0
                        && ((right_shift < 32 && ((shl >> (32 - right_shift)) & 1) != 0)
                            || ((shl >> (64 - right_shift)) & 1) != 0)
                    {
                        block_has_complementary_shifts = true;
                        break;
                    }
                }
            }
            shl_masks[source_index] = 0;
            shr_masks[source_index] = 0;
        }
        touched_shift_sources.clear();
        let instruction_count = block.instructions.len();
        deleted.clear();
        deleted.resize(instruction_count, false);
        block_settlement_indices.clear();
        if has_settlements {
            for settlement in &contracts_ref.boundary_settlements {
                if settlement.block == block.id {
                    block_settlement_indices.push(settlement.instruction_index as usize);
                }
            }
        }
        let mut block_changed = false;
        let mut last_barrier_pos: Option<usize> = None;
        let mut last_work_pos: Option<usize> = None;

        for cand_index in 0..instruction_count {
            if !deleted[cand_index] && cand_index > 0 {
                let alu_candidate = {
                    let cand = &block.instructions[cand_index];
                    alu_kind(cand.kind).and_then(|(alu_operation, commutative)| {
                        if cand.operands.len() != 3
                            || !cand.implicit_uses.is_empty()
                            || !cand.implicit_defs.is_empty()
                            || cand.clobbers != clobbers
                            || mem_inst_ids.binary_search(&cand.id).is_ok()
                        {
                            return None;
                        }
                        let (o0, o1, o2) = (cand.operands[0], cand.operands[1], cand.operands[2]);
                        if o0.access != RegisterOperandAccess::Use
                            || o1.access != RegisterOperandAccess::Use
                            || o2.access != RegisterOperandAccess::Def
                            || o0.fixed_view.is_some()
                            || o1.fixed_view.is_some()
                            || o2.fixed_view.is_some()
                            || o0.tied_to.is_some()
                            || o1.tied_to.is_some()
                            || o2.tied_to.is_some()
                            || o0.early_clobber
                            || o1.early_clobber
                            || o2.early_clobber
                            || o0.class != expected_class
                            || o1.class != expected_class
                            || o2.class != expected_class
                            || !is_expected_class
                                .get(o0.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            || !is_expected_class
                                .get(o1.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            || !is_expected_class
                                .get(o2.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                        {
                            return None;
                        }
                        Some((alu_operation, commutative, o0, o1, o2))
                    })
                };

                if let Some((alu_operation, commutative, o0, o1, dst_op)) = alu_candidate
                    && !(block_has_complementary_shifts
                        && matches!(
                            alu_operation,
                            ShiftedAluOp::BitwiseXor | ShiftedAluOp::BitwiseOr
                        ))
                {
                    // Try RHS first (required for non-commutative Subtract); try LHS for commutative ops.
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
                        let raw_pos = eligible_shift_pos[sh_idx];
                        if raw_pos == NO_POS {
                            continue;
                        }
                        let sh_pos = raw_pos as usize;
                        if deleted[sh_pos] {
                            continue;
                        }
                        let (dir, shift, src_op, sh_has_work, sh_has_obl, sh_id) = {
                            let sh_inst = &block.instructions[sh_pos];
                            let Some((dir, shift)) = shift_kind(sh_inst.kind) else {
                                continue;
                            };
                            (
                                dir,
                                shift,
                                sh_inst.operands[0],
                                !sh_inst.provenance.work.is_empty(),
                                sh_inst.provenance.has_any_obligations(),
                                sh_inst.id,
                            )
                        };
                        if origin_index.has_other(sh_id, sh_reg) {
                            continue;
                        }

                        let source_index = src_op.virtual_register.0 as usize;
                        let source_clobbered = if source_index < vreg_count {
                            last_write_pos[source_index] != NO_POS
                                && (last_write_pos[source_index] as usize) > sh_pos
                        } else {
                            true
                        };
                        let sh_has_work_or_obl = sh_has_work || sh_has_obl;
                        let barrier_blocked = (sh_has_work_or_obl
                            && last_barrier_pos.is_some_and(|position| position > sh_pos))
                            || (sh_has_obl
                                && last_work_pos.is_some_and(|position| position > sh_pos));
                        let settlement_blocked = !block_settlement_indices.is_empty()
                            && block_settlement_indices.iter().any(|&settle_index| {
                                settle_index == sh_pos
                                    || (sh_has_work_or_obl
                                        && settle_index > sh_pos
                                        && settle_index <= cand_index)
                            });
                        if source_clobbered || barrier_blocked || settlement_blocked {
                            continue;
                        }

                        let mut merged_prov = block.instructions[cand_index].provenance.clone();
                        merge_provenance(&mut merged_prov, &block.instructions[sh_pos].provenance);
                        if !merged_prov.work_settles_only_claimed_sites() {
                            continue;
                        }
                        let destination_instruction = &mut block.instructions[cand_index];
                        destination_instruction.kind = SelectedInstructionKind::ShiftedAluI64 {
                            op: alu_operation,
                            shift_kind: dir,
                            shift,
                        };
                        destination_instruction.constraint = add_key;
                        destination_instruction.operands[0] = SelectedOperand {
                            operand: 0,
                            ..other_op
                        };
                        destination_instruction.operands[1] = SelectedOperand {
                            operand: 1,
                            ..src_op
                        };
                        destination_instruction.operands[2] = SelectedOperand {
                            operand: 2,
                            ..dst_op
                        };
                        destination_instruction.implicit_uses = (implicit_uses.clone()).into();
                        destination_instruction.implicit_defs = (implicit_defs.clone()).into();
                        destination_instruction.clobbers = (clobbers.clone()).into();
                        destination_instruction.provenance = merged_prov;
                        deleted[sh_pos] = true;
                        uses[sh_idx] = 0;
                        eligible_shift_pos[sh_idx] = NO_POS;
                        block_changed = true;
                        any_fused = true;
                        break;
                    }
                }
            }

            let inst = &block.instructions[cand_index];
            if inst.operands.len() == 2
                && inst.operands[1].access == RegisterOperandAccess::Def
                && shift_kind(inst.kind).is_some()
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.clobbers.is_empty()
                && inst.provenance.edges.is_empty()
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[1].early_clobber
                && inst.operands[0].class == expected_class
                && inst.operands[1].class == expected_class
                && is_expected_class
                    .get(inst.operands[0].virtual_register.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && mem_inst_ids.binary_search(&inst.id).is_err()
            {
                let def_index = inst.operands[1].virtual_register.0 as usize;
                if def_index < vreg_count {
                    if eligible_shift_pos[def_index] == NO_POS {
                        touched_shifts.push(def_index);
                    }
                    eligible_shift_pos[def_index] = cand_index as u32;
                }
            }
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let reg_index = operand.virtual_register.0 as usize;
                    if reg_index < vreg_count {
                        if last_write_pos[reg_index] == NO_POS {
                            touched_writes.push(reg_index);
                        }
                        last_write_pos[reg_index] = cand_index as u32;
                    }
                }
            }
            if inst.kind.is_call_or_barrier()
                || inst.kind.effect().may_trap
                || inst.provenance.has_any_obligations()
            {
                last_barrier_pos = Some(cand_index);
            }
            if !inst.provenance.work.is_empty() {
                last_work_pos = Some(cand_index);
            }
        }

        for reg_index in touched_shifts.drain(..) {
            eligible_shift_pos[reg_index] = NO_POS;
        }
        for reg_index in touched_writes.drain(..) {
            last_write_pos[reg_index] = NO_POS;
        }

        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(instruction_count + 1);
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
            let mut reg_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[reg_index];
                reg_index += 1;
                keep
            });
        }
    }
    drop(contracts_ref);

    if any_fused {
        if !settlement_remaps.is_empty() {
            if settlement_remaps.len() > 1
                && !settlement_remaps.is_sorted_by_key(|(block_id, _)| *block_id)
            {
                settlement_remaps.sort_unstable_by_key(|(block_id, _)| *block_id);
            }
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            for settlement in &mut contracts.boundary_settlements {
                if let Ok(position) = settlement_remaps
                    .binary_search_by_key(&settlement.block, |(block_id, _)| *block_id)
                    && let Some(&mapped) = settlement_remaps[position]
                        .1
                        .get(settlement.instruction_index as usize)
                {
                    settlement.instruction_index = mapped;
                }
            }
        }
        if let Some(flags) = register_flags {
            selected_instructions::compaction::prune_dead_metadata_with_register_flags(
                function, flags,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata(function);
        }
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::fuse_shifted_alu;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedConstraintKeys,
        SelectedFunction, SelectedFunctionContracts, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator, ShiftDirection,
        ShiftedAluOp, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    fn build_fn(
        target: NativeTarget,
        shift_kind: SelectedInstructionKind,
        alu_kind: SelectedInstructionKind,
        shift_on_lhs: bool,
        extra_use: bool,
    ) -> (
        SelectedFunction,
        SelectedConstraintKeys,
        register_model::PreparedRegisterConstraintCatalog,
    ) {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let catalog = env.constraints().clone();
        let keys = env.selected_keys();
        let constraints = keys.clone();
        let gpr_class = super::row(&catalog, keys.copy_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let make_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let i0 = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(0),
            shift_kind,
            keys.copy_i64,
            &[VirtualRegisterId(1), VirtualRegisterId(2)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let alu_key = match alu_kind {
            SelectedInstructionKind::WrappingAddI64 => keys.add_i64,
            _ => keys.subtract_i64,
        };
        let alu_ops = if shift_on_lhs {
            [
                VirtualRegisterId(2),
                VirtualRegisterId(0),
                VirtualRegisterId(3),
            ]
        } else {
            [
                VirtualRegisterId(0),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
            ]
        };
        let i1 = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(1),
            alu_kind,
            alu_key,
            &alu_ops,
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let mut instructions = vec![i0, i1];
        let mut virtual_registers = vec![
            make_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            make_vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            make_vreg(
                2,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 1,
                },
            ),
            make_vreg(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 2,
                },
            ),
        ];
        let return_register = if extra_use {
            let i2 = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                &[
                    VirtualRegisterId(3),
                    VirtualRegisterId(2),
                    VirtualRegisterId(4),
                ],
                SelectedInstructionProvenance::default(),
                &catalog,
            )
            .unwrap();
            instructions.push(i2);
            virtual_registers.push(make_vreg(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 2,
                },
            ));
            VirtualRegisterId(4)
        } else {
            VirtualRegisterId(3)
        };
        let return_instruction = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(instructions.len() as u32),
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[return_register],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        };
        (function, constraints, catalog)
    }

    #[test]
    fn fuses_shifted_alu_on_aarch64_and_skips_lhs_sub_multi_use_and_x86_64() {
        // Positive 1: AArch64 commutative LHS shift (lsr #29) + eor -> ShiftedAluI64(Xor, RightUnsigned, 29).
        let (mut func, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        fuse_shifted_alu(&mut func, &constraints, &cat, None).unwrap();
        assert_eq!(func.blocks[0].instructions.len(), 1);
        let instruction = &func.blocks[0].instructions[0];
        assert_eq!(
            instruction.kind,
            SelectedInstructionKind::ShiftedAluI64 {
                op: ShiftedAluOp::BitwiseXor,
                shift_kind: ShiftDirection::RightUnsigned,
                shift: 29,
            }
        );
        assert_eq!(
            instruction.operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        assert_eq!(
            instruction.operands[1].virtual_register,
            VirtualRegisterId(1)
        );

        // Positive 2: AArch64 RHS shift (asr #7) + sub -> ShiftedAluI64(Subtract, RightSigned, 7).
        let (mut sub_rhs, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightI64Immediate { shift: 7 },
            SelectedInstructionKind::WrappingSubtractI64,
            false,
            false,
        );
        fuse_shifted_alu(&mut sub_rhs, &constraints, &cat, None).unwrap();
        assert_eq!(sub_rhs.blocks[0].instructions.len(), 1);
        assert_eq!(
            sub_rhs.blocks[0].instructions[0].kind,
            SelectedInstructionKind::ShiftedAluI64 {
                op: ShiftedAluOp::Subtract,
                shift_kind: ShiftDirection::RightSigned,
                shift: 7,
            }
        );

        // Negative 1: non-commutative LHS shift into Subtract must NOT fuse.
        let (mut sub_lhs, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
            SelectedInstructionKind::WrappingSubtractI64,
            true,
            false,
        );
        fuse_shifted_alu(&mut sub_lhs, &constraints, &cat, None).unwrap();
        assert_eq!(sub_lhs.blocks[0].instructions.len(), 2);

        // Negative 2: multi-use shift must NOT fuse.
        let (mut multi, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 8 },
            SelectedInstructionKind::BitwiseOrI64,
            false,
            true,
        );
        fuse_shifted_alu(&mut multi, &constraints, &cat, None).unwrap();
        assert_eq!(multi.blocks[0].instructions.len(), 3);

        // Negative 3: x86-64 must NOT fuse.
        let (mut x64, constraints, cat) = build_fn(
            NativeTarget::linux_x64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            false,
            false,
        );
        fuse_shifted_alu(&mut x64, &constraints, &cat, None).unwrap();
        assert_eq!(x64.blocks[0].instructions.len(), 2);
    }

    #[test]
    fn skips_entry_defined_and_spill_address_shift_destinations() {
        // Negative 4: entry-defined shift destination has 2 defs (entry + shift) and must NOT fuse.
        let (mut entry_dst, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        entry_dst.virtual_registers[2].origin = VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(9).unwrap(),
            parameter_index: 2,
        };
        fuse_shifted_alu(&mut entry_dst, &constraints, &cat, None).unwrap();
        assert_eq!(entry_dst.blocks[0].instructions.len(), 2);

        // Negative 5: shift destination referenced by SpillAddress must NOT fuse.
        let (mut spill_dst, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        let template = spill_dst.virtual_registers[2].clone();
        let next_id = VirtualRegisterId(spill_dst.virtual_registers.len() as u32);
        spill_dst.virtual_registers.push(VirtualRegister {
            id: next_id,
            origin: VirtualRegisterOrigin::SpillAddress {
                instruction: SelectedInstructionId(0),
                register: VirtualRegisterId(2),
            },
            ..template
        });
        fuse_shifted_alu(&mut spill_dst, &constraints, &cat, None).unwrap();
        assert_eq!(spill_dst.blocks[0].instructions.len(), 2);
    }

    #[test]
    fn preserves_inlined_obligations_and_saturates_matching_work_settlements() {
        let (mut func, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        let op1 = semantic_vocabulary::OperationId::new(1).unwrap();
        let shift_prov = &mut func.blocks[0].instructions[0].provenance;
        shift_prov.operations.push(op1);
        shift_prov
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                units: 2,
            });
        shift_prov.push_inlined_obligation(
            MachineId::new(7).unwrap(),
            semantic_vocabulary::ObligationId::new(11).unwrap(),
        );
        let alu_prov = &mut func.blocks[0].instructions[1].provenance;
        alu_prov.operations.push(op1);
        alu_prov
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                units: 3,
            });
        alu_prov.push_inlined_obligation(
            MachineId::new(8).unwrap(),
            semantic_vocabulary::ObligationId::new(12).unwrap(),
        );

        fuse_shifted_alu(&mut func, &constraints, &cat, None).unwrap();
        assert_eq!(func.blocks[0].instructions.len(), 1);
        let fused = &func.blocks[0].instructions[0];
        assert!(fused.provenance.work_settles_only_claimed_sites());
        assert_eq!(fused.provenance.work.len(), 1);
        assert_eq!(fused.provenance.work[0].units, 5);
        assert_eq!(
            fused.provenance.inlined_obligations(),
            &[
                (
                    MachineId::new(8).unwrap(),
                    semantic_vocabulary::ObligationId::new(12).unwrap()
                ),
                (
                    MachineId::new(7).unwrap(),
                    semantic_vocabulary::ObligationId::new(11).unwrap()
                ),
            ]
        );
    }

    #[test]
    fn blocks_fusion_across_traps_obligations_work_settlements_and_unclaimed_sites() {
        let make_with_middle = |middle: selected_instructions::SelectedInstruction| {
            let (mut func, constraints, cat) = build_fn(
                NativeTarget::macos_arm64(),
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
                SelectedInstructionKind::BitwiseXorI64,
                true,
                false,
            );
            let next_vreg = VirtualRegisterId(func.virtual_registers.len() as u32);
            let template = func.virtual_registers[0].clone();
            Arc::make_mut(&mut func.contracts)
                .virtual_registers
                .push(VirtualRegister {
                    id: next_vreg,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: middle.id,
                        operand: 1,
                    },
                    ..template
                });
            func.blocks[0].instructions.insert(1, middle);
            (func, constraints, cat)
        };

        // 1. Shift with inlined obligation must not cross trapping ExactRemainderI64.
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
                .unwrap();
        let cat = env.constraints().clone();
        let keys = env.selected_keys();
        let gpr_class = super::row(&cat, keys.copy_i64).unwrap().operands[0].class;
        let trap_mid = selected_instructions::SelectedInstruction {
            id: SelectedInstructionId(99),
            kind: SelectedInstructionKind::ExactRemainderI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            constraint: keys.add_i64,
            operands: (vec![
                selected_instructions::SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: register_model::RegisterOperandAccess::Use,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                selected_instructions::SelectedOperand {
                    operand: 1,
                    virtual_register: VirtualRegisterId(1),
                    access: register_model::RegisterOperandAccess::Use,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                selected_instructions::SelectedOperand {
                    operand: 2,
                    virtual_register: VirtualRegisterId(4),
                    access: register_model::RegisterOperandAccess::Def,
                    class: gpr_class,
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
        let (mut trap_fn, constraints, cat) = make_with_middle(trap_mid);
        trap_fn.blocks[0].instructions[0]
            .provenance
            .push_inlined_obligation(
                MachineId::new(7).unwrap(),
                semantic_vocabulary::ObligationId::new(11).unwrap(),
            );
        fuse_shifted_alu(&mut trap_fn, &constraints, &cat, None).unwrap();
        assert_eq!(trap_fn.blocks[0].instructions.len(), 3);

        // 2. Shift with inlined obligation must not cross intervening work-bearing instruction.
        let op2 = semantic_vocabulary::OperationId::new(2).unwrap();
        let mut work_prov = SelectedInstructionProvenance::default();
        work_prov.operations.push(op2);
        work_prov
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op2),
                units: 1,
            });
        let work_mid = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(99),
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[VirtualRegisterId(0), VirtualRegisterId(4)],
            work_prov,
            &cat,
        )
        .unwrap();
        let (mut work_fn, constraints, cat) = make_with_middle(work_mid);
        work_fn.blocks[0].instructions[0]
            .provenance
            .push_inlined_obligation(
                MachineId::new(7).unwrap(),
                semantic_vocabulary::ObligationId::new(11).unwrap(),
            );
        fuse_shifted_alu(&mut work_fn, &constraints, &cat, None).unwrap();
        assert_eq!(work_fn.blocks[0].instructions.len(), 3);

        // 3. Shift anchored by a boundary settlement must not be deleted.
        let (mut settled_fn, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        Arc::make_mut(&mut settled_fn.contracts)
            .boundary_settlements
            .push(selected_instructions::SelectedBoundarySettlement {
                block: SelectedBlockId(0),
                instruction_index: 0,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: EdgeId::new(10).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            });
        fuse_shifted_alu(&mut settled_fn, &constraints, &cat, None).unwrap();
        assert_eq!(settled_fn.blocks[0].instructions.len(), 2);

        // 4. Unclaimed work settlement site blocks fusion.
        let (mut unclaimed_fn, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        unclaimed_fn.blocks[0].instructions[0].provenance.work.push(
            operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(
                    semantic_vocabulary::OperationId::new(99).unwrap(),
                ),
                units: 1,
            },
        );
        fuse_shifted_alu(&mut unclaimed_fn, &constraints, &cat, None).unwrap();
        assert_eq!(unclaimed_fn.blocks[0].instructions.len(), 2);
    }

    #[test]
    fn fuse_shifted_alu_preserves_provenance_values_and_rejects_early_clobber() {
        let (mut func, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        let shift_val = ValueId::new(77).unwrap();
        func.blocks[0].instructions[0]
            .provenance
            .values
            .push(shift_val);
        fuse_shifted_alu(&mut func, &constraints, &cat, None).unwrap();
        assert_eq!(func.blocks[0].instructions.len(), 1);
        assert!(matches!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::ShiftedAluI64 {
                op: ShiftedAluOp::BitwiseXor,
                shift_kind: ShiftDirection::RightUnsigned,
                shift: 29,
            }
        ));
        assert!(
            func.blocks[0].instructions[0]
                .provenance
                .values
                .contains(&shift_val),
            "deleted shift provenance.values must be preserved on fused ShiftedAluI64"
        );

        let (mut early_clobber_fn, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        early_clobber_fn.blocks[0].instructions[0].operands[1].early_clobber = true;
        fuse_shifted_alu(&mut early_clobber_fn, &constraints, &cat, None).unwrap();
        assert_eq!(
            early_clobber_fn.blocks[0].instructions.len(),
            2,
            "shift with early_clobber operand must not fuse"
        );
    }

    #[test]
    fn preserves_complementary_shift_pairs_in_xor_trees_and_fuses_unpaired_xor_shifts() {
        // Positive: SHA-256 sigma0-like 5-way XOR tree on v0 with (v0 >> 7)/(v0 << 25)
        // and (v0 >> 18)/(v0 << 14) plus unpaired (v0 >> 3). All XORs stay unfused so
        // N05 widths_and_rotates can collapse both complementary pairs into RotateRight.
        let (mut xor_tree_fn, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 7 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        let copy_key = constraints.copy_i64;
        let xor_key = constraints.subtract_i64;
        let gpr_class = super::row(&cat, copy_key).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let make_scratch = |id: u32, inst_id: u32| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let make_shift = |inst_id: u32, kind, src: u32, dst: u32| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(inst_id),
                kind,
                copy_key,
                &[VirtualRegisterId(src), VirtualRegisterId(dst)],
                SelectedInstructionProvenance::default(),
                &cat,
            )
            .unwrap()
        };
        let make_xor = |inst_id: u32, lhs: u32, rhs: u32, dst: u32| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(inst_id),
                SelectedInstructionKind::BitwiseXorI64,
                xor_key,
                &[
                    VirtualRegisterId(lhs),
                    VirtualRegisterId(rhs),
                    VirtualRegisterId(dst),
                ],
                SelectedInstructionProvenance::default(),
                &cat,
            )
            .unwrap()
        };
        // Rewrite block 0 to hold:
        //   v2 = v0 >> 7, v3 = v0 >> 18, v4 = v0 >> 3, v5 = v0 << 25, v6 = v0 << 14
        //   v7 = v2 ^ v3, v8 = v7 ^ v4, v9 = v8 ^ v5, v10 = v9 ^ v6
        let tree_instructions = vec![
            make_shift(
                0,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 7 },
                0,
                2,
            ),
            make_shift(
                1,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 18 },
                0,
                3,
            ),
            make_shift(
                2,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 3 },
                0,
                4,
            ),
            make_shift(
                3,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 25 },
                0,
                5,
            ),
            make_shift(
                4,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 14 },
                0,
                6,
            ),
            make_xor(5, 2, 3, 7),
            make_xor(6, 7, 4, 8),
            make_xor(7, 8, 5, 9),
            make_xor(8, 9, 6, 10),
        ];
        let mut tree_vregs = xor_tree_fn.virtual_registers[..2].to_vec();
        for id in 2..=10u32 {
            tree_vregs.push(make_scratch(id, id - 2));
        }
        let contracts = std::sync::Arc::make_mut(&mut xor_tree_fn.contracts);
        contracts.virtual_registers = tree_vregs;
        xor_tree_fn.blocks[0].instructions = tree_instructions;
        let expected_len = xor_tree_fn.blocks[0].instructions.len();
        fuse_shifted_alu(&mut xor_tree_fn, &constraints, &cat, None).unwrap();
        assert_eq!(
            xor_tree_fn.blocks[0].instructions.len(),
            expected_len,
            "complementary shift pairs in XOR tree must remain unfused for N05 rotate folding"
        );
        assert!(
            xor_tree_fn.blocks[0].instructions.iter().all(|inst| {
                !matches!(inst.kind, SelectedInstructionKind::ShiftedAluI64 { .. })
            })
        );

        // Negative control: unpaired `(v1 >> 3) ^ v0` still fuses into ShiftedAluI64.
        let (mut unpaired_fn, constraints, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 3 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        fuse_shifted_alu(&mut unpaired_fn, &constraints, &cat, None).unwrap();
        assert_eq!(unpaired_fn.blocks[0].instructions.len(), 1);
        assert!(matches!(
            unpaired_fn.blocks[0].instructions[0].kind,
            SelectedInstructionKind::ShiftedAluI64 {
                op: ShiftedAluOp::BitwiseXor,
                shift_kind: ShiftDirection::RightUnsigned,
                shift: 3,
            }
        ));
    }
}
