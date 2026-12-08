//! Fuse same-block single-use 64-bit immediate shifts into following 64-bit ALU
//! instructions on AArch64 (`add`/`sub`/`and`/`orr`/`eor rd, rn, rm, lsl/lsr/asr #shift`).

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::constraints::row;
use register_model::{PreparedRegisterConstraintCatalog, RegisterOperandAccess};
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedOperand,
    SelectedSelectionConstraints, ShiftDirection, ShiftedAluOp, terminator_instruction,
    terminator_successors,
};

fn merge_provenance(
    target: &mut SelectedInstructionProvenance,
    mut extra: SelectedInstructionProvenanceData,
) {
    if extra.operations.is_empty()
        && extra.edges.is_empty()
        && extra.work.is_empty()
        && extra.obligations.is_empty()
    {
        return;
    }
    let mut data = target.clone().into_data();
    data.operations.append(&mut extra.operations);
    data.operations.sort_unstable();
    data.operations.dedup();
    data.edges.append(&mut extra.edges);
    data.edges.sort_unstable();
    data.edges.dedup();
    data.work.append(&mut extra.work);
    data.work.sort_unstable();
    data.work.dedup();
    data.obligations.append(&mut extra.obligations);
    data.obligations.sort_unstable();
    data.obligations.dedup();
    *target = SelectedInstructionProvenance::from_data(data);
}

fn alu_kind(kind: SelectedInstructionKind) -> Option<(ShiftedAluOp, bool)> {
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
    match kind {
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } if (1..=63).contains(&shift) => {
            Some((ShiftDirection::Left, shift))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } if (1..=63).contains(&shift) => {
            Some((ShiftDirection::RightUnsigned, shift))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } if (1..=63).contains(&shift) => {
            Some((ShiftDirection::RightSigned, shift))
        }
        _ => None,
    }
}

/// Fuse same-block single-use `Shift{Left,RightU,RightI}64Immediate` instructions
/// into a following `Add`/`Subtract`/`Bitwise{And,Or,Xor}` on AArch64 (gated on
/// `constraints.keys.multiply_add_i64.is_some()` so x86-64 is never rewritten).
/// Runs after `fuse_rotate_right` so complementary shift pairs still collapse
/// into `RotateRightI64Immediate` first.
pub(crate) fn fuse_shifted_alu(
    function: &mut SelectedFunction,
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    if constraints.keys.multiply_add_i64.is_none() {
        return Ok(());
    }
    let add_key = constraints.keys.add_i64;
    let add_row = row(catalog, add_key)?;
    if add_row.operands.len() != 3
        || add_row.operands[0].access != RegisterOperandAccess::Use
        || add_row.operands[1].access != RegisterOperandAccess::Use
        || add_row.operands[2].access != RegisterOperandAccess::Def
        || add_row
            .operands
            .iter()
            .any(|op| op.fixed_view.is_some() || op.tied_to.is_some())
        || !add_row.implicit_uses.is_empty()
        || !add_row.implicit_defs.is_empty()
    {
        return Ok(());
    }
    let expected_class = add_row.operands[0].class;
    if add_row.operands.iter().any(|op| op.class != expected_class) {
        return Ok(());
    }
    let implicit_uses = add_row.implicit_uses.clone();
    let implicit_defs = add_row.implicit_defs.clone();
    let clobbers = add_row.clobbers.clone();

    let has_shift = function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|inst| shift_kind(inst.kind).is_some())
    });
    if !has_shift {
        return Ok(());
    }

    let vreg_count = function.virtual_registers.len();
    let mut defs = vec![0u32; vreg_count];
    let mut uses = vec![0u32; vreg_count];
    let mut pinned_or_tied: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.entry_fixed_view.is_some())
        .collect();
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();

    let record_ops = |ops: &[SelectedOperand],
                      defs: &mut [u32],
                      uses: &mut [u32],
                      pinned_or_tied: &mut [bool]| {
        for op in ops {
            let idx = op.virtual_register.0 as usize;
            if idx >= defs.len() {
                continue;
            }
            if op.fixed_view.is_some() || op.tied_to.is_some() {
                pinned_or_tied[idx] = true;
            }
            match op.access {
                RegisterOperandAccess::Use => {
                    uses[idx] = uses[idx].saturating_add(1);
                }
                RegisterOperandAccess::Def => {
                    defs[idx] = defs[idx].saturating_add(1);
                }
                RegisterOperandAccess::UseDef => {
                    defs[idx] = defs[idx].saturating_add(1);
                    uses[idx] = uses[idx].saturating_add(1);
                    pinned_or_tied[idx] = true;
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
        for succ in terminator_successors(&block.terminator) {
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
                    _ => {}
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
                        _ => {}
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
    mem_inst_ids.sort_unstable();
    let has_settlements = !function.boundary_settlements.is_empty();
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut any_fused = false;

    for block in function.blocks.iter_mut() {
        let len = block.instructions.len();
        if len < 2 {
            continue;
        }
        let mut deleted = vec![false; len];
        let mut block_changed = false;

        for k in 1..len {
            if deleted[k] {
                continue;
            }
            let (op, commutative, o0, o1, dst_op) = {
                let cand = &block.instructions[k];
                let Some((op, commutative)) = alu_kind(cand.kind) else {
                    continue;
                };
                if cand.operands.len() != 3
                    || !cand.implicit_uses.is_empty()
                    || !cand.implicit_defs.is_empty()
                    || cand.clobbers != clobbers
                    || mem_inst_ids.binary_search(&cand.id).is_ok()
                {
                    continue;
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
                    continue;
                }
                (op, commutative, o0, o1, o2)
            };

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

                // Locate the single-use immediate shift earlier in this block.
                let mut found: Option<(usize, ShiftDirection, u8, SelectedOperand, bool)> = None;
                for p in (0..k).rev() {
                    if deleted[p] {
                        continue;
                    }
                    let inst = &block.instructions[p];
                    if inst.operands.len() == 2
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[1].virtual_register == sh_reg
                    {
                        if let Some((dir, shift)) = shift_kind(inst.kind)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.clobbers.is_empty()
                            && inst.provenance.edges.is_empty()
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && is_expected_class
                                .get(inst.operands[0].virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            && mem_inst_ids.binary_search(&inst.id).is_err()
                        {
                            let has_work_or_obl = !inst.provenance.work.is_empty()
                                || !inst.provenance.obligations.is_empty();
                            found = Some((p, dir, shift, inst.operands[0], has_work_or_obl));
                        }
                        break;
                    }
                }
                let Some((sh_pos, dir, shift, src_op, sh_has_work_or_obl)) = found else {
                    continue;
                };

                let src_reg = src_op.virtual_register;
                let mut blocked = false;
                for m in (sh_pos + 1)..k {
                    if deleted[m] {
                        continue;
                    }
                    let mid = &block.instructions[m];
                    let writes_src = mid.operands.iter().any(|op| {
                        matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) && op.virtual_register == src_reg
                    });
                    if writes_src {
                        blocked = true;
                        break;
                    }
                    let is_call_barrier = mid.kind.call_target().is_some()
                        || matches!(
                            mid.kind,
                            SelectedInstructionKind::NormalizedForeignCall { .. }
                                | SelectedInstructionKind::AtomicFence
                                | SelectedInstructionKind::Crash
                        );
                    if sh_has_work_or_obl && is_call_barrier {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    continue;
                }

                let sh_prov = block.instructions[sh_pos].provenance.clone().into_data();
                let dst_inst = &mut block.instructions[k];
                dst_inst.kind = SelectedInstructionKind::ShiftedAluI64 {
                    op,
                    shift_kind: dir,
                    shift,
                };
                dst_inst.constraint = add_key;
                dst_inst.operands = vec![
                    SelectedOperand {
                        operand: 0,
                        ..other_op
                    },
                    SelectedOperand {
                        operand: 1,
                        ..src_op
                    },
                    SelectedOperand {
                        operand: 2,
                        ..dst_op
                    },
                ];
                dst_inst.implicit_uses = implicit_uses.clone();
                dst_inst.implicit_defs = implicit_defs.clone();
                dst_inst.clobbers = clobbers.clone();
                merge_provenance(&mut dst_inst.provenance, sh_prov);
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

    if any_fused {
        if !settlement_remaps.is_empty() {
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            for settlement in &mut contracts.boundary_settlements {
                if let Some((_, prefix)) = settlement_remaps
                    .iter()
                    .find(|(block_id, _)| *block_id == settlement.block)
                    && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
                {
                    settlement.instruction_index = mapped;
                }
            }
        }
        selected_instructions::compaction::prune_dead_metadata(function);
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::fuse_shifted_alu;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedSelectionConstraints, SelectedTerminator,
        ShiftDirection, ShiftedAluOp, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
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
        SelectedSelectionConstraints,
        register_model::PreparedRegisterConstraintCatalog,
    ) {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let catalog = env.constraints().clone();
        let keys = env.selected_keys();
        let constraints = SelectedSelectionConstraints {
            keys: keys.clone(),
            fixed_inputs: Vec::new(),
        };
        let gpr_class = super::row(&catalog, keys.copy_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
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
            v(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            v(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            v(
                2,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 1,
                },
            ),
            v(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 2,
                },
            ),
        ];
        let ret_reg = if extra_use {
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
            virtual_registers.push(v(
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
        let ret = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(instructions.len() as u32),
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[ret_reg],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let func = SelectedFunction {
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
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        };
        (func, constraints, catalog)
    }

    #[test]
    fn fuses_shifted_alu_on_aarch64_and_skips_lhs_sub_multi_use_and_x86_64() {
        // Positive 1: AArch64 commutative LHS shift (lsr #29) + eor -> ShiftedAluI64(Xor, RightUnsigned, 29).
        let (mut func, c, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            true,
            false,
        );
        fuse_shifted_alu(&mut func, &c, &cat).unwrap();
        assert_eq!(func.blocks[0].instructions.len(), 1);
        let inst = &func.blocks[0].instructions[0];
        assert_eq!(
            inst.kind,
            SelectedInstructionKind::ShiftedAluI64 {
                op: ShiftedAluOp::BitwiseXor,
                shift_kind: ShiftDirection::RightUnsigned,
                shift: 29,
            }
        );
        assert_eq!(inst.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(inst.operands[1].virtual_register, VirtualRegisterId(1));

        // Positive 2: AArch64 RHS shift (asr #7) + sub -> ShiftedAluI64(Subtract, RightSigned, 7).
        let (mut sub_rhs, c, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftRightI64Immediate { shift: 7 },
            SelectedInstructionKind::WrappingSubtractI64,
            false,
            false,
        );
        fuse_shifted_alu(&mut sub_rhs, &c, &cat).unwrap();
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
        let (mut sub_lhs, c, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
            SelectedInstructionKind::WrappingSubtractI64,
            true,
            false,
        );
        fuse_shifted_alu(&mut sub_lhs, &c, &cat).unwrap();
        assert_eq!(sub_lhs.blocks[0].instructions.len(), 2);

        // Negative 2: multi-use shift must NOT fuse.
        let (mut multi, c, cat) = build_fn(
            NativeTarget::macos_arm64(),
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 8 },
            SelectedInstructionKind::BitwiseOrI64,
            false,
            true,
        );
        fuse_shifted_alu(&mut multi, &c, &cat).unwrap();
        assert_eq!(multi.blocks[0].instructions.len(), 3);

        // Negative 3: x86-64 must NOT fuse.
        let (mut x64, c, cat) = build_fn(
            NativeTarget::linux_x64(),
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 29 },
            SelectedInstructionKind::BitwiseXorI64,
            false,
            false,
        );
        fuse_shifted_alu(&mut x64, &c, &cat).unwrap();
        assert_eq!(x64.blocks[0].instructions.len(), 2);
    }
}
