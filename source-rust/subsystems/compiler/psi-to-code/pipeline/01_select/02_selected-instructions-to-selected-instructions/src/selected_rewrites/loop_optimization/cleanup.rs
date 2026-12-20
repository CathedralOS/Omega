// Overflow-free remaining-count guard and 256-bit steady-state loop emission
// ahead of the original 128-bit cleanup tail.
//
// CFG transformation:
//   Before: preheader -> orig_header -> orig_body -> orig_header
//                                   \-> orig_exit
//   After:  preheader -> wide_guard -> wide_body -> wide_guard
//                                  \-> orig_header (exact 0..1 iteration cleanup tail)
//
// Overflow safety:
// - Runtime bound: `wide_guard` checks `index < bound` first (`>=` jumps to
//   `orig_header`), then in `wide_remaining_check` computes `rem = bound - index`
//   (guaranteed non-underflowing because `index < bound`) and branches to
//   `wide_body` iff `rem >= 2 * step` (otherwise to `orig_header`).
// - Constant bound `limit >= 2 * step`: `wide_guard` compares `index <= limit - 2 * step`
//   via `index < (limit - 2 * step + 1)` (or `limit - 2 * step` when exact),
//   never overflowing `u64`.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterOperandAccess};
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccess, SelectedOperand, SelectedSuccessor, SelectedTerminator, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};

use super::counted_loop::{CountedVectorLoop, LoopBound, block_index};
use super::widening::{WidenedOpRole, WideningPlan};

fn packed_vec256_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).expect("u256 integer type"))
}

fn packed_vec128_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 integer type"))
}

fn u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"))
}

/// Emit the widened 256-bit steady-state loop ahead of the original 128-bit
/// loop (which serves as the exact odd-count cleanup tail). Returns `true`
/// when the function was rewritten.
pub(crate) fn emit_widened_contiguous32_loop(
    function: &mut SelectedFunction,
    candidate: &CountedVectorLoop,
    plan: &WideningPlan,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    let Some(wide_step) = candidate.step.checked_mul(2) else {
        return false;
    };
    let Some(preheader_index) = block_index(function, candidate.preheader_block) else {
        return false;
    };
    let Some(header_index) = block_index(function, candidate.header_block) else {
        return false;
    };
    let Some(body_index) = block_index(function, candidate.body_block) else {
        return false;
    };

    let header_origin = function.blocks[header_index].origin;
    let body_origin = function.blocks[body_index].origin;
    let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader_index].terminator
    else {
        return false;
    };
    let preheader_jump_successor = successor.clone();

    let mut next_instruction_id = next_inst_id(function);
    let mut next_block_raw = next_block_id(function);

    let wide_guard_id = SelectedBlockId(next_block_raw);
    next_block_raw += 1;
    let wide_rem_id = matches!(candidate.bound, LoopBound::Runtime(_)).then(|| {
        let id = SelectedBlockId(next_block_raw);
        next_block_raw += 1;
        id
    });
    let wide_body_id = SelectedBlockId(next_block_raw);

    let edge_to = |block: SelectedBlockId| SelectedSuccessor {
        block,
        ..preheader_jump_successor.clone()
    };

    // Build wide body instructions and map each 128-bit body vector def to a
    // fresh 256-bit virtual register. For `Independent16` 2D strided-row ops,
    // compute `iv_next = iv + step` once and pack/unpack row pairs via
    // `PackedInsertHigh128Of256Reg` / `PackedExtract{Low,High}128Of256Reg`.
    let original_body_instructions = function.blocks[body_index].instructions.clone();
    let mut vreg_map: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut wide_body_instructions = Vec::with_capacity(original_body_instructions.len() * 3);
    let mut wide_memory_accesses: Vec<SelectedMemoryAccess> = Vec::new();

    let strided_second_iv = if plan.independent16_loads > 0 || plan.independent16_stores > 0 {
        let Ok(step_offset) = i32::try_from(candidate.step) else {
            return false;
        };
        let Some(add_row) = environment.constraint(keys.add_i64_immediate) else {
            return false;
        };
        let Some(iv_class) = add_row.operands.get(1).map(|operand| operand.class) else {
            return false;
        };
        let iv_next_inst_id = SelectedInstructionId(next_instruction_id);
        let iv_next_vreg =
            push_virtual_register(function, iv_class, u64_scalar_type(), iv_next_inst_id, 1);
        let Some(iv_next_inst) = build_instruction(
            &mut next_instruction_id,
            SelectedInstructionKind::WrappingAddI64Immediate {
                offset: step_offset,
            },
            keys.add_i64_immediate,
            &[candidate.induction_variable, iv_next_vreg],
            environment,
            SelectedInstructionProvenance::default(),
        ) else {
            return false;
        };
        wide_body_instructions.push(iv_next_inst);
        Some(iv_next_vreg)
    } else {
        None
    };

    for &(position, spec) in &plan.body_specs {
        let original = &original_body_instructions[position];
        if spec.role == WidenedOpRole::StridedLoad {
            let Some(second_iv) = strided_second_iv else {
                return false;
            };
            let Some(insert_key) = keys.packed_insert_high_128_of_256_reg else {
                return false;
            };
            let Some(load_row) = environment.constraint(original.constraint) else {
                return false;
            };
            let Some(insert_row) = environment.constraint(insert_key) else {
                return false;
            };
            let [base_op, _idx_op, dst_op] = original.operands.as_slice() else {
                return false;
            };
            let row0_id = SelectedInstructionId(next_instruction_id);
            let row0_vreg = push_virtual_register(
                function,
                load_row.operands[2].class,
                packed_vec128_scalar_type(),
                row0_id,
                2,
            );
            let Some(load0) = build_instruction(
                &mut next_instruction_id,
                original.kind,
                original.constraint,
                &[
                    base_op.virtual_register,
                    candidate.induction_variable,
                    row0_vreg,
                ],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            let row1_id = SelectedInstructionId(next_instruction_id);
            let row1_vreg = push_virtual_register(
                function,
                load_row.operands[2].class,
                packed_vec128_scalar_type(),
                row1_id,
                2,
            );
            let Some(load1) = build_instruction(
                &mut next_instruction_id,
                original.kind,
                original.constraint,
                &[base_op.virtual_register, second_iv, row1_vreg],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            let insert_id = SelectedInstructionId(next_instruction_id);
            let paired_vreg = push_virtual_register(
                function,
                insert_row.operands[2].class,
                packed_vec256_scalar_type(),
                insert_id,
                2,
            );
            let Some(insert_inst) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::PackedInsertHigh128Of256Reg,
                insert_key,
                &[row0_vreg, row1_vreg, paired_vreg],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            if let Some(existing_access) = function
                .memory_accesses
                .iter()
                .find(|access| access.instruction == original.id)
                .cloned()
            {
                wide_memory_accesses.push(SelectedMemoryAccess {
                    instruction: row0_id,
                    ..existing_access.clone()
                });
                wide_memory_accesses.push(SelectedMemoryAccess {
                    instruction: row1_id,
                    ..existing_access
                });
            }
            vreg_map.push((dst_op.virtual_register, paired_vreg));
            wide_body_instructions.push(load0);
            wide_body_instructions.push(load1);
            wide_body_instructions.push(insert_inst);
            continue;
        }
        if spec.role == WidenedOpRole::StridedStore {
            let Some(second_iv) = strided_second_iv else {
                return false;
            };
            let Some(extract_key) = keys.packed_extract_128_of_256_reg else {
                return false;
            };
            let Some(extract_row) = environment.constraint(extract_key) else {
                return false;
            };
            let [base_op, _idx_op, val_op] = original.operands.as_slice() else {
                return false;
            };
            let Some(val_ymm) = lookup_mapped(&vreg_map, val_op.virtual_register) else {
                return false;
            };
            let lo_id = SelectedInstructionId(next_instruction_id);
            let lo_vreg = push_virtual_register(
                function,
                extract_row.operands[1].class,
                packed_vec128_scalar_type(),
                lo_id,
                1,
            );
            let Some(extract_lo) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::PackedExtractLow128Of256Reg,
                extract_key,
                &[val_ymm, lo_vreg],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            let hi_id = SelectedInstructionId(next_instruction_id);
            let hi_vreg = push_virtual_register(
                function,
                extract_row.operands[1].class,
                packed_vec128_scalar_type(),
                hi_id,
                1,
            );
            let Some(extract_hi) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::PackedExtractHigh128Of256Reg,
                extract_key,
                &[val_ymm, hi_vreg],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            let store0_id = SelectedInstructionId(next_instruction_id);
            let Some(store0) = build_instruction(
                &mut next_instruction_id,
                original.kind,
                original.constraint,
                &[
                    base_op.virtual_register,
                    candidate.induction_variable,
                    lo_vreg,
                ],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            let store1_id = SelectedInstructionId(next_instruction_id);
            let Some(store1) = build_instruction(
                &mut next_instruction_id,
                original.kind,
                original.constraint,
                &[base_op.virtual_register, second_iv, hi_vreg],
                environment,
                original.provenance.clone(),
            ) else {
                return false;
            };
            if let Some(existing_access) = function
                .memory_accesses
                .iter()
                .find(|access| access.instruction == original.id)
                .cloned()
            {
                wide_memory_accesses.push(SelectedMemoryAccess {
                    instruction: store0_id,
                    ..existing_access.clone()
                });
                wide_memory_accesses.push(SelectedMemoryAccess {
                    instruction: store1_id,
                    ..existing_access
                });
            }
            wide_body_instructions.push(extract_lo);
            wide_body_instructions.push(extract_hi);
            wide_body_instructions.push(store0);
            wide_body_instructions.push(store1);
            continue;
        }

        let Some(constraint_row) = environment.constraint(spec.constraint_key) else {
            return false;
        };
        let inst_id = SelectedInstructionId(next_instruction_id);
        next_instruction_id += 1;

        let mut operands = Vec::with_capacity(original.operands.len());
        for (operand_position, (orig_operand, row_operand)) in original
            .operands
            .iter()
            .zip(constraint_row.operands.iter())
            .enumerate()
        {
            let vreg = match orig_operand.access {
                RegisterOperandAccess::Def => {
                    let fresh_vreg = push_virtual_register(
                        function,
                        row_operand.class,
                        packed_vec256_scalar_type(),
                        inst_id,
                        operand_position as u16,
                    );
                    vreg_map.push((orig_operand.virtual_register, fresh_vreg));
                    fresh_vreg
                }
                RegisterOperandAccess::Use => {
                    lookup_mapped(&vreg_map, orig_operand.virtual_register)
                        .unwrap_or(orig_operand.virtual_register)
                }
                RegisterOperandAccess::UseDef => {
                    lookup_mapped(&vreg_map, orig_operand.virtual_register)
                        .unwrap_or(orig_operand.virtual_register)
                }
            };
            operands.push(SelectedOperand {
                operand: orig_operand.operand,
                virtual_register: vreg,
                access: row_operand.access,
                class: row_operand.class,
                fixed_view: row_operand.fixed_view,
                tied_to: row_operand.tied_to,
                early_clobber: row_operand.early_clobber,
            });
        }

        if matches!(
            spec.role,
            WidenedOpRole::ContiguousLoad | WidenedOpRole::ContiguousStore
        ) && let Some(existing_access) = function
            .memory_accesses
            .iter()
            .find(|access| access.instruction == original.id)
            .cloned()
        {
            wide_memory_accesses.push(SelectedMemoryAccess {
                instruction: inst_id,
                byte_count: existing_access.byte_count.saturating_mul(2),
                ..existing_access
            });
        }

        wide_body_instructions.push(SelectedInstruction {
            id: inst_id,
            kind: spec.kind_256,
            constraint: spec.constraint_key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: original.provenance.clone(),
        });
    }

    // Emit the widened induction-variable step (`iv = iv + 2 * step`).
    let Ok(wide_step_offset) = i32::try_from(wide_step) else {
        return false;
    };
    let orig_step_inst = &original_body_instructions[candidate.step_instruction_index];
    let Some(wide_step_inst) = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::WrappingAddI64Immediate {
            offset: wide_step_offset,
        },
        keys.add_i64_immediate,
        &[candidate.induction_variable, candidate.induction_variable],
        environment,
        orig_step_inst.provenance.clone(),
    ) else {
        return false;
    };
    wide_body_instructions.push(wide_step_inst);

    let Some(wide_body_jump) = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::Jump,
        keys.jump,
        &[],
        environment,
        SelectedInstructionProvenance::default(),
    ) else {
        return false;
    };

    let wide_body_block = SelectedBlock {
        id: wide_body_id,
        origin: body_origin,
        instructions: wide_body_instructions,
        terminator: SelectedTerminator::Jump {
            instruction: wide_body_jump,
            successor: edge_to(wide_guard_id),
        },
    };

    // Build overflow-free guard block(s).
    let mut new_blocks = Vec::with_capacity(3);
    match candidate.bound {
        LoopBound::Constant(limit) => {
            let Some(max_start) = limit.checked_sub(wide_step) else {
                return false;
            };
            // Safe to run a 2-iteration wide body iff `index <= max_start`,
            // i.e. `index < max_start + 1` (or `!(index > max_start)`).
            let Some(exclusive_cutoff) = max_start.checked_add(1) else {
                return false;
            };
            let Some(compare_inst) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(u128::from(exclusive_cutoff)),
                },
                keys.compare_i64_immediate,
                &[candidate.induction_variable],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            let Some(branch_inst) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            new_blocks.push(SelectedBlock {
                id: wide_guard_id,
                origin: header_origin,
                instructions: vec![compare_inst],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_inst,
                    when_less: edge_to(wide_body_id),
                    when_not_less: edge_to(candidate.header_block),
                },
            });
        }
        LoopBound::Runtime(limit_reg) => {
            let rem_block_id = wide_rem_id.expect("runtime bound allocates remaining check block");
            // Step 1: check `index < limit_reg` so `limit_reg - index` cannot underflow.
            let Some(cmp_bound) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                &[candidate.induction_variable, limit_reg],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            let Some(branch_bound) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            new_blocks.push(SelectedBlock {
                id: wide_guard_id,
                origin: header_origin,
                instructions: vec![cmp_bound],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_bound,
                    when_less: edge_to(rem_block_id),
                    when_not_less: edge_to(candidate.header_block),
                },
            });

            // Step 2: compute `remaining = limit_reg - index` and test `remaining < wide_step`.
            let Some(sub_row) = environment.constraint(keys.subtract_i64) else {
                return false;
            };
            let Some(rem_class) = sub_row.operands.get(2).map(|operand| operand.class) else {
                return false;
            };
            let rem_inst_id = SelectedInstructionId(next_instruction_id);
            let remaining_reg =
                push_virtual_register(function, rem_class, u64_scalar_type(), rem_inst_id, 2);
            let Some(sub_inst) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::WrappingSubtractI64,
                keys.subtract_i64,
                &[limit_reg, candidate.induction_variable, remaining_reg],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            let Some(cmp_rem) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(u128::from(wide_step)),
                },
                keys.compare_i64_immediate,
                &[remaining_reg],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            let Some(branch_rem) = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            ) else {
                return false;
            };
            new_blocks.push(SelectedBlock {
                id: rem_block_id,
                origin: header_origin,
                instructions: vec![sub_inst, cmp_rem],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_rem,
                    when_less: edge_to(candidate.header_block),
                    when_not_less: edge_to(wide_body_id),
                },
            });
        }
    }

    new_blocks.push(wide_body_block);

    // Commit the CFG rewrite: redirect preheader -> `wide_guard_id` and append new blocks.
    let SelectedTerminator::Jump { successor, .. } =
        &mut function.blocks[preheader_index].terminator
    else {
        return false;
    };
    successor.block = wide_guard_id;
    function.blocks.extend(new_blocks);
    function.memory_accesses.extend(wide_memory_accesses);
    true
}

fn next_inst_id(function: &SelectedFunction) -> u32 {
    function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .map(|instruction| instruction.id.0)
                .chain(std::iter::once(
                    selected_instructions::terminator_instruction(&block.terminator)
                        .id
                        .0,
                ))
        })
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1))
}

fn next_block_id(function: &SelectedFunction) -> u32 {
    function
        .blocks
        .iter()
        .map(|block| block.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1))
}

fn lookup_mapped(
    mapping: &[(VirtualRegisterId, VirtualRegisterId)],
    source: VirtualRegisterId,
) -> Option<VirtualRegisterId> {
    mapping
        .iter()
        .rev()
        .find_map(|&(from, to)| (from == source).then_some(to))
}

fn push_virtual_register(
    function: &mut SelectedFunction,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let next_id = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let id = VirtualRegisterId(next_id);
    function.virtual_registers.push(VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn build_instruction(
    next_id: &mut u32,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    registers: &[VirtualRegisterId],
    environment: &ValidatedTargetRegisterEnvironment,
    provenance: SelectedInstructionProvenance,
) -> Option<SelectedInstruction> {
    let row = environment.constraint(key)?;
    if row.operands.len() != registers.len() {
        return None;
    }
    let id = SelectedInstructionId(*next_id);
    *next_id += 1;
    let operands = row
        .operands
        .iter()
        .zip(registers.iter())
        .enumerate()
        .map(
            |(index, (row_operand, &virtual_register))| SelectedOperand {
                operand: index as u16,
                virtual_register,
                access: row_operand.access,
                class: row_operand.class,
                fixed_view: row_operand.fixed_view,
                tied_to: row_operand.tied_to,
                early_clobber: row_operand.early_clobber,
            },
        )
        .collect();
    Some(SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands,
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
        provenance,
    })
}
