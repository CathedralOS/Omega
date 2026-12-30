// 2x / 4x interleaved loop-group emitter for `SelectedLoopOptimization`.
//
// Emits `interleave` independent vector streams (`128b`, `256b` or `512b`) per backedge
// ahead of the original loop (which remains intact as the exact
// `0..(iterations_per_group - 1)` cleanup tail), fronted by an overflow-free
// remaining-count guard. Each stream receives fresh virtual registers and an
// explicit stream byte displacement (`byte_offset + stream * bytes_per_vector`)
// so independent load-compute-store chains overlap freely on out-of-order CPUs.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterOperandAccess};
use selected_instruction_analyses::loop_optimization::LoopShape;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccess, SelectedOperand, SelectedSuccessor, SelectedTerminator, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

use super::counted_loop::{CountedVectorLoop, LoopAccessTopology, LoopBound, block_index};
use super::widening::{WidenedOpRole, WideningPlan};

fn packed_vec128_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 integer type"))
}

fn packed_vec256_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).expect("u256 integer type"))
}

fn u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"))
}

/// Emit a 2x or 4x interleaved steady-state loop group (`128b`, `256b` or `512b`) ahead
/// of the original loop, returning the new group-body `SelectedBlockId`
/// on success. Fails closed (`None`) without mutating `function` if `shape` is
/// unsupported or any arithmetic/offset overflows.
pub(crate) fn emit_interleaved_loop(
    function: &mut SelectedFunction,
    candidate: &CountedVectorLoop,
    shape: LoopShape,
    widening_plan: Option<&WideningPlan>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Option<SelectedBlockId> {
    let zmm = shape.iterations_per_vector == 4;
    match (shape.iterations_per_vector, shape.interleave, widening_plan) {
        (1, 2 | 4, None) | (2, 2 | 4, Some(_)) | (4, 1, Some(_)) => (),
        _ => return None,
    }
    let units_per_iteration = match candidate.topology {
        LoopAccessTopology::Contiguous32 => 1,
        LoopAccessTopology::Contiguous64 if zmm => 2,
        LoopAccessTopology::Contiguous64 | LoopAccessTopology::Independent16 => return None,
    };
    let group_iterations = u64::from(shape.iterations_per_group() / units_per_iteration);
    let group_step = candidate.step.checked_mul(group_iterations)?;
    let group_step_offset = i32::try_from(group_step).ok()?;
    let bytes_per_vector = i32::try_from(shape.vector_bits() / 8).ok()?;

    let preheader_index = block_index(function, candidate.preheader_block)?;
    let header_index = block_index(function, candidate.header_block)?;
    let body_index = block_index(function, candidate.body_block)?;

    let header_origin = function.blocks[header_index].origin;
    let body_origin = function.blocks[body_index].origin;
    let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader_index].terminator
    else {
        return None;
    };
    let preheader_jump_successor = successor.clone();

    let mut next_instruction_id = next_inst_id(function);
    let mut next_block_raw = next_block_id(function);

    let group_guard_id = SelectedBlockId(next_block_raw);
    next_block_raw += 1;
    let group_rem_id = matches!(candidate.bound, LoopBound::Runtime(_)).then(|| {
        let id = SelectedBlockId(next_block_raw);
        next_block_raw += 1;
        id
    });
    let group_body_id = SelectedBlockId(next_block_raw);

    let edge_to = |block: SelectedBlockId| SelectedSuccessor {
        block,
        ..preheader_jump_successor.clone()
    };

    let original_body_instructions = function.blocks[body_index].instructions.clone();
    let mut staged_vregs = function.virtual_registers.clone();
    let mut group_body_instructions =
        Vec::with_capacity(original_body_instructions.len() * (shape.interleave as usize) + 1);
    let mut group_memory_accesses: Vec<SelectedMemoryAccess> = Vec::new();

    for stream in 0..shape.interleave {
        let stream_byte_displacement = bytes_per_vector.checked_mul(i32::try_from(stream).ok()?)?;
        let mut vreg_map: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();

        if let Some(plan) = widening_plan {
            let scalar_type = if zmm {
                ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 512).expect("u512 integer type"),
                )
            } else {
                packed_vec256_scalar_type()
            };
            for &(position, spec) in &plan.body_specs {
                let original = &original_body_instructions[position];
                let (kind, key, address_kind) = if zmm {
                    super::widening::widen_lane_equivalent_256_to_512(spec.kind_256, keys)?
                } else {
                    (
                        offset_indexed_kind(spec.kind_256, stream_byte_displacement)?,
                        spec.constraint_key,
                        None,
                    )
                };
                let constraint_row = environment.constraint(key)?;
                let address = if let Some(address_kind) = address_kind {
                    let [base, index, _] = original.operands.as_slice() else {
                        return None;
                    };
                    let address = push_staged_vreg(
                        &mut staged_vregs,
                        base.class,
                        u64_scalar_type(),
                        SelectedInstructionId(next_instruction_id),
                        2,
                    );
                    group_body_instructions.push(build_instruction(
                        &mut next_instruction_id,
                        address_kind,
                        keys.add_i64,
                        &[base.virtual_register, index.virtual_register, address],
                        environment,
                        original.provenance.clone(),
                    )?);
                    Some(address)
                } else {
                    None
                };
                // The base and index become a single address operand.
                let source = &original.operands[usize::from(address.is_some())..];
                // YMM FMA takes the accumulator first. ZMM vfmadd231ps
                // ties the destination to the third input instead.
                let reordered;
                let source = if original.kind == SelectedInstructionKind::PackedFmaF32x8Reg
                    && kind == SelectedInstructionKind::PackedFmaF32x16
                {
                    let [accumulator, left, right, destination] = source else {
                        return None;
                    };
                    reordered = [*left, *right, *accumulator, *destination];
                    &reordered[..]
                } else {
                    source
                };
                if source.len() != constraint_row.operands.len() {
                    return None;
                }
                let instruction_id = SelectedInstructionId(next_instruction_id);
                next_instruction_id += 1;

                let mut operands = Vec::with_capacity(original.operands.len());
                for (operand_position, (orig_operand, row_operand)) in source
                    .iter()
                    .zip(constraint_row.operands.iter())
                    .enumerate()
                {
                    if row_operand.access != orig_operand.access {
                        return None;
                    }
                    let virtual_register = match orig_operand.access {
                        RegisterOperandAccess::Use
                            if operand_position == 0 && address.is_some() =>
                        {
                            address?
                        }
                        RegisterOperandAccess::Def => {
                            let fresh = push_staged_vreg(
                                &mut staged_vregs,
                                row_operand.class,
                                scalar_type,
                                instruction_id,
                                operand_position as u16,
                            );
                            vreg_map.push((orig_operand.virtual_register, fresh));
                            fresh
                        }
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef => {
                            lookup_mapped(&vreg_map, orig_operand.virtual_register)
                                .unwrap_or(orig_operand.virtual_register)
                        }
                    };
                    operands.push(SelectedOperand {
                        operand: operand_position as u16,
                        virtual_register,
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
                    let extra_bytes = u32::try_from(stream_byte_displacement).ok()?;
                    group_memory_accesses.push(SelectedMemoryAccess {
                        instruction: instruction_id,
                        byte_offset: existing_access.byte_offset.checked_add(extra_bytes)?,
                        byte_count: existing_access
                            .byte_count
                            .checked_mul(shape.iterations_per_vector / units_per_iteration)?,
                        ..existing_access
                    });
                }

                group_body_instructions.push(SelectedInstruction {
                    id: instruction_id,
                    kind,
                    constraint: key,
                    operands: operands.into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: original.provenance.clone(),
                });
            }
        } else {
            // 128-bit interleaved stream (`128 x interleave`).
            for (position, original) in original_body_instructions.iter().enumerate() {
                if position == candidate.step_instruction_index {
                    continue;
                }
                let kind = offset_indexed_kind(original.kind, stream_byte_displacement)?;
                let instruction_id = SelectedInstructionId(next_instruction_id);
                next_instruction_id += 1;

                let mut operands = Vec::with_capacity(original.operands.len());
                for (operand_position, orig_operand) in original.operands.iter().enumerate() {
                    let virtual_register = match orig_operand.access {
                        RegisterOperandAccess::Def => {
                            let scalar_type = staged_vregs
                                .iter()
                                .find(|reg| reg.id == orig_operand.virtual_register)
                                .map_or_else(packed_vec128_scalar_type, |reg| reg.scalar_type);
                            let fresh = push_staged_vreg(
                                &mut staged_vregs,
                                orig_operand.class,
                                scalar_type,
                                instruction_id,
                                operand_position as u16,
                            );
                            vreg_map.push((orig_operand.virtual_register, fresh));
                            fresh
                        }
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef => {
                            lookup_mapped(&vreg_map, orig_operand.virtual_register)
                                .unwrap_or(orig_operand.virtual_register)
                        }
                    };
                    operands.push(SelectedOperand {
                        virtual_register,
                        ..*orig_operand
                    });
                }

                if matches!(
                    kind,
                    SelectedInstructionKind::PackedLoad128Indexed { .. }
                        | SelectedInstructionKind::PackedStore128Indexed { .. }
                ) && let Some(existing_access) = function
                    .memory_accesses
                    .iter()
                    .find(|access| access.instruction == original.id)
                    .cloned()
                {
                    let extra_bytes = u32::try_from(stream_byte_displacement).ok()?;
                    group_memory_accesses.push(SelectedMemoryAccess {
                        instruction: instruction_id,
                        byte_offset: existing_access.byte_offset.checked_add(extra_bytes)?,
                        ..existing_access
                    });
                }

                group_body_instructions.push(SelectedInstruction {
                    id: instruction_id,
                    kind,
                    constraint: original.constraint,
                    operands: operands.into(),
                    implicit_uses: original.implicit_uses,
                    implicit_defs: original.implicit_defs,
                    clobbers: original.clobbers,
                    provenance: original.provenance.clone(),
                });
            }
        }
    }

    // Emit the group induction-variable step (`iv = iv + group_step`).
    let original_step_instruction = &original_body_instructions[candidate.step_instruction_index];
    let group_step_instruction = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::WrappingAddI64Immediate {
            offset: group_step_offset,
        },
        keys.add_i64_immediate,
        &[candidate.induction_variable, candidate.induction_variable],
        environment,
        original_step_instruction.provenance.clone(),
    )?;
    group_body_instructions.push(group_step_instruction);

    let group_body_jump = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::Jump,
        keys.jump,
        &[],
        environment,
        SelectedInstructionProvenance::default(),
    )?;

    let group_body_block = SelectedBlock {
        id: group_body_id,
        origin: body_origin,
        instructions: group_body_instructions,
        terminator: SelectedTerminator::Jump {
            instruction: group_body_jump,
            successor: edge_to(group_guard_id),
        },
    };

    // Emit overflow-free remaining-count guard(s).
    let mut new_blocks = Vec::with_capacity(3);
    match candidate.bound {
        LoopBound::Constant(limit) => {
            let max_start = limit.checked_sub(group_step)?;
            let exclusive_cutoff = max_start.checked_add(1)?;
            let compare_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                        exclusive_cutoff,
                    ),
                },
                keys.compare_i64_immediate,
                &[candidate.induction_variable],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let branch_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            new_blocks.push(SelectedBlock {
                id: group_guard_id,
                origin: header_origin,
                instructions: vec![compare_instruction],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_instruction,
                    when_less: edge_to(group_body_id),
                    when_not_less: edge_to(candidate.header_block),
                },
            });
        }
        LoopBound::Runtime(limit_reg) => {
            let rem_block_id = group_rem_id?;
            let cmp_bound = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                &[candidate.induction_variable, limit_reg],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let branch_bound = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            new_blocks.push(SelectedBlock {
                id: group_guard_id,
                origin: header_origin,
                instructions: vec![cmp_bound],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_bound,
                    when_less: edge_to(rem_block_id),
                    when_not_less: edge_to(candidate.header_block),
                },
            });

            let sub_row = environment.constraint(keys.subtract_i64)?;
            let rem_class = sub_row.operands.get(2)?.class;
            let rem_inst_id = SelectedInstructionId(next_instruction_id);
            let remaining_register = push_staged_vreg(
                &mut staged_vregs,
                rem_class,
                u64_scalar_type(),
                rem_inst_id,
                2,
            );
            let subtraction_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::WrappingSubtractI64,
                keys.subtract_i64,
                &[limit_reg, candidate.induction_variable, remaining_register],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let cmp_rem = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(group_step),
                },
                keys.compare_i64_immediate,
                &[remaining_register],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let branch_rem = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            new_blocks.push(SelectedBlock {
                id: rem_block_id,
                origin: header_origin,
                instructions: vec![subtraction_instruction, cmp_rem],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_rem,
                    when_less: edge_to(candidate.header_block),
                    when_not_less: edge_to(group_body_id),
                },
            });
        }
    }

    new_blocks.push(group_body_block);

    // Commit atomically: only mutate `function` once every block and vreg succeeded.
    function.virtual_registers = staged_vregs;
    let SelectedTerminator::Jump { successor, .. } =
        &mut function.blocks[preheader_index].terminator
    else {
        return None;
    };
    successor.block = group_guard_id;
    candidate
        .header_setup
        .emit(function, preheader_index, header_index);
    function.blocks.extend(new_blocks);
    function.memory_accesses.extend(group_memory_accesses);
    Some(group_body_id)
}

fn offset_indexed_kind(
    kind: SelectedInstructionKind,
    stream_byte_displacement: i32,
) -> Option<SelectedInstructionKind> {
    if stream_byte_displacement == 0 {
        return Some(kind);
    }
    if let SelectedInstructionKind::PackedLoad128Indexed { byte_offset, scale } = kind {
        return Some(SelectedInstructionKind::PackedLoad128Indexed {
            byte_offset: byte_offset.checked_add(stream_byte_displacement)?,
            scale,
        });
    }
    if let SelectedInstructionKind::PackedStore128Indexed { byte_offset, scale } = kind {
        return Some(SelectedInstructionKind::PackedStore128Indexed {
            byte_offset: byte_offset.checked_add(stream_byte_displacement)?,
            scale,
        });
    }
    if let SelectedInstructionKind::PackedLoad256Indexed { byte_offset, scale } = kind {
        return Some(SelectedInstructionKind::PackedLoad256Indexed {
            byte_offset: byte_offset.checked_add(stream_byte_displacement)?,
            scale,
        });
    }
    if let SelectedInstructionKind::PackedStore256Indexed { byte_offset, scale } = kind {
        return Some(SelectedInstructionKind::PackedStore256Indexed {
            byte_offset: byte_offset.checked_add(stream_byte_displacement)?,
            scale,
        });
    }
    Some(kind)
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

fn push_staged_vreg(
    virtual_registers: &mut Vec<VirtualRegister>,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let next_id = virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let id = VirtualRegisterId(next_id);
    virtual_registers.push(VirtualRegister {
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
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::loop_optimization::counted_loop::discover_counted_vector_loops;
    use crate::selected_rewrites::loop_optimization::widening::build_widening_plan;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedInvariantScratch, verify_selected_function_invariants_with_scratch,
    };
    use target::NativeTarget;

    #[test]
    fn interleave_2x_emits_two_independent_256b_streams_with_exact_displacements() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let mut function =
            crate::selected_rewrites::loop_optimization::tests::build_128b_loop_function_for_tests(
                &environment,
                Some(36),
                4,
                4,
                SelectedInstructionKind::PackedAddF32x4Reg,
                keys.packed_add_f32x4_reg.unwrap(),
            );
        let loops = discover_counted_vector_loops(&function);
        assert_eq!(loops.len(), 1);
        let candidate = &loops[0];
        let plan = build_widening_plan(&function, candidate, &environment, &keys).unwrap();

        let group_body = emit_interleaved_loop(
            &mut function,
            candidate,
            LoopShape::vector_group(2, 2, 2, false),
            Some(&plan),
            &environment,
            &keys,
        )
        .expect("256 x 2 interleave should succeed");

        let body = function.block(group_body).unwrap();
        let load_offsets: Vec<i32> = body
            .instructions
            .iter()
            .filter_map(|instruction| {
                if let SelectedInstructionKind::PackedLoad256Indexed { byte_offset, .. } =
                    instruction.kind
                {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(load_offsets, vec![0, 0, 32, 32]);

        let store_offsets: Vec<i32> = body
            .instructions
            .iter()
            .filter_map(|instruction| {
                if let SelectedInstructionKind::PackedStore256Indexed { byte_offset, .. } =
                    instruction.kind
                {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(store_offsets, vec![0, 32]);

        let mut scratch = SelectedInvariantScratch::default();
        verify_selected_function_invariants_with_scratch(&function, &mut scratch)
            .expect("interleaved 256x2 function must satisfy selected invariants");
    }

    #[test]
    fn interleave_128x2_runtime_bound_and_invalid_factor_fail_closed() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let mut function =
            crate::selected_rewrites::loop_optimization::tests::build_128b_loop_function_for_tests(
                &environment,
                None,
                4,
                4,
                SelectedInstructionKind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg.unwrap(),
            );
        let loops = discover_counted_vector_loops(&function);
        let candidate = &loops[0];

        // Unsupported interleave factor (`3`) fails closed without mutating `function`.
        let snapshot = function.clone();
        assert!(
            emit_interleaved_loop(
                &mut function,
                candidate,
                LoopShape::vector_group(1, 3, 3, false),
                None,
                &environment,
                &keys,
            )
            .is_none()
        );
        assert_eq!(function, snapshot);

        // Valid 128 x 2 runtime-bound interleave emits two 128-bit streams at +0 and +16.
        let group_body = emit_interleaved_loop(
            &mut function,
            candidate,
            LoopShape::unroll(2, false),
            None,
            &environment,
            &keys,
        )
        .expect("128 x 2 interleave should succeed");
        let body = function.block(group_body).unwrap();
        let store_offsets: Vec<i32> = body
            .instructions
            .iter()
            .filter_map(|instruction| {
                if let SelectedInstructionKind::PackedStore128Indexed { byte_offset, .. } =
                    instruction.kind
                {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(store_offsets, vec![0, 16]);

        let mut scratch = SelectedInvariantScratch::default();
        verify_selected_function_invariants_with_scratch(&function, &mut scratch)
            .expect("interleaved 128x2 function must satisfy selected invariants");
    }
}
