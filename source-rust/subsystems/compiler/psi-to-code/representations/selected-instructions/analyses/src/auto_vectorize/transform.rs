// Rewrites a verified `VectorizableLoop` into guarded single-vector blocks, preheader setup, and an optional handoff to `unroll::GroupLoop`.

use super::*;

pub(super) fn alloc_inst(next_id: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_id);
    *next_id = next_id.saturating_add(1);
    id
}

pub(super) fn push_vreg(
    function: &mut SelectedFunction,
    class: RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> Result<VirtualRegisterId, VectorizationError> {
    let id = VirtualRegisterId(next_vreg_id(function)?);
    function.virtual_registers.push(VirtualRegister {
        id,
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(super) fn tap_sib_displacement(
    memory: VectorMemory,
    base: BasePointerSource,
    tap_bytes: u32,
) -> Option<i32> {
    if !(memory.x86 && memory.indexed) {
        return None;
    }
    let base_disp = u32::try_from(base.sib_displacement()).ok()?;
    let total = base_disp.checked_add(tap_bytes)?;
    (total <= i32::MAX as u32 - 3 * 32).then_some(total as i32)
}

pub(super) fn tap_base_key(
    memory: VectorMemory,
    base: BasePointerSource,
    lane_bytes: u8,
    tap_bytes: u32,
) -> (BasePointerSource, u8, u32) {
    if tap_bytes == 0
        || memory.width == VectorWidth::Bits512
        || tap_sib_displacement(memory, base, tap_bytes).is_some()
    {
        (base, lane_bytes, 0)
    } else {
        (base, lane_bytes, tap_bytes)
    }
}

pub(super) fn emit_vector_select(
    emit: &mut unroll::Emitter<'_>,
    memory: VectorMemory,
    compare: VectorCompareOp,
    cmp_lhs: VirtualRegisterId,
    cmp_rhs: VirtualRegisterId,
    when_true: VirtualRegisterId,
    when_false: VirtualRegisterId,
    output_instructions: &mut Vec<SelectedInstruction>,
) -> Result<VirtualRegisterId, VectorizationError> {
    if memory.width == VectorWidth::Bits512 {
        use selected_instructions::instructions::IntegerBinary512 as Binary;
        let key = emit
            .constraints
            .packed_add_f32x16
            .ok_or(VectorizationError::MalformedLoop)?;
        let mask = emit.scratch(when_true, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedIntegerBinary512 {
                operation: compare.zmm_operation(),
            },
            key,
            &[cmp_lhs, cmp_rhs, mask],
        )?);
        let true_part = emit.scratch(when_true, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedIntegerBinary512 {
                operation: Binary::And,
            },
            key,
            &[mask, when_true, true_part],
        )?);
        let false_part = emit.scratch(when_false, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedIntegerBinary512 {
                operation: Binary::AndNot,
            },
            key,
            &[mask, when_false, false_part],
        )?);
        let result = emit.scratch(when_true, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedIntegerBinary512 {
                operation: Binary::Or,
            },
            key,
            &[true_part, false_part, result],
        )?);
        return Ok(result);
    }
    if memory.wide() {
        let cmp_kind = compare
            .avx2_kind()
            .ok_or(VectorizationError::MalformedLoop)?;
        let key = emit
            .constraints
            .packed_add_f32x8_reg
            .ok_or(VectorizationError::MalformedLoop)?;
        let mask = emit.scratch(when_true, 2)?;
        output_instructions.push(emit.instruction(cmp_kind, key, &[cmp_lhs, cmp_rhs, mask])?);
        let true_part = emit.scratch(when_true, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedAndU8x32Reg,
            key,
            &[mask, when_true, true_part],
        )?);
        let false_part = emit.scratch(when_false, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedAndNotU8x32Reg,
            key,
            &[mask, when_false, false_part],
        )?);
        let result = emit.scratch(when_true, 2)?;
        output_instructions.push(emit.instruction(
            SelectedInstructionKind::PackedOrU8x32Reg,
            key,
            &[true_part, false_part, result],
        )?);
        return Ok(result);
    }
    let (cmp_kind, cmp_key) = compare
        .kind_and_key(emit.constraints)
        .ok_or(VectorizationError::MalformedLoop)?;
    let select_key = emit
        .constraints
        .packed_bit_select_i16x8_reg
        .ok_or(VectorizationError::MalformedLoop)?;
    let mask = emit.scratch(when_true, 2)?;
    output_instructions.push(emit.instruction(cmp_kind, cmp_key, &[cmp_lhs, cmp_rhs, mask])?);
    let result = emit.scratch(when_true, 3)?;
    output_instructions.push(emit.instruction(
        SelectedInstructionKind::PackedBitSelectI16x8Reg,
        select_key,
        &[mask, when_true, when_false, result],
    )?);
    Ok(result)
}

pub(super) fn transform_loop(
    function: &mut SelectedFunction,
    lp: &VectorizableLoop,
    place_index: &MemoryPlaceIndex,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    memory: VectorMemory,
    gpr_class: RegisterClassId,
    vector_class: RegisterClassId,
    next_inst_id: &mut u32,
) -> Result<(), VectorizationError> {
    if !function
        .blocks
        .iter()
        .enumerate()
        .all(|(index, block)| block.id.0 as usize == index)
        || !function
            .virtual_registers
            .iter()
            .enumerate()
            .all(|(index, register)| register.id.0 as usize == index)
    {
        return Err(VectorizationError::MalformedLoop);
    }
    let vector_bytes: u32 = match memory.width {
        VectorWidth::Bits128 => 16,
        VectorWidth::Bits256 => 32,
        VectorWidth::Bits512 => 64,
    };
    let zmm = memory.width == VectorWidth::Bits512;
    let vl = u64::from(vector_bytes) / u64::from(lp.domain.elem_size());
    let vec128_class = row(
        catalog,
        constraints
            .packed_load_128
            .ok_or(VectorizationError::MalformedLoop)?,
    )?
    .operands[1]
        .class;
    let shift = lp.domain.index_shift();
    let mut op_prov = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![lp.owner_op],
        edges: Vec::new(),
        work: Vec::new(),
        obligations: Vec::new(),
        values: Vec::new(),
    });
    if let Some((inlined_machine, call_chain)) = [lp.header_block, lp.latch]
        .into_iter()
        .filter_map(|block_id| function.block(block_id))
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
        })
        .find_map(|inst| {
            inst.provenance
                .inlined_machine()
                .map(|machine| (machine, inst.provenance.inlined_call_chain().to_vec()))
        })
    {
        op_prov.set_inlined_machine(inlined_machine);
        if !call_chain.is_empty() {
            op_prov.set_inlined_call_chain(call_chain);
        }
    }

    let u64_ty = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64)
            .map_err(|_| VectorizationError::MalformedLoop)?,
    );
    let vec128_ty = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 128)
            .map_err(|_| VectorizationError::MalformedLoop)?,
    );

    let vector_type = if memory.wide() {
        ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, if zmm { 512 } else { 256 })
                .map_err(|_| VectorizationError::MalformedLoop)?,
        )
    } else {
        vec128_ty
    };
    let op_cont_edge = |target_block: SelectedBlockId| SelectedSuccessor {
        block: target_block,
        source_target: lp.header_src_block,
        psi_edge: None,
        role: SelectedSuccessorRole::OperationContinuation {
            operation: lp.owner_op,
        },
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Constant bounds admit a single unsigned test at entry and on the
    // backedge. index < end - (lanes - 1) implies index + lanes <= end
    // without ever forming a possibly overflowing index + lanes in the guard.
    // A dynamic bound still needs the initial index < end test before subtraction.
    let needs_remaining = matches!(lp.limit, LoopLimit::Register(_));
    // For mixed widths, bias each base by the starting element once.
    // A single group counter then addresses every transfer at its own scale.
    let group_index = !memory.x86 && (lp.narrow.is_some() || lp.widening);
    let group_shift = vl.trailing_zeros() as u8;
    let byte_output = lp.narrow.is_some_and(NarrowStore::is_byte);
    let single_vector =
        !group_index && matches!(lp.limit, LoopLimit::Constant(end) if end < 2 * vl);
    // AArch64's Q-register addressing can scale an index by 1 or 16, never
    // by 2 or 4. Keep the offset in bytes so every address is base + offset.
    // Byte lanes already use that unit, including on both scalar edges.
    // Only wider lanes need a scale guard and a conversion back on exit.
    let byte_index = !memory.x86
        && !group_index
        && memory.indexed
        && !matches!(lp.limit, LoopLimit::Constant(end) if end > u64::MAX >> shift);
    let advance_bytes =
        byte_index && (!single_vector || matches!(lp.output, LoopOutput::Reduce(_)));
    let (max_tap_elements, any_wrapping_tap) =
        lp.dag
            .iter()
            .fold((0u64, false), |(max_tap, wrapping), node| match *node {
                VecDagNode::Load {
                    tap_elements,
                    offset_exact,
                    ..
                } if tap_elements > 0 => (
                    max_tap.max(u64::from(tap_elements)),
                    wrapping || !offset_exact,
                ),
                VecDagNode::Broadcast(_)
                | VecDagNode::Widening(_)
                | VecDagNode::Load { .. }
                | VecDagNode::SignExtend { .. }
                | VecDagNode::Binary { .. }
                | VecDagNode::Select { .. } => (max_tap, wrapping),
            });
    let scaled_counter = advance_bytes && shift != 0;
    let guard_scale =
        needs_remaining && (scaled_counter || (max_tap_elements > 0 && any_wrapping_tap));
    let byte_sum = !memory.x86 && shift == 0 && matches!(lp.output, LoopOutput::Reduce(_));
    let batch = byte_sum
        && !matches!(lp.limit, LoopLimit::Constant(end) if end < absolute_difference::BYTE_BATCH + 16);
    let first_new_id = next_block_id(function)?;
    let batch_header_id = batch.then_some(SelectedBlockId(first_new_id));
    let scalar_header_id = SelectedBlockId(
        first_new_id
            .checked_add(u32::from(batch))
            .ok_or(VectorizationError::MalformedLoop)?,
    );
    let vec_guard_id = SelectedBlockId(
        scalar_header_id
            .0
            .checked_add(1)
            .ok_or(VectorizationError::MalformedLoop)?,
    );
    let scale_guard_id = SelectedBlockId(
        vec_guard_id
            .0
            .checked_add(u32::from(needs_remaining))
            .ok_or(VectorizationError::MalformedLoop)?,
    );
    let vec_preheader_id = SelectedBlockId(
        scale_guard_id
            .0
            .checked_add(u32::from(guard_scale))
            .ok_or(VectorizationError::MalformedLoop)?,
    );
    let vec_body_id = SelectedBlockId(
        vec_preheader_id
            .0
            .checked_add(1)
            .ok_or(VectorizationError::MalformedLoop)?,
    );
    let overlap =
        !memory.x86 && needs_remaining && (advance_bytes || lp.widening) && lp.can_repeat_stores();
    let vector_exit =
        if scaled_counter || group_index || matches!(lp.output, LoopOutput::Reduce(_)) || overlap {
            SelectedBlockId(
                vec_body_id
                    .0
                    .checked_add(1)
                    .ok_or(VectorizationError::MalformedLoop)?,
            )
        } else {
            scalar_header_id
        };

    let mut header_instructions = Vec::new();
    // Preserve the original bound in the scalar header. Larger fixed cutoffs
    // use a fresh register so an arbitrary u64 need never fit an immediate.
    let constant_limit = |function: &mut SelectedFunction,
                          instructions: &mut Vec<SelectedInstruction>,
                          value: u64,
                          next_inst_id: &mut u32|
     -> Result<LoopLimit, VectorizationError> {
        if value <= 4095 {
            return Ok(LoopLimit::Constant(value));
        }
        let instruction = alloc_inst(next_inst_id);
        let bound = push_vreg(function, gpr_class, u64_ty, instruction, 0)?;
        instructions.push(build_inst(
            instruction,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(value),
            },
            constraints.materialize_i64,
            &[bound],
            catalog,
            op_prov.clone(),
        )?);
        Ok(LoopLimit::Register(bound))
    };
    let element_cutoff = |end: u64| {
        end.checked_sub(vl - 1)
            .ok_or(VectorizationError::MalformedLoop)
    };
    let cutoff = match lp.limit {
        LoopLimit::Register(_) => lp.limit,
        LoopLimit::Constant(end) => constant_limit(
            function,
            &mut header_instructions,
            element_cutoff(end)?,
            next_inst_id,
        )?,
    };
    let compare_index = |instruction, index, limit| match limit {
        LoopLimit::Register(register) => build_inst(
            instruction,
            SelectedInstructionKind::CompareI64,
            constraints.compare_i64,
            &[index, register],
            catalog,
            op_prov.clone(),
        ),
        LoopLimit::Constant(value) => build_inst(
            instruction,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(value),
            },
            constraints.compare_i64_immediate,
            &[index],
            catalog,
            op_prov.clone(),
        ),
    };
    header_instructions.push(compare_index(alloc_inst(next_inst_id), lp.iv, cutoff)?);
    let header_br = build_inst(
        alloc_inst(next_inst_id),
        SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
        constraints.conditional_branch,
        &[],
        catalog,
        op_prov.clone(),
    )?;
    let new_header_term = SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
        instruction: header_br,
        when_not_less: op_cont_edge(scalar_header_id),
        when_less: op_cont_edge(vec_guard_id),
    };

    let (header_entry_instructions, header_entry_term, batch_header_block) =
        if let Some(batch_header_id) = batch_header_id {
            let entry_jump = SelectedTerminator::Jump {
                instruction: build_inst(
                    alloc_inst(next_inst_id),
                    SelectedInstructionKind::Jump,
                    constraints.jump,
                    &[],
                    catalog,
                    op_prov.clone(),
                )?,
                successor: op_cont_edge(batch_header_id),
            };
            (
                Vec::new(),
                entry_jump,
                Some((batch_header_id, header_instructions, new_header_term)),
            )
        } else {
            (header_instructions, new_header_term, None)
        };

    let header_mut = function
        .block_mut(lp.header_block)
        .ok_or(VectorizationError::MalformedLoop)?;
    let header_reloads = match lp.output {
        LoopOutput::Reduce(sum) => sum.reloads.max(lp.reloads),
        LoopOutput::Store { .. } => lp.reloads,
    };
    let orig_header_insts = if header_reloads != 0 {
        let scalar_test = header_mut.instructions.split_off(header_reloads);
        header_mut.instructions.extend(header_entry_instructions);
        scalar_test
    } else {
        std::mem::replace(&mut header_mut.instructions, header_entry_instructions)
    };
    let orig_header_term = std::mem::replace(&mut header_mut.terminator, header_entry_term);
    let op_origin = SelectedBlockOrigin::Operation {
        source: lp.header_src_block,
        operation: lp.owner_op,
    };
    if let Some((batch_header_id, batch_header_insts, batch_header_term)) = batch_header_block {
        function.blocks.push(SelectedBlock {
            id: batch_header_id,
            origin: op_origin,
            instructions: batch_header_insts,
            terminator: batch_header_term,
        });
    }
    function.blocks.push(SelectedBlock {
        id: scalar_header_id,
        origin: op_origin,
        instructions: orig_header_insts,
        terminator: orig_header_term,
    });

    // The count can only decrease. Once a promoted loop takes the scalar
    // fallback, it can never regain a full vector. Keep a plain scalar
    // backedge inside that loop instead of retesting every vector guard.
    // Source edges with parameter transfers still need their original target.
    if let Some(SelectedBlock {
        origin: SelectedBlockOrigin::Operation { .. },
        terminator: SelectedTerminator::Jump { successor, .. },
        ..
    }) = function.block_mut(lp.latch)
        && successor.block == lp.header_block
        && successor.bindings.is_empty()
        && successor.structural_bindings.is_empty()
        && successor.structural_case.is_none()
        && successor.work.is_empty()
    {
        successor.block = scalar_header_id;
    }

    // Both uses are dominated by index < end or a complete vector step.
    let compare_remaining = |function: &mut SelectedFunction,
                             instructions: &mut Vec<SelectedInstruction>,
                             limit: VirtualRegisterId,
                             next_inst_id: &mut u32|
     -> Result<VirtualRegisterId, VectorizationError> {
        let subtract = alloc_inst(next_inst_id);
        let remaining = push_vreg(function, gpr_class, u64_ty, subtract, 2)?;
        instructions.push(build_inst(
            subtract,
            SelectedInstructionKind::WrappingSubtractI64,
            constraints.subtract_i64,
            &[limit, lp.iv, remaining],
            catalog,
            op_prov.clone(),
        )?);
        instructions.push(build_inst(
            alloc_inst(next_inst_id),
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(vl),
            },
            constraints.compare_i64_immediate,
            &[remaining],
            catalog,
            op_prov.clone(),
        )?);
        Ok(remaining)
    };
    let mut remaining_register = None;
    if let LoopLimit::Register(limit) = lp.limit {
        let mut instructions = Vec::new();
        remaining_register = Some(compare_remaining(
            function,
            &mut instructions,
            limit,
            next_inst_id,
        )?);
        let instruction = build_inst(
            alloc_inst(next_inst_id),
            SelectedInstructionKind::ConditionalBranchU64LessThan,
            constraints.conditional_branch,
            &[],
            catalog,
            op_prov.clone(),
        )?;
        function.blocks.push(SelectedBlock {
            id: vec_guard_id,
            origin: op_origin,
            instructions,
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction,
                when_less: op_cont_edge(scalar_header_id),
                when_not_less: op_cont_edge(scale_guard_id),
            },
        });
    }

    if let LoopLimit::Register(limit) = lp.limit
        && guard_scale
    {
        // A runtime end with high bits set cannot be represented in bytes or
        // safely shifted by the maximum tap offset. Take the untouched scalar
        // path before shifting or offsetting either operand.
        let mut instructions = Vec::new();
        let scale_bound = if shift == 0 {
            u64::MAX
        } else {
            1u64 << (64 - shift)
        };
        let overflow = scale_bound
            .checked_sub(max_tap_elements)
            .ok_or(VectorizationError::MalformedLoop)?;
        let overflow = constant_limit(function, &mut instructions, overflow, next_inst_id)?;
        instructions.push(compare_index(alloc_inst(next_inst_id), limit, overflow)?);
        function.blocks.push(SelectedBlock {
            id: scale_guard_id,
            origin: op_origin,
            instructions,
            terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: build_inst(
                    alloc_inst(next_inst_id),
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                    constraints.conditional_branch,
                    &[],
                    catalog,
                    op_prov.clone(),
                )?,
                when_not_less: op_cont_edge(scalar_header_id),
                when_less: op_cont_edge(vec_preheader_id),
            },
        });
    }

    // Set up the byte index only on the path with at least one full vector.
    let mut preheader_insts = Vec::new();
    let to_bytes = |function: &mut SelectedFunction,
                    instructions: &mut Vec<SelectedInstruction>,
                    index,
                    next_inst_id: &mut u32|
     -> Result<VirtualRegisterId, VectorizationError> {
        if shift == 0 {
            return Ok(index);
        }
        let instruction = alloc_inst(next_inst_id);
        let offset = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
        instructions.push(build_inst(
            instruction,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift },
            constraints.extend_integer_word,
            &[index, offset],
            catalog,
            op_prov.clone(),
        )?);
        Ok(offset)
    };
    let materialize = |function: &mut SelectedFunction,
                       instructions: &mut Vec<SelectedInstruction>,
                       value: u64,
                       next_inst_id: &mut u32| {
        let instruction = alloc_inst(next_inst_id);
        let register = push_vreg(function, gpr_class, u64_ty, instruction, 0)?;
        instructions.push(build_inst(
            instruction,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(value),
            },
            constraints.materialize_i64,
            &[register],
            catalog,
            op_prov.clone(),
        )?);
        Ok::<_, VectorizationError>(register)
    };
    let initial_offset = if group_index {
        materialize(function, &mut preheader_insts, 0, next_inst_id)?
    } else if byte_index {
        to_bytes(function, &mut preheader_insts, lp.iv, next_inst_id)?
    } else {
        lp.iv
    };
    // Compare against the first *invalid* vector start. The incoming index
    // need not be a multiple of the lane count, even for a fixed-size array.
    let backedge_cutoff = if group_index || batch {
        // The entry test proved at least one vector remains. Subtract
        // before dividing so that a nonzero start preserves the tail.
        let remaining = match lp.limit {
            LoopLimit::Register(_) => {
                remaining_register.ok_or(VectorizationError::MalformedLoop)?
            }
            LoopLimit::Constant(end) => {
                let end = materialize(function, &mut preheader_insts, end, next_inst_id)?;
                let subtract = alloc_inst(next_inst_id);
                let remaining = push_vreg(function, gpr_class, u64_ty, subtract, 2)?;
                preheader_insts.push(build_inst(
                    subtract,
                    SelectedInstructionKind::WrappingSubtractI64,
                    constraints.subtract_i64,
                    &[end, lp.iv, remaining],
                    catalog,
                    op_prov.clone(),
                )?);
                remaining
            }
        };
        remaining_register = Some(remaining);
        if batch {
            let mut emit = unroll::Emitter {
                function,
                constraints,
                catalog,
                next_id: next_inst_id,
                provenance: op_prov.clone(),
            };
            absolute_difference::byte_cutoff(&mut emit, &mut preheader_insts, lp.iv, remaining)?
        } else {
            let instruction = alloc_inst(next_inst_id);
            let groups = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
            preheader_insts.push(build_inst(
                instruction,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: group_shift },
                constraints.extend_integer_word,
                &[remaining, groups],
                catalog,
                op_prov.clone(),
            )?);
            LoopLimit::Register(groups)
        }
    } else if advance_bytes || (memory.x86 && needs_remaining) {
        match lp.limit {
            LoopLimit::Constant(_) if shift == 0 => cutoff,
            LoopLimit::Constant(end) => constant_limit(
                function,
                &mut preheader_insts,
                element_cutoff(end)? << shift,
                next_inst_id,
            )?,
            LoopLimit::Register(limit) => {
                let subtract = alloc_inst(next_inst_id);
                let bound = push_vreg(function, gpr_class, u64_ty, subtract, 1)?;
                preheader_insts.push(build_inst(
                    subtract,
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                IntegerValue::Unsigned(u128::from(vl - 1)),
                            )
                            .expect("selected immediate fits 64 bits"),
                    },
                    constraints.subtract_i64_immediate,
                    &[limit, bound],
                    catalog,
                    op_prov.clone(),
                )?);
                LoopLimit::Register(if memory.x86 {
                    bound
                } else {
                    to_bytes(function, &mut preheader_insts, bound, next_inst_id)?
                })
            }
        }
    } else {
        cutoff
    };
    let step = if group_index {
        1
    } else if advance_bytes {
        16
    } else {
        vl
    };
    let step_register = materialize(function, &mut preheader_insts, step, next_inst_id)?;
    let mut base_ptr_map = SmallMap::new();
    let store_bytes = if byte_output {
        1
    } else if lp.narrow.is_some() {
        2
    } else {
        lp.domain.elem_size()
    };
    let mut needed_bases = Vec::new();
    for node in &lp.dag {
        if let VecDagNode::Load {
            base,
            lane_bytes,
            tap_elements,
            ..
        } = *node
        {
            let tap_bytes = tap_elements
                .checked_mul(u32::from(lane_bytes))
                .ok_or(VectorizationError::MalformedLoop)?;
            let key = tap_base_key(memory, base, lane_bytes, tap_bytes);
            if !needed_bases.contains(&key) {
                needed_bases.push(key);
            }
        }
    }
    if let LoopOutput::Store { base, .. } = lp.output {
        let key = (base, store_bytes, 0u32);
        if !needed_bases.contains(&key) {
            needed_bases.push(key);
        }
    }
    for (base, lane_bytes, tap_bytes) in needed_bases {
        let mut address = match base {
            BasePointerSource::Direct { ptr_vreg } => ptr_vreg,
            BasePointerSource::Field { root, .. }
                if memory.x86
                    && memory.indexed
                    && tap_sib_displacement(memory, base, tap_bytes).is_some()
                    && base.sib_displacement() != 0 =>
            {
                root
            }
            BasePointerSource::Field { root, byte_offset } => {
                let instruction = alloc_inst(next_inst_id);
                let projected = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
                preheader_insts.push(build_inst(
                    instruction,
                    SelectedInstructionKind::AddressOffset { byte_offset },
                    constraints
                        .address_offset
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[root, projected],
                    catalog,
                    op_prov.clone(),
                )?);
                projected
            }
            BasePointerSource::Descriptor { desc_vreg } => {
                let load64_key = constraints
                    .load64
                    .ok_or(VectorizationError::MalformedLoop)?;
                let ld_id = alloc_inst(next_inst_id);
                let ptr_vreg = push_vreg(function, gpr_class, u64_ty, ld_id, 1)?;
                let ld_inst = build_inst(
                    ld_id,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    &[desc_vreg, ptr_vreg],
                    catalog,
                    op_prov.clone(),
                )?;
                preheader_insts.push(ld_inst);
                ptr_vreg
            }
        };
        if group_index || lp.narrow.is_some() {
            let address_shift = lane_bytes.trailing_zeros() as u8;
            let offset = lp
                .narrow
                .filter(|narrow| narrow.source == base)
                .and_then(|narrow| narrow.source_offset);
            for index in offset.into_iter().chain(group_index.then_some(lp.iv)) {
                let instruction = alloc_inst(next_inst_id);
                let adjusted = push_vreg(function, gpr_class, u64_ty, instruction, 2)?;
                preheader_insts.push(build_inst(
                    instruction,
                    if address_shift == 0 {
                        SelectedInstructionKind::WrappingAddI64
                    } else {
                        SelectedInstructionKind::AddShiftedLeftI64 {
                            shift: address_shift,
                        }
                    },
                    constraints.add_i64,
                    &[address, index, adjusted],
                    catalog,
                    op_prov.clone(),
                )?);
                address = adjusted;
            }
        }
        if tap_bytes != 0 {
            let instruction = alloc_inst(next_inst_id);
            let biased = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
            preheader_insts.push(build_inst(
                instruction,
                SelectedInstructionKind::AddressOffset {
                    byte_offset: tap_bytes,
                },
                constraints
                    .address_offset
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[address, biased],
                catalog,
                op_prov.clone(),
            )?);
            address = biased;
        }
        base_ptr_map.insert((base, lane_bytes, tap_bytes), address);
    }
    let preheader_jmp_id = alloc_inst(next_inst_id);
    let preheader_jmp = build_inst(
        preheader_jmp_id,
        SelectedInstructionKind::Jump,
        constraints.jump,
        &[],
        catalog,
        op_prov.clone(),
    )?;
    let mut vec_preheader = SelectedBlock {
        id: vec_preheader_id,
        origin: op_origin,
        instructions: preheader_insts,
        terminator: SelectedTerminator::Jump {
            instruction: preheader_jmp,
            successor: op_cont_edge(vec_body_id),
        },
    };

    // Wider offsets that cannot be advanced safely in bytes still share a
    // single element-to-byte conversion per iteration.
    let mut body_insts = Vec::new();
    let byte_off_vreg = if (memory.x86 && memory.indexed) || group_index || byte_index || shift == 0
    {
        initial_offset
    } else {
        to_bytes(function, &mut body_insts, lp.iv, next_inst_id)?
    };

    // Select register-offset memory directly while both operands are known.
    // Only x86 can scale a vector access by the scalar element width.
    let scale = if memory.x86 { lp.domain.elem_size() } else { 1 };
    let emit_access = |function: &mut SelectedFunction,
                       instructions: &mut Vec<SelectedInstruction>,
                       base: BasePointerSource,
                       place: PlaceId,
                       original: SelectedInstructionId,
                       lane_bytes: u8,
                       tap_bytes: u32,
                       store_value: Option<VirtualRegisterId>,
                       next_inst_id: &mut u32|
     -> Result<VirtualRegisterId, VectorizationError> {
        let base_key = tap_base_key(memory, base, lane_bytes, tap_bytes);
        let base_register = *base_ptr_map
            .get(&base_key)
            .ok_or(VectorizationError::MalformedLoop)?;
        let address = if memory.indexed {
            base_register
        } else {
            let addition = alloc_inst(next_inst_id);
            let address = push_vreg(function, gpr_class, u64_ty, addition, 2)?;
            instructions.push(build_inst(
                addition,
                SelectedInstructionKind::WrappingAddI64,
                constraints.add_i64,
                &[base_register, byte_off_vreg, address],
                catalog,
                op_prov.clone(),
            )?);
            address
        };
        let instruction = alloc_inst(next_inst_id);
        let byte_count = u32::from(lane_bytes) * vl as u32;
        let byte_offset = tap_sib_displacement(memory, base, tap_bytes).unwrap_or(0);
        let (value, role, key, kind) = match store_value {
            None if byte_count == 4 || byte_count == 8 => {
                let loaded = push_vreg(function, vec128_class, vec128_ty, instruction, 2)?;
                let (key, kind) = if byte_count == 4 {
                    if memory.x86 {
                        (
                            constraints
                                .packed_load32_indexed
                                .ok_or(VectorizationError::MalformedLoop)?,
                            SelectedInstructionKind::PackedLoad32ScaledIndexed {
                                byte_offset,
                                scale: lane_bytes,
                            },
                        )
                    } else {
                        (
                            memory.load,
                            SelectedInstructionKind::PackedLoad32ZeroExtendIndexed,
                        )
                    }
                } else {
                    (
                        constraints
                            .packed_load64_zero_extend_indexed
                            .ok_or(VectorizationError::MalformedLoop)?,
                        SelectedInstructionKind::PackedLoad64ZeroExtendIndexed {
                            byte_offset: if memory.x86 { byte_offset } else { 0 },
                            scale: if memory.x86 { lane_bytes } else { 8 },
                        },
                    )
                };
                (loaded, SelectedMemoryAccessRole::ReadPlace, key, kind)
            }
            None if byte_count == 16 && memory.wide() => {
                let loaded = push_vreg(function, vec128_class, vec128_ty, instruction, 2)?;
                let key = constraints
                    .packed_load32_indexed
                    .ok_or(VectorizationError::MalformedLoop)?;
                let kind = SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset,
                    scale: lane_bytes,
                };
                (loaded, SelectedMemoryAccessRole::ReadPlace, key, kind)
            }
            None => {
                let operand = if memory.indexed { 2 } else { 1 };
                let loaded = push_vreg(function, vector_class, vector_type, instruction, operand)?;
                let kind = if zmm {
                    if tap_bytes != 0 {
                        SelectedInstructionKind::PackedLoad512 {
                            byte_offset: tap_bytes,
                        }
                    } else {
                        SelectedInstructionKind::PackedLoadInteger512 { lane_bytes }
                    }
                } else if memory.wide() {
                    SelectedInstructionKind::PackedLoad256Indexed {
                        byte_offset,
                        scale: lane_bytes,
                    }
                } else if memory.indexed {
                    SelectedInstructionKind::PackedLoad128Indexed {
                        byte_offset,
                        scale: if group_index {
                            16
                        } else if memory.x86 {
                            lane_bytes
                        } else {
                            scale
                        },
                    }
                } else {
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }
                };
                (
                    loaded,
                    SelectedMemoryAccessRole::ReadPlace,
                    memory.load,
                    kind,
                )
            }
            Some(value) if byte_output => (
                value,
                SelectedMemoryAccessRole::WritePlace,
                memory.store,
                SelectedInstructionKind::PackedStore32Indexed,
            ),
            Some(value) if lp.narrow.is_some() && !memory.wide() => (
                value,
                SelectedMemoryAccessRole::WritePlace,
                constraints
                    .packed_store64_indexed
                    .ok_or(VectorizationError::MalformedLoop)?,
                SelectedInstructionKind::PackedStore64Indexed {
                    byte_offset: 0,
                    scale: if memory.x86 { 2 } else { 8 },
                },
            ),
            Some(value) => {
                let kind = if zmm {
                    SelectedInstructionKind::PackedStoreInteger512 { lane_bytes }
                } else if memory.wide() && lp.narrow.is_none() {
                    SelectedInstructionKind::PackedStore256Indexed { byte_offset, scale }
                } else if memory.indexed {
                    SelectedInstructionKind::PackedStore128Indexed {
                        byte_offset,
                        scale: if group_index {
                            16
                        } else if lp.narrow.is_some() {
                            2
                        } else {
                            scale
                        },
                    }
                } else {
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
                };
                (
                    value,
                    SelectedMemoryAccessRole::WritePlace,
                    memory.store,
                    kind,
                )
            }
        };
        let direct = [address, value];
        let indexed = [address, byte_off_vreg, value];
        instructions.push(build_inst(
            instruction,
            kind,
            key,
            if memory.indexed { &indexed } else { &direct },
            catalog,
            op_prov.clone(),
        )?);
        let byte_offset = match lp.narrow {
            Some(narrow) if store_value.is_none() => narrow.source_displacement,
            Some(_) => 0,
            None => place_index
                .access(function, original)
                .map_or(0, |access| access.byte_offset)
                .checked_add(tap_bytes)
                .ok_or(VectorizationError::MalformedLoop)?,
        };
        function.memory_accesses.push(SelectedMemoryAccess {
            instruction,
            origin: SelectedMemoryAccessOrigin::Operation(lp.owner_op),
            place,
            byte_offset,
            byte_count,
            role,
        });
        Ok(value)
    };
    let last_use = if memory.x86 || advance_bytes || lp.widening {
        lp.last_uses()
    } else {
        Vec::new()
    };
    let mut dag_vregs: Vec<VirtualRegisterId> = Vec::with_capacity(lp.dag.len());
    for (position, node) in lp.dag.iter().enumerate() {
        match node {
            VecDagNode::SignExtend { input, shift } => {
                // Shift the retained sign bit to bit 31, then replicate it
                // back down each lane. Wrapping preserves the low bits.
                let mut source = dag_vregs[*input];
                for (kind, key) in memory.sign_extension(*shift, constraints) {
                    let instruction = alloc_inst(next_inst_id);
                    let result = push_vreg(function, vector_class, vector_type, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        kind,
                        key.ok_or(VectorizationError::MalformedLoop)?,
                        &[source, result],
                        catalog,
                        op_prov.clone(),
                    )?);
                    source = result;
                }
                dag_vregs.push(source);
            }
            VecDagNode::Widening(operation) => {
                if memory.x86 {
                    let widening::Operation::Extend(extension, input) = *operation else {
                        return Err(VectorizationError::MalformedLoop);
                    };
                    let (kind, key) = x86::widen_instruction(extension, memory.wide(), constraints)
                        .ok_or(VectorizationError::MalformedLoop)?;
                    let instruction = alloc_inst(next_inst_id);
                    let result = push_vreg(function, vector_class, vector_type, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        kind,
                        key,
                        &[dag_vregs[input], result],
                        catalog,
                        op_prov.clone(),
                    )?);
                    dag_vregs.push(result);
                } else {
                    let (kind, key) = operation
                        .instruction(constraints)
                        .ok_or(VectorizationError::MalformedLoop)?;
                    let mut operation = *operation;
                    let inputs = operation.operands();
                    let instruction = alloc_inst(next_inst_id);
                    let result = push_vreg(
                        function,
                        vec128_class,
                        vec128_ty,
                        instruction,
                        inputs.len() as u16,
                    )?;
                    let mut operands = [result; 4];
                    for (slot, &input) in operands.iter_mut().zip(inputs.iter()) {
                        *slot = dag_vregs[input];
                    }
                    body_insts.push(build_inst(
                        instruction,
                        kind,
                        key,
                        &operands[..=inputs.len()],
                        catalog,
                        op_prov.clone(),
                    )?);
                    dag_vregs.push(result);
                }
            }
            VecDagNode::Load {
                base,
                place,
                instruction,
                lane_bytes,
                tap_elements,
                ..
            } => {
                let tap_bytes = tap_elements
                    .checked_mul(u32::from(*lane_bytes))
                    .ok_or(VectorizationError::MalformedLoop)?;
                dag_vregs.push(emit_access(
                    function,
                    &mut body_insts,
                    *base,
                    *place,
                    *instruction,
                    *lane_bytes,
                    tap_bytes,
                    None,
                    next_inst_id,
                )?);
            }
            VecDagNode::Broadcast(source) => {
                if zmm && matches!(source, UniformScalar::Literal(0)) {
                    let instruction = alloc_inst(next_inst_id);
                    let vector = push_vreg(function, vector_class, vector_type, instruction, 0)?;
                    vec_preheader.instructions.push(build_inst(
                        instruction,
                        SelectedInstructionKind::PackedMaterializeZero512,
                        constraints
                            .packed_materialize_zero_512
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[vector],
                        catalog,
                        op_prov.clone(),
                    )?);
                    dag_vregs.push(vector);
                    continue;
                }
                if memory.x86
                    && let UniformScalar::Float32(float_source) = *source
                {
                    let instruction = alloc_inst(next_inst_id);
                    let vector = push_vreg(function, vector_class, vector_type, instruction, 1)?;
                    let (kind, key) = if memory.wide() {
                        (
                            SelectedInstructionKind::PackedSplatF32x8Reg,
                            constraints.packed_splat_f32x8_reg,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedSseUnary128Reg {
                                operation:
                                    selected_instructions::instructions::SseUnaryOp::SplatFloat32,
                            },
                            constraints.packed_copy_128_reg,
                        )
                    };
                    vec_preheader.instructions.push(build_inst(
                        instruction,
                        kind,
                        key.ok_or(VectorizationError::MalformedLoop)?,
                        &[float_source, vector],
                        catalog,
                        op_prov.clone(),
                    )?);
                    dag_vregs.push(vector);
                    continue;
                }
                let scalar = match *source {
                    UniformScalar::Gpr(register) => register,
                    UniformScalar::Float32(source) => {
                        // FMOV transfers the original 32 bits, including a NaN
                        // payload or minus zero. DUP and the scalar tail share
                        // this live-in without any numerical conversion.
                        let instruction = alloc_inst(next_inst_id);
                        let bits = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
                        vec_preheader.instructions.push(build_inst(
                            instruction,
                            SelectedInstructionKind::Float32ToBits,
                            constraints
                                .float32_to_bits
                                .ok_or(VectorizationError::MalformedLoop)?,
                            &[source, bits],
                            catalog,
                            op_prov.clone(),
                        )?);
                        bits
                    }
                    UniformScalar::Literal(bits) => {
                        let instruction = alloc_inst(next_inst_id);
                        let register = push_vreg(function, gpr_class, u64_ty, instruction, 0)?;
                        vec_preheader.instructions.push(build_inst(
                            instruction,
                            SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::unsigned(
                                    bits,
                                ),
                            },
                            constraints.materialize_i64,
                            &[register],
                            catalog,
                            op_prov.clone(),
                        )?);
                        register
                    }
                };
                let instruction = alloc_inst(next_inst_id);
                let vector = push_vreg(function, vector_class, vector_type, instruction, 1)?;
                let lane_bytes = lp.domain.elem_size();
                let (kind, key) = if zmm {
                    (
                        SelectedInstructionKind::PackedBroadcastGpr512 { lane_bytes },
                        constraints.packed_load_512,
                    )
                } else if memory.wide() {
                    (
                        SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes },
                        constraints.packed_load_256,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedBroadcastGpr {
                            lane_bytes,
                            half_width: false,
                        },
                        constraints.packed_broadcast_gpr,
                    )
                };
                vec_preheader.instructions.push(build_inst(
                    instruction,
                    kind,
                    key.ok_or(VectorizationError::MalformedLoop)?,
                    &[scalar, vector],
                    catalog,
                    op_prov.clone(),
                )?);
                dag_vregs.push(vector);
            }
            VecDagNode::Binary {
                op: binary_op,
                lhs,
                rhs,
            } => {
                if memory.x86 && x86::is_u8_sad(lp, *binary_op) {
                    let (kind, key) = if memory.wide() {
                        (
                            SelectedInstructionKind::PackedSadU8x32Reg,
                            constraints
                                .packed_add_f32x8_reg
                                .ok_or(VectorizationError::MalformedLoop)?,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedSseBinary128Reg {
                                operation:
                                    selected_instructions::instructions::SseIntegerOp::SadUnsignedBytes,
                            },
                            constraints
                                .packed_binary_128_tied_left_reg
                                .ok_or(VectorizationError::MalformedLoop)?,
                        )
                    };
                    let (left, right, copy) = if !memory.wide() {
                        x86::destructive_inputs(lp, &last_use, position, *binary_op, *lhs, *rhs)
                    } else {
                        (*lhs, *rhs, false)
                    };
                    let mut vlhs = dag_vregs[left];
                    let vrhs = dag_vregs[right];
                    if copy {
                        let instruction = alloc_inst(next_inst_id);
                        let scratch =
                            push_vreg(function, vector_class, vector_type, instruction, 1)?;
                        body_insts.push(build_inst(
                            instruction,
                            SelectedInstructionKind::PackedCopy128Reg,
                            constraints
                                .packed_copy_128_reg
                                .ok_or(VectorizationError::MalformedLoop)?,
                            &[vlhs, scratch],
                            catalog,
                            op_prov.clone(),
                        )?);
                        vlhs = scratch;
                    }
                    let op_id = alloc_inst(next_inst_id);
                    let vres = push_vreg(function, vector_class, vector_type, op_id, 2)?;
                    body_insts.push(build_inst(
                        op_id,
                        kind,
                        key,
                        &[vlhs, vrhs, vres],
                        catalog,
                        op_prov.clone(),
                    )?);
                    dag_vregs.push(vres);
                    continue;
                }
                if memory.x86
                    && let VectorBinaryOp::Difference { operation, .. } = *binary_op
                    && let Some(((max_kind, max_key), (min_kind, min_key), (sub_kind, sub_key))) =
                        x86::ordered_difference_ops(operation, memory.width, constraints)
                {
                    let vlhs = dag_vregs[*lhs];
                    let vrhs = dag_vregs[*rhs];
                    let maximum_value = if memory.wide() {
                        let id = alloc_inst(next_inst_id);
                        let result = push_vreg(function, vector_class, vector_type, id, 2)?;
                        body_insts.push(build_inst(
                            id,
                            max_kind,
                            max_key,
                            &[vlhs, vrhs, result],
                            catalog,
                            op_prov.clone(),
                        )?);
                        result
                    } else {
                        let copy_id = alloc_inst(next_inst_id);
                        let copy_register =
                            push_vreg(function, vector_class, vector_type, copy_id, 1)?;
                        body_insts.push(build_inst(
                            copy_id,
                            SelectedInstructionKind::PackedCopy128Reg,
                            constraints
                                .packed_copy_128_reg
                                .ok_or(VectorizationError::MalformedLoop)?,
                            &[vlhs, copy_register],
                            catalog,
                            op_prov.clone(),
                        )?);
                        let id = alloc_inst(next_inst_id);
                        let result = push_vreg(function, vector_class, vector_type, id, 2)?;
                        body_insts.push(build_inst(
                            id,
                            max_kind,
                            max_key,
                            &[copy_register, vrhs, result],
                            catalog,
                            op_prov.clone(),
                        )?);
                        result
                    };
                    let minimum_value = if memory.wide() {
                        let id = alloc_inst(next_inst_id);
                        let result = push_vreg(function, vector_class, vector_type, id, 2)?;
                        body_insts.push(build_inst(
                            id,
                            min_kind,
                            min_key,
                            &[vlhs, vrhs, result],
                            catalog,
                            op_prov.clone(),
                        )?);
                        result
                    } else {
                        let copy_id = alloc_inst(next_inst_id);
                        let copy_register =
                            push_vreg(function, vector_class, vector_type, copy_id, 1)?;
                        body_insts.push(build_inst(
                            copy_id,
                            SelectedInstructionKind::PackedCopy128Reg,
                            constraints
                                .packed_copy_128_reg
                                .ok_or(VectorizationError::MalformedLoop)?,
                            &[vlhs, copy_register],
                            catalog,
                            op_prov.clone(),
                        )?);
                        let id = alloc_inst(next_inst_id);
                        let result = push_vreg(function, vector_class, vector_type, id, 2)?;
                        body_insts.push(build_inst(
                            id,
                            min_kind,
                            min_key,
                            &[copy_register, vrhs, result],
                            catalog,
                            op_prov.clone(),
                        )?);
                        result
                    };
                    let sub_id = alloc_inst(next_inst_id);
                    let vres = push_vreg(function, vector_class, vector_type, sub_id, 2)?;
                    body_insts.push(build_inst(
                        sub_id,
                        sub_kind,
                        sub_key,
                        &[maximum_value, minimum_value, vres],
                        catalog,
                        op_prov.clone(),
                    )?);
                    dag_vregs.push(vres);
                    continue;
                }
                let (kind, key) = memory
                    .binary(*binary_op, constraints)
                    .ok_or(VectorizationError::MalformedLoop)?;
                let (left, right, copy) =
                    if matches!(kind, SelectedInstructionKind::PackedSseBinary128Reg { .. }) {
                        x86::destructive_inputs(lp, &last_use, position, *binary_op, *lhs, *rhs)
                    } else {
                        (*lhs, *rhs, false)
                    };
                let mut vlhs = dag_vregs[left];
                let vrhs = dag_vregs[right];
                if copy {
                    let instruction = alloc_inst(next_inst_id);
                    let scratch = push_vreg(function, vector_class, vector_type, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        SelectedInstructionKind::PackedCopy128Reg,
                        constraints
                            .packed_copy_128_reg
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[vlhs, scratch],
                        catalog,
                        op_prov.clone(),
                    )?);
                    vlhs = scratch;
                }
                let op_id = alloc_inst(next_inst_id);
                let vres = push_vreg(function, vector_class, vector_type, op_id, 2)?;
                let op_inst = build_inst(
                    op_id,
                    kind,
                    key,
                    &[vlhs, vrhs, vres],
                    catalog,
                    op_prov.clone(),
                )?;
                body_insts.push(op_inst);
                let mut emit = unroll::Emitter {
                    function,
                    constraints,
                    catalog,
                    next_id: next_inst_id,
                    provenance: op_prov.clone(),
                };
                dag_vregs.push(emit.finish_binary(*binary_op, vres, memory, &mut body_insts)?);
            }
            VecDagNode::Select {
                compare,
                cmp_lhs,
                cmp_rhs,
                when_true,
                when_false,
            } => {
                let mut emit = unroll::Emitter {
                    function,
                    constraints,
                    catalog,
                    next_id: next_inst_id,
                    provenance: op_prov.clone(),
                };
                let selected = emit_vector_select(
                    &mut emit,
                    memory,
                    *compare,
                    dag_vregs[*cmp_lhs],
                    dag_vregs[*cmp_rhs],
                    dag_vregs[*when_true],
                    dag_vregs[*when_false],
                    &mut body_insts,
                )?;
                dag_vregs.push(selected);
            }
        }
    }

    let mut stored = dag_vregs[lp.root];
    if let Some(narrow) = lp.narrow {
        use SelectedInstructionKind as Kind;
        let keys = constraints;
        let packed = |function: &mut SelectedFunction,
                      instructions: &mut Vec<SelectedInstruction>,
                      kind,
                      key: Option<RegisterConstraintKey>,
                      inputs: &[VirtualRegisterId],
                      next_id: &mut u32| {
            let instruction = alloc_inst(next_id);
            let result = push_vreg(
                function,
                vec128_class,
                vec128_ty,
                instruction,
                inputs.len() as u16,
            )?;
            let mut operands = [result; 4];
            operands[..inputs.len()].copy_from_slice(inputs);
            instructions.push(build_inst(
                instruction,
                kind,
                key.ok_or(VectorizationError::MalformedLoop)?,
                &operands[..=inputs.len()],
                catalog,
                op_prov.clone(),
            )?);
            Ok::<_, VectorizationError>(result)
        };
        let (kind, key) = match narrow.conversion {
            NarrowConversion::Saturating(..) => (
                Kind::PackedNarrowI32x4ToI16x4SaturatingReg,
                keys.packed_narrow_i32x4_to_i16x4_saturating_reg,
            ),
            NarrowConversion::Wrapping(_) if memory.wide() => {
                // PACKSSDW is exact only after every low halfword was sign extended.
                // Packing a duplicate input and restoring linear order puts all
                // eight original low halves in the first XMM lane.
                for (kind, key) in memory.sign_extension(16, constraints) {
                    let instruction = alloc_inst(next_inst_id);
                    let result = push_vreg(function, vector_class, vector_type, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        kind,
                        key.ok_or(VectorizationError::MalformedLoop)?,
                        &[stored, result],
                        catalog,
                        op_prov.clone(),
                    )?);
                    stored = result;
                }
                let instruction = alloc_inst(next_inst_id);
                let packed = push_vreg(function, vector_class, vector_type, instruction, 2)?;
                body_insts.push(build_inst(
                    instruction,
                    Kind::PackedPackI32x8ToI16x16Reg,
                    keys.packed_add_f32x8_reg
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[stored, stored, packed],
                    catalog,
                    op_prov.clone(),
                )?);
                stored = packed;
                (
                    Kind::PackedExtractLow128Of256Reg,
                    keys.packed_extract_128_of_256_reg,
                )
            }
            NarrowConversion::Wrapping(_) => (
                Kind::PackedNarrowI32x4ToI16x4WrappingReg,
                keys.packed_narrow_i32x4_to_i16x4_wrapping_reg,
            ),
        };
        if let NarrowConversion::Saturating(_, Some(scale)) = narrow.conversion {
            let preheader = &mut vec_preheader.instructions;
            let broadcast = Kind::PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            };
            let bias = materialize(function, preheader, u64::from(scale.bias), next_inst_id)?;
            let bias = packed(
                function,
                preheader,
                broadcast,
                keys.packed_broadcast_gpr,
                &[bias],
                next_inst_id,
            )?;
            let sum = packed(
                function,
                &mut body_insts,
                Kind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg,
                &[stored, bias],
                next_inst_id,
            )?;
            let adjusted = packed(
                function,
                &mut body_insts,
                Kind::PackedShiftRightArithmeticI32x4Reg { count: scale.shift },
                keys.packed_shift_right_i32x4_reg,
                &[sum],
                next_inst_id,
            )?;
            stored = if let Some((mode, when_nonzero)) = scale.when {
                // The scalar branch tests the whole register. Form its mask
                // once, without assuming the input is a canonical Boolean.
                let all = materialize(function, preheader, u64::MAX, next_inst_id)?;
                preheader.push(build_inst(
                    alloc_inst(next_inst_id),
                    Kind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[mode],
                    catalog,
                    op_prov.clone(),
                )?);
                let instruction = alloc_inst(next_inst_id);
                let mask = push_vreg(function, gpr_class, u64_ty, instruction, 2)?;
                let condition = if when_nonzero {
                    selected_instructions::SelectI64Condition::NotEqual
                } else {
                    selected_instructions::SelectI64Condition::Equal
                };
                preheader.push(build_inst(
                    instruction,
                    Kind::SelectI64 { condition },
                    keys.select_i64.ok_or(VectorizationError::MalformedLoop)?,
                    &[all, initial_offset, mask],
                    catalog,
                    op_prov.clone(),
                )?);
                let mask = packed(
                    function,
                    preheader,
                    broadcast,
                    keys.packed_broadcast_gpr,
                    &[mask],
                    next_inst_id,
                )?;
                packed(
                    function,
                    &mut body_insts,
                    Kind::PackedBitSelectI16x8Reg,
                    keys.packed_bit_select_i16x8_reg,
                    &[mask, adjusted, stored],
                    next_inst_id,
                )?
            } else {
                adjusted
            };
        }
        stored = packed(
            function,
            &mut body_insts,
            kind,
            key,
            &[stored],
            next_inst_id,
        )?;
        if byte_output {
            // Clamping to i16 first preserves the entire unsigned byte range.
            stored = packed(
                function,
                &mut body_insts,
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg,
                keys.packed_narrow_i16x8_to_u8x8_saturating_reg,
                &[stored],
                next_inst_id,
            )?;
        }
        // Low16(value << count) equals Low16(Low16(value) << count).
        // SSHL and PSLLW zero a halfword for counts 16..31. Masking to four
        // bits here would incorrectly turn those into shifts 0..15.
        if let NarrowConversion::Wrapping(Some(shift)) = narrow.conversion {
            let amount = match shift {
                WordShift::Masked(register) => register,
                WordShift::LowFiveBits(source) => {
                    let instruction = alloc_inst(next_inst_id);
                    let masked = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
                    vec_preheader.instructions.push(build_inst(
                        instruction,
                        SelectedInstructionKind::BitwiseAndI64Mask { width: 5 },
                        constraints.extend_integer_word,
                        &[source, masked],
                        catalog,
                        op_prov.clone(),
                    )?);
                    masked
                }
            };
            // PSLLW consumes one unsigned low quadword count. Broadcasting
            // would make even a shift by one exceed the lane width.
            let (count_kind, count_key, shift_kind, shift_key) = if memory.x86 {
                (
                    Kind::PackedFromGpr64ZeroExtend,
                    keys.packed_from_gpr64_zero_extend,
                    Kind::PackedShiftLeftUniformI16x8Reg,
                    keys.packed_binary_128_tied_left_reg,
                )
            } else {
                (
                    Kind::PackedBroadcastGpr {
                        lane_bytes: 2,
                        half_width: false,
                    },
                    keys.packed_broadcast_gpr,
                    Kind::PackedShiftLanesI16x8Reg,
                    keys.packed_shift_lanes_i16x8_reg,
                )
            };
            let count = packed(
                function,
                &mut vec_preheader.instructions,
                count_kind,
                count_key,
                &[amount],
                next_inst_id,
            )?;
            stored = packed(
                function,
                &mut body_insts,
                shift_kind,
                shift_key,
                &[stored, count],
                next_inst_id,
            )?;
        }
    }
    if let LoopOutput::Store {
        base,
        place,
        instruction,
    } = lp.output
    {
        emit_access(
            function,
            &mut body_insts,
            base,
            place,
            instruction,
            store_bytes,
            0,
            Some(stored),
            next_inst_id,
        )?;
    }

    let counter = if group_index || advance_bytes {
        initial_offset
    } else {
        lp.iv
    };
    let tail_update = body_insts.len();
    let iv_add_id = alloc_inst(next_inst_id);
    let iv_next_vreg = push_vreg(function, gpr_class, u64_ty, iv_add_id, 2)?;
    let iv_add_instruction = build_inst(
        iv_add_id,
        SelectedInstructionKind::WrappingAddI64,
        constraints.add_i64,
        &[counter, step_register, iv_next_vreg],
        catalog,
        op_prov.clone(),
    )?;
    body_insts.push(iv_add_instruction);

    let iv_copy_id = alloc_inst(next_inst_id);
    let iv_copy_instruction = build_inst(
        iv_copy_id,
        SelectedInstructionKind::CopyI64,
        constraints.copy_i64,
        &[iv_next_vreg, counter],
        catalog,
        op_prov.clone(),
    )?;
    body_insts.push(iv_copy_instruction);

    // A constant smaller than two full vectors has no vector backedge.
    let terminator = if single_vector {
        SelectedTerminator::Jump {
            instruction: build_inst(
                alloc_inst(next_inst_id),
                SelectedInstructionKind::Jump,
                constraints.jump,
                &[],
                catalog,
                op_prov.clone(),
            )?,
            successor: op_cont_edge(vector_exit),
        }
    } else {
        // A loop backedge must be the taken edge. Layout cannot put the
        // vector body immediately after itself as a fallthrough block.
        let branch = |kind, next_id: &mut u32| {
            build_inst(
                alloc_inst(next_id),
                kind,
                constraints.conditional_branch,
                &[],
                catalog,
                op_prov.clone(),
            )
        };
        if let LoopLimit::Register(limit) = lp.limit
            && !advance_bytes
            && !memory.x86
            && !group_index
        {
            compare_remaining(function, &mut body_insts, limit, next_inst_id)?;
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: branch(
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                    next_inst_id,
                )?,
                when_not_less: op_cont_edge(vec_body_id),
                when_less: op_cont_edge(scalar_header_id),
            }
        } else {
            body_insts.push(compare_index(
                alloc_inst(next_inst_id),
                counter,
                backedge_cutoff,
            )?);
            SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch(
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    next_inst_id,
                )?,
                when_less: op_cont_edge(vec_body_id),
                when_not_less: op_cont_edge(vector_exit),
            }
        }
    };
    function.blocks.push(vec_preheader);
    function.blocks.push(SelectedBlock {
        id: vec_body_id,
        origin: op_origin,
        instructions: body_insts,
        terminator,
    });
    if scaled_counter || group_index || matches!(lp.output, LoopOutput::Reduce(_)) || overlap {
        let mut emit = unroll::Emitter {
            function,
            constraints,
            catalog,
            next_id: next_inst_id,
            provenance: op_prov.clone(),
        };
        let recovery = if memory.x86 {
            Vec::new()
        } else {
            emit.recover_index(lp, counter, false)?
        };
        if overlap {
            // Re-enter the distance guard with exactly one vector left.
            // This rebuilds biased bases from a possibly unaligned start.
            unroll::finish_map(
                &mut emit,
                lp,
                recovery,
                vl,
                vector_exit,
                op_cont_edge(vec_guard_id),
                op_cont_edge(scalar_header_id),
                op_origin,
            )?;
        } else {
            function.blocks.push(SelectedBlock {
                id: vector_exit,
                origin: op_origin,
                instructions: recovery,
                terminator: SelectedTerminator::Jump {
                    instruction: build_inst(
                        alloc_inst(next_inst_id),
                        SelectedInstructionKind::Jump,
                        constraints.jump,
                        &[],
                        catalog,
                        op_prov.clone(),
                    )?,
                    successor: op_cont_edge(batch_header_id.unwrap_or(scalar_header_id)),
                },
            });
        }
    }
    // The group guard and the single-vector cleanup must use the same units.
    if advance_bytes
        || lp.widening
        || (memory.x86
            && !zmm
            && lp.narrow.is_none()
            && (!single_vector || matches!(lp.output, LoopOutput::Reduce(_))))
    {
        unroll::GroupLoop {
            memory,
            candidate: lp,
            bases: &base_ptr_map,
            dag_vregs: &dag_vregs,
            last_use: &last_use,
            place_index,
            counter,
            cutoff: backedge_cutoff,
            preheader: vec_preheader_id,
            tail: vec_body_id,
            tail_update,
            exit: vector_exit,
            overlap_entry: overlap.then_some((vec_guard_id, scalar_header_id)),
            remaining: remaining_register,
        }
        .prepend(function, constraints, catalog, next_inst_id, op_prov)?;
    }

    Ok(())
}

pub(super) fn build_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    virtual_registers: &[VirtualRegisterId],
    catalog: &PreparedRegisterConstraintCatalog,
    provenance: SelectedInstructionProvenance,
) -> Result<SelectedInstruction, VectorizationError> {
    let constraint_row = row(catalog, key)?;
    if constraint_row.operands.len() != virtual_registers.len() {
        return Err(VectorizationError::MalformedLoop);
    }
    let operands = constraint_row
        .operands
        .iter()
        .zip(virtual_registers.iter())
        .map(|(spec, &virtual_register)| SelectedOperand {
            operand: spec.operand,
            virtual_register,
            access: spec.access,
            class: spec.class,
            fixed_view: spec.fixed_view,
            early_clobber: spec.early_clobber,
            tied_to: spec.tied_to,
        })
        .collect();
    Ok(SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands,
        implicit_uses: constraint_row.implicit_uses.as_slice().into(),
        implicit_defs: constraint_row.implicit_defs.as_slice().into(),
        clobbers: constraint_row.clobbers.as_slice().into(),
        provenance,
    })
}
