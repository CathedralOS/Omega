// x86-64 memory-source ALU/compare operand folding.
// Mirrors Omega `addressing/address-mode-fold/x86_memory_alu_fold.omg`.

use super::*;

/// Fuses single-use same-block `Load64`/`Load8` instructions directly into
/// x86-64 memory-source `CompareMemI64`, `CompareMemI64Immediate`, and `AddMemI64`
/// instructions when no intervening memory effect, trap, or live flag conflict exists.
pub(in crate::selected_rewrites::vector_promotion) fn fold_x86_scalar_memory_alu_operands_in(
    scratch: &mut AddressFoldScratch,
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    mut on_mem_remap: impl FnMut(SelectedInstructionId, SelectedInstructionId),
) -> bool {
    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return false;
    }
    let cmp_mem_row = keys
        .compare_mem_i64
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let cmp_mem_imm_row = keys
        .compare_mem_i64_immediate
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let add_mem_row = keys
        .add_mem_i64
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    if cmp_mem_row.is_none() && cmp_mem_imm_row.is_none() && add_mem_row.is_none() {
        return false;
    }
    if !function.blocks.iter().any(|block| {
        block.instructions.len() >= 2
            && block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64 { .. } | SelectedInstructionKind::Load8 { .. }
                )
            })
    }) {
        return false;
    }
    let Some(flags_units) = environment
        .physical()
        .model()
        .view_named("condition_flags")
        .map(|view| view.units.as_slice())
    else {
        return false;
    };
    let touches_flags = |units: &[register_model::RegisterUnitId]| {
        units.iter().any(|unit| flags_units.contains(unit))
    };

    let settled_blocks = &mut scratch.settled_blocks;
    let has_settlements = cleanup::collect_settled_blocks_into(function, settled_blocks);
    let flags_live_on_entry = scratch.flags.compute(&function.blocks, flags_units);
    let use_counts = &mut scratch.use_counts;
    let origin_index = &mut scratch.origins;
    cleanup::collect_vreg_uses(function, use_counts, Some(origin_index));
    let protected_foreign_ops = scratch.foreign_operations.reset();
    cleanup::collect_protected_foreign_ops_into(function, protected_foreign_ops);
    let has_protected_foreign_ops = !protected_foreign_ops.is_empty();
    let protected_structural_obs_insts = &mut scratch.protected_structural_obs_insts;
    protected_structural_obs_insts.clear();
    for register in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralObservation { instruction, .. } = register.origin {
            protected_structural_obs_insts.insert(instruction.0);
        }
    }

    let is_trap_and_memory_free = |inst: &SelectedInstruction| -> bool {
        register_op_purity(&inst.kind).is_some()
            || matches!(
                inst.kind,
                SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ExtendIntegerWord(_)
                    | SelectedInstructionKind::BitwiseAndI64
                    | SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::BitwiseNotI64
                    | SelectedInstructionKind::LzcntU64
                    | SelectedInstructionKind::LzcntU32
                    | SelectedInstructionKind::LeadingZerosNonZeroU64
                    | SelectedInstructionKind::LeadingZerosNonZeroU32
                    | SelectedInstructionKind::TrailingZerosNonZeroU64
                    | SelectedInstructionKind::TrailingZerosNonZeroU32
                    | SelectedInstructionKind::Bmi1TrailingZerosU64
                    | SelectedInstructionKind::Bmi1TrailingZerosU32
                    | SelectedInstructionKind::TrailingZerosU64
                    | SelectedInstructionKind::TrailingZerosU32
                    | SelectedInstructionKind::LeadingZerosU64
                    | SelectedInstructionKind::LeadingZerosU32
                    | SelectedInstructionKind::SwapBytesU64
                    | SelectedInstructionKind::SwapBytesU32
                    | SelectedInstructionKind::CountOnesU64
                    | SelectedInstructionKind::CountOnesU32
                    | SelectedInstructionKind::Sse42CountOnesU64
                    | SelectedInstructionKind::Sse42CountOnesU32
                    | SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                    | SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64
                    | SelectedInstructionKind::CompareI64Immediate { .. }
                    | SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
                    | SelectedInstructionKind::MaterializeBooleanU64LessThan
                    | SelectedInstructionKind::MaterializeBooleanI64LessThan
                    | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                    | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                    | SelectedInstructionKind::SelectI64 { .. }
            )
    };

    let mut changed = false;
    let removed = scratch.removed.reset();
    for block in &mut function.blocks {
        let len = block.instructions.len();
        if len < 2 || (has_settlements && settled_blocks.contains(block.id.0)) {
            continue;
        }
        removed.clear();
        removed.resize(len, false);
        let mut block_removed = false;

        for load_index in 0..len {
            if removed[load_index] {
                continue;
            }
            let (width, byte_offset, base, loaded, is_protected, load_has_work, load_has_obl) = {
                let load = &block.instructions[load_index];
                if load.operands.len() != 2
                    || !load.implicit_uses.is_empty()
                    || !load.implicit_defs.is_empty()
                    || !load.clobbers.is_empty()
                    || !load.provenance.edges_slice().is_empty()
                    || load.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || operand.early_clobber
                    })
                {
                    continue;
                }
                let is_prot =
                    (has_protected_foreign_ops
                        && load.provenance.operations_slice().iter().any(|operation| {
                            protected_foreign_ops.binary_search(operation).is_ok()
                        }))
                        || protected_structural_obs_insts.contains(load.id.0)
                        || origin_index.has_other(load.id, load.operands[1].virtual_register);
                // Targeted post-index load folding recognizes only Load8 and Load64; other kinds are skipped.
                let (width, byte_offset) = match load.kind {
                    SelectedInstructionKind::Load64 { byte_offset } => (8u8, byte_offset),
                    SelectedInstructionKind::Load8 { byte_offset } => (1u8, byte_offset),
                    SelectedInstructionKind::LoadPacked { .. }
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::ByteViewAddress
                    | SelectedInstructionKind::Load8Indexed
                    | SelectedInstructionKind::Load16Indexed
                    | SelectedInstructionKind::Load32Indexed
                    | SelectedInstructionKind::Load64Indexed
                    | SelectedInstructionKind::LoadIndexed { .. }
                    | SelectedInstructionKind::StoreIndexed { .. }
                    | SelectedInstructionKind::CompareMemI64 { .. }
                    | SelectedInstructionKind::CompareMemI64Immediate { .. }
                    | SelectedInstructionKind::AddMemI64 { .. }
                    | SelectedInstructionKind::Load64Pair { .. }
                    | SelectedInstructionKind::Store64Pair { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::ImageAddress { .. }
                    | SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        continue;
                    }
                };
                (
                    width,
                    byte_offset,
                    load.operands[0].virtual_register,
                    load.operands[1].virtual_register,
                    is_prot,
                    !load.provenance.work_slice().is_empty(),
                    load.provenance.has_any_obligations(),
                )
            };
            if is_protected {
                continue;
            }
            let Ok(disp) = i32::try_from(byte_offset) else {
                continue;
            };
            if base == loaded
                || is_multi_def(loaded)
                || is_multi_def(base)
                || use_counts.get(loaded.0).copied().unwrap_or(0) != 1
            {
                continue;
            }

            // Locate the sole use later in this same block while ensuring no intervening
            // memory effect, trap, call, barrier, or redefinition of `base`.
            let mut target_use: Option<usize> = None;
            let mut safe = true;
            for (mid_index, mid) in block.instructions.iter().enumerate().skip(load_index + 1) {
                if removed[mid_index] {
                    continue;
                }
                let uses_loaded_count = mid
                    .operands
                    .iter()
                    .filter(|operand| {
                        matches!(
                            operand.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) && operand.virtual_register == loaded
                    })
                    .count();
                if uses_loaded_count > 0 {
                    if uses_loaded_count == 1
                        && mid.implicit_uses.is_empty()
                        && !mid.operands.iter().any(|operand| {
                            operand.fixed_view.is_some()
                                || operand.tied_to.is_some()
                                || operand.early_clobber
                        })
                        && (!has_protected_foreign_ops
                            || !mid.provenance.operations_slice().iter().any(|operation| {
                                protected_foreign_ops.binary_search(operation).is_ok()
                            }))
                    {
                        target_use = Some(mid_index);
                    }
                    break;
                }
                if !is_trap_and_memory_free(mid)
                    || mid.kind.effect().may_trap
                    || ((load_has_work || load_has_obl)
                        && (mid.provenance.has_any_obligations()
                            || (load_has_obl && !mid.provenance.work_slice().is_empty())))
                {
                    safe = false;
                    break;
                }
                if mid.operands.iter().any(|operand| {
                    matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && operand.virtual_register == base
                }) {
                    safe = false;
                    break;
                }
            }
            let Some(use_idx) = target_use.filter(|_| safe) else {
                continue;
            };

            let dummy_vreg = VirtualRegisterId(0);
            // Targeted constant-index folding recognizer; other instructions are skipped.
            let replacement = match block.instructions[use_idx].kind {
                SelectedInstructionKind::CompareI64 if width == 8 => {
                    if let (Some((key, row)), [op0, op1]) =
                        (cmp_mem_row, block.instructions[use_idx].operands.as_slice())
                    {
                        let r0 = op0.virtual_register;
                        let r1 = op1.virtual_register;
                        if r0 == loaded && r1 != loaded {
                            Some((
                                SelectedInstructionKind::CompareMemI64 {
                                    byte_offset: disp,
                                    mem_on_left: true,
                                },
                                key,
                                row,
                                [r1, base, dummy_vreg],
                                2usize,
                            ))
                        } else if r1 == loaded && r0 != loaded {
                            Some((
                                SelectedInstructionKind::CompareMemI64 {
                                    byte_offset: disp,
                                    mem_on_left: false,
                                },
                                key,
                                row,
                                [r0, base, dummy_vreg],
                                2usize,
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::CompareI64Immediate { immediate } => {
                    if let Some((key, row)) = cmp_mem_imm_row {
                        if width == 8 {
                            let fits_i32 = match immediate.into_integer_value() {
                                IntegerValue::Signed(signed_value) => {
                                    i32::try_from(signed_value).is_ok()
                                }
                                IntegerValue::Unsigned(unsigned_value) => {
                                    i32::try_from(unsigned_value).is_ok()
                                }
                            };
                            fits_i32.then_some((
                                SelectedInstructionKind::CompareMemI64Immediate {
                                    immediate,
                                    byte_offset: disp,
                                    byte_size: 8,
                                },
                                key,
                                row,
                                [base, dummy_vreg, dummy_vreg],
                                1usize,
                            ))
                        } else {
                            // `Load8` zero-extends to 64 bits: folding into 8-bit `cmp [mem], imm8`
                            // preserves ZF and unsigned CF iff imm fits `u8` and all flag consumers
                            // before the next flag kill only observe unsigned/equality conditions.
                            let fits_u8 = integer_value_to_u64(immediate.into_integer_value())
                                .is_some_and(|value| value <= 255);
                            let mut unsigned_or_eq_only = fits_u8;
                            if unsigned_or_eq_only {
                                let mut killed = false;
                                for (k_idx, after) in
                                    block.instructions.iter().enumerate().skip(use_idx + 1)
                                {
                                    if removed[k_idx] {
                                        continue;
                                    }
                                    if touches_flags(&after.implicit_uses)
                                        && !matches!(
                                            after.kind,
                                            SelectedInstructionKind::MaterializeBooleanEqual
                                                | SelectedInstructionKind::MaterializeBooleanNotEqual
                                                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                                                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                                        )
                                    {
                                        unsigned_or_eq_only = false;
                                        break;
                                    }
                                    if touches_flags(&after.implicit_defs)
                                        || touches_flags(&after.clobbers)
                                    {
                                        killed = true;
                                        break;
                                    }
                                }
                                if unsigned_or_eq_only && !killed {
                                    unsigned_or_eq_only = matches!(
                                        terminator_instruction(&block.terminator).kind,
                                        SelectedInstructionKind::ConditionalBranchZero
                                            | SelectedInstructionKind::ConditionalBranchNonZero
                                            | SelectedInstructionKind::ConditionalBranchU64LessThan
                                            | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                                            | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
                                            | SelectedInstructionKind::ConditionalBranchU64GreaterThan
                                    ) && super::strength_reduce::flags_dead_into_successors(
                                        &block.terminator,
                                        flags_live_on_entry,
                                    );
                                }
                            }
                            unsigned_or_eq_only.then_some((
                                SelectedInstructionKind::CompareMemI64Immediate {
                                    immediate,
                                    byte_offset: disp,
                                    byte_size: 1,
                                },
                                key,
                                row,
                                [base, dummy_vreg, dummy_vreg],
                                1usize,
                            ))
                        }
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::WrappingAddI64
                | SelectedInstructionKind::ExactAddI64 { .. }
                    if width == 8 =>
                {
                    // `AddMemI64` clobbers RFLAGS, so only fuse when RFLAGS is provably dead.
                    let mut flags_live_into_reader = false;
                    let mut flags_dead = false;
                    for (k_idx, after) in block.instructions.iter().enumerate().skip(use_idx + 1) {
                        if removed[k_idx] {
                            continue;
                        }
                        if touches_flags(&after.implicit_uses) {
                            flags_live_into_reader = true;
                            break;
                        }
                        if touches_flags(&after.implicit_defs) || touches_flags(&after.clobbers) {
                            flags_dead = true;
                            break;
                        }
                    }
                    if !flags_live_into_reader
                        && !flags_dead
                        && !touches_flags(&terminator_instruction(&block.terminator).implicit_uses)
                    {
                        flags_dead = matches!(block.terminator, SelectedTerminator::Return { .. });
                    }
                    if flags_dead
                        && let (Some((key, row)), [op0, op1, op2]) =
                            (add_mem_row, block.instructions[use_idx].operands.as_slice())
                    {
                        let r0 = op0.virtual_register;
                        let r1 = op1.virtual_register;
                        let destination = op2.virtual_register;
                        if r0 == loaded && r1 != loaded {
                            Some((
                                SelectedInstructionKind::AddMemI64 { byte_offset: disp },
                                key,
                                row,
                                [r1, base, destination],
                                3usize,
                            ))
                        } else if r1 == loaded && r0 != loaded {
                            Some((
                                SelectedInstructionKind::AddMemI64 { byte_offset: disp },
                                key,
                                row,
                                [r0, base, destination],
                                3usize,
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64
                | SelectedInstructionKind::CompareShiftedI64 { .. }
                | SelectedInstructionKind::CompareShiftedI32 { .. }
                | SelectedInstructionKind::TestShiftedI64 { .. }
                | SelectedInstructionKind::TestShiftedI32 { .. }
                | SelectedInstructionKind::ConditionalCompareI64 { .. }
                | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
                | SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::MaterializeBooleanEqual
                | SelectedInstructionKind::MaterializeBooleanNotEqual
                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan
                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                | SelectedInstructionKind::SelectTransformedI64 { .. }
                | SelectedInstructionKind::SelectI64 { .. }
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
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => None,
            };

            if let Some((new_kind, new_key, new_row, new_vregs, new_vreg_count)) = replacement
                && block.instructions[use_idx]
                    .implicit_defs
                    .iter()
                    .all(|unit| new_row.implicit_defs.contains(unit))
            {
                let mut merged_prov = block.instructions[use_idx].provenance.clone();
                cleanup::merge_provenance_into(
                    &mut merged_prov,
                    block.instructions[load_index].provenance.clone(),
                );
                if merged_prov.work_settles_only_claimed_sites() {
                    let load_id = block.instructions[load_index].id;
                    let _ = std::mem::take(&mut block.instructions[load_index].provenance);
                    removed[load_index] = true;
                    block_removed = true;
                    let consumer = &mut block.instructions[use_idx];
                    consumer.kind = new_kind;
                    consumer.constraint = new_key;
                    consumer.operands = make_operands(new_row, &new_vregs[..new_vreg_count]).into();
                    consumer.implicit_uses = (new_row.implicit_uses).as_slice().into();
                    consumer.implicit_defs = (new_row.implicit_defs).as_slice().into();
                    consumer.clobbers = (new_row.clobbers).as_slice().into();
                    consumer.provenance = merged_prov;
                    on_mem_remap(load_id, consumer.id);
                    changed = true;
                }
            }
        }

        if block_removed {
            let mut instruction_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !removed[instruction_index];
                instruction_index += 1;
                keep
            });
        }
    }
    changed
}
