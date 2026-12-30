// Single-use `movemask(a) | movemask(b)` / `&` bitwise fusion into vector
// bitwise ops followed by a single `PackedMovemaskU8x16Reg`. Mirrors Omega `movemask.omg`.

use super::*;

/// Fuses single-use `BitwiseOrI64`/`BitwiseAndI64` of two `PackedMovemaskU8x16Reg`
/// results into a single vector bitwise op followed by one `PackedMovemaskU8x16Reg`.
/// `movemask(a) | movemask(b) == movemask(a | b)` and `&` hold lane-by-lane on bit 7.
pub(super) fn fuse_movemask_bitwise_ops(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    multi_def_vregs: &VregSet,
) -> bool {
    let Some(mm_key) = packed_keys.movemask_u8x16_reg else {
        return false;
    };
    let Some(mm_row) = environment.constraint(mm_key) else {
        return false;
    };
    let or_pair = packed_keys
        .bit_or_u8x16_reg
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let and_pair = packed_keys
        .bit_and_u8x16_reg
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    if or_pair.is_none() && and_pair.is_none() {
        return false;
    }
    if !function
        .instructions()
        .any(|inst| inst.kind == SelectedInstructionKind::PackedMovemaskU8x16Reg)
    {
        return false;
    }

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .map(|instruction| instruction.id.0)
                .chain(std::iter::once(
                    terminator_instruction(&block.terminator).id.0,
                ))
        })
        .max()
        .map_or(0, |max_id| max_id + 1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1);

    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let flag_units = environment
        .constraint(environment.selected_keys().compare_i64_immediate)
        .map(|row| row.implicit_defs.as_slice())
        .filter(|units| !units.is_empty());
    let flags_live_on_entry = flag_units
        .map(|units| strength_reduce::compute_flags_live_on_entry(&function.blocks, units));
    let mut any_changed = false;
    let mut use_counts = selected_instructions::scratch::StampMap::new();
    let mut mm_defs: selected_instructions::scratch::StampMap<(VirtualRegisterId, Vec<usize>)> =
        selected_instructions::scratch::StampMap::new();
    let mut deleted = selected_instructions::scratch::StampSet::new();
    let mut origin_index = selected_instructions::compaction::OriginInstructionIndex::default();
    loop {
        cleanup::collect_vreg_uses(function, &mut use_counts, Some(&mut origin_index));
        let mut iter_changed = false;
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();
        for block in &mut function.blocks {
            if has_settlements && settled_blocks.contains(block.id.0) {
                continue;
            }
            // Maps a single-use GPR holding a movemask value to
            // `(source_vec, indices_to_delete_if_fused)`.
            mm_defs.clear();
            let mut fused_at: FlatMap<
                usize,
                (
                    Vec<usize>,
                    SelectedInstructionKind,
                    RegisterConstraintKey,
                    &RegisterInstructionConstraint,
                    VirtualRegisterId,
                    VirtualRegisterId,
                    VirtualRegisterId,
                ),
            > = FlatMap::new();
            deleted.clear();

            for (i_idx, inst) in block.instructions.iter().enumerate() {
                if inst
                    .operands
                    .iter()
                    .any(|operand| operand.fixed_view.is_some())
                    || inst.provenance.has_any_obligations()
                    || !inst.implicit_uses.is_empty()
                {
                    continue;
                }
                // Targeted movemask-fusion peephole match; unmatched instructions are left unchanged.
                match inst.kind {
                    SelectedInstructionKind::PackedMovemaskU8x16Reg
                        if inst.operands.len() == 2
                            && inst.implicit_defs.is_empty()
                            && inst
                                .operands
                                .iter()
                                .all(|operand| operand.tied_to.is_none()) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&source)
                            && !multi_def_vregs.contains(&destination)
                            && use_counts.get(destination.0).copied() == Some(1)
                            && !origin_index.has_other(inst.id, destination)
                        {
                            mm_defs.insert(destination.0, (source, vec![i_idx]));
                        }
                    }
                    SelectedInstructionKind::CopyI64 | SelectedInstructionKind::ZeroExtendU32
                        if inst.operands.len() == 2
                            && inst.implicit_defs.is_empty()
                            && inst
                                .operands
                                .iter()
                                .all(|operand| operand.tied_to.is_none()) =>
                    {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&destination)
                            && use_counts.get(destination.0).copied() == Some(1)
                            && !origin_index.has_other(inst.id, destination)
                            && let Some((vec_src, chain)) = mm_defs.get(source.0)
                        {
                            let vec_src = *vec_src;
                            let mut next_chain = chain.clone();
                            next_chain.push(i_idx);
                            mm_defs.insert(destination.0, (vec_src, next_chain));
                        }
                    }
                    SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseAndI64
                        if inst.operands.len() == 3 =>
                    {
                        let vec_op = if inst.kind == SelectedInstructionKind::BitwiseOrI64 {
                            or_pair.map(|(key, row)| {
                                (SelectedInstructionKind::PackedBitOrU8x16Reg, key, row)
                            })
                        } else {
                            and_pair.map(|(key, row)| {
                                (SelectedInstructionKind::PackedBitAndU8x16Reg, key, row)
                            })
                        };
                        let Some((vec_kind, vec_key, vec_row)) = vec_op else {
                            continue;
                        };
                        if !inst.implicit_defs.is_empty() {
                            let Some(units) = flag_units else {
                                continue;
                            };
                            let Some(live_on_entry) = flags_live_on_entry.as_deref() else {
                                continue;
                            };
                            if inst.implicit_defs.iter().any(|unit| !units.contains(unit)) {
                                continue;
                            }
                            let touches_flags = |list: &[register_model::RegisterUnitId]| {
                                list.iter().any(|unit| units.contains(unit))
                            };
                            let mut flags_dead = false;
                            let mut flags_read = false;
                            for after in &block.instructions[i_idx + 1..] {
                                if touches_flags(&after.implicit_uses) {
                                    flags_read = true;
                                    break;
                                }
                                if touches_flags(&after.implicit_defs)
                                    || touches_flags(&after.clobbers)
                                {
                                    flags_dead = true;
                                    break;
                                }
                            }
                            if flags_read {
                                continue;
                            }
                            if !flags_dead {
                                let term = terminator_instruction(&block.terminator);
                                if touches_flags(&term.implicit_uses)
                                    || (!touches_flags(&term.implicit_defs)
                                        && !touches_flags(&term.clobbers)
                                        && !strength_reduce::flags_dead_into_successors(
                                            &block.terminator,
                                            live_on_entry,
                                        ))
                                {
                                    continue;
                                }
                            }
                        }
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination = inst.operands[2].virtual_register;
                        if left_register == right_register {
                            continue;
                        }
                        if let (Some((va, chain_a)), Some((vb, chain_b))) =
                            (mm_defs.get(left_register.0), mm_defs.get(right_register.0))
                            && chain_a
                                .iter()
                                .all(|&inst_index| !deleted.contains(inst_index as u32))
                            && chain_b
                                .iter()
                                .all(|&inst_index| !deleted.contains(inst_index as u32))
                        {
                            let mut prov_ok = true;
                            let mut merged_prov = inst.provenance.clone();
                            for &inst_index in chain_a.iter().chain(chain_b.iter()) {
                                let source_prov = &block.instructions[inst_index].provenance;
                                if !source_prov.work_slice().is_empty()
                                    && (inst_index + 1..i_idx).any(|between_index| {
                                        !chain_a.contains(&between_index)
                                            && !chain_b.contains(&between_index)
                                            && (block.instructions[between_index]
                                                .provenance
                                                .has_any_obligations()
                                                || block.instructions[between_index]
                                                    .kind
                                                    .is_call_or_barrier()
                                                || block.instructions[between_index]
                                                    .kind
                                                    .effect()
                                                    .may_trap)
                                    })
                                {
                                    prov_ok = false;
                                    break;
                                }
                                cleanup::merge_provenance_into(
                                    &mut merged_prov,
                                    source_prov.clone(),
                                );
                            }
                            if !prov_ok || !merged_prov.work_settles_only_claimed_sites() {
                                continue;
                            }
                            let mut merged_del = Vec::with_capacity(chain_a.len() + chain_b.len());
                            for &inst_index in chain_a.iter().chain(chain_b.iter()) {
                                deleted.insert(inst_index as u32);
                                merged_del.push(inst_index);
                            }
                            fused_at.insert(
                                i_idx,
                                (
                                    merged_del,
                                    vec_kind,
                                    vec_key,
                                    vec_row,
                                    *va,
                                    *vb,
                                    destination,
                                ),
                            );
                        }
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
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

            if fused_at.is_empty() {
                continue;
            }
            iter_changed = true;
            any_changed = true;
            let orig = std::mem::take(&mut block.instructions);
            let mut rebuilt = Vec::with_capacity(orig.len());
            let mut deleted_provs: Vec<(usize, SelectedInstructionProvenance)> = Vec::new();
            for (i_idx, inst) in orig.into_iter().enumerate() {
                if deleted.contains(i_idx as u32) {
                    deleted_provs.push((i_idx, inst.provenance));
                    continue;
                }
                if let Some((del_idxs, vec_kind, vec_key, vec_row, va, vb, destination)) =
                    fused_at.get(&i_idx)
                {
                    let comb_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let comb_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    added_vregs.push(VirtualRegister {
                        id: comb_vreg,
                        scalar_type: packed_vector_scalar_type(),
                        class: vec128_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: comb_id,
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    rebuilt.push(SelectedInstruction {
                        id: comb_id,
                        kind: *vec_kind,
                        constraint: *vec_key,
                        operands: make_operands(vec_row, &[*va, *vb, comb_vreg]).into(),
                        implicit_uses: (vec_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (vec_row.implicit_defs.as_slice()).into(),
                        clobbers: (vec_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    let mut merged_prov = inst.provenance;
                    for &d_idx in del_idxs {
                        if let Ok(found_index) = deleted_provs
                            .binary_search_by_key(&d_idx, |&(entry_index, _)| entry_index)
                        {
                            cleanup::merge_provenance_into(
                                &mut merged_prov,
                                deleted_provs[found_index].1.clone(),
                            );
                        }
                    }
                    rebuilt.push(SelectedInstruction {
                        id: inst.id,
                        kind: SelectedInstructionKind::PackedMovemaskU8x16Reg,
                        constraint: mm_key,
                        operands: make_operands(mm_row, &[comb_vreg, *destination]).into(),
                        implicit_uses: (mm_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mm_row.implicit_defs.as_slice()).into(),
                        clobbers: (mm_row.clobbers.as_slice()).into(),
                        provenance: merged_prov,
                    });
                } else {
                    rebuilt.push(inst);
                }
            }
            block.instructions = rebuilt;
        }
        function.virtual_registers.extend(added_vregs);
        if !iter_changed {
            break;
        }
    }
    any_changed
}
