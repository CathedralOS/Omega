// Diamond if-conversion rewrite driver and substitution/aliasing helpers.

use super::super::literal_speculation::LiteralSpeculationSite;
use super::arm_lowering_and_branch_extract::*;
use super::*;

pub(super) fn if_convert_diamonds_core(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: Option<&selected_instructions::SelectedValueRanges>,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    scratch: &mut IfConvertScratch,
) -> bool {
    if function.blocks.len() < 2
        || !function
            .blocks
            .iter()
            .any(|block| extract_conditional_branch(&block.terminator).is_some())
    {
        return false;
    }
    let literal_policy = publication.map(literal_speculation::LiteralSpeculation::new);
    let Some(select_key) = keys.select_i64 else {
        return false;
    };
    let Some(select_row) = environment.constraint(select_key) else {
        return false;
    };
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if select_row.operands.len() != 3
        || select_row.operands[0].access != RegisterOperandAccess::Use
        || select_row.operands[1].access != RegisterOperandAccess::Use
        || select_row.operands[2].access != RegisterOperandAccess::Def
        || select_row.operands[0].class != gpr64_class
        || select_row.operands[1].class != gpr64_class
        || select_row.operands[2].class != gpr64_class
        || select_row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
        || !select_row.implicit_defs.is_empty()
        || !select_row.clobbers.is_empty()
        || !jump_row.operands.is_empty()
    {
        return false;
    }
    let nzcv_units = select_row.implicit_uses.as_slice();
    let mat_bool_supported = environment
        .constraint(keys.materialize_boolean)
        .is_some_and(|row| {
            row.operands.len() == 1
                && row.operands[0].access == RegisterOperandAccess::Def
                && row.operands[0].class == gpr64_class
                && row.operands[0].fixed_view.is_none()
                && row.operands[0].tied_to.is_none()
                && !row.operands[0].early_clobber
                && row.implicit_uses.as_slice() == nzcv_units
                && row.implicit_defs.is_empty()
                && row.clobbers.is_empty()
        });
    let cmp0_row = environment.constraint(keys.compare_i64_zero).filter(|row| {
        row.operands.len() == 1
            && row.operands[0].access == RegisterOperandAccess::Use
            && row.operands[0].class == gpr64_class
            && row.operands[0].fixed_view.is_none()
            && row.operands[0].tied_to.is_none()
            && !row.operands[0].early_clobber
            && row.implicit_uses.is_empty()
            && nzcv_units
                .iter()
                .all(|unit| row.implicit_defs.contains(unit))
    });
    let jump_implicit_uses = jump_row.implicit_uses.as_slice();
    let jump_implicit_defs = jump_row.implicit_defs.as_slice();
    let jump_clobbers = jump_row.clobbers.as_slice();

    let entry_index = function.block_index(function.entry_block).unwrap_or(0);
    let block_count = function.blocks.len();
    let index_by_id = &mut scratch.index_by_id;
    index_by_id.clear();
    index_by_id.prepare_len(block_count);
    for (block_index, block) in function.blocks.iter().enumerate() {
        index_by_id.insert(block.id, block_index);
    }
    let block_states = &mut scratch.blocks;
    block_states.clear();
    block_states.resize(block_count, BlockIfConvertState::default());
    for block in function.blocks.iter() {
        for succ in terminator_successors(&block.terminator) {
            if let Some(&destination_index) = index_by_id.get(&succ.block) {
                block_states[destination_index].pred_count += 1;
            }
        }
    }

    let block_has_parameters = &mut scratch.block_has_params;
    block_has_parameters.clear();
    block_has_parameters.prepare_len(block_count);
    for register in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            block_has_parameters.insert(block);
        }
    }

    // Fast CFG pre-check: avoid allocating vreg/use/memory/flag-liveness tables
    // unless at least one conditional branch has a diamond or return-diamond shape.
    let has_publication = publication.is_some();
    let has_candidate_diamond = (0..function.blocks.len()).any(|header_idx| {
        let Some((branch_inst, _, taken, fallthrough, zero_cmp_vreg)) =
            extract_conditional_branch(&function.blocks[header_idx].terminator)
        else {
            return false;
        };
        let cond_flags_ok = match zero_cmp_vreg {
            None => nzcv_units
                .iter()
                .all(|unit| branch_inst.implicit_uses.contains(unit)),
            Some(_) => cmp0_row.is_some(),
        };
        if !cond_flags_ok
            || branch_inst.provenance.has_any_obligations()
            || !successor_is_plain(taken)
            || !successor_is_plain(fallthrough)
        {
            return false;
        }
        let Some((join_idx, then_ok)) = follow_arm_chain_endpoint(
            taken,
            header_idx,
            entry_index,
            &function.blocks,
            index_by_id,
            block_states,
            block_has_parameters,
            has_publication,
        ) else {
            return false;
        };
        if !then_ok {
            return false;
        }
        let Some((else_join_idx, else_ok)) = follow_arm_chain_endpoint(
            fallthrough,
            header_idx,
            entry_index,
            &function.blocks,
            index_by_id,
            block_states,
            block_has_parameters,
            has_publication,
        ) else {
            return false;
        };
        if !else_ok {
            return false;
        }
        if join_idx == else_join_idx {
            return true;
        }
        if !matches!(
            function.blocks[join_idx].terminator,
            SelectedTerminator::Return { .. }
        ) || !matches!(
            function.blocks[else_join_idx].terminator,
            SelectedTerminator::Return { .. }
        ) {
            return false;
        }
        let then_end = &function.blocks[join_idx].instructions;
        let else_end = &function.blocks[else_join_idx].instructions;
        then_end.len() <= MAX_RETURN_PER_ARM_INSTS + 6
            && else_end.len() <= MAX_RETURN_PER_ARM_INSTS + 6
            && then_end
                .iter()
                .all(|inst| arm_inst_may_be_convertible(inst, has_publication))
            && else_end
                .iter()
                .all(|inst| arm_inst_may_be_convertible(inst, has_publication))
    });
    if !has_candidate_diamond {
        return false;
    }

    let vreg_count = function.virtual_registers.len();
    let vreg_info = &mut scratch.vreg_info;
    vreg_info.clear();
    vreg_info.prepare_len(vreg_count);
    let origin_vregs_by_instruction = &mut scratch.origin_vregs_by_inst;
    origin_vregs_by_instruction.clear();
    let spill_referenced_vregs = &mut scratch.spill_referenced_vregs;
    spill_referenced_vregs.clear();
    spill_referenced_vregs.prepare_len(vreg_count);
    // Single pass over `virtual_registers` populates `vreg_info`, `origin_vregs_by_inst`, and `spill_referenced_vregs`.
    let mut next_vreg_id = 0u32;
    for virtual_register in &function.virtual_registers {
        next_vreg_id = next_vreg_id.max(virtual_register.id.0);
        vreg_info.insert(
            virtual_register.id,
            (virtual_register.class, virtual_register.scalar_type),
        );
        if let Some(inst_id) = origin_instruction(virtual_register.origin) {
            origin_vregs_by_instruction
                .get_or_insert_with(inst_id, || InstOriginVregs::Single(virtual_register.id))
                .record(virtual_register.id);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = virtual_register.origin {
            spill_referenced_vregs.insert(register);
        }
    }
    next_vreg_id = next_vreg_id.saturating_add(1);
    let use_counts = &mut scratch.use_counts;
    use_counts.clear();
    use_counts.prepare_len(vreg_count);
    cleanup::collect_vreg_use_counts_into(function, use_counts);
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    let obligation_mem_insts = &mut scratch.obligation_mem_insts;
    obligation_mem_insts.clear();
    // Single pass over `memory_accesses` populates all three memory/spill sets.
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction);
        if super::is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction);
        }
        if let Some(register) = super::strength_reduce::spill_register_of_memory_access(access.role)
        {
            spill_referenced_vregs.insert(register);
        }
    }
    let multi_def_vregs = &mut scratch.multi_def_vregs;
    multi_def_vregs.clear();
    multi_def_vregs.prepare_len(vreg_count);
    super::slot_analysis::visit_multi_def_vregs_with_scratch(
        function,
        &mut scratch.multi_def_scratch,
        |vreg| {
            multi_def_vregs.insert(vreg);
        },
    );
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            spill_referenced_vregs.insert(register);
        }
    }
    let identity_bound_uses = &mut scratch.identity_bound_uses;
    identity_bound_uses.clear();
    identity_bound_uses.prepare_len(vreg_count);
    for block in function.blocks.iter() {
        for succ in terminator_successors(&block.terminator) {
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(register),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(register),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: register,
                        ..
                    } => {
                        identity_bound_uses.insert(register);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(_),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(_),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                {
                    identity_bound_uses.insert(pointer);
                }
                for payload in &case.payloads {
                    if let selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        ..
                    } = payload.transport
                    {
                        identity_bound_uses.insert(argument);
                    }
                }
            }
        }
    }

    let mut next_inst_id = 0;
    let mut has_feature_probe = false;
    for instruction in function.instructions_and_terminators() {
        next_inst_id = next_inst_id.max(instruction.id.0.saturating_add(1));
        // Join-parameter substitution and store forwarding rewrite all uses.
        // An exact token must still name the operand checked at its source.
        if preserves_operand_identity(instruction) {
            for register in instruction.vreg_uses() {
                identity_bound_uses.insert(register);
            }
        }
        has_feature_probe |= matches!(
            instruction.kind,
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
            }
        );
    }

    compute_flags_live_on_entry(&function.blocks, index_by_id, nzcv_units, block_states);
    let parameter_subst = &mut scratch.param_subst;
    parameter_subst.clear();
    let live_before_branch = &mut scratch.live_before_branch;
    live_before_branch.clear();
    live_before_branch.prepare_len(vreg_count);
    let removed_mem_insts = &mut scratch.removed_mem_insts;
    removed_mem_insts.clear();
    let mut has_removed_mem_insts = false;
    let removed_scratch_vregs = &mut scratch.removed_scratch_vregs;
    removed_scratch_vregs.clear();
    let mut has_removed_scratch_vregs = false;
    let speculated_definitions = &mut scratch.speculated_definitions;
    speculated_definitions.clear();
    let mut changed = false;

    for header_idx in 0..function.blocks.len() {
        if block_states[header_idx].is_removed() || block_states[header_idx].is_touched() {
            continue;
        }
        let Some((branch_inst, cond, taken, fallthrough, zero_cmp_vreg)) =
            extract_conditional_branch(&function.blocks[header_idx].terminator)
        else {
            continue;
        };
        let cond_flags_ok = match zero_cmp_vreg {
            None => nzcv_units
                .iter()
                .all(|unit| branch_inst.implicit_uses.contains(unit)),
            Some(cond_vreg) => {
                cmp0_row.is_some()
                    && vreg_info
                        .get(&cond_vreg)
                        .is_some_and(|&(class, _)| class == gpr64_class)
            }
        };
        if !cond_flags_ok
            || branch_inst.provenance.has_any_obligations()
            || !successor_is_plain(taken)
            || !successor_is_plain(fallthrough)
        {
            continue;
        }
        let Some((join_idx, then_join_succ, then_blocks)) = follow_arm_chain(
            taken,
            header_idx,
            entry_index,
            &function.blocks,
            index_by_id,
            block_states,
            block_has_parameters,
        ) else {
            continue;
        };
        let Some((else_join_idx, else_join_succ, else_blocks)) = follow_arm_chain(
            fallthrough,
            header_idx,
            entry_index,
            &function.blocks,
            index_by_id,
            block_states,
            block_has_parameters,
        ) else {
            continue;
        };
        // An arm-local definition's facts need only hold on its own path.
        // Filter both endpoints of an order just like individual intervals,
        // including across multi-block arms and earlier conversions.
        let header = function.blocks[header_idx].id;
        let header_facts = |register| {
            let ranges = ranges?;
            if multi_def_vregs.contains(&register) || speculated_definitions.contains(&register) {
                return None;
            }
            let defines = |block_index: usize| {
                function.blocks[block_index]
                    .instructions
                    .iter()
                    .any(|instruction| {
                        instruction.operands.iter().any(|operand| {
                            operand.virtual_register == register
                                && operand.access != RegisterOperandAccess::Use
                        })
                    })
            };
            if then_blocks
                .iter()
                .chain(else_blocks.iter())
                .copied()
                .any(defines)
                || (join_idx != else_join_idx && (defines(join_idx) || defines(else_join_idx)))
            {
                return None;
            }
            Some(ranges)
        };
        let header_range = |register| header_facts(register)?.range_at_block(register, header);
        if join_idx != else_join_idx {
            // Return-diamond if-conversion: both arms terminate in distinct
            // single-predecessor `Return` blocks with compatible GPR return
            // contracts (e.g., short-circuit boolean predicates `b == c1 || b == c2`).
            if join_idx == entry_index
                || else_join_idx == entry_index
                || join_idx == header_idx
                || else_join_idx == header_idx
                || block_states[join_idx].is_removed()
                || block_states[else_join_idx].is_removed()
                || block_states[join_idx].is_touched()
                || block_states[else_join_idx].is_touched()
                || block_states[join_idx].pred_count != 1
                || block_states[else_join_idx].pred_count != 1
                || then_blocks.contains(&join_idx)
                || then_blocks.contains(&else_join_idx)
                || else_blocks.contains(&join_idx)
                || else_blocks.contains(&else_join_idx)
                || then_blocks
                    .iter()
                    .any(|block_index| else_blocks.contains(block_index))
                || block_has_parameters.contains(&function.blocks[join_idx].id)
                || block_has_parameters.contains(&function.blocks[else_join_idx].id)
                || !bindings_all_unused(&then_join_succ.bindings)
                || !bindings_all_unused(&else_join_succ.bindings)
            {
                continue;
            }
            let (
                SelectedTerminator::Return {
                    instruction: ret_t_ref,
                    psi_return_edge: ret_t_edge,
                },
                SelectedTerminator::Return {
                    instruction: ret_e_ref,
                    ..
                },
            ) = (
                &function.blocks[join_idx].terminator,
                &function.blocks[else_join_idx].terminator,
            )
            else {
                continue;
            };
            if ret_t_ref.kind != ret_e_ref.kind
                || ret_t_ref.constraint != ret_e_ref.constraint
                || ret_t_ref.implicit_uses != ret_e_ref.implicit_uses
                || ret_t_ref.implicit_defs != ret_e_ref.implicit_defs
                || ret_t_ref.clobbers != ret_e_ref.clobbers
                || ret_t_ref.operands.len() != ret_e_ref.operands.len()
                || ret_t_ref.operands.len() > 1
                || ret_t_ref.provenance.has_any_obligations()
                || ret_e_ref.provenance.has_any_obligations()
            {
                continue;
            }
            let ret_val_pair: Option<(VirtualRegisterId, VirtualRegisterId, ScalarType)> =
                if ret_t_ref.operands.len() == 1 {
                    let op_t = &ret_t_ref.operands[0];
                    let op_e = &ret_e_ref.operands[0];
                    if op_t.access != RegisterOperandAccess::Use
                        || op_e.access != RegisterOperandAccess::Use
                        || op_t.class != gpr64_class
                        || op_e.class != gpr64_class
                        || op_t.fixed_view != op_e.fixed_view
                        || op_t.tied_to.is_some()
                        || op_e.tied_to.is_some()
                        || op_t.early_clobber
                        || op_e.early_clobber
                    {
                        continue;
                    }
                    let Some(&(c_t, ty_t)) = vreg_info.get(&op_t.virtual_register) else {
                        continue;
                    };
                    let Some(&(c_e, ty_e)) = vreg_info.get(&op_e.virtual_register) else {
                        continue;
                    };
                    if c_t != gpr64_class || c_e != gpr64_class || ty_t != ty_e {
                        continue;
                    }
                    Some((op_t.virtual_register, op_e.virtual_register, ty_t))
                } else {
                    None
                };

            let mut full_then = then_blocks;
            full_then.push(join_idx);
            let mut full_else = else_blocks;
            full_else.push(else_join_idx);

            let then_inst_total: usize = full_then
                .iter()
                .map(|&block_index| function.blocks[block_index].instructions.len())
                .sum();
            let else_inst_total: usize = full_else
                .iter()
                .map(|&block_index| function.blocks[block_index].instructions.len())
                .sum();
            let then_nc: usize = full_then
                .iter()
                .map(|&block_index| count_non_copy(&function.blocks[block_index].instructions))
                .sum();
            let else_nc: usize = full_else
                .iter()
                .map(|&block_index| count_non_copy(&function.blocks[block_index].instructions))
                .sum();
            let budget_ok = then_inst_total <= MAX_RETURN_PER_ARM_INSTS
                && else_inst_total <= MAX_RETURN_PER_ARM_INSTS
                && then_nc <= MAX_RETURN_PER_ARM_NON_COPY
                && else_nc <= MAX_RETURN_PER_ARM_NON_COPY
                && (then_nc + else_nc <= MAX_TOTAL_NON_COPY
                    || (then_nc.min(else_nc) <= 2
                        && then_nc + else_nc <= MAX_RETURN_TOTAL_NON_COPY));
            if !budget_ok {
                continue;
            }

            let has_settlement_in_return_arms = !function.boundary_settlements.is_empty()
                && function.boundary_settlements.iter().any(|settlement| {
                    full_then
                        .iter()
                        .chain(full_else.iter())
                        .any(|&block_index| function.blocks[block_index].id == settlement.block)
                });
            if has_settlement_in_return_arms {
                continue;
            }

            // Every edge work settlement we merge from `taken` or intermediate
            // `then` jump edges onto `ret_inst.provenance` must settle that
            // edge's own `psi_edge` so `work_settles_only_claimed_sites()` holds.
            let edge_work_claims_own_edge =
                |edge: &selected_instructions::SelectedSuccessor| -> bool {
                    edge.work.is_empty()
                        || edge.psi_edge.is_some_and(|psi_edge| {
                            edge.work.iter().all(|work_item| {
                                work_item.units != 0
                                    && work_item.site
                                        == operation_evidence::provenance::PsiProvenance::Edge(
                                            psi_edge,
                                        )
                            })
                        })
                };
            if !edge_work_claims_own_edge(taken)
                || full_then[..full_then.len() - 1].iter().any(|&block_index| {
                    matches!(
                        &function.blocks[block_index].terminator,
                        SelectedTerminator::Jump { successor, .. }
                            if !edge_work_claims_own_edge(successor)
                    )
                })
            {
                continue;
            }
            if zero_cmp_vreg.is_some()
                && ret_t_ref
                    .implicit_uses
                    .iter()
                    .any(|unit| nzcv_units.contains(unit))
            {
                continue;
            }

            let trailing_flag_group_start = if zero_cmp_vreg.is_some() {
                None
            } else {
                find_trailing_flag_group_start(
                    &function.blocks[header_idx].instructions,
                    nzcv_units,
                    full_then
                        .iter()
                        .chain(full_else.iter())
                        .flat_map(|&block_index| function.blocks[block_index].instructions.iter()),
                )
            };
            if let Some(start) = trailing_flag_group_start
                && !function.boundary_settlements.is_empty()
                && function.boundary_settlements.iter().any(|settlement| {
                    settlement.block == function.blocks[header_idx].id
                        && (settlement.instruction_index as usize) >= start
                })
            {
                continue;
            }
            let can_clobber_flags = zero_cmp_vreg.is_some() || trailing_flag_group_start.is_some();
            let clobberable_flag_units = can_clobber_flags.then_some(nzcv_units);

            let insertion_limit =
                trailing_flag_group_start.unwrap_or(function.blocks[header_idx].instructions.len());
            let speculation_site = literal_policy
                .as_ref()
                .map(|policy| LiteralSpeculationSite {
                    header_range: &header_range,
                    policy,
                    function: &*function,
                    header: header_idx,
                    insertion_limit,
                });
            if let Some(site) = &speculation_site {
                site.policy.begin_diamond();
            }
            let ordered_difference_pair = ordered_difference_compared_pair(
                cond,
                &function.blocks[header_idx].instructions,
                trailing_flag_group_start,
            );
            let arm_chain_safe = |arm_blocks: &[usize]| -> bool {
                let mut local_flags = false;
                arm_blocks.iter().all(|&block_index| {
                    arm_instructions_are_safe_with_limits(
                        &function.blocks[block_index].instructions,
                        mem_access_insts,
                        vreg_info,
                        gpr64_class,
                        clobberable_flag_units,
                        MAX_RETURN_PER_ARM_INSTS,
                        MAX_RETURN_PER_ARM_NON_COPY,
                        &mut local_flags,
                        ArmSpeculationContext {
                            literal: speculation_site.as_ref(),
                            ordered_difference_pair,
                            header,
                            header_facts: &header_facts,
                            has_feature_probe,
                        },
                    )
                })
            };
            if !arm_chain_safe(&full_then) || !arm_chain_safe(&full_else) {
                continue;
            }

            // Require single-def SSA inside return arms so no live multi-def
            // register or VirtualRegisterOrigin can be disturbed.
            let any_mdef = full_then
                .iter()
                .chain(full_else.iter())
                .any(|&block_index| {
                    arm_has_mdef(&function.blocks[block_index].instructions, multi_def_vregs)
                });
            if any_mdef {
                continue;
            }

            let mut ret_inst = ret_t_ref.clone();
            let ret_edge = *ret_t_edge;
            let mut ret_e_prov = ret_e_ref.provenance.clone();
            // Keep only the `then` path's work settlements (verified equal to `else`)
            // so total settled work is never doubled.
            ret_e_prov.clear_work();
            let mut merged_prov = branch_inst.provenance.clone();
            let select_provenance = inlined_context_provenance(&branch_inst.provenance);
            for &block_index in &full_then[..full_then.len() - 1] {
                if let SelectedTerminator::Jump {
                    instruction,
                    successor,
                } = &function.blocks[block_index].terminator
                {
                    merge_provenance_data(&mut merged_prov, instruction.provenance.clone());
                    if !successor.work.is_empty() {
                        let data = &mut *merged_prov;
                        if let Some(edge) = successor.psi_edge
                            && !data.edges.contains(&edge)
                        {
                            data.edges.push(edge);
                        }
                        for work_item in &successor.work {
                            if let Some(existing) = data
                                .work
                                .iter_mut()
                                .find(|existing| existing.site == work_item.site)
                            {
                                existing.units = existing.units.saturating_add(work_item.units);
                            } else {
                                data.work.push(*work_item);
                            }
                        }
                        if data.edges.len() > 1 {
                            if !data.edges.is_sorted() {
                                data.edges.sort();
                            }
                            data.edges.dedup();
                        }
                    }
                }
            }
            if !taken.work.is_empty() {
                let data = &mut *merged_prov;
                if let Some(edge) = taken.psi_edge
                    && !data.edges.contains(&edge)
                {
                    data.edges.push(edge);
                }
                for work_item in &taken.work {
                    if let Some(existing) = data
                        .work
                        .iter_mut()
                        .find(|existing| existing.site == work_item.site)
                    {
                        existing.units = existing.units.saturating_add(work_item.units);
                    } else {
                        data.work.push(*work_item);
                    }
                }
                if data.edges.len() > 1 {
                    if !data.edges.is_sorted() {
                        data.edges.sort();
                    }
                    data.edges.dedup();
                }
            }
            for &block_index in &full_else[..full_else.len() - 1] {
                if let SelectedTerminator::Jump { instruction, .. } =
                    &function.blocks[block_index].terminator
                {
                    let mut else_prov = instruction.provenance.clone();
                    else_prov.clear_work();
                    merge_provenance_data(&mut merged_prov, else_prov);
                }
            }
            merge_provenance_data(&mut merged_prov, ret_e_prov);
            merge_provenance_data(&mut ret_inst.provenance, merged_prov);
            if !ret_inst.provenance.work_settles_only_claimed_sites() {
                continue;
            }

            let true_path = taken.block;
            let false_path = fallthrough.block;
            let mut moved_then = Vec::with_capacity(then_inst_total);
            for &block_index in &full_then {
                moved_then.extend(std::mem::take(
                    &mut function.blocks[block_index].instructions,
                ));
            }
            let mut moved_else = Vec::with_capacity(else_inst_total);
            for &block_index in &full_else {
                moved_else.extend(std::mem::take(
                    &mut function.blocks[block_index].instructions,
                ));
            }

            let mut select_insts = Vec::new();
            if let Some((true_arg, false_arg, scalar_type)) = ret_val_pair {
                // The opposite result may replace the whole select if it also
                // agrees here. Otherwise simplify each input under its own guard.
                let mut selected_true = true_arg;
                let mut selected_false = false_arg;
                let mut common = (true_arg == false_arg).then_some(true_arg);
                if let Some(ranges) = ranges.filter(|ranges| {
                    !changed && common.is_none() && !ranges.block_entries.is_empty()
                }) {
                    for (path, arm, selected, other_arm, other) in [
                        (
                            true_path,
                            &moved_then,
                            &mut selected_true,
                            &moved_else,
                            false_arg,
                        ),
                        (
                            false_path,
                            &moved_else,
                            &mut selected_false,
                            &moved_then,
                            true_arg,
                        ),
                    ] {
                        let source = return_source_on_path(arm, *selected, path, ranges);
                        if source == return_source_on_path(other_arm, other, path, ranges) {
                            common = Some(other);
                            break;
                        }
                        if vreg_info.get(&source) == Some(&(gpr64_class, scalar_type))
                            && !multi_def_vregs.contains(&source)
                        {
                            *selected = source;
                        }
                    }
                }
                if let Some(source) = common {
                    ret_inst.operands[0].virtual_register = source;
                } else {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let sel_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    function.virtual_registers.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 2,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: select_key,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: selected_true,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: selected_false,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (nzcv_units.to_vec()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                    ret_inst.operands[0].virtual_register = sel_vreg;
                }
            }

            if ranges.is_some() {
                record_speculated_definitions(speculated_definitions, &moved_then, &moved_else);
            }
            let header = &mut function.blocks[header_idx];
            if let Some(cond_vreg) = zero_cmp_vreg {
                header.instructions.extend(moved_then);
                header.instructions.extend(moved_else);
                if !select_insts.is_empty() {
                    let cmp0 = cmp0_row.expect("checked above");
                    let cmp_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    header.instructions.push(SelectedInstruction {
                        id: cmp_inst_id,
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: cond_vreg,
                            access: RegisterOperandAccess::Use,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (cmp0.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp0.implicit_defs.as_slice()).into(),
                        clobbers: (cmp0.clobbers.as_slice()).into(),
                        provenance: select_provenance.clone(),
                    });
                }
                header.instructions.extend(select_insts);
            } else {
                let trailing_flag_group = trailing_flag_group_start
                    .map(|start| header.instructions.split_off(start))
                    .unwrap_or_default();
                header.instructions.extend(moved_then);
                header.instructions.extend(moved_else);
                // A lone pure comparison has no remaining consumer when
                // this return needs no select. Preserve its work on return.
                if select_insts.is_empty()
                    && let [compare] = trailing_flag_group.as_slice()
                    && ret_inst.implicit_uses.iter().all(|unit| {
                        !compare.implicit_defs.contains(unit) && !compare.clobbers.contains(unit)
                    })
                    && compare.implicit_uses.is_empty()
                    && compare.provenance.edges.is_empty()
                    && !compare.provenance.has_any_obligations()
                    && compare.provenance.work_settles_only_claimed_sites()
                    && !origin_vregs_by_instruction.contains_key(&compare.id)
                    && !mem_access_insts.contains(&compare.id)
                {
                    merge_provenance_data(&mut ret_inst.provenance, compare.provenance.clone());
                } else {
                    header.instructions.extend(trailing_flag_group);
                }
                header.instructions.extend(select_insts);
            }

            header.terminator = SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: ret_edge,
            };
            for &block_index in full_then.iter().chain(full_else.iter()) {
                block_states[block_index].mark_removed();
                block_states[block_index].mark_touched();
            }
            block_states[header_idx].mark_touched();
            changed = true;
            continue;
        }
        if join_idx == header_idx
            || block_states[join_idx].is_removed()
            || block_states[join_idx].is_touched()
            || join_idx == entry_index
            || then_blocks.contains(&join_idx)
            || else_blocks.contains(&join_idx)
            || then_blocks
                .iter()
                .any(|block_index| else_blocks.contains(block_index))
        {
            continue;
        }

        let join_id = function.blocks[join_idx].id;
        let join_psi_edge = then_join_succ
            .psi_edge
            .or(else_join_succ.psi_edge)
            .or(taken.psi_edge)
            .or(fallthrough.psi_edge);
        let join_edge_plan = match function.blocks[join_idx].origin {
            SelectedBlockOrigin::Source(_) if join_psi_edge.is_some() => {
                Some((SelectedSuccessorRole::Semantic, join_psi_edge))
            }
            SelectedBlockOrigin::EdgeTransfer {
                edge: owner,
                target,
            } if join_psi_edge == Some(owner)
                && target == then_join_succ.source_target
                && then_join_succ
                    .bindings
                    .iter()
                    .all(|binding| binding.transport == SelectedValueTransport::Unused)
                && else_join_succ
                    .bindings
                    .iter()
                    .all(|binding| binding.transport == SelectedValueTransport::Unused) =>
            {
                Some((SelectedSuccessorRole::Semantic, Some(owner)))
            }
            SelectedBlockOrigin::Operation { source, operation }
                if matches!(
                    function.blocks[header_idx].origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                ) && source == function.blocks[header_idx].source_block()
                    && source == then_join_succ.source_target
                    && then_join_succ.bindings.is_empty()
                    && else_join_succ.bindings.is_empty()
                    && then_join_succ.structural_bindings.is_empty()
                    && branch_inst.provenance.edges.is_empty()
                    && branch_inst.provenance.work.is_empty()
                    && then_blocks
                        .iter()
                        .chain(else_blocks.iter())
                        .all(|&block_index| {
                            let term =
                                terminator_instruction(&function.blocks[block_index].terminator);
                            term.provenance.edges.is_empty()
                                && term.provenance.work.is_empty()
                                && function.blocks[block_index]
                                    .instructions
                                    .iter()
                                    .all(|inst| {
                                        !matches!(inst.kind, SelectedInstructionKind::CopyI64)
                                            || (inst.provenance.edges.is_empty()
                                                && inst.provenance.work.is_empty())
                                    })
                        })
                    && (branch_inst.provenance.operations.contains(&operation)
                        || then_blocks
                            .iter()
                            .chain(else_blocks.iter())
                            .any(|&block_index| {
                                terminator_instruction(&function.blocks[block_index].terminator)
                                    .provenance
                                    .operations
                                    .contains(&operation)
                            })) =>
            {
                Some((
                    SelectedSuccessorRole::OperationContinuation { operation },
                    None,
                ))
            }
            SelectedBlockOrigin::Source(_)
            | SelectedBlockOrigin::Operation { .. }
            | SelectedBlockOrigin::CaseDispatch { .. }
            | SelectedBlockOrigin::EdgeTransfer { .. } => None,
        };
        let Some((join_role, join_psi_edge)) = join_edge_plan else {
            continue;
        };

        let join_reads_flags = block_states
            .get(join_idx)
            .is_none_or(|state| state.is_flags_live_in());
        if join_reads_flags && zero_cmp_vreg.is_some() {
            continue;
        }

        let trailing_flag_group_start = if zero_cmp_vreg.is_some() {
            None
        } else {
            find_trailing_flag_group_start(
                &function.blocks[header_idx].instructions,
                nzcv_units,
                then_blocks
                    .iter()
                    .chain(else_blocks.iter())
                    .flat_map(|&block_index| function.blocks[block_index].instructions.iter()),
            )
        };
        let can_clobber_flags = zero_cmp_vreg.is_some() || trailing_flag_group_start.is_some();
        let clobberable_flag_units = can_clobber_flags.then_some(nzcv_units);

        // Check if both arms end with an identical-slot local frame store
        // (`Store64` / `Store32Frame` / `Store16Frame` / `Store8Frame`) that
        // can be sunk past the join via `SelectI64` / `MaterializeBoolean*`.
        let sunk_store_info: Option<(LocalStorageSlotId, u32, u8, ScalarType)> = (|| {
            let &then_last = then_blocks.last()?;
            let &else_last = else_blocks.last()?;
            let st_t = function.blocks[then_last].instructions.last()?;
            let st_e = function.blocks[else_last].instructions.last()?;
            let (slot_t, off_t, width_t) = local_frame_store_target(st_t.kind)?;
            let (slot_e, off_e, width_e) = local_frame_store_target(st_e.kind)?;
            let scratch_ok = match (st_t.operands.len(), st_e.operands.len()) {
                (1, 1) => !origin_vregs_by_instruction.contains_key(&st_e.id),
                (2, 2) => {
                    let s_t = &st_t.operands[1];
                    let s_e = &st_e.operands[1];
                    s_t.access == RegisterOperandAccess::Def
                        && s_e.access == RegisterOperandAccess::Def
                        && s_t.fixed_view.is_none()
                        && s_e.fixed_view.is_none()
                        && s_t.tied_to.is_none()
                        && s_e.tied_to.is_none()
                        && s_t.early_clobber == s_e.early_clobber
                        && use_counts.get(s_t.virtual_register.0).copied().unwrap_or(0) == 0
                        && use_counts.get(s_e.virtual_register.0).copied().unwrap_or(0) == 0
                        && origin_vregs_by_instruction
                            .get(&st_e.id)
                            .is_none_or(|regs| !regs.has_other_than(s_e.virtual_register))
                }
                _ => false,
            };
            if slot_t != slot_e
                || off_t != off_e
                || width_t != width_e
                || st_t.constraint != st_e.constraint
                || !scratch_ok
                || st_t.operands[0].access != RegisterOperandAccess::Use
                || st_e.operands[0].access != RegisterOperandAccess::Use
                || st_t.operands[0].fixed_view.is_some()
                || st_e.operands[0].fixed_view.is_some()
                || st_t.operands[0].tied_to.is_some()
                || st_e.operands[0].tied_to.is_some()
                || st_t.operands[0].early_clobber
                || st_e.operands[0].early_clobber
                || st_t.clobbers != st_e.clobbers
                || (join_reads_flags && !st_t.clobbers.is_empty())
                || st_t.clobbers.iter().any(|unit| !nzcv_units.contains(unit))
                || st_t.implicit_uses != st_e.implicit_uses
                || st_t
                    .implicit_uses
                    .iter()
                    .any(|unit| nzcv_units.contains(unit))
                || !st_t.implicit_defs.is_empty()
                || !st_e.implicit_defs.is_empty()
                || st_t.provenance.has_any_obligations()
                || st_e.provenance.has_any_obligations()
                || obligation_mem_insts.contains(&st_t.id)
                || obligation_mem_insts.contains(&st_e.id)
                || !st_t.provenance.work.is_empty()
                || !st_e.provenance.work.is_empty()
            {
                return None;
            }
            let &(c_t, ty_t) = vreg_info.get(&st_t.operands[0].virtual_register)?;
            let &(c_e, ty_e) = vreg_info.get(&st_e.operands[0].virtual_register)?;
            if c_t != gpr64_class || c_e != gpr64_class || ty_t != ty_e {
                return None;
            }
            Some((slot_t, off_t, width_t, ty_t))
        })();
        let has_sunk_store = sunk_store_info.is_some();
        let then_last_blk = then_blocks.last().copied();
        let else_last_blk = else_blocks.last().copied();
        let arm_slice = |block_index: usize| -> &[SelectedInstruction] {
            let insts = &function.blocks[block_index].instructions;
            if has_sunk_store
                && (Some(block_index) == then_last_blk || Some(block_index) == else_last_blk)
            {
                &insts[..insts.len() - 1]
            } else {
                insts.as_slice()
            }
        };

        let then_nc: usize = then_blocks
            .iter()
            .map(|&block_index| count_effective_non_copy(arm_slice(block_index)).0)
            .sum();
        let else_nc: usize = else_blocks
            .iter()
            .map(|&block_index| count_effective_non_copy(arm_slice(block_index)).0)
            .sum();
        let total_non_copy = then_nc + else_nc;
        let is_select_chain_diamond = then_nc.min(else_nc) <= 2
            && total_non_copy <= MAX_RETURN_TOTAL_NON_COPY
            && then_blocks
                .iter()
                .chain(else_blocks.iter())
                .all(|&block_index| arm_slice(block_index).iter().all(is_pure_select_chain_inst));
        let (arm_max_insts, arm_max_nc, total_max_nc) = if is_select_chain_diamond {
            (
                MAX_RETURN_PER_ARM_INSTS,
                MAX_RETURN_PER_ARM_NON_COPY,
                MAX_RETURN_TOTAL_NON_COPY,
            )
        } else {
            (MAX_PER_ARM_INSTS, MAX_PER_ARM_NON_COPY, MAX_TOTAL_NON_COPY)
        };
        let has_settlement_in_arms = !function.boundary_settlements.is_empty()
            && function.boundary_settlements.iter().any(|settlement| {
                (trailing_flag_group_start.is_some_and(|start| {
                    settlement.block == function.blocks[header_idx].id
                        && (settlement.instruction_index as usize) >= start
                })) || then_blocks
                    .iter()
                    .chain(else_blocks.iter())
                    .any(|&block_index| function.blocks[block_index].id == settlement.block)
            });
        let insertion_limit =
            trailing_flag_group_start.unwrap_or(function.blocks[header_idx].instructions.len());
        let speculation_site = literal_policy
            .as_ref()
            .map(|policy| LiteralSpeculationSite {
                header_range: &header_range,
                policy,
                function: &*function,
                header: header_idx,
                insertion_limit,
            });
        if let Some(site) = &speculation_site {
            site.policy.begin_diamond();
        }
        let ordered_difference_pair = ordered_difference_compared_pair(
            cond,
            &function.blocks[header_idx].instructions,
            trailing_flag_group_start,
        );
        if has_settlement_in_arms
            || total_non_copy > total_max_nc
            || !then_blocks
                .iter()
                .chain(else_blocks.iter())
                .all(|&block_index| {
                    arm_instructions_are_safe(
                        arm_slice(block_index),
                        mem_access_insts,
                        vreg_info,
                        gpr64_class,
                        clobberable_flag_units,
                        arm_max_insts,
                        arm_max_nc,
                        ArmSpeculationContext {
                            literal: speculation_site.as_ref(),
                            ordered_difference_pair,
                            header,
                            header_facts: &header_facts,
                            has_feature_probe,
                        },
                    )
                })
        {
            continue;
        }

        // Check shared multi-def destinations across the two arms.
        let mut then_mdefs = SmallVregSet::new();
        let mut else_mdefs = SmallVregSet::new();
        if !then_blocks.iter().all(|&block_index| {
            collect_renamable_arm_defs(arm_slice(block_index), multi_def_vregs, &mut then_mdefs)
        }) || !else_blocks.iter().all(|&block_index| {
            collect_renamable_arm_defs(arm_slice(block_index), multi_def_vregs, &mut else_mdefs)
        }) {
            continue;
        }
        let mut shared_mdefs = SmallVregSet::new();
        shared_mdefs.extend(then_mdefs.iter().copied());
        shared_mdefs.extend(else_mdefs.iter().copied());
        if then_mdefs.has_symmetric_difference(&else_mdefs) {
            // Any multi-def written by only one arm must already be live before
            // the branch at `header_idx` so its pre-branch value is guaranteed
            // defined for the other path.
            let header_id = function.blocks[header_idx].id;
            live_before_branch.clear();
            for register in &function.virtual_registers {
                if matches!(
                    register.origin,
                    VirtualRegisterOrigin::EntryParameter { .. }
                ) || matches!(
                    register.origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. }
                        if block == header_id || block == function.entry_block
                ) {
                    live_before_branch.insert(register.id);
                }
            }
            let header_prefix_len =
                trailing_flag_group_start.unwrap_or(function.blocks[header_idx].instructions.len());
            for inst in &function.blocks[header_idx].instructions[..header_prefix_len] {
                for operand in &inst.operands {
                    if operand.access == RegisterOperandAccess::Def {
                        live_before_branch.insert(operand.virtual_register);
                    }
                }
            }
            if entry_index != header_idx {
                for inst in &function.blocks[entry_index].instructions {
                    for operand in &inst.operands {
                        if operand.access == RegisterOperandAccess::Def {
                            live_before_branch.insert(operand.virtual_register);
                        }
                    }
                }
            }
            if !then_mdefs.all_symmetric_difference(&else_mdefs, |register| {
                live_before_branch.contains(&register)
            }) {
                continue;
            }
        }

        if then_join_succ.bindings.len() != else_join_succ.bindings.len() {
            continue;
        }

        let mut binding_selects: Vec<(
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
            ScalarType,
        )> = Vec::new();
        let mut bindings_ok = true;
        for (bi, (tb, eb)) in then_join_succ
            .bindings
            .iter()
            .zip(else_join_succ.bindings.iter())
            .enumerate()
        {
            if tb.semantic.parameter != eb.semantic.parameter {
                bindings_ok = false;
                break;
            }
            match (tb.transport, eb.transport) {
                (SelectedValueTransport::Unused, SelectedValueTransport::Unused) => {}
                (
                    SelectedValueTransport::Registers {
                        argument: a_t,
                        parameter: p_t,
                    },
                    SelectedValueTransport::Registers {
                        argument: a_e,
                        parameter: p_e,
                    },
                ) if p_t == p_e => {
                    if a_t != a_e {
                        let Some(&(p_class, p_ty)) = vreg_info.get(&p_t) else {
                            bindings_ok = false;
                            break;
                        };
                        let t_ok = vreg_info
                            .get(&a_t)
                            .is_some_and(|&(reg_class, _)| reg_class == gpr64_class);
                        let e_ok = vreg_info
                            .get(&a_e)
                            .is_some_and(|&(reg_class, _)| reg_class == gpr64_class);
                        if p_class != gpr64_class || !t_ok || !e_ok {
                            bindings_ok = false;
                            break;
                        }
                        binding_selects.push((bi, p_t, a_t, a_e, p_ty));
                    }
                }
                _ => {
                    bindings_ok = false;
                    break;
                }
            }
        }
        // Cleanup can leave two direct edges with distinct join arguments.
        // No arm instructions need moving in that case.
        if !bindings_ok
            || (then_blocks.is_empty() && else_blocks.is_empty() && binding_selects.is_empty())
            || binding_selects.len() + shared_mdefs.len() + usize::from(has_sunk_store)
                > MAX_SELECTS_PER_DIAMOND
        {
            continue;
        }

        // Preserve logical work settlements soundly: both paths must settle the
        // exact same control-flow edge work units. When an earlier cleanup pass
        // folded an in-block operation onto one arm's `Jump` terminator while
        // the other arm's `Jump` carries no work, re-home that arm's `Operation`
        // work onto a surviving pure arm instruction (which executes
        // unconditionally in `header`) so the replacement `Jump` to `Join`
        // neither drops nor doubles work.
        let path_work_summary = |branch_edge: &selected_instructions::SelectedSuccessor,
                                 arm_blocks: &[usize]|
         -> (u64, u64, bool, bool) {
            let mut edge_units = work_units(&branch_edge.work);
            let mut jinst_units = 0u64;
            let mut has_edge_work = !branch_edge.work.is_empty();
            let mut jinst_ops_only = true;
            for &block_index in arm_blocks {
                if let SelectedTerminator::Jump {
                    instruction,
                    successor,
                } = &function.blocks[block_index].terminator
                {
                    edge_units += work_units(&successor.work);
                    jinst_units += work_units(&instruction.provenance.work);
                    has_edge_work |= !successor.work.is_empty();
                    if !instruction.provenance.work.is_empty()
                        && (!instruction.provenance.work_settles_only_claimed_sites()
                            || !instruction.provenance.work.iter().all(|settlement| {
                                matches!(
                                    settlement.site,
                                    operation_evidence::provenance::PsiProvenance::Operation(_)
                                )
                            }))
                    {
                        jinst_ops_only = false;
                    }
                }
            }
            (edge_units, jinst_units, has_edge_work, jinst_ops_only)
        };
        let (then_edge_units, then_jinst_units, then_has_work, then_jinst_ops_only) =
            path_work_summary(taken, &then_blocks);
        let (else_edge_units, else_jinst_units, _, else_jinst_ops_only) =
            path_work_summary(fallthrough, &else_blocks);
        let then_work_units = then_edge_units + then_jinst_units;
        let else_work_units = else_edge_units + else_jinst_units;
        let sunk_count = usize::from(has_sunk_store);
        let rehome_jump_work_to_arm: Option<bool> = if then_work_units == else_work_units {
            None
        } else if then_edge_units == else_edge_units
            && then_jinst_units == 0
            && else_jinst_units > 0
            && else_jinst_ops_only
            && else_blocks
                .iter()
                .map(|&block_index| function.blocks[block_index].instructions.len())
                .sum::<usize>()
                > sunk_count
        {
            Some(false)
        } else if then_edge_units == else_edge_units
            && else_jinst_units == 0
            && then_jinst_units > 0
            && then_jinst_ops_only
            && then_blocks
                .iter()
                .map(|&block_index| function.blocks[block_index].instructions.len())
                .sum::<usize>()
                > sunk_count
        {
            Some(true)
        } else {
            continue;
        };
        if matches!(
            join_role,
            SelectedSuccessorRole::OperationContinuation { .. }
        ) && then_has_work
        {
            continue;
        }

        let rehomed_arm_prov: Option<SelectedInstructionProvenance> =
            if let Some(is_then_arm) = rehome_jump_work_to_arm {
                let arm_blocks = if is_then_arm {
                    &then_blocks
                } else {
                    &else_blocks
                };
                let Some(first_inst) = arm_blocks
                    .iter()
                    .find_map(|&block_index| function.blocks[block_index].instructions.first())
                else {
                    continue;
                };
                let mut host_prov = first_inst.provenance.clone();
                for &block_index in arm_blocks {
                    let SelectedTerminator::Jump { instruction, .. } =
                        &function.blocks[block_index].terminator
                    else {
                        unreachable!()
                    };
                    if !instruction.provenance.work.is_empty() {
                        merge_provenance_data(&mut host_prov, instruction.provenance.clone());
                    }
                }
                if !host_prov.work_settles_only_claimed_sites() {
                    continue;
                }
                Some(host_prov)
            } else {
                None
            };

        let branch_id = branch_inst.id;
        let mut merged_prov = branch_inst.provenance.clone();
        let select_provenance = inlined_context_provenance(&branch_inst.provenance);
        for &block_index in &then_blocks {
            let SelectedTerminator::Jump { instruction, .. } =
                &function.blocks[block_index].terminator
            else {
                unreachable!()
            };
            let mut then_prov = instruction.provenance.clone();
            if rehome_jump_work_to_arm == Some(true) {
                then_prov.clear_work();
            }
            merge_provenance_data(&mut merged_prov, then_prov);
        }
        for &block_index in &else_blocks {
            let SelectedTerminator::Jump { instruction, .. } =
                &function.blocks[block_index].terminator
            else {
                unreachable!()
            };
            let mut else_prov = instruction.provenance.clone();
            else_prov.clear_work();
            merge_provenance_data(&mut merged_prov, else_prov);
        }
        if !merged_prov.work_settles_only_claimed_sites() {
            continue;
        }

        // All checks passed! Perform the rewrite.
        let then_path_work = if then_has_work {
            let mut work = taken.work.clone();
            for &block_index in &then_blocks {
                if let SelectedTerminator::Jump { successor, .. } =
                    &function.blocks[block_index].terminator
                {
                    work.extend(successor.work.iter().cloned());
                }
            }
            work
        } else {
            Vec::new()
        };
        // The header had a `ConditionalBranch`, so its origin is `Source`, `CaseDispatch`, or
        // `Operation` (never `EdgeTransfer`). `join_role` is `Semantic` for `Source`/`EdgeTransfer`
        // joins and `OperationContinuation { operation }` for `Operation` joins, matching
        // `liveness::edge_values::validate_transports`.
        let mut new_bindings = then_join_succ.bindings.clone();
        let join_source_target = then_join_succ.source_target;
        let join_structural_bindings = then_join_succ.structural_bindings.clone();

        let mut raw_then = Vec::new();
        for &block_index in &then_blocks {
            raw_then.extend(std::mem::take(
                &mut function.blocks[block_index].instructions,
            ));
        }
        let mut raw_else = Vec::new();
        for &block_index in &else_blocks {
            raw_else.extend(std::mem::take(
                &mut function.blocks[block_index].instructions,
            ));
        }
        if let Some(host_prov) = rehomed_arm_prov {
            if rehome_jump_work_to_arm == Some(true) {
                raw_then[0].provenance = host_prov;
            } else {
                raw_else[0].provenance = host_prov;
            }
        }
        let sunk_stores = if has_sunk_store {
            Some((
                raw_then.pop().expect("checked non-empty then local store"),
                raw_else.pop().expect("checked non-empty else local store"),
            ))
        } else {
            None
        };

        if ranges.is_some() {
            record_speculated_definitions(speculated_definitions, &raw_then, &raw_else);
        }
        let mut new_vregs = Vec::new();
        let mut elided_inst_ids: Vec<SelectedInstructionId> = Vec::new();
        let (mut moved_then, then_remap) = lower_arm_shared_defs(
            raw_then,
            &shared_mdefs,
            vreg_info,
            origin_vregs_by_instruction,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut elided_inst_ids,
            &mut merged_prov,
        );
        let (mut moved_else, else_remap) = lower_arm_shared_defs(
            raw_else,
            &shared_mdefs,
            vreg_info,
            origin_vregs_by_instruction,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut elided_inst_ids,
            &mut merged_prov,
        );

        let mut select_insts = Vec::with_capacity(binding_selects.len() + shared_mdefs.len());
        let mut rehomed_origins: Vec<(VirtualRegisterId, SelectedInstructionId, u16)> = Vec::new();

        // 1. Emit `SelectI64` for shared multi-def destinations (writing directly to `dst`).
        for &destination in &shared_mdefs {
            let true_arg = then_remap.get(destination).unwrap_or(destination);
            let false_arg = else_remap.get(destination).unwrap_or(destination);
            if true_arg == false_arg {
                // Both arms produce the identical value; if it's already in `dst`, nothing to do.
                if true_arg != destination {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    rehomed_origins.push((destination, sel_inst_id, 1));
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: destination,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                }
                continue;
            }
            let sel_inst_id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            rehomed_origins.push((destination, sel_inst_id, 2));
            select_insts.push(SelectedInstruction {
                id: sel_inst_id,
                kind: SelectedInstructionKind::SelectI64 { condition: cond },
                constraint: select_key,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: true_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: false_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: destination,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: (nzcv_units.to_vec()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: select_provenance.clone(),
            });
        }

        // 2. Emit `SelectI64` for join-edge `BlockParameter` bindings.
        for (bi, param, raw_true_arg, raw_false_arg, scalar_type) in binding_selects {
            let true_arg = then_remap.get(raw_true_arg).unwrap_or(raw_true_arg);
            let false_arg = else_remap.get(raw_false_arg).unwrap_or(raw_false_arg);
            if true_arg == false_arg {
                let existing_sv = function
                    .virtual_registers
                    .iter()
                    .chain(new_vregs.iter())
                    .find(|register| register.id == true_arg && register.scalar_type == scalar_type)
                    .and_then(|register| match register.origin {
                        VirtualRegisterOrigin::EntryParameter { source_value, .. }
                        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                        | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                            Some(source_value)
                        }
                        VirtualRegisterOrigin::ActivationOwner
                        | VirtualRegisterOrigin::StructuralParameter { .. }
                        | VirtualRegisterOrigin::InstructionScratch { .. }
                        | VirtualRegisterOrigin::StructuralObservation { .. }
                        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                        | VirtualRegisterOrigin::SpillAddress { .. }
                        | VirtualRegisterOrigin::AbiTransport { .. } => None,
                    });
                if let Some(sv) = existing_sv {
                    new_bindings[bi].semantic.argument = sv;
                    new_bindings[bi].transport = SelectedValueTransport::Registers {
                        argument: true_arg,
                        parameter: param,
                    };
                } else {
                    let copy_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let sel_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    let sv = new_bindings[bi].semantic.parameter;
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: copy_inst_id,
                            source_value: sv,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: copy_inst_id,
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                    new_bindings[bi].semantic.argument = sv;
                    new_bindings[bi].transport = SelectedValueTransport::Registers {
                        argument: sel_vreg,
                        parameter: param,
                    };
                }
                continue;
            }
            let sel_inst_id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            let sel_vreg = VirtualRegisterId(next_vreg_id);
            next_vreg_id += 1;
            let sv = new_bindings[bi].semantic.parameter;
            new_vregs.push(VirtualRegister {
                id: sel_vreg,
                scalar_type,
                class: gpr64_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: sel_inst_id,
                    source_value: sv,
                },
                entry_fixed_view: None,
                definition_site: None,
            });
            select_insts.push(SelectedInstruction {
                id: sel_inst_id,
                kind: SelectedInstructionKind::SelectI64 { condition: cond },
                constraint: select_key,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: true_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: false_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: sel_vreg,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: (nzcv_units.to_vec()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: select_provenance.clone(),
            });
            new_bindings[bi].semantic.argument = sv;
            new_bindings[bi].transport = SelectedValueTransport::Registers {
                argument: sel_vreg,
                parameter: param,
            };
        }

        // 3. Emit `MaterializeBoolean*` / `SelectI64` + single sunk local frame store.
        let mut sunk_store_forward: Option<(
            LocalStorageSlotId,
            u32,
            u8,
            ScalarType,
            VirtualRegisterId,
            bool,
        )> = None;
        if let (
            Some((mut then_store, else_store)),
            Some((sunk_slot, sunk_off, sunk_width, scalar_type)),
        ) = (sunk_stores, sunk_store_info)
        {
            let raw_t = then_store.operands[0].virtual_register;
            let raw_e = else_store.operands[0].virtual_register;
            let true_arg = then_remap.get(raw_t).unwrap_or(raw_t);
            let false_arg = else_remap.get(raw_e).unwrap_or(raw_e);
            let const_slices = [
                moved_then.as_slice(),
                moved_else.as_slice(),
                function.blocks[header_idx].instructions.as_slice(),
            ];
            let t_const = (!multi_def_vregs.contains(&true_arg))
                .then(|| lookup_const_01(true_arg, &const_slices))
                .flatten();
            let f_const = (!multi_def_vregs.contains(&false_arg))
                .then(|| lookup_const_01(false_arg, &const_slices))
                .flatten();
            let (stored_vreg, stored_is_bool_01) = if true_arg == false_arg {
                (true_arg, matches!(t_const, Some(0 | 1)))
            } else {
                let is_bool_01 =
                    matches!((t_const, f_const), (Some(1), Some(0)) | (Some(0), Some(1)));
                let sel_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                let sel_vreg = VirtualRegisterId(next_vreg_id);
                next_vreg_id += 1;
                if mat_bool_supported
                    && let Some(mat_kind) = materialize_boolean_for_select(cond, t_const, f_const)
                {
                    let mut prune_dead_const =
                        |arm_insts: &mut Vec<SelectedInstruction>,
                         raw_vreg: VirtualRegisterId,
                         remapped_vreg: VirtualRegisterId| {
                            if raw_vreg != remapped_vreg
                                || multi_def_vregs.contains(&remapped_vreg)
                                || shared_mdefs.contains(&remapped_vreg)
                                || use_counts.get(remapped_vreg.0).copied().unwrap_or(0) != 1
                                || new_bindings.iter().any(|binding| {
                                    matches!(
                                        binding.transport,
                                        SelectedValueTransport::Registers { argument, .. }
                                            if argument == remapped_vreg
                                    )
                                })
                            {
                                return;
                            }
                            if let Some(position) = arm_insts.iter().position(|inst| {
                                matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
                                    && inst.operands.len() == 1
                                    && inst.operands[0].access == RegisterOperandAccess::Def
                                    && inst.operands[0].virtual_register == remapped_vreg
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && inst.implicit_uses.is_empty()
                                    && inst.implicit_defs.is_empty()
                                    && inst.clobbers.is_empty()
                                    && !inst.provenance.has_any_obligations()
                                    && inst.provenance.edges.is_empty()
                                    && inst.provenance.work_settles_only_claimed_sites()
                                    && !origin_vregs_by_instruction
                                        .get(&inst.id)
                                        .is_some_and(|regs| regs.has_other_than(remapped_vreg))
                            }) {
                                let dead = arm_insts.remove(position);
                                merge_provenance_data(&mut merged_prov, dead.provenance);
                                removed_scratch_vregs.insert(remapped_vreg);
                                has_removed_scratch_vregs = true;
                            }
                        };
                    prune_dead_const(&mut moved_then, raw_t, true_arg);
                    prune_dead_const(&mut moved_else, raw_e, false_arg);
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 0,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: mat_kind,
                        constraint: keys.materialize_boolean,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: sel_vreg,
                            access: RegisterOperandAccess::Def,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (nzcv_units.to_vec()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                } else {
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 2,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: select_key,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: false_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (nzcv_units.to_vec()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                }
                (sel_vreg, is_bool_01)
            };
            then_store.operands[0].virtual_register = stored_vreg;
            removed_mem_insts.insert(else_store.id);
            has_removed_mem_insts = true;
            if else_store.operands.len() == 2 {
                removed_scratch_vregs.insert(else_store.operands[1].virtual_register);
                has_removed_scratch_vregs = true;
            }
            merge_provenance_data(&mut then_store.provenance, else_store.provenance);
            select_insts.push(then_store);
            sunk_store_forward = Some((
                sunk_slot,
                sunk_off,
                sunk_width,
                scalar_type,
                stored_vreg,
                stored_is_bool_01,
            ));
        }

        // If `join_idx` had only the two diamond edges entering it (pred_count == 2),
        // it now has a single predecessor (`header_idx`): eliminate its BlockParameters
        // so `merge_single_predecessor_blocks` immediately fuses `join_idx` into `header_idx`,
        // and forward any immediately-following matching local-slot load directly to
        // `stored_vreg` so downstream DCE / dead-store elimination removes the stack slot.
        let join_now_single_pred = block_states[join_idx].pred_count == 2;
        if join_now_single_pred && join_idx != entry_index {
            let can_supply_edge_sv = |arg: VirtualRegisterId| -> bool {
                function
                    .virtual_registers
                    .iter()
                    .chain(new_vregs.iter())
                    .find(|register| register.id == arg)
                    .is_some_and(|register| {
                        matches!(
                            register.origin,
                            VirtualRegisterOrigin::EntryParameter { .. }
                                | VirtualRegisterOrigin::BlockParameter { .. }
                                | VirtualRegisterOrigin::InstructionResult { .. }
                                | VirtualRegisterOrigin::InstructionScratch { .. }
                        )
                    })
            };
            let all_subst_safe = new_bindings.iter().all(|binding| match binding.transport {
                SelectedValueTransport::Unused => true,
                SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } => {
                    !multi_def_vregs.contains(&parameter)
                        && !multi_def_vregs.contains(&argument)
                        && !spill_referenced_vregs.contains(&parameter)
                        && !identity_bound_uses.contains(&parameter)
                        && can_supply_edge_sv(argument)
                }
            });
            if all_subst_safe {
                for binding in &mut new_bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        parameter_subst.insert(parameter, argument);
                        binding.transport = SelectedValueTransport::Unused;
                    }
                }
            }
            let join_has_settlement = function
                .boundary_settlements
                .iter()
                .any(|settlement| settlement.block == join_id);
            if let Some((
                sunk_slot,
                sunk_off,
                sunk_width,
                scalar_type,
                stored_vreg,
                stored_is_bool_01,
            )) = sunk_store_forward
                && !join_has_settlement
                && !multi_def_vregs.contains(&stored_vreg)
                && can_supply_edge_sv(stored_vreg)
            {
                let join_insts = &mut function.blocks[join_idx].instructions;
                let mut drop_indices: Vec<usize> = Vec::new();
                for (ji, inst) in join_insts.iter().enumerate() {
                    if local_frame_load_matches(
                        inst.kind,
                        sunk_slot,
                        sunk_off,
                        sunk_width,
                        stored_is_bool_01,
                    ) {
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && inst.implicit_defs.is_empty()
                            && !inst.provenance.has_any_obligations()
                            && !obligation_mem_insts.contains(&inst.id)
                            && inst.provenance.work.is_empty()
                            && inst.provenance.edges.is_empty()
                        {
                            let destination = inst.operands[0].virtual_register;
                            let other_origin = origin_vregs_by_instruction
                                .get(&inst.id)
                                .is_some_and(|regs| regs.has_other_than(destination));
                            if destination != stored_vreg
                                && !multi_def_vregs.contains(&destination)
                                && !spill_referenced_vregs.contains(&destination)
                                && !identity_bound_uses.contains(&destination)
                                && !other_origin
                                && vreg_info.get(&destination) == Some(&(gpr64_class, scalar_type))
                            {
                                parameter_subst.insert(destination, stored_vreg);
                                removed_mem_insts.insert(inst.id);
                                has_removed_mem_insts = true;
                                drop_indices.push(ji);
                            }
                        }
                        continue;
                    }
                    if let Some((slot, writes, byte_offset, width)) =
                        inst.kind.direct_frame_access()
                    {
                        if !writes {
                            continue;
                        }
                        if direct_local_ranges_disjoint(
                            sunk_slot,
                            sunk_off,
                            sunk_width,
                            slot,
                            byte_offset,
                            width,
                        ) {
                            continue;
                        }
                        break;
                    }
                    if inst.kind.algebraic_properties().is_pure_value_op
                        || is_pure_flag_setter(inst)
                        || is_pure_flag_consumer(&inst.kind)
                        || is_pure_flag_updater(&inst.kind)
                    {
                        continue;
                    }
                    break;
                }
                for ji in drop_indices.into_iter().rev() {
                    join_insts.remove(ji);
                }
            }
        }

        if !elided_inst_ids.is_empty() {
            for reg in &mut function.virtual_registers {
                if origin_instruction(reg.origin).is_some_and(|id| elided_inst_ids.contains(&id))
                    && let Some(&(_, new_inst_id, new_operand)) = rehomed_origins
                        .iter()
                        .find(|&&(register, _, _)| register == reg.id)
                {
                    rehome_origin_instruction(&mut reg.origin, new_inst_id, new_operand);
                }
            }
        }
        function.virtual_registers.extend(new_vregs);

        let header = &mut function.blocks[header_idx];
        if let Some(cond_vreg) = zero_cmp_vreg {
            header.instructions.extend(moved_then);
            header.instructions.extend(moved_else);
            if select_insts
                .iter()
                .any(|inst| is_pure_flag_consumer(&inst.kind))
            {
                let cmp0 = cmp0_row.expect("checked above");
                let cmp_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                header.instructions.push(SelectedInstruction {
                    id: cmp_inst_id,
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: cond_vreg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (cmp0.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp0.implicit_defs.as_slice()).into(),
                    clobbers: (cmp0.clobbers.as_slice()).into(),
                    provenance: select_provenance.clone(),
                });
            }
            header.instructions.extend(select_insts);
        } else {
            let trailing_flag_group = trailing_flag_group_start
                .map(|start| header.instructions.split_off(start))
                .unwrap_or_default();
            header.instructions.extend(moved_then);
            header.instructions.extend(moved_else);
            header.instructions.extend(trailing_flag_group);
            header.instructions.extend(select_insts);
        }

        header.terminator = SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: branch_id,
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Default::default(),
                implicit_uses: (jump_implicit_uses.to_vec()).into(),
                implicit_defs: (jump_implicit_defs.to_vec()).into(),
                clobbers: (jump_clobbers.to_vec()).into(),
                provenance: merged_prov,
            },
            successor: selected_instructions::SelectedSuccessor {
                role: join_role,
                psi_edge: join_psi_edge,
                block: join_id,
                source_target: join_source_target,
                bindings: new_bindings,
                structural_bindings: join_structural_bindings,
                structural_case: None,
                work: then_path_work,
            },
        };

        for &block_index in then_blocks.iter().chain(else_blocks.iter()) {
            block_states[block_index].mark_removed();
            block_states[block_index].mark_touched();
        }
        block_states[header_idx].mark_touched();
        block_states[join_idx].mark_touched();
        // Two direct header edges already reached this join. Replacing
        // those bindings alone does not introduce a new predecessor.
        if !then_blocks.is_empty() || !else_blocks.is_empty() {
            block_states[join_idx].flags |= BLOCK_FLAG_REPLACED_PREDECESSOR;
        }
        block_states[join_idx].pred_count = block_states[join_idx].pred_count.saturating_sub(1);
        changed = true;
    }

    if !changed {
        return false;
    }

    if !parameter_subst.is_empty() {
        let mut next_value_id = max_used_value_id(function).saturating_add(1);
        replace_vreg_uses(function, parameter_subst, &mut next_value_id);
        function
            .virtual_registers
            .retain(|register| !parameter_subst.contains_key(&register.id));
    }
    if has_removed_scratch_vregs {
        function
            .virtual_registers
            .retain(|register| !removed_scratch_vregs.contains(&register.id));
    }
    if has_removed_mem_insts {
        function
            .memory_accesses
            .retain(|access| !removed_mem_insts.contains(&access.instruction));
    }

    if block_states.iter().any(|state| state.is_removed()) {
        let kept: Vec<SelectedBlock> = function
            .blocks
            .iter()
            .enumerate()
            .filter(|&(block_index, _)| !block_states[block_index].is_removed())
            .map(|(_, block)| block.clone())
            .collect();
        function.blocks = SelectedBlocks::from(kept);
    }

    true
}

fn record_speculated_definitions(
    definitions: &mut DenseIdSet<VirtualRegisterId>,
    then_arm: &[SelectedInstruction],
    else_arm: &[SelectedInstruction],
) {
    for instruction in then_arm.iter().chain(else_arm) {
        for operand in &instruction.operands {
            if operand.access != RegisterOperandAccess::Use {
                definitions.insert(operand.virtual_register);
            }
        }
    }
}

pub(super) fn resolve_subst_vreg(
    subst: &TrackedVregMap<VirtualRegisterId>,
    mut virtual_register: VirtualRegisterId,
) -> VirtualRegisterId {
    for _ in 0..subst.values.len() {
        if let Some(&next) = subst.get(&virtual_register) {
            virtual_register = next;
        } else {
            break;
        }
    }
    virtual_register
}

pub(super) fn collect_resolved_subst_targets(
    subst: &TrackedVregMap<VirtualRegisterId>,
) -> StampSet {
    let mut targets = StampSet::new();
    for &value_vreg in subst.values() {
        targets.insert(resolve_subst_vreg(subst, value_vreg).0);
    }
    targets
}

pub(super) fn direct_local_ranges_disjoint(
    sunk_slot: LocalStorageSlotId,
    sunk_off: u32,
    sunk_width: u8,
    slot: FrameStorageSlotId,
    byte_offset: u32,
    width: usize,
) -> bool {
    let FrameStorageSlotId::Local(w_slot) = slot else {
        return false;
    };
    if w_slot != sunk_slot {
        return true;
    }
    let Ok(w_width) = u64::try_from(width) else {
        return false;
    };
    let sunk_start = u64::from(sunk_off);
    let sunk_end = sunk_start + u64::from(sunk_width);
    let write_start = u64::from(byte_offset);
    let Some(write_end) = write_start.checked_add(w_width) else {
        return false;
    };
    write_end <= sunk_start || sunk_end <= write_start
}
