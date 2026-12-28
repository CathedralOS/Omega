// Compare-branch and select range-check folding.
// Mirrors Omega `scalar/strength-reduce/analysis/range_and_shift.omg`.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BoundKind {
    UnsignedLo(u64),
    UnsignedHiExcl(u64),
    SignedLo(i64),
    SignedHiExcl(i64),
}

#[derive(Clone, Copy)]
pub(super) struct CmpBranchView<'a> {
    instruction: &'a SelectedInstruction,
    when_less: &'a SelectedSuccessor,
    when_not_less: &'a SelectedSuccessor,
    signed: bool,
    prefer_ge: bool,
}

pub(super) fn decompose_cmp_branch(term: &SelectedTerminator) -> Option<CmpBranchView<'_>> {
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
pub(super) const fn stay_bound_for_cmp_branch(
    signed: bool,
    shared_is_less: bool,
    immediate: IntegerValue,
) -> Option<BoundKind> {
    match (signed, shared_is_less) {
        (false, true) => match integer_value_to_u64(immediate) {
            Some(bound) => Some(BoundKind::UnsignedLo(bound)),
            None => None,
        },
        (false, false) => match integer_value_to_u64(immediate) {
            Some(bound) => Some(BoundKind::UnsignedHiExcl(bound)),
            None => None,
        },
        (true, true) => match integer_value_to_i64(immediate) {
            Some(bound) => Some(BoundKind::SignedLo(bound)),
            None => None,
        },
        (true, false) => match integer_value_to_i64(immediate) {
            Some(bound) => Some(BoundKind::SignedHiExcl(bound)),
            None => None,
        },
    }
}

pub(super) fn same_edge_bindings(
    left: &[SelectedValueBinding],
    right: &[SelectedValueBinding],
) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(left_binding, right_binding)| {
                left_binding.transport == right_binding.transport
                    && left_binding.semantic.parameter == right_binding.semantic.parameter
                    && left_binding.semantic.scalar_type == right_binding.semantic.scalar_type
            })
}

/// Combines two range bounds into `(lo, width)` representing `lo <= x < lo + width`,
/// verifiable as `(x.wrapping_sub(lo)) < width` unsigned, when `lo` and `width`
/// both fit in `1..=4095`.
pub(super) const fn combine_half_open_range(
    first: BoundKind,
    second: BoundKind,
) -> Option<(u64, u64)> {
    match (first, second) {
        (BoundKind::UnsignedLo(lower), BoundKind::UnsignedHiExcl(upper))
        | (BoundKind::UnsignedHiExcl(upper), BoundKind::UnsignedLo(lower)) => {
            if lower >= 1 && lower <= 4095 && upper > lower {
                let width = upper - lower;
                if width >= 1 && width <= 4095 {
                    return Some((lower, width));
                }
            }
            None
        }
        (BoundKind::SignedLo(lower), BoundKind::SignedHiExcl(upper))
        | (BoundKind::SignedHiExcl(upper), BoundKind::SignedLo(lower)) => {
            if lower >= 1 && lower <= 4095 && upper > lower {
                let width = (upper as u64) - (lower as u64);
                if width >= 1 && width <= 4095 {
                    return Some((lower as u64, width));
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn conditional_fallthrough_block(term: &SelectedTerminator) -> Option<SelectedBlockId> {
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

pub(super) fn can_assign_folded_fallthrough(
    b1_idx: usize,
    b2_idx: usize,
    target_index: usize,
    entry_index: Option<usize>,
    dead_blocks: &[bool],
    fallthrough_next: &[u32],
    fallthrough_pred_counts: &[usize],
) -> bool {
    if target_index == b1_idx
        || target_index == b2_idx
        || Some(target_index) == entry_index
        || dead_blocks[target_index]
    {
        return false;
    }
    let Ok(target_u32) = u32::try_from(target_index) else {
        return false;
    };
    if target_u32 == NO_FALLTHROUGH {
        return false;
    }
    let released = usize::from(fallthrough_next[b1_idx] == target_u32)
        + usize::from(fallthrough_next[b2_idx] == target_u32);
    if fallthrough_pred_counts[target_index].saturating_sub(released) != 0 {
        return false;
    }
    let mut cursor = target_u32;
    for _ in 0..fallthrough_next.len() {
        if cursor == NO_FALLTHROUGH {
            return true;
        }
        let current_index = cursor as usize;
        if current_index == b1_idx {
            return false;
        }
        if current_index == b2_idx {
            return true;
        }
        cursor = fallthrough_next[current_index];
    }
    false
}

pub(super) fn fold_branch_range_checks(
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
                block
                    .instructions
                    .last()
                    .map(|instruction| &instruction.kind),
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
                    .map(|position| positions[position].1)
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
        for (block_index, block) in function.blocks.iter().enumerate() {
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
                fallthrough_next[block_index] = ft_u32;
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
            let tested_register = cmp1.operands[0].virtual_register;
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
                    || cmp2.operands[0].virtual_register != tested_register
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
                        || flags_live_on_entry.get(shared1.block.0 as usize) != Some(&false)
                        || flags_live_on_entry.get(other2.block.0 as usize) != Some(&false)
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
                    let Some((lower, width)) = combine_half_open_range(bound1, bound2) else {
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
                        for work_item in fall1.work.iter().chain(shared2.work.iter()) {
                            if !data
                                .work
                                .iter()
                                .any(|existing| existing.site == work_item.site)
                            {
                                data.work.push(*work_item);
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
                        lower,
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
                lower,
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
                        immediate: IntegerValue::Unsigned(u128::from(lower)),
                    },
                    constraint: keys.subtract_i64_immediate,
                    operands: make_operands(sub_row, &[tested_register, tmp_vreg]).into(),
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
            .filter(|&(block_index, _)| !dead_blocks[block_index])
            .map(|(_, block)| block.clone())
            .collect();
        function.blocks = SelectedBlocks::from(kept);
    }

    any_changed
}

/// Converts a single comparison `(cond, imm)` into a half-open stay bound
/// representing the values where the comparison is TRUE.
pub(super) fn true_bound_for_select_cond(
    cond: SelectI64Condition,
    immediate: IntegerValue,
) -> Option<BoundKind> {
    match cond {
        SelectI64Condition::U64GreaterOrEqual => {
            Some(BoundKind::UnsignedLo(integer_value_to_u64(immediate)?))
        }
        SelectI64Condition::U64GreaterThan => {
            let bound = integer_value_to_u64(immediate)?.checked_add(1)?;
            Some(BoundKind::UnsignedLo(bound))
        }
        SelectI64Condition::U64LessThan => {
            Some(BoundKind::UnsignedHiExcl(integer_value_to_u64(immediate)?))
        }
        SelectI64Condition::U64LessOrEqual => {
            let bound = integer_value_to_u64(immediate)?.checked_add(1)?;
            Some(BoundKind::UnsignedHiExcl(bound))
        }
        SelectI64Condition::I64GreaterOrEqual => {
            Some(BoundKind::SignedLo(integer_value_to_i64(immediate)?))
        }
        SelectI64Condition::I64GreaterThan => {
            let bound = integer_value_to_i64(immediate)?.checked_add(1)?;
            Some(BoundKind::SignedLo(bound))
        }
        SelectI64Condition::I64LessThan => {
            Some(BoundKind::SignedHiExcl(integer_value_to_i64(immediate)?))
        }
        SelectI64Condition::I64LessOrEqual => {
            let bound = integer_value_to_i64(immediate)?.checked_add(1)?;
            Some(BoundKind::SignedHiExcl(bound))
        }
        SelectI64Condition::Equal | SelectI64Condition::NotEqual => None,
    }
}

pub(super) fn fold_select_range_checks(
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
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) && (operand.virtual_register.0 as usize) < use_counts.len()
                {
                    use_counts[operand.virtual_register.0 as usize] += 1;
                }
            }
        }
        let term_instruction = terminator_instruction(&block.terminator);
        for operand in &term_instruction.operands {
            if matches!(
                operand.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            ) && (operand.virtual_register.0 as usize) < use_counts.len()
            {
                use_counts[operand.virtual_register.0 as usize] += 1;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) && (register.0 as usize) < use_counts.len()
                {
                    use_counts[register.0 as usize] += 1;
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

    for block_index in 0..function.blocks.len() {
        let len = function.blocks[block_index].instructions.len();
        if len < 4
            || (has_settlements && settled_blocks.contains(function.blocks[block_index].id.0))
            || !function.blocks[block_index]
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

        for instruction_index in 0..len {
            let inst = &function.blocks[block_index].instructions[instruction_index];
            let simple = (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                && !inst.provenance.has_any_obligations()
                && inst.operands.iter().all(|operand| {
                    operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && !operand.early_clobber
                });

            if let SelectedInstructionKind::CompareI64Immediate { immediate } = inst.kind
                && simple
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs == cmp_row.implicit_defs
                && cmp_row
                    .clobbers
                    .iter()
                    .all(|unit| inst.clobbers.contains(unit))
                && inst.provenance.edges.is_empty()
            {
                last_cmp = Some((
                    instruction_index,
                    inst.operands[0].virtual_register,
                    immediate,
                ));
                continue;
            }

            if simple
                && let Some(cond) = SelectI64Condition::from_materialize_boolean(inst.kind)
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && inst_reads_flags(inst, flag_units)
                && inst.implicit_defs.is_empty()
                && inst.clobbers.is_empty()
                && let Some((cmp_idx, tested_register, imm)) = last_cmp
                && let Some(bound) = true_bound_for_select_cond(cond, imm)
            {
                let b_reg = inst.operands[0].virtual_register;
                local_consts.remove(b_reg.0);
                if b_reg == tested_register || inst_writes_flags(inst, flag_units) {
                    last_cmp = None;
                }
                if use_counts.get(b_reg.0 as usize).copied().unwrap_or(0) == 1
                    && inst.provenance.edges.is_empty()
                {
                    active_bool = Some((cmp_idx, instruction_index, b_reg, tested_register, bound));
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
                && cmp2_idx < instruction_index
                && flags_dead_after(
                    &function.blocks[block_index].instructions,
                    &function.blocks[block_index].terminator,
                    instruction_index,
                    flag_units,
                    &flags_live_on_entry,
                )
                && !origin_index.has_any(function.blocks[block_index].instructions[cmp1_idx].id)
                && !origin_index.has_other(
                    function.blocks[block_index].instructions[mat1_idx].id,
                    b1_reg,
                )
            {
                // Verify no instruction between `cmp1_idx` and `i` redefines `x1`
                // or `b1_reg` (after `mat1_idx`), no other instruction reads
                // `cmp1`'s or `cmp2`'s flags, and work settlements do not cross calls/barriers.
                let cmp1_has_work = !function.blocks[block_index].instructions[cmp1_idx]
                    .provenance
                    .work
                    .is_empty();
                let mat1_has_work = !function.blocks[block_index].instructions[mat1_idx]
                    .provenance
                    .work
                    .is_empty();
                let x_unchanged = (cmp1_idx + 1..instruction_index).all(|between_index| {
                    let mid = &function.blocks[block_index].instructions[between_index];
                    let bad_flag_read = between_index != mat1_idx
                        && between_index != cmp2_idx
                        && inst_reads_flags(mid, flag_units);
                    let bad_work_barrier = ((cmp1_has_work && between_index < cmp2_idx)
                        || (mat1_has_work && between_index > mat1_idx))
                        && (mid.kind.is_call_or_barrier()
                            || mid.kind.effect().may_trap
                            || mid.provenance.has_any_obligations());
                    let bad_def = mid.operands.iter().any(|operand| {
                        matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) && (operand.virtual_register == x1
                            || (between_index > mat1_idx && operand.virtual_register == b1_reg))
                    });
                    !bad_flag_read && !bad_work_barrier && !bad_def
                });
                if x_unchanged {
                    let t_val = inst.operands[0].virtual_register;
                    let f_val = inst.operands[1].virtual_register;
                    let destination = inst.operands[2].virtual_register;
                    let lookup_const = |register: VirtualRegisterId| {
                        local_consts
                            .get(register.0)
                            .copied()
                            .or_else(|| global_consts.get(register.0 as usize).copied().flatten())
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
                        && let Some((lower, width)) = combine_half_open_range(bound1, bound2)
                    {
                        let mut merged_cmp2_prov = function.blocks[block_index].instructions
                            [cmp2_idx]
                            .provenance
                            .clone();
                        merge_provenance_into(
                            &mut merged_cmp2_prov,
                            function.blocks[block_index].instructions[cmp1_idx]
                                .provenance
                                .clone(),
                        );
                        let mut merged_sel_prov = function.blocks[block_index].instructions
                            [instruction_index]
                            .provenance
                            .clone();
                        merge_provenance_into(
                            &mut merged_sel_prov,
                            function.blocks[block_index].instructions[mat1_idx]
                                .provenance
                                .clone(),
                        );
                        if merged_cmp2_prov.work_settles_only_claimed_sites()
                            && merged_sel_prov.work_settles_only_claimed_sites()
                        {
                            let _ = std::mem::take(
                                &mut function.blocks[block_index].instructions[cmp1_idx].provenance,
                            );
                            let _ = std::mem::take(
                                &mut function.blocks[block_index].instructions[mat1_idx].provenance,
                            );
                            let sub_id = next_instruction_id(&mut next_inst);
                            let tmp_vreg = alloc_scratch_vreg(
                                function,
                                &mut next_vreg,
                                sub_id,
                                1,
                                gpr64_class,
                            );
                            let subtraction_instruction = SelectedInstruction {
                                id: sub_id,
                                kind: SelectedInstructionKind::WrappingSubtractI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(lower)),
                                },
                                constraint: keys.subtract_i64_immediate,
                                operands: make_operands(sub_row, &[x1, tmp_vreg]).into(),
                                implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                                clobbers: (sub_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            };

                            let cmp2_inst =
                                &mut function.blocks[block_index].instructions[cmp2_idx];
                            cmp2_inst.kind = SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(u128::from(width - 1)),
                            };
                            cmp2_inst.constraint = keys.compare_i64_immediate;
                            cmp2_inst.operands = make_operands(cmp_row, &[tmp_vreg]).into();
                            cmp2_inst.implicit_uses = (cmp_row.implicit_uses.as_slice()).into();
                            cmp2_inst.implicit_defs = (cmp_row.implicit_defs.as_slice()).into();
                            cmp2_inst.clobbers = (cmp_row.clobbers.as_slice()).into();
                            cmp2_inst.provenance = merged_cmp2_prov;

                            let sel_instruction =
                                &mut function.blocks[block_index].instructions[instruction_index];
                            let sel_id = sel_instruction.id;
                            sel_instruction.kind =
                                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual;
                            sel_instruction.constraint = keys.materialize_boolean;
                            sel_instruction.operands =
                                make_operands(mat_bool_row, &[destination]).into();
                            sel_instruction.implicit_uses =
                                (mat_bool_row.implicit_uses.as_slice()).into();
                            sel_instruction.implicit_defs =
                                (mat_bool_row.implicit_defs.as_slice()).into();
                            sel_instruction.clobbers = (mat_bool_row.clobbers.as_slice()).into();
                            sel_instruction.provenance = merged_sel_prov;

                            deleted[cmp1_idx] = true;
                            deleted[mat1_idx] = true;
                            insertions.push((cmp2_idx, subtraction_instruction));
                            rehomed_to_op0.push((sel_id, destination));
                            local_consts.remove(destination.0);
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
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let def = operand.virtual_register;
                    local_consts.remove(def.0);
                    if let Some((_, _, _, tested_register, _)) = active_bool
                        && def == tested_register
                    {
                        active_bool = None;
                    }
                    if let Some((_, tested_register, _)) = last_cmp
                        && def == tested_register
                    {
                        last_cmp = None;
                    }
                }
            }
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && let Some(constant) = integer_value_to_u64(value)
            {
                local_consts.insert(inst.operands[0].virtual_register.0, constant);
            }
        }

        if block_changed {
            let old = std::mem::take(&mut function.blocks[block_index].instructions);
            let mut out = Vec::with_capacity(old.len() + insertions.len());
            let mut ins_iter = insertions.drain(..).peekable();
            for (instruction_index, inst) in old.into_iter().enumerate() {
                while ins_iter
                    .peek()
                    .is_some_and(|(at, _)| *at == instruction_index)
                {
                    out.push(ins_iter.next().expect("peeked").1);
                }
                if !deleted[instruction_index] {
                    out.push(inst);
                }
            }
            function.blocks[block_index].instructions = out;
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
    let branch_changed = fold_branch_range_checks(function, environment, keys, gpr64_class);
    let select_changed = fold_select_range_checks(function, environment, keys, gpr64_class);
    branch_changed || select_changed
}
