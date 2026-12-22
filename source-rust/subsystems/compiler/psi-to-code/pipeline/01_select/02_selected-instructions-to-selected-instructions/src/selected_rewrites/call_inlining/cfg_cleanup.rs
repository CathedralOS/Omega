// Support module for `call_inlining`: post-inlining CFG and peephole cleanups
// (edge-transfer chain folding, trivial jump threading, single-predecessor
// block merging, x86-64 float min/max diamond folding, and float-bit roundtrip
// cancellation).

use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

fn merge_work_settlements(
    target: &mut Vec<operation_evidence::provenance::WorkSettlement>,
    extra: impl IntoIterator<Item = operation_evidence::provenance::WorkSettlement>,
) {
    for settlement in extra {
        if let Some(existing) = target
            .iter_mut()
            .find(|existing| existing.site == settlement.site)
        {
            existing.units = existing.units.saturating_add(settlement.units);
        } else {
            target.push(settlement);
        }
    }
}

fn push_unique_op(
    target: &mut Vec<semantic_vocabulary::OperationId>,
    op: semantic_vocabulary::OperationId,
) {
    if !target.contains(&op) {
        target.push(op);
    }
}

fn instruction_blocks_work_sinking(inst: &SelectedInstruction) -> bool {
    inst.kind.is_call_or_barrier() || inst.kind.effect().may_trap
}

fn instruction_blocks_obligation_motion(inst: &SelectedInstruction) -> bool {
    instruction_blocks_work_sinking(inst) || inst.provenance.has_any_obligations()
}

pub(crate) struct EdgeCopyRows<'a> {
    pub(crate) copy_i64_row: &'a RegisterInstructionConstraint, // Validated 2-operand GP copy constraint.
    pub(crate) copy_i64_class: RegisterClassId,
    pub(crate) copy_128: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>, // Optional 128-bit vector register copy constraint when the target exposes one.
    pub(crate) copy_256: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
    pub(crate) copy_512: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
}

/// Folds `A -> E -> B` into `A` when `A` jumps unconditionally to edge-transfer block `E`,
/// `E` has single predecessor `A`, and `B` is entered only from `E`. Turns `B`'s block
/// parameters into explicit copies (usually coalesced during allocation) and moves edge work
/// onto those copies. Also bypasses `E` directly to `B` when `B` has multiple predecessors
/// and `E` holds only register bindings with no instructions or work.
pub(crate) fn fold_edge_transfer_chains(
    function: &mut SelectedFunction,
    copy_rows: &EdgeCopyRows<'_>,
) -> Result<(), StructuralRewriteError> {
    if !function
        .blocks
        .iter()
        .any(|block| matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. }))
    {
        return Ok(());
    }
    let mut index_by_id: StampMap<usize> = StampMap::new();
    let mut pred_counts: Vec<usize> = Vec::new();
    let mut removed: Vec<bool> = Vec::new();
    let mut bound: StampSet = StampSet::new();
    let mut settlement_blocks: StampSet = StampSet::new();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
    }
    let mut next_inst_id: Option<u32> = None;
    loop {
        index_by_id.clear();
        for (i, b) in function.blocks.iter().enumerate() {
            index_by_id.insert(b.id.0, i);
        }
        pred_counts.clear();
        pred_counts.resize(function.blocks.len(), 0);
        for block in function.blocks.iter() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&dst) = index_by_id.get(succ.block.0) {
                    pred_counts[dst] += 1;
                }
            }
        }
        enum Action {
            FoldIntoA(usize, usize, usize),
            BypassEdgeTransfer(usize, usize),
        }
        let mut action = None;
        for (a_idx, a) in function.blocks.iter().enumerate() {
            if matches!(
                a.origin,
                SelectedBlockOrigin::EdgeTransfer { .. } | SelectedBlockOrigin::CaseDispatch { .. }
            ) {
                continue;
            }
            let SelectedTerminator::Jump {
                instruction: a_jump,
                successor: a_succ,
            } = &a.terminator
            else {
                continue;
            };
            // The jump to `E` only names bindings; `E`'s successor carries their registers.
            if !a_jump.provenance.work.is_empty()
                || a_succ.bindings.iter().any(|binding| {
                    binding.transport != selected_instructions::SelectedValueTransport::Unused
                })
                || !a_succ.structural_bindings.is_empty()
                || a_succ.structural_case.is_some()
            {
                continue;
            }
            let Some(&e_idx) = index_by_id.get(a_succ.block.0) else {
                continue;
            };
            let e = &function.blocks[e_idx];
            if e_idx == a_idx
                || e.id == function.entry_block
                || pred_counts[e_idx] != 1
                || settlement_blocks.contains(e.id.0)
                || !matches!(e.origin, SelectedBlockOrigin::EdgeTransfer { .. })
            {
                continue;
            }
            let SelectedTerminator::Jump {
                instruction: e_jump,
                successor: e_succ,
            } = &e.terminator
            else {
                continue;
            };
            if !e_succ.structural_bindings.is_empty() || e_succ.structural_case.is_some() {
                continue;
            }
            let Some(&b_idx) = index_by_id.get(e_succ.block.0) else {
                continue;
            };
            let b = &function.blocks[b_idx];
            if b_idx != e_idx
                && e.instructions.is_empty()
                && e_succ.work.is_empty()
                && !e_jump.provenance.has_any_obligations()
                && matches!(b.origin, SelectedBlockOrigin::Source(_))
                && e_succ.bindings.iter().all(|binding| {
                    matches!(
                        binding.transport,
                        selected_instructions::SelectedValueTransport::Registers { .. }
                            | selected_instructions::SelectedValueTransport::Unused
                    )
                })
            {
                action = Some(Action::BypassEdgeTransfer(a_idx, e_idx));
                break;
            }
            let has_register_binding = e_succ.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { .. }
                )
            });
            let a_has_terminator_settlement = function
                .boundary_settlements
                .iter()
                .any(|s| s.block == a.id && (s.instruction_index as usize) >= a.instructions.len());
            let a_work_sinks_across_e_barrier = !a_succ.work.is_empty()
                && e.instructions.iter().any(instruction_blocks_work_sinking);
            let a_work_all_claimed_by_edges = a_succ.work.iter().all(|settlement| {
                matches!(
                    settlement.site,
                    operation_evidence::provenance::PsiProvenance::Edge(edge)
                        if a_succ.psi_edge == Some(edge)
                            || e_succ.psi_edge == Some(edge)
                            || a_jump.provenance.edges.contains(&edge)
                            || e_jump.provenance.edges.contains(&edge)
                )
            });
            // Edge work attaches to the first parameter copy, so work needs at least one binding.
            if a_has_terminator_settlement
                || a_jump.provenance.has_any_obligations()
                || !a_jump.provenance.operations.is_empty()
                || !a_jump.provenance.values.is_empty()
                || !e_succ.work.is_empty()
                || !e_jump.provenance.work.is_empty()
                || !e_jump.provenance.operations.is_empty()
                || !e_jump.provenance.values.is_empty()
                || e_jump.provenance.has_any_obligations()
                || a_work_sinks_across_e_barrier
                || !a_work_all_claimed_by_edges
                || ((!e_jump.provenance.edges.is_empty() || !a_jump.provenance.edges.is_empty())
                    && !has_register_binding
                    && !matches!(b.terminator, SelectedTerminator::Jump { .. }))
                || (!a_succ.work.is_empty() && !has_register_binding)
                || !e_succ
                    .bindings
                    .iter()
                    .all(|binding| match binding.transport {
                        selected_instructions::SelectedValueTransport::Registers {
                            parameter,
                            ..
                        } => {
                            let class = function.virtual_registers[parameter.0 as usize].class;
                            class == copy_rows.copy_i64_class
                                || copy_rows
                                    .copy_128
                                    .is_some_and(|(_, _, vec_class)| class == vec_class)
                                || copy_rows
                                    .copy_256
                                    .is_some_and(|(_, _, vec_class)| class == vec_class)
                                || copy_rows
                                    .copy_512
                                    .is_some_and(|(_, _, vector_class)| class == vector_class)
                        }
                        selected_instructions::SelectedValueTransport::Unused => true,
                    })
            {
                continue;
            }
            if b_idx == a_idx
                || b_idx == e_idx
                || b.id == function.entry_block
                || pred_counts[b_idx] != 1
                || !matches!(
                    b.origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                )
                || matches!(
                    b.terminator,
                    SelectedTerminator::OperationTrap { .. }
                        | SelectedTerminator::OperationInvokeNoNormal { .. }
                )
                // Keep `OperationContinuation` edges in the same source block that owns them.
                || (b.source_block() != a.source_block()
                    && terminator_successors(&b.terminator).iter().any(|next| {
                        matches!(next.role, SelectedSuccessorRole::OperationContinuation { .. })
                    }))
            {
                continue;
            }
            // Require the edge to bind every parameter of `B` without duplicate targets or
            // parallel-move write-before-read hazards (sequential copies cannot clobber a
            // parameter that is also read as an argument by another binding on the same edge).
            bound.clear();
            let mut duplicate_parameter = false;
            for binding in &e_succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    parameter, ..
                } = binding.transport
                    && !bound.insert(parameter.0)
                {
                    duplicate_parameter = true;
                    break;
                }
            }
            let has_parallel_binding_hazard = e_succ.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } if argument != parameter && bound.contains(argument.0)
                )
            });
            if duplicate_parameter
                || has_parallel_binding_hazard
                || function.virtual_registers.iter().enumerate().any(|(index, reg)| {
                    matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { block, .. } if block == b.id)
                        && !bound.contains(index as u32)
                })
            {
                continue;
            }
            action = Some(Action::FoldIntoA(a_idx, e_idx, b_idx));
            break;
        }
        let Some(action) = action else {
            return Ok(());
        };
        if let Action::BypassEdgeTransfer(a_idx, e_idx) = action {
            let e_id = function.blocks[e_idx].id;
            let (e_provenance, mut new_succ) = let_else_jump(&function.blocks[e_idx].terminator);
            new_succ.role = SelectedSuccessorRole::Semantic;
            if let SelectedTerminator::Jump {
                instruction,
                successor,
            } = &mut function.blocks[a_idx].terminator
            {
                let a_work = std::mem::take(&mut successor.work);
                merge_provenance_and_work(&mut instruction.provenance, e_provenance, a_work);
                *successor = new_succ;
            }
            removed.clear();
            removed.extend(function.blocks.iter().map(|block| block.id == e_id));
            remove_blocks(&mut function.blocks, &removed);
            continue;
        }
        let Action::FoldIntoA(a_idx, e_idx, b_idx) = action else {
            unreachable!()
        };
        let first_id = *next_inst_id.get_or_insert_with(|| {
            function
                .blocks
                .iter()
                .flat_map(|block| {
                    block
                        .instructions
                        .iter()
                        .map(|inst| inst.id.0)
                        .chain(std::iter::once(
                            terminator_instruction(&block.terminator).id.0,
                        ))
                })
                .max()
                .unwrap_or(0)
                + 1
        });
        let a_id = function.blocks[a_idx].id;
        let b_id = function.blocks[b_idx].id;
        let e_id = function.blocks[e_idx].id;
        let (a_edge, a_work, a_jump_edges) = {
            let SelectedTerminator::Jump {
                instruction,
                successor,
            } = &function.blocks[a_idx].terminator
            else {
                unreachable!("checked above")
            };
            (
                successor.psi_edge,
                successor.work.clone(),
                instruction.provenance.edges.clone(),
            )
        };
        let (e_provenance, e_succ) = let_else_jump(&function.blocks[e_idx].terminator);
        let e_inlined_machine = e_provenance.inlined_machine();
        let e_inlined_call_chain = e_provenance.inlined_call_chain().to_vec();
        let (e_edge, bindings) = (e_succ.psi_edge, e_succ.bindings);
        let e_instructions = std::mem::take(&mut function.blocks[e_idx].instructions);
        let mut copies = Vec::with_capacity(bindings.len());
        let mut pending_work = Some(a_work);
        let mut combined_jump_edges = a_jump_edges;
        combined_jump_edges.extend(e_provenance.into_data().edges);
        let mut pending_e_edges = Some(combined_jump_edges);
        let mut next_copy_id = first_id;
        for binding in &bindings {
            let selected_instructions::SelectedValueTransport::Registers {
                argument,
                parameter,
            } = binding.transport
            else {
                continue;
            };
            let id = SelectedInstructionId(next_copy_id);
            next_copy_id += 1;
            let mut provenance = SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    values: vec![binding.semantic.parameter],
                    ..Default::default()
                },
            );
            if let Some(inlined_machine) = e_inlined_machine {
                provenance.set_inlined_machine(inlined_machine);
            }
            if !e_inlined_call_chain.is_empty() {
                provenance.set_inlined_call_chain(e_inlined_call_chain.clone());
            }
            if let Some(work) = pending_work.take().filter(|work| !work.is_empty()) {
                provenance.edges.extend(a_edge);
                merge_work_settlements(&mut provenance.work, work);
            }
            if let Some(extra_edges) = pending_e_edges.take() {
                provenance.edges.extend(extra_edges);
            }
            provenance.edges.extend(e_edge);
            provenance.edges.sort();
            provenance.edges.dedup();
            let class = function.virtual_registers[parameter.0 as usize].class;
            let (kind, copy_row) = if class == copy_rows.copy_i64_class {
                (SelectedInstructionKind::CopyI64, copy_rows.copy_i64_row)
            } else if let Some((_, row, vec_class)) = copy_rows.copy_128
                && class == vec_class
            {
                (SelectedInstructionKind::PackedCopy128Reg, row)
            } else if let Some((_, row, vec_class)) = copy_rows.copy_256
                && class == vec_class
            {
                (SelectedInstructionKind::PackedCopy256Reg, row)
            } else if let Some((_, row, vector_class)) = copy_rows.copy_512
                && class == vector_class
            {
                (SelectedInstructionKind::PackedCopy512Reg, row)
            } else {
                unreachable!("checked above")
            };
            copies.push(instruction_from_row(
                id,
                kind,
                &[argument, parameter],
                provenance,
                copy_row,
            )?);
            function.virtual_registers[parameter.0 as usize].origin =
                VirtualRegisterOrigin::InstructionResult {
                    instruction: id,
                    source_value: binding.semantic.parameter,
                };
        }
        next_inst_id = Some(next_copy_id);
        debug_assert!(pending_work.is_none_or(|work| work.is_empty()));
        let a_len = (function.blocks[a_idx].instructions.len()
            + e_instructions.len()
            + copies.len()) as u32;
        let b_instructions = std::mem::take(&mut function.blocks[b_idx].instructions);
        let mut b_terminator = function.blocks[b_idx].terminator.clone();
        if let Some(extra_edges) = pending_e_edges.take().filter(|edges| !edges.is_empty())
            && let SelectedTerminator::Jump { instruction, .. } = &mut b_terminator
        {
            let mut edges = extra_edges;
            edges.extend(std::mem::take(&mut instruction.provenance.edges));
            edges.sort();
            edges.dedup();
            instruction.provenance.edges = edges;
        }
        let a_block = &mut function.blocks[a_idx];
        a_block.instructions.extend(e_instructions);
        a_block.instructions.extend(copies);
        a_block.instructions.extend(b_instructions);
        a_block.terminator = b_terminator;
        for settlement in &mut function.boundary_settlements {
            if settlement.block == b_id {
                settlement.block = a_id;
                settlement.instruction_index += a_len;
                settlement_blocks.insert(a_id.0);
            }
        }
        removed.clear();
        removed.extend(
            function
                .blocks
                .iter()
                .map(|block| block.id == e_id || block.id == b_id),
        );
        remove_blocks(&mut function.blocks, &removed);
    }
}

/// Removes blocks marked in `removed` in place while keeping the rest in order.
fn remove_blocks(blocks: &mut SelectedBlocks, removed: &[bool]) {
    let mut rows: Vec<&mut SelectedBlock> = blocks.iter_mut().collect();
    let mut kept = 0;
    for (index, &gone) in removed.iter().enumerate() {
        if gone {
            continue;
        }
        if kept != index {
            let (front, back) = rows.split_at_mut(index);
            std::mem::swap(&mut *front[kept], &mut *back[0]);
        }
        kept += 1;
    }
    blocks.truncate(kept);
}

/// Extracts `(provenance, successor)` from a `Jump` terminator already verified above.
fn let_else_jump(
    terminator: &SelectedTerminator,
) -> (SelectedInstructionProvenance, SelectedSuccessor) {
    let SelectedTerminator::Jump {
        instruction,
        successor,
    } = terminator
    else {
        unreachable!("checked above");
    };
    (instruction.provenance.clone(), successor.clone())
}

fn conditional_fallthrough(terminator: &SelectedTerminator) -> Option<SelectedBlockId> {
    match terminator {
        SelectedTerminator::ConditionalBranch { when_zero, .. }
        | SelectedTerminator::ConditionalBranchZero {
            when_nonzero: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64LessThan {
            when_not_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_not_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_greater: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_less_or_equal: when_zero,
            ..
        } => Some(when_zero.block),
        SelectedTerminator::Jump { .. }
        | SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    }
}

/// Threads `Semantic` edges past trivial empty `Jump` blocks (no instructions, no live
/// bindings, no structural payload, no work/edges/obligations) directly to the terminal
/// `SelectedBlockOrigin::Source` block, respecting Stage 12 `ordinary::derive_order`
/// fallthrough constraints, and removes unreachable blocks.
pub(crate) fn thread_trivial_jump_blocks(function: &mut SelectedFunction) -> bool {
    let mut changed = false;
    let mut block_param_blocks = StampSet::new();
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            block_param_blocks.insert(block.0);
        }
    }
    let mut settlement_blocks = StampSet::new();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
    }
    let mut by_id: StampMap<usize> = StampMap::new();
    let mut trivial_next: StampMap<SelectedBlockId> = StampMap::new();
    let mut trivial_keys: Vec<SelectedBlockId> = Vec::new();
    let mut resolved: StampMap<(SelectedBlockId, BlockId)> = StampMap::new();
    let mut visited = StampSet::new();
    let mut fallthrough_pred_counts: StampMap<usize> = StampMap::new();
    let mut fallthrough_next: StampMap<SelectedBlockId> = StampMap::new();
    let mut reachable: Vec<bool> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut removed: Vec<bool> = Vec::new();
    loop {
        by_id.clear();
        for (i, b) in function.blocks.iter().enumerate() {
            by_id.insert(b.id.0, i);
        }
        trivial_next.clear();
        trivial_keys.clear();
        for block in &function.blocks {
            if block.id == function.entry_block
                || !block.instructions.is_empty()
                || block_param_blocks.contains(block.id.0)
                || settlement_blocks.contains(block.id.0)
                || !matches!(
                    block.origin,
                    SelectedBlockOrigin::Source(_)
                        | SelectedBlockOrigin::EdgeTransfer { .. }
                        | SelectedBlockOrigin::Operation { .. }
                )
            {
                continue;
            }
            let SelectedTerminator::Jump {
                instruction: j_inst,
                successor: j_succ,
            } = &block.terminator
            else {
                continue;
            };
            if j_succ.block == block.id
                || j_succ.bindings.iter().any(|binding| {
                    binding.transport != selected_instructions::SelectedValueTransport::Unused
                })
                || !j_succ.structural_bindings.is_empty()
                || j_succ.structural_case.is_some()
                || !j_succ.work.is_empty()
                || !j_inst.provenance.work.is_empty()
                || !j_inst.provenance.edges.is_empty()
                || j_inst.provenance.has_any_obligations()
            {
                continue;
            }
            if trivial_next.insert(block.id.0, j_succ.block).is_none() {
                trivial_keys.push(block.id);
            }
        }
        if trivial_keys.is_empty() {
            break;
        }
        resolved.clear();
        let mut resolved_any = false;
        for &start in &trivial_keys {
            visited.clear();
            let cur = crate::follow_trivial_jumps(
                start,
                |id| trivial_next.get(id.0).copied(),
                |id| visited.insert(id.0),
            );
            if cur != start
                && let Some(&idx) = by_id.get(cur.0)
                && matches!(function.blocks[idx].origin, SelectedBlockOrigin::Source(_))
            {
                resolved.insert(start.0, (cur, function.blocks[idx].source_block()));
                resolved_any = true;
            }
        }
        if !resolved_any {
            break;
        }
        fallthrough_pred_counts.clear();
        fallthrough_next.clear();
        let mut fallthrough_edges = 0usize;
        for block in &function.blocks {
            if let Some(target) = conditional_fallthrough(&block.terminator) {
                *fallthrough_pred_counts.get_or_insert_with(target.0, || 0) += 1;
                if fallthrough_next.insert(block.id.0, target).is_none() {
                    fallthrough_edges += 1;
                }
            }
        }
        let entry_block = function.entry_block;
        let mut step_changed = false;
        for block in &mut function.blocks {
            if !matches!(
                block.origin,
                SelectedBlockOrigin::Source(_)
                    | SelectedBlockOrigin::CaseDispatch { .. }
                    | SelectedBlockOrigin::Operation { .. }
            ) {
                continue;
            }
            let block_id = block.id;
            let is_cond = matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            );
            let succs = terminator_successors_mut(&mut block.terminator);
            let total_succs = succs.len();
            for (ord, edge) in succs.into_iter().enumerate() {
                if edge.role != SelectedSuccessorRole::Semantic
                    || edge.bindings.iter().any(|binding| {
                        binding.transport != selected_instructions::SelectedValueTransport::Unused
                    })
                    || !edge.structural_bindings.is_empty()
                    || edge.structural_case.is_some()
                    || !edge.work.is_empty()
                {
                    continue;
                }
                let Some(&(target_block, target_source_block)) = resolved.get(edge.block.0) else {
                    continue;
                };
                if target_block == edge.block {
                    continue;
                }
                let is_fallthrough = is_cond && total_succs == 2 && ord == 1;
                if is_fallthrough {
                    if target_block == entry_block
                        || target_block == block_id
                        || fallthrough_pred_counts
                            .get(target_block.0)
                            .copied()
                            .unwrap_or(0)
                            != 0
                    {
                        continue;
                    }
                    let mut cycle = false;
                    let mut cursor = Some(target_block);
                    for _ in 0..fallthrough_edges {
                        let Some(next) = cursor else { break };
                        if next == block_id {
                            cycle = true;
                            break;
                        }
                        cursor = fallthrough_next.get(next.0).copied();
                    }
                    if cycle {
                        continue;
                    }
                    if let Some(count) = fallthrough_pred_counts.get_mut(edge.block.0) {
                        *count = count.saturating_sub(1);
                    }
                    *fallthrough_pred_counts.get_or_insert_with(target_block.0, || 0) += 1;
                    if fallthrough_next.insert(block_id.0, target_block).is_none() {
                        fallthrough_edges += 1;
                    }
                }
                edge.block = target_block;
                edge.source_target = target_source_block;
                edge.bindings.clear();
                step_changed = true;
            }
        }
        if !step_changed {
            break;
        }
        // Prune blocks now unreachable from `entry_block`.
        by_id.clear();
        for (i, b) in function.blocks.iter().enumerate() {
            by_id.insert(b.id.0, i);
        }
        reachable.clear();
        reachable.resize(function.blocks.len(), false);
        if let Some(&entry_idx) = by_id.get(function.entry_block.0) {
            stack.clear();
            stack.push(entry_idx);
            reachable[entry_idx] = true;
            while let Some(idx) = stack.pop() {
                for succ in terminator_successors(&function.blocks[idx].terminator) {
                    if let Some(&next) = by_id.get(succ.block.0)
                        && !reachable[next]
                    {
                        reachable[next] = true;
                        stack.push(next);
                    }
                }
            }
            removed.clear();
            let mut any_removed = false;
            for (idx, &is_reachable) in reachable.iter().enumerate() {
                let is_dead =
                    !is_reachable && !settlement_blocks.contains(function.blocks[idx].id.0);
                any_removed |= is_dead;
                removed.push(is_dead);
            }
            if any_removed {
                remove_blocks(&mut function.blocks, &removed);
            }
        }
        changed = true;
    }
    changed
}

/// Merges each single-predecessor block into its predecessor when the jump carries no work
/// or bindings. One forward pass suffices: merging `b2` into `b1` preserves all other
/// predecessor counts and cannot unlock merges for earlier blocks, so re-checking `b1` in
/// place reaches the same fixpoint.
pub(crate) fn merge_single_predecessor_blocks(function: &mut SelectedFunction) {
    if function.blocks.len() <= 1 {
        return;
    }

    let mut block_param_blocks = StampSet::new();
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            block_param_blocks.insert(block.0);
        }
    }
    let mut settlement_blocks = StampSet::new();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
    }
    // Only Stage 09's `StructuralBlockParameter` view descriptors and `NormalizedForeignCall`
    // results match `SelectedMemoryAccessOrigin::Block(owner)` against `block.source_block()`.
    let mut block_origin_memory_access_blocks: Vec<semantic_vocabulary::BlockId> =
        function
            .memory_accesses
            .iter()
            .filter_map(|access| match (access.origin, access.role) {
                (
                    selected_instructions::SelectedMemoryAccessOrigin::Block(owner),
                    selected_instructions::SelectedMemoryAccessRole::AddressLocal {
                        slot:
                            selected_instructions::LocalStorageSlotId::StructuralBlockParameter {
                                ..
                            },
                    },
                ) => Some(owner),
                _ => None,
            })
            .collect();
    if block_origin_memory_access_blocks.len() > 1 {
        if !block_origin_memory_access_blocks.is_sorted() {
            block_origin_memory_access_blocks.sort_unstable();
        }
        block_origin_memory_access_blocks.dedup();
    }

    // Merge intra-source-block chains first so multi-block inlined `OperationContinuation`
    // regions collapse to their enclosing `Semantic` terminator before cross-source merging.
    let mut index_by_id: StampMap<usize> = StampMap::new();
    let mut fallthrough_next: StampMap<SelectedBlockId> = StampMap::new();
    let mut removed: Vec<bool> = Vec::new();
    let mut pred_counts: Vec<usize> = Vec::new();
    for same_source_only in [true, false] {
        removed.clear();
        removed.resize(function.blocks.len(), false);
        index_by_id.clear();
        fallthrough_next.clear();
        let mut fallthrough_edges = 0usize;
        for (i, b) in function.blocks.iter().enumerate() {
            index_by_id.insert(b.id.0, i);
            if let Some(target) = conditional_fallthrough(&b.terminator)
                && fallthrough_next.insert(b.id.0, target).is_none()
            {
                fallthrough_edges += 1;
            }
        }
        pred_counts.clear();
        pred_counts.resize(function.blocks.len(), 0);
        for block in function.blocks.iter() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&dst) = index_by_id.get(succ.block.0) {
                    pred_counts[dst] += 1;
                }
            }
        }

        for b1_idx in 0..function.blocks.len() {
            if removed[b1_idx] {
                continue;
            }
            loop {
                let (b2_idx, b1_id, b2_id, b2_fallthrough, b1_jump_prov, b1_edge_work) = {
                    let b1 = &function.blocks[b1_idx];
                    if matches!(
                        b1.origin,
                        SelectedBlockOrigin::EdgeTransfer { .. }
                            | SelectedBlockOrigin::CaseDispatch { .. }
                    ) {
                        break;
                    }
                    let SelectedTerminator::Jump {
                        instruction: jump_inst,
                        successor,
                    } = &b1.terminator
                    else {
                        break;
                    };
                    if successor.bindings.iter().any(|binding| {
                        binding.transport != selected_instructions::SelectedValueTransport::Unused
                    }) || !successor.structural_bindings.is_empty()
                        || successor.structural_case.is_some()
                    {
                        break;
                    }
                    let Some(&b2_idx) = index_by_id.get(successor.block.0) else {
                        break;
                    };
                    if b1_idx == b2_idx || removed[b2_idx] {
                        break;
                    }
                    let b2 = &function.blocks[b2_idx];
                    let source_ok = if same_source_only {
                        b1.source_block() == b2.source_block()
                    } else {
                        block_origin_memory_access_blocks
                            .binary_search(&b2.source_block())
                            .is_err()
                            && !b2.instructions.iter().any(|inst| {
                                matches!(
                                    inst.kind,
                                    SelectedInstructionKind::NormalizedForeignCall { .. }
                                )
                            })
                    };
                    let has_any_continuation =
                        terminator_successors(&b2.terminator).iter().any(|next| {
                            matches!(
                                next.role,
                                SelectedSuccessorRole::OperationContinuation { .. }
                                    | SelectedSuccessorRole::EdgeTransferContinuation
                                    | SelectedSuccessorRole::CaseDispatchContinuation
                            )
                        });
                    let has_nonsemantic_continuation =
                        terminator_successors(&b2.terminator).iter().any(|next| {
                            matches!(
                                next.role,
                                SelectedSuccessorRole::EdgeTransferContinuation
                                    | SelectedSuccessorRole::CaseDispatchContinuation
                            ) || (!same_source_only
                                && matches!(
                                    next.role,
                                    SelectedSuccessorRole::OperationContinuation { .. }
                                ))
                        });
                    let b2_term_is_jump_or_branch = matches!(
                        b2.terminator,
                        SelectedTerminator::Jump { .. }
                            | SelectedTerminator::ConditionalBranch { .. }
                            | SelectedTerminator::ConditionalBranchZero { .. }
                            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                    );
                    let b2_term_is_semantic = (b2_term_is_jump_or_branch
                        || matches!(
                            b2.terminator,
                            SelectedTerminator::Return { .. } | SelectedTerminator::TailCall { .. }
                        ))
                        && !has_any_continuation;
                    // `OperationContinuation` terminators may absorb extra `operations`/`values`
                    // from a merged jump while keeping `work`, `edges`, and `obligations` empty
                    // (matching Stage 15 `implementation_successor` attribution).
                    let b2_term_accepts_op_only = b2_term_is_jump_or_branch
                        && terminator_successors(&b2.terminator).iter().all(|next| {
                            matches!(
                                next.role,
                                SelectedSuccessorRole::Semantic
                                    | SelectedSuccessorRole::OperationContinuation { .. }
                            )
                        });
                    let has_work_or_edge_payload = !jump_inst.provenance.work.is_empty()
                        || !jump_inst.provenance.edges.is_empty()
                        || jump_inst.provenance.has_any_obligations()
                        || !successor.work.is_empty();
                    let has_work_to_sink =
                        !jump_inst.provenance.work.is_empty() || !successor.work.is_empty();
                    let has_obligation_to_sink = jump_inst.provenance.has_any_obligations();
                    let b1_has_terminator_settlement = settlement_blocks.contains(b1.id.0)
                        && function.boundary_settlements.iter().any(|s| {
                            s.block == b1.id
                                && (s.instruction_index as usize) >= b1.instructions.len()
                        });
                    // Pure non-trapping, non-call/barrier instructions with proved static
                    // obligations execute unconditionally along the straight-line merged block,
                    // so edge/jump work settlements may sink past them to `b2`'s terminator
                    // without losing or reordering work. Obligations themselves still do not
                    // cross other obligation-bearing instructions.
                    let b2_blocks_sinking = (has_work_to_sink
                        && (settlement_blocks.contains(b2.id.0)
                            || b2.instructions.iter().any(instruction_blocks_work_sinking)))
                        || (has_obligation_to_sink
                            && (settlement_blocks.contains(b2.id.0)
                                || b2
                                    .instructions
                                    .iter()
                                    .any(instruction_blocks_obligation_motion)));
                    let has_payload_to_transfer =
                        !jump_inst.provenance.is_empty() || !successor.work.is_empty();
                    let payload_ok = !has_payload_to_transfer
                        || b2_term_is_semantic
                        || (!has_work_or_edge_payload && b2_term_accepts_op_only);
                    let b2_fallthrough = conditional_fallthrough(&b2.terminator);
                    // Merging `b2` into `b1` transfers `b2`'s conditional fallthrough edge
                    // onto `b1`. Refuse when that would form a self-fallthrough (`b1 -> b1`)
                    // or a fallthrough cycle (`b1 -> ... -> b1`), which Stage 12 rejects.
                    let creates_fallthrough_cycle = if let Some(ft) = b2_fallthrough {
                        let mut cycle = false;
                        let mut cursor = Some(ft);
                        for _ in 0..=fallthrough_edges {
                            let Some(next) = cursor else { break };
                            if next == b1.id {
                                cycle = true;
                                break;
                            }
                            cursor = fallthrough_next.get(next.0).copied();
                        }
                        cycle
                    } else {
                        false
                    };
                    if b2.id == function.entry_block
                        || pred_counts[b2_idx] != 1
                        || !source_ok
                        || block_param_blocks.contains(b2.id.0)
                        || b1_has_terminator_settlement
                        || b2_blocks_sinking
                        || !matches!(
                            b2.origin,
                            SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                        )
                        || matches!(
                            b2.terminator,
                            SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                        )
                        || has_nonsemantic_continuation
                        || !payload_ok
                        || creates_fallthrough_cycle
                    {
                        break;
                    }
                    (
                        b2_idx,
                        b1.id,
                        b2.id,
                        b2_fallthrough,
                        jump_inst.provenance.clone(),
                        successor.work.clone(),
                    )
                };

                let b2_instructions = std::mem::take(&mut function.blocks[b2_idx].instructions);
                let mut b2_terminator = function.blocks[b2_idx].terminator.clone();
                if !b1_jump_prov.is_empty() || !b1_edge_work.is_empty() {
                    let tp = match &mut b2_terminator {
                        SelectedTerminator::Return { instruction, .. }
                        | SelectedTerminator::TailCall { instruction, .. }
                        | SelectedTerminator::Jump { instruction, .. }
                        | SelectedTerminator::ConditionalBranch { instruction, .. }
                        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
                        | SelectedTerminator::ConditionalBranchU64LessThan {
                            instruction, ..
                        }
                        | SelectedTerminator::ConditionalBranchI64LessThan {
                            instruction, ..
                        }
                        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                            instruction,
                            ..
                        }
                        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                            instruction,
                            ..
                        }
                        | SelectedTerminator::ConditionalBranchU64LessOrEqual {
                            instruction, ..
                        }
                        | SelectedTerminator::ConditionalBranchU64GreaterThan {
                            instruction, ..
                        } => &mut instruction.provenance,
                        SelectedTerminator::EliminateEmpty { .. }
                        | SelectedTerminator::InvokeNoNormal { .. }
                        | SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                        | SelectedTerminator::Crash { .. }
                        | SelectedTerminator::PrivilegeExit { .. }
                        | SelectedTerminator::HostedExitProcess { .. } => {
                            unreachable!("checked b2_term_is_semantic")
                        }
                    };
                    merge_provenance_and_work(tp, b1_jump_prov, b1_edge_work);
                }
                let b1_orig_len = function.blocks[b1_idx].instructions.len() as u32;
                let b1_mut = &mut function.blocks[b1_idx];
                b1_mut.instructions.extend(b2_instructions);
                b1_mut.terminator = b2_terminator;
                if let Some(ft) = b2_fallthrough
                    && fallthrough_next.insert(b1_id.0, ft).is_none()
                {
                    fallthrough_edges += 1;
                }

                for settlement in &mut function.boundary_settlements {
                    if settlement.block == b2_id {
                        settlement.block = b1_id;
                        settlement.instruction_index += b1_orig_len;
                        settlement_blocks.insert(b1_id.0);
                    }
                }
                removed[b2_idx] = true;
            }
        }

        if removed.iter().any(|&r| r) {
            remove_blocks(&mut function.blocks, &removed);
        }
    }
}

fn for_each_spill_referenced_vreg(
    function: &SelectedFunction,
    mut visit: impl FnMut(VirtualRegisterId),
) {
    use selected_instructions::{LocalStorageSlotId, SelectedMemoryAccessRole as R};
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            visit(reg.id);
            visit(register);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            visit(register);
        }
    }
    for access in &function.memory_accesses {
        match access.role {
            R::ReadLocal {
                slot: LocalStorageSlotId::Spill { register },
            }
            | R::WriteLocal {
                slot: LocalStorageSlotId::Spill { register },
            }
            | R::AddressLocal {
                slot: LocalStorageSlotId::Spill { register },
            } => visit(register),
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
            | R::AddressOutgoing { .. } => {}
        }
    }
}

fn compute_flags_live_on_entry(
    blocks: &selected_instructions::SelectedBlocks,
    flag_units: &[register_model::RegisterUnitId],
) -> Vec<bool> {
    let max_id = blocks.iter().map(|b| b.id.0 as usize).max().unwrap_or(0);
    let slot_count = max_id + 1;
    let mut live_in = vec![false; slot_count];
    if flag_units.is_empty() || blocks.is_empty() {
        return live_in;
    }

    let mut flag_mask = 0u128;
    let mut has_high_flag = false;
    for &unit in flag_units {
        if unit.0 < 128 {
            flag_mask |= 1u128 << unit.0;
        } else {
            has_high_flag = true;
        }
    }
    let touches_flags = |units: &[register_model::RegisterUnitId]| {
        units.iter().any(|unit| {
            if unit.0 < 128 {
                (flag_mask & (1u128 << unit.0)) != 0
            } else {
                has_high_flag && flag_units.contains(unit)
            }
        })
    };

    let mut transparent = vec![false; slot_count];
    let mut pending: Vec<u32> = Vec::new();
    let mut pred_counts: Vec<u32> = vec![0u32; slot_count];
    let mut total_edges: usize = 0;

    for block in blocks {
        let id = block.id.0 as usize;
        let mut decided = false;
        for inst in &block.instructions {
            if touches_flags(&inst.implicit_uses) {
                live_in[id] = true;
                pending.push(block.id.0);
                decided = true;
                break;
            }
            if touches_flags(&inst.implicit_defs) || touches_flags(&inst.clobbers) {
                decided = true;
                break;
            }
        }
        if !decided {
            let term = terminator_instruction(&block.terminator);
            if touches_flags(&term.implicit_uses) {
                live_in[id] = true;
                pending.push(block.id.0);
            } else if !touches_flags(&term.implicit_defs) && !touches_flags(&term.clobbers) {
                transparent[id] = true;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            let succ_id = succ.block.0 as usize;
            if succ_id < slot_count {
                pred_counts[succ_id] += 1;
                total_edges += 1;
            }
        }
    }

    if pending.is_empty() || total_edges == 0 {
        return live_in;
    }

    let mut pred_offsets: Vec<u32> = Vec::with_capacity(slot_count + 1);
    let mut running: u32 = 0;
    for &count in &pred_counts {
        pred_offsets.push(running);
        running = running
            .checked_add(count)
            .expect("predecessor edge count fits in u32");
    }
    pred_offsets.push(running);

    let mut pred_cursors = pred_offsets[..slot_count].to_vec();
    let mut pred_ids: Vec<u32> = vec![0u32; total_edges];
    for block in blocks {
        let pred_id = block.id.0;
        for succ in terminator_successors(&block.terminator) {
            let succ_id = succ.block.0 as usize;
            if succ_id < slot_count {
                let slot = pred_cursors[succ_id] as usize;
                pred_ids[slot] = pred_id;
                pred_cursors[succ_id] += 1;
            }
        }
    }

    while let Some(id_u32) = pending.pop() {
        let id = id_u32 as usize;
        let start = pred_offsets[id] as usize;
        let end = pred_offsets[id + 1] as usize;
        for &pred_u32 in &pred_ids[start..end] {
            let pred = pred_u32 as usize;
            if transparent[pred] && !live_in[pred] {
                live_in[pred] = true;
                pending.push(pred_u32);
            }
        }
    }
    live_in
}

/// Folds 2-arm IEEE-754 float compare-and-select diamonds on x86-64 into branchless
/// `NearestIeeeFloatArithmetic { Minimum | Maximum }` (`vminss`/`vmaxss`/`vminsd`/`vmaxsd`),
/// which match `(src1 < src2) ? src1 : src2` and `(src1 > src2) ? src1 : src2` bit-for-bit
/// for all IEEE-754 inputs including `NaN` and `±0.0`.
pub(super) fn fold_branchless_float_minmax_diamonds(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> bool {
    use selected_instructions::IeeeFloatArithmeticOperation as FloatOp;
    use selected_instructions::compaction::{
        EdgeRegister, OriginInstructionIndex, successor_registers,
    };
    use semantic_vocabulary::{IeeeFloatComparisonOperation as FloatCmp, ValueId};

    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return false;
    }
    let keys = environment.selected_keys();
    let Some(float_key) = keys.ieee_float_arithmetic else {
        return false;
    };
    let Some(float_row) = environment.constraint(float_key) else {
        return false;
    };
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if float_row.operands.len() != 3 {
        return false;
    }
    let Some(flag_units) = environment
        .physical()
        .model()
        .view_named("condition_flags")
        .map(|view| view.units.as_slice())
    else {
        return false;
    };
    let has_minmax_candidate = function.blocks.iter().any(|block| {
        if !matches!(block.origin, SelectedBlockOrigin::Source(_))
            || !matches!(block.terminator, SelectedTerminator::ConditionalBranch { .. })
            || block.instructions.len() < 2
        {
            return false;
        }
        let n = block.instructions.len();
        let check_at = |idx: usize| {
            matches!(
                block.instructions[idx].kind,
                SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                    if matches!(form.operation, FloatOp::Compare(FloatCmp::Less | FloatCmp::Greater))
            )
        };
        check_at(n - 2) || (n >= 3 && check_at(n - 3))
    });
    if !has_minmax_candidate {
        return false;
    }
    let gp_class = float_row.operands[2].class;

    let mut settlement_blocks = StampSet::new();
    for s in &function.boundary_settlements {
        settlement_blocks.insert(s.block.0);
    }

    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0)
        .max()
        .map_or(0, |m| m.saturating_add(1));
    let mut next_value_id: u64 = function
        .virtual_registers
        .iter()
        .filter_map(|r| match r.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => {
                Some(source_value.get())
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => None,
        })
        .max()
        .map_or(1, |m| m.saturating_add(1));

    let mut any_changed = false;
    let mut block_index: StampMap<usize> = StampMap::new();
    let mut pred_counts: Vec<usize> = Vec::new();
    let mut removed: Vec<bool> = Vec::new();
    let mut use_counts: StampMap<usize> = StampMap::new();
    let mut def_counts: StampMap<usize> = StampMap::new();
    let mut reg_class: StampMap<RegisterClassId> = StampMap::new();
    let mut spill_vregs = StampSet::new();
    for_each_spill_referenced_vreg(function, |reg| {
        spill_vregs.insert(reg.0);
    });
    for _ in 0..32 {
        let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, flag_units);
        let origin_index = OriginInstructionIndex::from_function(function);
        block_index.clear();
        for (i, b) in function.blocks.iter().enumerate() {
            block_index.insert(b.id.0, i);
        }
        pred_counts.clear();
        pred_counts.resize(function.blocks.len(), 0);
        for b in &function.blocks {
            for succ in terminator_successors(&b.terminator) {
                if let Some(&idx) = block_index.get(succ.block.0) {
                    pred_counts[idx] += 1;
                }
            }
        }
        def_counts.clear();
        reg_class.clear();
        for reg in &function.virtual_registers {
            reg_class.insert(reg.id.0, reg.class);
            if reg.origin.is_entry_defined()
                || reg.entry_fixed_view.is_some()
                || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
            {
                *def_counts.get_or_insert_with(reg.id.0, || 0) += 1;
            }
        }
        use_counts.clear();
        for_each_spill_referenced_vreg(function, |reg| {
            *use_counts.get_or_insert_with(reg.0, || 0) += 1;
        });
        for b in &function.blocks {
            for inst in &b.instructions {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        *use_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                    }
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        *def_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                    }
                }
            }
            for op in &terminator_instruction(&b.terminator).operands {
                *use_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                }
            }
            for succ in terminator_successors(&b.terminator) {
                successor_registers(succ, |role, reg| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) {
                        *use_counts.get_or_insert_with(reg.0, || 0) += 1;
                    }
                    if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                        *def_counts.get_or_insert_with(reg.0, || 0) += 1;
                    }
                });
            }
        }

        let mut matched: Option<(
            usize,
            Vec<usize>,
            Vec<usize>,
            selected_instructions::IeeeFloatArithmeticForm,
            VirtualRegisterId,
            VirtualRegisterId,
            usize,
            VirtualRegisterId,
            selected_instructions::SelectedSuccessor,
            SelectedInstructionId,
            usize,
            SelectedInstructionProvenance,
            SelectedInstructionProvenance,
        )> = None;

        // Follow 0 or 1 single-predecessor Jump blocks (e.g., `ArmBlock -> EdgeTransfer -> Join`).
        // `EdgeTransfer` blocks may contain pure `Copy` chains (snapshot + transfer); trace those
        // copies back to their source virtual registers.
        let resolve_arm = |start_idx: usize| -> Option<(
            Vec<usize>,
            &selected_instructions::SelectedSuccessor,
            Vec<(VirtualRegisterId, VirtualRegisterId)>,
        )> {
            let mut chain = Vec::new();
            let mut copy_map: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
            let mut cur = start_idx;
            for _ in 0..2 {
                if pred_counts[cur] != 1
                    || function.blocks[cur].id == function.entry_block
                    || settlement_blocks.contains(function.blocks[cur].id.0)
                {
                    return None;
                }
                let is_edge_transfer = matches!(
                    function.blocks[cur].origin,
                    SelectedBlockOrigin::EdgeTransfer { .. }
                );
                if !function.blocks[cur].instructions.is_empty() {
                    if !is_edge_transfer {
                        return None;
                    }
                    for inst in &function.blocks[cur].instructions {
                        if !matches!(inst.kind, SelectedInstructionKind::CopyI64)
                            || inst.operands.len() != 2
                            || inst.operands[0].access != RegisterOperandAccess::Use
                            || inst.operands[1].access != RegisterOperandAccess::Def
                            || inst.operands[1].early_clobber
                            || inst
                                .operands
                                .iter()
                                .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                            || !inst.implicit_uses.is_empty()
                            || !inst.implicit_defs.is_empty()
                            || !inst.clobbers.is_empty()
                            || inst.provenance.has_any_obligations()
                            || !inst.provenance.work.is_empty()
                            || !inst.provenance.edges.is_empty()
                            || !inst.provenance.operations.is_empty()
                            || origin_index.has_other(inst.id, inst.operands[1].virtual_register)
                        {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if def_counts.get(dst.0).copied().unwrap_or(0) != 1
                            || spill_vregs.contains(dst.0)
                        {
                            return None;
                        }
                        let root = copy_map
                            .iter()
                            .rev()
                            .find(|&&(k, _)| k == src)
                            .map_or(src, |&(_, v)| v);
                        copy_map.push((dst, root));
                    }
                }
                let SelectedTerminator::Jump {
                    instruction: j_inst,
                    successor,
                } = &function.blocks[cur].terminator
                else {
                    return None;
                };
                if j_inst.provenance.has_any_obligations()
                    || !j_inst.provenance.edges.is_empty()
                    || origin_index.has_any(j_inst.id)
                    || successor.structural_case.is_some()
                    || !successor.structural_bindings.is_empty()
                {
                    return None;
                }
                chain.push(cur);
                let &next_idx = block_index.get(successor.block.0)?;
                if matches!(
                    function.blocks[next_idx].origin,
                    SelectedBlockOrigin::Source(_)
                ) {
                    if successor.role != SelectedSuccessorRole::Semantic {
                        return None;
                    }
                    // Every `CopyI64` destination in the dead arm chain must only be used inside
                    // this chain and its outgoing `successor.bindings`; otherwise removing the arm
                    // would drop a definition read by surviving blocks.
                    for &(dst, _) in &copy_map {
                        let mut arm_uses = 0usize;
                        for &block_idx in &chain {
                            for inst in &function.blocks[block_idx].instructions {
                                if inst.operands[0].virtual_register == dst {
                                    arm_uses += 1;
                                }
                            }
                        }
                        for binding in &successor.bindings {
                            if let SelectedValueTransport::Registers { argument, .. } =
                                binding.transport
                                && argument == dst
                            {
                                arm_uses += 1;
                            }
                        }
                        if use_counts.get(dst.0).copied().unwrap_or(0) != arm_uses {
                            return None;
                        }
                    }
                    return Some((chain, successor, copy_map));
                }
                if !matches!(
                    successor.role,
                    SelectedSuccessorRole::Semantic
                        | SelectedSuccessorRole::EdgeTransferContinuation
                ) || successor
                    .bindings
                    .iter()
                    .any(|b| b.transport != selected_instructions::SelectedValueTransport::Unused)
                {
                    return None;
                }
                cur = next_idx;
            }
            None
        };

        for (c_idx, c_block) in function.blocks.iter().enumerate() {
            if !matches!(c_block.origin, SelectedBlockOrigin::Source(_))
                || settlement_blocks.contains(c_block.id.0)
            {
                continue;
            }
            let SelectedTerminator::ConditionalBranch {
                instruction: br_inst,
                when_nonzero,
                when_zero,
            } = &c_block.terminator
            else {
                continue;
            };
            if !matches!(
                br_inst.kind,
                SelectedInstructionKind::ConditionalBranchNonZero
            ) || br_inst.provenance.has_any_obligations()
            {
                continue;
            }
            let case_has_payload =
                |sc: &Option<selected_instructions::SelectedStructuralCaseEdge>| {
                    sc.as_ref().is_some_and(|c| {
                        c.payloads.iter().any(|p| {
                            !matches!(
                                p.transport,
                                selected_instructions::SelectedCasePayloadTransport::Unused
                            )
                        })
                    })
                };
            let work_units = |w: &[operation_evidence::provenance::WorkSettlement]| -> u64 {
                w.iter().map(|s| s.units).sum()
            };
            if when_nonzero.block == when_zero.block
                || !matches!(
                    when_nonzero.role,
                    SelectedSuccessorRole::Semantic
                        | SelectedSuccessorRole::EdgeTransferContinuation
                )
                || !matches!(
                    when_zero.role,
                    SelectedSuccessorRole::Semantic
                        | SelectedSuccessorRole::EdgeTransferContinuation
                )
                || !when_nonzero.bindings.is_empty()
                || !when_nonzero.structural_bindings.is_empty()
                || case_has_payload(&when_nonzero.structural_case)
                || !when_zero.bindings.is_empty()
                || !when_zero.structural_bindings.is_empty()
                || case_has_payload(&when_zero.structural_case)
                || work_units(&when_nonzero.work) != work_units(&when_zero.work)
            {
                continue;
            }
            let n = c_block.instructions.len();
            if n < 2 {
                continue;
            }
            let cmpz_inst = &c_block.instructions[n - 1];
            if cmpz_inst
                .operands
                .iter()
                .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                || origin_index.has_any(cmpz_inst.id)
            {
                continue;
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            // Targeted float-minmax compare peephole; other instructions skip folding.
            let (cmp_idx, pop_count, true_is_when_zero) = match cmpz_inst.kind {
                SelectedInstructionKind::CompareI64Zero if cmpz_inst.operands.len() == 1 => {
                    (n - 2, 2usize, false)
                }
                SelectedInstructionKind::CompareI64Immediate { immediate }
                    if cmpz_inst.operands.len() == 1
                        && matches!(
                            immediate,
                            semantic_vocabulary::IntegerValue::Signed(1)
                                | semantic_vocabulary::IntegerValue::Unsigned(1)
                        ) =>
                {
                    (n - 2, 2usize, true)
                }
                SelectedInstructionKind::CompareI64 if cmpz_inst.operands.len() == 2 && n >= 3 => {
                    let mat_inst = &c_block.instructions[n - 2];
                    let is_one = matches!(
                        mat_inst.kind,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Signed(1)
                                | semantic_vocabulary::IntegerValue::Unsigned(1)
                        }
                    ) && mat_inst.operands.len() == 1
                        && mat_inst.operands[0].fixed_view.is_none()
                        && mat_inst.operands[0].tied_to.is_none()
                        && mat_inst.provenance.edges.is_empty()
                        && !mat_inst.provenance.has_any_obligations()
                        && !origin_index
                            .has_other(mat_inst.id, mat_inst.operands[0].virtual_register)
                        && cmpz_inst.operands[1].virtual_register
                            == mat_inst.operands[0].virtual_register
                        && use_counts
                            .get(mat_inst.operands[0].virtual_register.0)
                            .copied()
                            == Some(1);
                    if !is_one {
                        continue;
                    }
                    (n - 3, 3usize, true)
                }
                _ => continue,
            };
            let cmp_inst = &c_block.instructions[cmp_idx];
            let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = cmp_inst.kind else {
                continue;
            };
            let FloatOp::Compare(cmp_op) = form.operation else {
                continue;
            };
            if !matches!(cmp_op, FloatCmp::Less | FloatCmp::Greater)
                || cmp_inst.operands.len() != 3
                || cmp_inst
                    .operands
                    .iter()
                    .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                || !cmp_inst.provenance.edges.is_empty()
                || cmp_inst.provenance.has_any_obligations()
                || !cmpz_inst.provenance.edges.is_empty()
                || cmpz_inst.provenance.has_any_obligations()
            {
                continue;
            }
            let lhs = cmp_inst.operands[0].virtual_register;
            let rhs = cmp_inst.operands[1].virtual_register;
            let cmp_bool = cmp_inst.operands[2].virtual_register;
            if cmpz_inst.operands[0].virtual_register != cmp_bool
                || use_counts.get(cmp_bool.0).copied() != Some(1)
                || origin_index.has_other(cmp_inst.id, cmp_bool)
            {
                continue;
            }
            let (true_edge, false_edge) = if true_is_when_zero {
                (when_zero, when_nonzero)
            } else {
                (when_nonzero, when_zero)
            };
            if true_edge.psi_edge.is_none() {
                continue;
            }
            let (Some(&t_start), Some(&f_start)) = (
                block_index.get(true_edge.block.0),
                block_index.get(false_edge.block.0),
            ) else {
                continue;
            };
            let (Some((t_chain, t_succ, t_copies)), Some((f_chain, f_succ, f_copies))) =
                (resolve_arm(t_start), resolve_arm(f_start))
            else {
                continue;
            };
            let chain_terminator_work_units = |chain: &[usize]| -> u64 {
                chain
                    .iter()
                    .map(|&idx| {
                        work_units(
                            &terminator_instruction(&function.blocks[idx].terminator)
                                .provenance
                                .work,
                        )
                    })
                    .sum()
            };
            if t_succ.block != f_succ.block
                || t_succ.source_target != f_succ.source_target
                || t_succ.bindings.len() != f_succ.bindings.len()
                || work_units(&t_succ.work) != work_units(&f_succ.work)
                || chain_terminator_work_units(&t_chain) != chain_terminator_work_units(&f_chain)
                || flags_live_on_entry
                    .get(t_succ.block.0 as usize)
                    .copied()
                    .unwrap_or(true)
            {
                continue;
            }
            let resolve_arg =
                |v: VirtualRegisterId, map: &[(VirtualRegisterId, VirtualRegisterId)]| {
                    map.iter()
                        .rev()
                        .find(|&&(k, _)| k == v)
                        .map_or(v, |&(_, root)| root)
                };
            // Find the single binding index where `t_succ` and `f_succ` differ (after chasing arm copies).
            let mut diff_idx: Option<usize> = None;
            let mut bindings_ok = true;
            let mut merged_other_args: Vec<(usize, VirtualRegisterId)> = Vec::new();
            for (idx, (tb, fb)) in t_succ.bindings.iter().zip(&f_succ.bindings).enumerate() {
                if tb.semantic.parameter != fb.semantic.parameter
                    || tb.semantic.scalar_type != fb.semantic.scalar_type
                {
                    bindings_ok = false;
                    break;
                }
                match (tb.transport, fb.transport) {
                    (
                        SelectedValueTransport::Registers {
                            argument: ta,
                            parameter: tp,
                        },
                        SelectedValueTransport::Registers {
                            argument: fa,
                            parameter: fp,
                        },
                    ) if tp == fp => {
                        let ta_root = resolve_arg(ta, &t_copies);
                        let fa_root = resolve_arg(fa, &f_copies);
                        if ta_root != fa_root {
                            if diff_idx.is_some() {
                                bindings_ok = false;
                                break;
                            }
                            diff_idx = Some(idx);
                        } else if ta != ta_root {
                            merged_other_args.push((idx, ta_root));
                        }
                    }
                    (a, b) if a == b => {}
                    _ => {
                        bindings_ok = false;
                        break;
                    }
                }
            }
            let Some(diff_idx) = diff_idx.filter(|_| bindings_ok) else {
                continue;
            };
            let (
                SelectedValueTransport::Registers {
                    argument: t_arg_raw,
                    parameter: param_vreg,
                },
                SelectedValueTransport::Registers {
                    argument: f_arg_raw,
                    parameter: f_param_vreg,
                },
            ) = (
                t_succ.bindings[diff_idx].transport,
                f_succ.bindings[diff_idx].transport,
            )
            else {
                continue;
            };
            if param_vreg != f_param_vreg
                || reg_class.get(lhs.0).copied() != Some(float_row.operands[0].class)
                || reg_class.get(rhs.0).copied() != Some(float_row.operands[1].class)
                || reg_class.get(param_vreg.0).copied() != Some(float_row.operands[2].class)
            {
                continue;
            }
            let t_arg = resolve_arg(t_arg_raw, &t_copies);
            let f_arg = resolve_arg(f_arg_raw, &f_copies);
            let (minmax_op, op0, op1) = match (
                cmp_op,
                t_arg == lhs && f_arg == rhs,
                t_arg == rhs && f_arg == lhs,
            ) {
                (FloatCmp::Less, true, _) => (FloatOp::Minimum, lhs, rhs),
                (FloatCmp::Less, _, true) => (FloatOp::Maximum, rhs, lhs),
                (FloatCmp::Greater, true, _) => (FloatOp::Maximum, lhs, rhs),
                (FloatCmp::Greater, _, true) => (FloatOp::Minimum, rhs, lhs),
                _ => continue,
            };
            let mut merged_succ = t_succ.clone();
            for (idx, root_arg) in merged_other_args {
                if let SelectedValueTransport::Registers { argument, .. } =
                    &mut merged_succ.bindings[idx].transport
                {
                    *argument = root_arg;
                }
            }
            merged_succ.role = SelectedSuccessorRole::Semantic;
            merged_succ.psi_edge = true_edge.psi_edge;
            merged_succ.structural_case = None;
            let mut merged_work = true_edge.work.clone();
            merge_work_settlements(&mut merged_work, merged_succ.work);
            merged_succ.work = merged_work;
            let mut combined_prov = cmp_inst.provenance.clone();
            for extra in &c_block.instructions[(cmp_idx + 1)..n] {
                for &op in &extra.provenance.operations {
                    push_unique_op(&mut combined_prov.operations, op);
                }
                merge_work_settlements(
                    &mut combined_prov.work,
                    extra.provenance.work.iter().copied(),
                );
            }
            if !combined_prov.work_settles_only_claimed_sites() {
                continue;
            }
            let mut jump_prov = br_inst.provenance.clone();
            // Both arms carry identical terminator work (verified above); take work from `t_chain`
            // once rather than summing both mutually exclusive arms.
            for &dead_idx in &t_chain {
                let dp = &terminator_instruction(&function.blocks[dead_idx].terminator).provenance;
                for &op in &dp.operations {
                    push_unique_op(&mut jump_prov.operations, op);
                }
                merge_work_settlements(&mut jump_prov.work, dp.work.iter().copied());
            }
            for &dead_idx in &f_chain {
                let dp = &terminator_instruction(&function.blocks[dead_idx].terminator).provenance;
                for &op in &dp.operations {
                    push_unique_op(&mut jump_prov.operations, op);
                }
            }
            if !jump_prov.work_settles_only_claimed_sites() {
                continue;
            }
            let minmax_form = selected_instructions::IeeeFloatArithmeticForm {
                operation: minmax_op,
                format: form.format,
            };
            matched = Some((
                c_idx,
                t_chain,
                f_chain,
                minmax_form,
                op0,
                op1,
                diff_idx,
                param_vreg,
                merged_succ,
                br_inst.id,
                pop_count,
                combined_prov,
                jump_prov,
            ));
            break;
        }

        let Some((
            c_idx,
            t_chain,
            f_chain,
            minmax_form,
            op0,
            op1,
            diff_idx,
            param_vreg,
            mut merged_succ,
            br_inst_id,
            pop_count,
            combined_prov,
            jump_prov,
        )) = matched
        else {
            break;
        };

        let mut popped = Vec::with_capacity(pop_count);
        for _ in 0..pop_count {
            popped.push(function.blocks[c_idx].instructions.pop().unwrap());
        }
        let cmp_inst = popped.pop().unwrap();

        let minmax_vreg = VirtualRegisterId(next_vreg_id);
        next_vreg_id = next_vreg_id.saturating_add(1);
        let minmax_sv = ValueId::new(next_value_id).expect("non-zero ValueId");
        next_value_id = next_value_id.saturating_add(1);
        function.virtual_registers.push(VirtualRegister {
            id: minmax_vreg,
            scalar_type: ScalarType::IeeeFloat(minmax_form.format),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: cmp_inst.id,
                source_value: minmax_sv,
            },
            definition_site: None,
            entry_fixed_view: None,
        });

        let minmax_operands = float_row
            .operands
            .iter()
            .zip([op0, op1, minmax_vreg])
            .map(|(op, vreg)| SelectedOperand {
                operand: op.operand,
                virtual_register: vreg,
                access: op.access,
                class: op.class,
                fixed_view: op.fixed_view,
                tied_to: op.tied_to,
                early_clobber: op.early_clobber,
            })
            .collect();
        function.blocks[c_idx]
            .instructions
            .push(SelectedInstruction {
                id: cmp_inst.id,
                kind: SelectedInstructionKind::NearestIeeeFloatArithmetic { form: minmax_form },
                constraint: float_key,
                operands: minmax_operands,
                implicit_uses: float_row.implicit_uses.clone(),
                implicit_defs: float_row.implicit_defs.clone(),
                clobbers: float_row.clobbers.clone(),
                provenance: combined_prov,
            });

        merged_succ.bindings[diff_idx].semantic.argument = minmax_sv;
        merged_succ.bindings[diff_idx].transport = SelectedValueTransport::Registers {
            argument: minmax_vreg,
            parameter: param_vreg,
        };

        function.blocks[c_idx].terminator = SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: br_inst_id,
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Vec::new(),
                implicit_uses: jump_row.implicit_uses.clone(),
                implicit_defs: jump_row.implicit_defs.clone(),
                clobbers: jump_row.clobbers.clone(),
                provenance: jump_prov,
            },
            successor: merged_succ,
        };

        // Remove the dead arm blocks.
        removed.clear();
        removed.resize(function.blocks.len(), false);
        for &dead_idx in t_chain.iter().chain(&f_chain) {
            removed[dead_idx] = true;
        }
        remove_blocks(&mut function.blocks, &removed);
        any_changed = true;
    }
    any_changed
}

#[derive(Clone, Copy)]
struct FloatBitAlias {
    replacement: VirtualRegisterId,
    def_block_index: usize,
    def_instruction_index: usize,
    cross_block_safe: bool,
}

fn instruction_zeroes_upper_32(inst: &SelectedInstruction) -> Option<VirtualRegisterId> {
    if inst.operands.iter().any(|op| op.tied_to.is_some()) {
        return None;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted 32-bit zero-extending producer recognizer for `Float32ToBits` roundtrip safety.
    match inst.kind {
        SelectedInstructionKind::Load8 { .. }
        | SelectedInstructionKind::Load8Indexed
        | SelectedInstructionKind::Load16 { .. }
        | SelectedInstructionKind::Load32 { .. }
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::Float32ToBits => inst
            .operands
            .get(1)
            .filter(|op| op.access == RegisterOperandAccess::Def)
            .map(|op| op.virtual_register),
        SelectedInstructionKind::MaterializeBooleanEqual
        | SelectedInstructionKind::MaterializeBooleanNotEqual
        | SelectedInstructionKind::MaterializeBooleanU64LessThan
        | SelectedInstructionKind::MaterializeBooleanI64LessThan
        | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
        | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => inst
            .operands
            .first()
            .filter(|op| op.access == RegisterOperandAccess::Def)
            .map(|op| op.virtual_register),
        SelectedInstructionKind::MaterializeI64 { value } => {
            let fits_u32 = match value {
                semantic_vocabulary::IntegerValue::Signed(v) => v >= 0 && v <= i128::from(u32::MAX),
                semantic_vocabulary::IntegerValue::Unsigned(v) => v <= u128::from(u32::MAX),
            };
            fits_u32
                .then(|| {
                    inst.operands
                        .first()
                        .filter(|op| op.access == RegisterOperandAccess::Def)
                        .map(|op| op.virtual_register)
                })
                .flatten()
        }
        _ => None,
    }
}

/// Cancels redundant intra-block `Float32ToBits(BitsToFloat32(g))` /
/// `BitsToFloat32(Float32ToBits(f))` (and f64) roundtrips from nested float inlining.
pub(super) fn cancel_float_bit_roundtrips(function: &mut SelectedFunction) {
    use selected_instructions::compaction::{
        EdgeRegister, OriginInstructionIndex, successor_registers,
    };
    if !function.normalized_foreign_calls.is_empty() {
        return;
    }
    let is_float_bit_xfer = |kind: SelectedInstructionKind| {
        matches!(
            kind,
            SelectedInstructionKind::Float32ToBits
                | SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::Float64ToBits
                | SelectedInstructionKind::BitsToFloat64
        )
    };
    let mut candidate_blocks: Vec<usize> = function
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(block_index, block)| {
            block
                .instructions
                .iter()
                .any(|inst| is_float_bit_xfer(inst.kind))
                .then_some(block_index)
        })
        .collect();
    if candidate_blocks.is_empty() {
        return;
    }
    // Hoist loop-invariant `reg_class`, `origin_index`, single-def block provenance, and
    // initial `def_counts` (updated incrementally when dead transfers are deleted) outside
    // the round loop.
    let mut def_counts: StampMap<usize> = StampMap::new();
    let mut reg_class: StampMap<RegisterClassId> = StampMap::new();
    let mut entry_defined_vregs = StampSet::new();
    let mut vreg_def_block: StampMap<usize> = StampMap::new();
    let mut block_index_by_id: StampMap<usize> = StampMap::new();
    let origin_index = OriginInstructionIndex::from_function(function);
    for reg in &function.virtual_registers {
        reg_class.insert(reg.id.0, reg.class);
        if reg.origin.is_entry_defined() {
            entry_defined_vregs.insert(reg.id.0);
        }
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            *def_counts.get_or_insert_with(reg.id.0, || 0) += 1;
        }
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        block_index_by_id.insert(block.id.0, block_index);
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
                    *def_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                    vreg_def_block.insert(op.virtual_register.0, block_index);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    *def_counts.get_or_insert_with(reg.0, || 0) += 1;
                }
            });
        }
    }
    let mut upper32_zero_vregs = StampSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let Some(def_vreg) = instruction_zeroes_upper_32(inst)
                && def_counts.get(def_vreg.0).copied().unwrap_or(0) == 1
            {
                upper32_zero_vregs.insert(def_vreg.0);
            }
        }
    }
    let block_succs: Vec<Vec<usize>> = function
        .blocks
        .iter()
        .map(|block| {
            terminator_successors(&block.terminator)
                .into_iter()
                .filter_map(|succ| block_index_by_id.get(succ.block.0).copied())
                .collect()
        })
        .collect();
    let mut reach_visited = vec![false; function.blocks.len()];
    let mut reach_stack: Vec<usize> = Vec::new();
    let mut is_cross_block_alias_safe = |orig: VirtualRegisterId, def_block_index: usize| -> bool {
        if entry_defined_vregs.contains(orig.0) {
            return true;
        }
        let Some(&orig_block_index) = vreg_def_block.get(orig.0) else {
            return false;
        };
        if orig_block_index == def_block_index {
            return true;
        }
        // `orig` is single-def in `orig_block_index`. Cross-block uses of `dst` can only read
        // a stale value of `orig` if `orig_block_index` is reachable from `def_block_index`
        // without passing back through `def_block_index`.
        reach_visited.fill(false);
        reach_stack.clear();
        reach_visited[def_block_index] = true;
        for &succ in &block_succs[def_block_index] {
            if succ == orig_block_index {
                return false;
            }
            if !reach_visited[succ] {
                reach_visited[succ] = true;
                reach_stack.push(succ);
            }
        }
        while let Some(cur) = reach_stack.pop() {
            for &succ in &block_succs[cur] {
                if succ == orig_block_index {
                    return false;
                }
                if !reach_visited[succ] {
                    reach_visited[succ] = true;
                    reach_stack.push(succ);
                }
            }
        }
        true
    };

    let mut aliases: StampMap<FloatBitAlias> = StampMap::new();
    let mut f32_to_bits: StampMap<VirtualRegisterId> = StampMap::new();
    let mut bits_to_f32: StampMap<VirtualRegisterId> = StampMap::new();
    let mut f64_to_bits: StampMap<VirtualRegisterId> = StampMap::new();
    let mut bits_to_f64: StampMap<VirtualRegisterId> = StampMap::new();
    let mut used = StampSet::new();
    let mut spill_vregs = StampSet::new();
    for_each_spill_referenced_vreg(function, |reg| {
        spill_vregs.insert(reg.0);
    });
    let mut settlement_blocks = StampSet::new();
    for s in &function.boundary_settlements {
        settlement_blocks.insert(s.block.0);
    }
    let mut deleted_insts = StampSet::new();
    let mut any_deleted_total = false;
    for _ in 0..16 {
        if candidate_blocks.is_empty() {
            break;
        }
        aliases.clear();
        let mut any_alias = false;
        for &block_index in &candidate_blocks {
            let block = &function.blocks[block_index];
            f32_to_bits.clear();
            bits_to_f32.clear();
            f64_to_bits.clear();
            bits_to_f64.clear();
            for (inst_index, inst) in block.instructions.iter().enumerate() {
                if inst.operands.len() != 2
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Def
                    || inst.operands[0].fixed_view.is_some()
                    || inst.operands[1].fixed_view.is_some()
                    || inst.operands[0].tied_to.is_some()
                    || inst.operands[1].tied_to.is_some()
                    || inst.operands[1].early_clobber
                {
                    continue;
                }
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                if def_counts.get(src.0).copied().unwrap_or(0) != 1
                    || def_counts.get(dst.0).copied().unwrap_or(0) != 1
                {
                    continue;
                }
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted float-bit roundtrip cancellation; other instructions are skipped unchanged.
                match inst.kind {
                    SelectedInstructionKind::CopyI64 => {
                        if upper32_zero_vregs.contains(src.0) {
                            upper32_zero_vregs.insert(dst.0);
                        }
                        if let Some(&f) = f32_to_bits.get(src.0) {
                            f32_to_bits.insert(dst.0, f);
                        }
                        if let Some(&f) = f64_to_bits.get(src.0) {
                            f64_to_bits.insert(dst.0, f);
                        }
                    }
                    SelectedInstructionKind::Float32ToBits => {
                        // `Float32ToBits(BitsToFloat32(g_orig))` truncates to 32 bits and
                        // zero-extends to 64 bits; only replace with `g_orig` when `g_orig`'s
                        // upper 32 bits are proved zero.
                        if let Some(&g_orig) = bits_to_f32.get(src.0)
                            && upper32_zero_vregs.contains(g_orig.0)
                            && reg_class.get(g_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(
                                dst.0,
                                FloatBitAlias {
                                    replacement: g_orig,
                                    def_block_index: block_index,
                                    def_instruction_index: inst_index,
                                    cross_block_safe: is_cross_block_alias_safe(
                                        g_orig,
                                        block_index,
                                    ),
                                },
                            );
                            any_alias = true;
                        } else {
                            f32_to_bits.insert(dst.0, src);
                        }
                    }
                    SelectedInstructionKind::BitsToFloat32 => {
                        if let Some(&f_orig) = f32_to_bits.get(src.0)
                            && reg_class.get(f_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(
                                dst.0,
                                FloatBitAlias {
                                    replacement: f_orig,
                                    def_block_index: block_index,
                                    def_instruction_index: inst_index,
                                    cross_block_safe: is_cross_block_alias_safe(
                                        f_orig,
                                        block_index,
                                    ),
                                },
                            );
                            any_alias = true;
                        } else {
                            bits_to_f32.insert(dst.0, src);
                        }
                    }
                    SelectedInstructionKind::Float64ToBits => {
                        if let Some(&g_orig) = bits_to_f64.get(src.0)
                            && reg_class.get(g_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(
                                dst.0,
                                FloatBitAlias {
                                    replacement: g_orig,
                                    def_block_index: block_index,
                                    def_instruction_index: inst_index,
                                    cross_block_safe: is_cross_block_alias_safe(
                                        g_orig,
                                        block_index,
                                    ),
                                },
                            );
                            any_alias = true;
                        } else {
                            f64_to_bits.insert(dst.0, src);
                        }
                    }
                    SelectedInstructionKind::BitsToFloat64 => {
                        if let Some(&f_orig) = f64_to_bits.get(src.0)
                            && reg_class.get(f_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(
                                dst.0,
                                FloatBitAlias {
                                    replacement: f_orig,
                                    def_block_index: block_index,
                                    def_instruction_index: inst_index,
                                    cross_block_safe: is_cross_block_alias_safe(
                                        f_orig,
                                        block_index,
                                    ),
                                },
                            );
                            any_alias = true;
                        } else {
                            bits_to_f64.insert(dst.0, src);
                        }
                    }
                    _ => {}
                }
            }
        }

        if !any_alias {
            break;
        }

        let resolve_at = |mut v: VirtualRegisterId,
                          use_block_index: usize,
                          use_instruction_index: Option<usize>|
         -> VirtualRegisterId {
            for _ in 0..32 {
                let Some(&alias) = aliases.get(v.0) else {
                    break;
                };
                if alias.replacement == v {
                    break;
                }
                let allowed = if use_block_index == alias.def_block_index {
                    use_instruction_index.is_none_or(|idx| idx > alias.def_instruction_index)
                } else {
                    alias.cross_block_safe
                };
                if !allowed {
                    break;
                }
                v = alias.replacement;
            }
            v
        };

        // Fused pass: rewrite untied `Use` operands through `aliases` while
        // collecting post-rewrite `used` virtual registers in a single walk of the CFG.
        used.clear();
        let mut changed = false;
        for (block_index, block) in function.blocks.iter_mut().enumerate() {
            for (inst_index, inst) in block.instructions.iter_mut().enumerate() {
                for op in &mut inst.operands {
                    match op.access {
                        RegisterOperandAccess::Use => {
                            if op.tied_to.is_none() {
                                let r =
                                    resolve_at(op.virtual_register, block_index, Some(inst_index));
                                if r != op.virtual_register {
                                    op.virtual_register = r;
                                    changed = true;
                                }
                            }
                            used.insert(op.virtual_register.0);
                        }
                        RegisterOperandAccess::UseDef => {
                            used.insert(op.virtual_register.0);
                        }
                        RegisterOperandAccess::Def => {}
                    }
                }
            }
            for op in &mut terminator_instruction_mut(&mut block.terminator).operands {
                match op.access {
                    RegisterOperandAccess::Use => {
                        if op.tied_to.is_none() {
                            let r = resolve_at(op.virtual_register, block_index, None);
                            if r != op.virtual_register {
                                op.virtual_register = r;
                                changed = true;
                            }
                        }
                        used.insert(op.virtual_register.0);
                    }
                    RegisterOperandAccess::UseDef => {
                        used.insert(op.virtual_register.0);
                    }
                    RegisterOperandAccess::Def => {}
                }
            }
            for succ in terminator_successors_mut(&mut block.terminator) {
                for binding in &mut succ.bindings {
                    if let SelectedValueTransport::Registers { argument, .. } =
                        &mut binding.transport
                    {
                        let r = resolve_at(*argument, block_index, None);
                        if r != *argument {
                            *argument = r;
                            changed = true;
                        }
                        used.insert(argument.0);
                    }
                }
                successor_registers(succ, |role, reg| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) {
                        used.insert(reg.0);
                    }
                });
            }
        }

        candidate_blocks.retain(|&block_index| {
            let block = &mut function.blocks[block_index];
            if settlement_blocks.contains(block.id.0) {
                return true;
            }
            let mut still_has_xfer = false;
            block.instructions.retain(|inst| {
                let is_xfer = is_float_bit_xfer(inst.kind);
                let dst = inst.operands.get(1).map(|o| o.virtual_register);
                let origin_ok = dst.is_some_and(|d| !origin_index.has_other(inst.id, d));
                let provenance_empty = inst.provenance.operations.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.work.is_empty()
                    && inst.provenance.edges.is_empty();
                let is_dead_xfer = is_xfer
                    && inst.operands.len() == 2
                    && inst.implicit_defs.is_empty()
                    && inst.clobbers.is_empty()
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && origin_ok
                    && provenance_empty
                    && def_counts
                        .get(inst.operands[1].virtual_register.0)
                        .copied()
                        .unwrap_or(0)
                        == 1
                    && !used.contains(inst.operands[1].virtual_register.0)
                    && !spill_vregs.contains(inst.operands[1].virtual_register.0);
                if is_dead_xfer {
                    if let Some(count) = def_counts.get_mut(inst.operands[1].virtual_register.0) {
                        *count = count.saturating_sub(1);
                    }
                    deleted_insts.insert(inst.id.0);
                    any_deleted_total = true;
                    changed = true;
                    false
                } else {
                    still_has_xfer |= is_xfer;
                    true
                }
            });
            still_has_xfer
        });

        if !changed {
            break;
        }
    }

    if any_deleted_total {
        let mut referenced_vregs = StampSet::new();
        for_each_spill_referenced_vreg(function, |reg| {
            referenced_vregs.insert(reg.0);
        });
        for block in &function.blocks {
            for inst in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for op in &inst.operands {
                    referenced_vregs.insert(op.virtual_register.0);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |_role, reg| {
                    referenced_vregs.insert(reg.0);
                });
            }
        }
        function.virtual_registers.retain(|r| {
            if referenced_vregs.contains(r.id.0) {
                return true;
            }
            !matches!(
                r.origin,
                VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                    | VirtualRegisterOrigin::InstructionResult { instruction, .. }
                    if deleted_insts.contains(instruction.0)
            )
        });
    }
}

#[cfg(test)]
mod tests {
    // Support module for `call_inlining`: post-inlining CFG and peephole cleanups
    // (edge-transfer chain folding, trivial jump threading, single-predecessor
    // block merging, x86-64 float min/max diamond folding, and float-bit roundtrip
    // cancellation).

    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as FloatOp, SelectedBlock,
        SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        SelectedValueBinding, SelectedValueTransport, VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IeeeFloatComparisonOperation as FloatCmp, IeeeFloatFormat, IntegerSign,
        IntegerType, MachineId, ScalarType, ValueId,
    };
    use target::NativeTarget;
    use target_vocabulary::ValueBinding;

    #[test]
    fn cancel_float_bit_roundtrips_preserves_spill_and_origin_dependents() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let f2b_key = keys.float64_to_bits.expect("float64_to_bits");
        let b2f_key = keys.bits_to_float64.expect("bits_to_float64");
        let copy_key = keys.copy_i64;
        let f2b_row = env.constraint(f2b_key).unwrap();
        let b2f_row = env.constraint(b2f_key).unwrap();
        let gpr_class = f2b_row.operands[1].class;
        let f64_class = f2b_row.operands[0].class;
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_func = |spill_v2: bool, observe_b2f: bool, with_work: bool| {
            let mut vregs = vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: f64_class,
                    scalar_type: f64_ty,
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
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: f64_class,
                    scalar_type: f64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(3),
                    class: f64_class,
                    scalar_type: f64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if observe_b2f {
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(4),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::StructuralObservation {
                        instruction: SelectedInstructionId(2),
                        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            let mut b2f_prov = SelectedInstructionProvenance::default();
            if with_work {
                b2f_prov
                    .work
                    .push(operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(
                            semantic_vocabulary::OperationId::new(10).unwrap(),
                        ),
                        units: 3,
                    });
            }
            let mut insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::Float64ToBits,
                    constraint: f2b_key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: f64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: f2b_row.implicit_uses.clone(),
                    implicit_defs: f2b_row.implicit_defs.clone(),
                    clobbers: f2b_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::BitsToFloat64,
                    constraint: b2f_key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Use,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(2),
                            access: RegisterOperandAccess::Def,
                            class: f64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: b2f_row.implicit_uses.clone(),
                    implicit_defs: b2f_row.implicit_defs.clone(),
                    clobbers: b2f_row.clobbers.clone(),
                    provenance: b2f_prov,
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: copy_key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(2),
                            access: RegisterOperandAccess::Use,
                            class: f64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(3),
                            access: RegisterOperandAccess::Def,
                            class: f64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            if observe_b2f {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: copy_key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(4),
                            access: RegisterOperandAccess::Use,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(4),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: if spill_v2 {
                        vec![SelectedLocalStorageSlot {
                            id: selected_instructions::LocalStorageSlotId::Spill {
                                register: VirtualRegisterId(2),
                            },
                            byte_size: 8,
                            alignment: 8,
                        }]
                    } else {
                        vec![]
                    },
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut plain = make_func(false, false, false);
        cancel_float_bit_roundtrips(&mut plain);
        assert_eq!(plain.blocks[0].instructions.len(), 2);
        assert!(
            !plain.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(2)),
            "redundant BitsToFloat64 should be eliminated in the plain twin"
        );
        assert_eq!(
            plain.blocks[0].instructions[1].operands[0].virtual_register,
            VirtualRegisterId(0)
        );

        let mut spilled = make_func(true, false, false);
        cancel_float_bit_roundtrips(&mut spilled);
        assert!(
            spilled.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(2)),
            "BitsToFloat64 defining a spill-referenced register must not be deleted"
        );
        assert!(
            spilled
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(2))
        );

        let mut observed = make_func(false, true, false);
        cancel_float_bit_roundtrips(&mut observed);
        assert!(
            observed.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(2)),
            "BitsToFloat64 referenced by StructuralObservation must not be deleted"
        );

        let mut with_work = make_func(false, false, true);
        cancel_float_bit_roundtrips(&mut with_work);
        assert!(
            with_work.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(2)),
            "BitsToFloat64 carrying provenance work must not be deleted"
        );
    }

    #[test]
    fn fold_branchless_float_minmax_diamonds_guards_flags_and_settlements() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let float_key = keys.ieee_float_arithmetic.expect("ieee_float_arithmetic");
        let float_row = env.constraint(float_key).unwrap();
        let cmpz_key = keys.compare_i64_zero;
        let cmpz_row = env.constraint(cmpz_key).unwrap();
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let f64_class = float_row.operands[0].class;
        let gpr_class = cmpz_row.operands[0].class;
        let flag_units = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units
            .clone();
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_settlement = |block: SelectedBlockId| SelectedBoundarySettlement {
            block,
            instruction_index: 0,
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

        let make_func = |join_reads_flags: bool, settled_block: Option<u32>| {
            let join_insts = if join_reads_flags {
                vec![SelectedInstruction {
                    id: SelectedInstructionId(20),
                    kind: SelectedInstructionKind::MaterializeBooleanEqual,
                    constraint: keys.materialize_boolean,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(4),
                        access: RegisterOperandAccess::Def,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: flag_units.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                }]
            } else {
                vec![]
            };
            let arm_binding = |arg_vreg: VirtualRegisterId, arg_val: u64| SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(arg_val).unwrap(),
                    parameter: ValueId::new(10).unwrap(),
                    scalar_type: f64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg_vreg,
                    parameter: VirtualRegisterId(3),
                },
            };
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
                    boundary_settlements: settled_block
                        .into_iter()
                        .map(|b| make_settlement(SelectedBlockId(b)))
                        .collect(),
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: f64_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: f64_class,
                            scalar_type: f64_ty,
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
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(3),
                            class: f64_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::BlockParameter {
                                source_value: ValueId::new(10).unwrap(),
                                block: SelectedBlockId(3),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(4),
                            class: gpr_class,
                            scalar_type: u64_ty,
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
                        instructions: vec![
                            SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::NearestIeeeFloatArithmetic {
                                    form: IeeeFloatArithmeticForm {
                                        operation: FloatOp::Compare(FloatCmp::Less),
                                        format: IeeeFloatFormat::Binary64,
                                    },
                                },
                                constraint: float_key,
                                operands: vec![
                                    SelectedOperand {
                                        operand: 0,
                                        virtual_register: VirtualRegisterId(0),
                                        access: RegisterOperandAccess::Use,
                                        class: f64_class,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    },
                                    SelectedOperand {
                                        operand: 1,
                                        virtual_register: VirtualRegisterId(1),
                                        access: RegisterOperandAccess::Use,
                                        class: f64_class,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    },
                                    SelectedOperand {
                                        operand: 2,
                                        virtual_register: VirtualRegisterId(2),
                                        access: RegisterOperandAccess::Def,
                                        class: gpr_class,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    },
                                ],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::CompareI64Zero,
                                constraint: cmpz_key,
                                operands: vec![SelectedOperand {
                                    operand: 0,
                                    virtual_register: VirtualRegisterId(2),
                                    access: RegisterOperandAccess::Use,
                                    class: gpr_class,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                }],
                                implicit_uses: cmpz_row.implicit_uses.clone(),
                                implicit_defs: cmpz_row.implicit_defs.clone(),
                                clobbers: cmpz_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                        ],
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: br_key,
                                operands: vec![],
                                implicit_uses: br_row.implicit_uses.clone(),
                                implicit_defs: br_row.implicit_defs.clone(),
                                clobbers: br_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_nonzero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: vec![],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                            when_zero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: vec![],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(4),
                                kind: SelectedInstructionKind::Jump,
                                constraint: keys.jump,
                                operands: vec![],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(3).unwrap()),
                                block: SelectedBlockId(3),
                                source_target: BlockId::new(4).unwrap(),
                                bindings: vec![arm_binding(VirtualRegisterId(0), 1)],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(5),
                                kind: SelectedInstructionKind::Jump,
                                constraint: keys.jump,
                                operands: vec![],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(4).unwrap()),
                                block: SelectedBlockId(3),
                                source_target: BlockId::new(4).unwrap(),
                                bindings: vec![arm_binding(VirtualRegisterId(1), 2)],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(3),
                        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                        instructions: join_insts,
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(6),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: vec![],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(5).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

        let mut plain = make_func(false, None);
        assert!(
            fold_branchless_float_minmax_diamonds(&mut plain, &env),
            "should fold float min diamond when flags are dead and blocks are unsettled"
        );
        assert_eq!(plain.blocks.len(), 2);

        for (label, join_flags, settled_block) in [
            ("join block reads flags", true, None),
            ("condition block has settlement", false, Some(0)),
            ("arm block has settlement", false, Some(1)),
        ] {
            let mut func = make_func(join_flags, settled_block);
            assert!(
                !fold_branchless_float_minmax_diamonds(&mut func, &env),
                "must not fold float minmax diamond when {label}"
            );
            assert_eq!(func.blocks.len(), 4);
        }
    }

    #[test]
    fn fold_edge_transfer_chains_preserves_settled_transfer_and_parallel_swap_bindings() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let gpr_class = copy_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let edge_copy_rows = EdgeCopyRows {
            copy_i64_row: copy_row,
            copy_i64_class: gpr_class,
            copy_128: None,
            copy_256: None,
            copy_512: None,
        };
        let jump_inst = |id: u32| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        };
        let make_settlement = |block: SelectedBlockId| SelectedBoundarySettlement {
            block,
            instruction_index: 0,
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

        // Case 1: Settled `EdgeTransfer` block must not be bypassed or folded away.
        let mut settled_transfer = SelectedFunction {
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
                boundary_settlements: vec![make_settlement(SelectedBlockId(1))],
                structural_block_parameters: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(1),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::EdgeTransferContinuation,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(1).unwrap(),
                        target: BlockId::new(2).unwrap(),
                    },
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(2),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ]
            .into(),
        };
        fold_edge_transfer_chains(&mut settled_transfer, &edge_copy_rows).unwrap();
        assert!(
            settled_transfer
                .blocks
                .iter()
                .any(|block| block.id == SelectedBlockId(1)),
            "settled EdgeTransfer block must remain present"
        );

        // Case 2: Parallel parameter swap `[p0 <- p1, p1 <- p0]` in `FoldIntoA` must not be
        // lowered into clobbering sequential copies.
        let mut parallel_swap = SelectedFunction {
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
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value: ValueId::new(1).unwrap(),
                            block: SelectedBlockId(2),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value: ValueId::new(2).unwrap(),
                            block: SelectedBlockId(2),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(10),
                            operand: 1,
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
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(1),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::EdgeTransferContinuation,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(1).unwrap(),
                        target: BlockId::new(2).unwrap(),
                    },
                    // Non-empty instruction disables `BypassEdgeTransfer` so `FoldIntoA` is tested.
                    instructions: vec![SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(2),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    }],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(2),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![
                                SelectedValueBinding {
                                    semantic: ValueBinding {
                                        argument: ValueId::new(2).unwrap(),
                                        parameter: ValueId::new(1).unwrap(),
                                        scalar_type: u64_ty,
                                    },
                                    transport: SelectedValueTransport::Registers {
                                        argument: VirtualRegisterId(1),
                                        parameter: VirtualRegisterId(0),
                                    },
                                },
                                SelectedValueBinding {
                                    semantic: ValueBinding {
                                        argument: ValueId::new(1).unwrap(),
                                        parameter: ValueId::new(2).unwrap(),
                                        scalar_type: u64_ty,
                                    },
                                    transport: SelectedValueTransport::Registers {
                                        argument: VirtualRegisterId(0),
                                        parameter: VirtualRegisterId(1),
                                    },
                                },
                            ],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ]
            .into(),
        };
        fold_edge_transfer_chains(&mut parallel_swap, &edge_copy_rows).unwrap();
        assert_eq!(
            parallel_swap.blocks.len(),
            3,
            "FoldIntoA must refuse parallel-swap bindings that would clobber under sequential copy lowering"
        );
    }

    #[test]
    fn thread_trivial_jump_blocks_preserves_settled_trivial_jump_block() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let jump_inst = |id: u32| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        };
        let mut func = SelectedFunction {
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
                boundary_settlements: vec![SelectedBoundarySettlement {
                    block: SelectedBlockId(1),
                    instruction_index: 0,
                    settlement:
                        selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                            edge: EdgeId::new(1).unwrap(),
                            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                            ),
                            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                            source: ValueId::new(1).unwrap(),
                        },
                }],
                structural_block_parameters: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(1),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(2),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(3).unwrap(),
                    },
                },
            ]
            .into(),
        };
        assert!(
            !thread_trivial_jump_blocks(&mut func),
            "trivial jump block carrying a boundary settlement must not be threaded or pruned"
        );
        assert_eq!(func.blocks.len(), 3);
        assert!(func.blocks.iter().any(|b| b.id == SelectedBlockId(1)));
    }

    #[test]
    fn fold_branchless_float_minmax_diamonds_guards_entry_arm_live_copies_and_work_doubling() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let float_key = keys.ieee_float_arithmetic.expect("ieee_float_arithmetic");
        let float_row = env.constraint(float_key).unwrap();
        let cmpz_key = keys.compare_i64_zero;
        let cmpz_row = env.constraint(cmpz_key).unwrap();
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let f64_class = float_row.operands[0].class;
        let gpr_class = cmpz_row.operands[0].class;
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let work_settlement = |units: u64| operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Operation(
                semantic_vocabulary::OperationId::new(7).unwrap(),
            ),
            units,
        };

        let make_func =
            |entry_is_arm: bool, live_copy_used_in_join: bool, arm_t_work: u64, arm_f_work: u64| {
                let mut vregs = vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: f64_class,
                        scalar_type: f64_ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: f64_class,
                        scalar_type: f64_ty,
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
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(3),
                        class: f64_class,
                        scalar_type: f64_ty,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value: ValueId::new(10).unwrap(),
                            block: SelectedBlockId(3),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ];
                let mut arm1_insts = vec![];
                let mut join_insts = vec![];
                let mut arm1_arg = VirtualRegisterId(0);
                let arm1_origin = if live_copy_used_in_join {
                    vregs.push(VirtualRegister {
                        id: VirtualRegisterId(4),
                        class: f64_class,
                        scalar_type: f64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(11),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    vregs.push(VirtualRegister {
                        id: VirtualRegisterId(5),
                        class: f64_class,
                        scalar_type: f64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(12),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    arm1_insts.push(SelectedInstruction {
                        id: SelectedInstructionId(11),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: f64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(4),
                                access: RegisterOperandAccess::Def,
                                class: f64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    join_insts.push(SelectedInstruction {
                        id: SelectedInstructionId(12),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(4),
                                access: RegisterOperandAccess::Use,
                                class: f64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(5),
                                access: RegisterOperandAccess::Def,
                                class: f64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    arm1_arg = VirtualRegisterId(4);
                    SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(1).unwrap(),
                        target: BlockId::new(4).unwrap(),
                    }
                } else {
                    SelectedBlockOrigin::Source(BlockId::new(2).unwrap())
                };
                let arm_binding =
                    |arg_vreg: VirtualRegisterId, arg_val: u64| SelectedValueBinding {
                        semantic: ValueBinding {
                            argument: ValueId::new(arg_val).unwrap(),
                            parameter: ValueId::new(10).unwrap(),
                            scalar_type: f64_ty,
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: arg_vreg,
                            parameter: VirtualRegisterId(3),
                        },
                    };
                let mut arm1_prov = SelectedInstructionProvenance::default();
                if arm_t_work > 0 {
                    arm1_prov
                        .operations
                        .push(semantic_vocabulary::OperationId::new(7).unwrap());
                    arm1_prov.work.push(work_settlement(arm_t_work));
                }
                let mut arm2_prov = SelectedInstructionProvenance::default();
                if arm_f_work > 0 {
                    arm2_prov
                        .operations
                        .push(semantic_vocabulary::OperationId::new(7).unwrap());
                    arm2_prov.work.push(work_settlement(arm_f_work));
                }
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
                        virtual_registers: vregs,
                    }),
                    entry_block: if entry_is_arm {
                        SelectedBlockId(1)
                    } else {
                        SelectedBlockId(0)
                    },
                    blocks: vec![
                        SelectedBlock {
                            id: SelectedBlockId(0),
                            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                            instructions: vec![
                                SelectedInstruction {
                                    id: SelectedInstructionId(1),
                                    kind: SelectedInstructionKind::NearestIeeeFloatArithmetic {
                                        form: IeeeFloatArithmeticForm {
                                            operation: FloatOp::Compare(FloatCmp::Less),
                                            format: IeeeFloatFormat::Binary64,
                                        },
                                    },
                                    constraint: float_key,
                                    operands: vec![
                                        SelectedOperand {
                                            operand: 0,
                                            virtual_register: VirtualRegisterId(0),
                                            access: RegisterOperandAccess::Use,
                                            class: f64_class,
                                            fixed_view: None,
                                            tied_to: None,
                                            early_clobber: false,
                                        },
                                        SelectedOperand {
                                            operand: 1,
                                            virtual_register: VirtualRegisterId(1),
                                            access: RegisterOperandAccess::Use,
                                            class: f64_class,
                                            fixed_view: None,
                                            tied_to: None,
                                            early_clobber: false,
                                        },
                                        SelectedOperand {
                                            operand: 2,
                                            virtual_register: VirtualRegisterId(2),
                                            access: RegisterOperandAccess::Def,
                                            class: gpr_class,
                                            fixed_view: None,
                                            tied_to: None,
                                            early_clobber: false,
                                        },
                                    ],
                                    implicit_uses: vec![],
                                    implicit_defs: vec![],
                                    clobbers: vec![],
                                    provenance: SelectedInstructionProvenance::default(),
                                },
                                SelectedInstruction {
                                    id: SelectedInstructionId(2),
                                    kind: SelectedInstructionKind::CompareI64Zero,
                                    constraint: cmpz_key,
                                    operands: vec![SelectedOperand {
                                        operand: 0,
                                        virtual_register: VirtualRegisterId(2),
                                        access: RegisterOperandAccess::Use,
                                        class: gpr_class,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    }],
                                    implicit_uses: cmpz_row.implicit_uses.clone(),
                                    implicit_defs: cmpz_row.implicit_defs.clone(),
                                    clobbers: cmpz_row.clobbers.clone(),
                                    provenance: SelectedInstructionProvenance::default(),
                                },
                            ],
                            terminator: SelectedTerminator::ConditionalBranch {
                                instruction: SelectedInstruction {
                                    id: SelectedInstructionId(3),
                                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                    constraint: br_key,
                                    operands: vec![],
                                    implicit_uses: br_row.implicit_uses.clone(),
                                    implicit_defs: br_row.implicit_defs.clone(),
                                    clobbers: br_row.clobbers.clone(),
                                    provenance: SelectedInstructionProvenance::default(),
                                },
                                when_nonzero: SelectedSuccessor {
                                    role: SelectedSuccessorRole::Semantic,
                                    psi_edge: Some(EdgeId::new(1).unwrap()),
                                    block: SelectedBlockId(1),
                                    source_target: BlockId::new(2).unwrap(),
                                    bindings: vec![],
                                    structural_bindings: vec![],
                                    structural_case: None,
                                    work: vec![],
                                },
                                when_zero: SelectedSuccessor {
                                    role: SelectedSuccessorRole::Semantic,
                                    psi_edge: Some(EdgeId::new(2).unwrap()),
                                    block: SelectedBlockId(2),
                                    source_target: BlockId::new(3).unwrap(),
                                    bindings: vec![],
                                    structural_bindings: vec![],
                                    structural_case: None,
                                    work: vec![],
                                },
                            },
                        },
                        SelectedBlock {
                            id: SelectedBlockId(1),
                            origin: arm1_origin,
                            instructions: arm1_insts,
                            terminator: SelectedTerminator::Jump {
                                instruction: SelectedInstruction {
                                    id: SelectedInstructionId(4),
                                    kind: SelectedInstructionKind::Jump,
                                    constraint: keys.jump,
                                    operands: vec![],
                                    implicit_uses: vec![],
                                    implicit_defs: vec![],
                                    clobbers: vec![],
                                    provenance: arm1_prov,
                                },
                                successor: SelectedSuccessor {
                                    role: SelectedSuccessorRole::Semantic,
                                    psi_edge: Some(EdgeId::new(3).unwrap()),
                                    block: SelectedBlockId(3),
                                    source_target: BlockId::new(4).unwrap(),
                                    bindings: vec![arm_binding(arm1_arg, 1)],
                                    structural_bindings: vec![],
                                    structural_case: None,
                                    work: vec![],
                                },
                            },
                        },
                        SelectedBlock {
                            id: SelectedBlockId(2),
                            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                            instructions: vec![],
                            terminator: SelectedTerminator::Jump {
                                instruction: SelectedInstruction {
                                    id: SelectedInstructionId(5),
                                    kind: SelectedInstructionKind::Jump,
                                    constraint: keys.jump,
                                    operands: vec![],
                                    implicit_uses: vec![],
                                    implicit_defs: vec![],
                                    clobbers: vec![],
                                    provenance: arm2_prov,
                                },
                                successor: SelectedSuccessor {
                                    role: SelectedSuccessorRole::Semantic,
                                    psi_edge: Some(EdgeId::new(4).unwrap()),
                                    block: SelectedBlockId(3),
                                    source_target: BlockId::new(4).unwrap(),
                                    bindings: vec![arm_binding(VirtualRegisterId(1), 2)],
                                    structural_bindings: vec![],
                                    structural_case: None,
                                    work: vec![],
                                },
                            },
                        },
                        SelectedBlock {
                            id: SelectedBlockId(3),
                            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                            instructions: join_insts,
                            terminator: SelectedTerminator::Return {
                                instruction: SelectedInstruction {
                                    id: SelectedInstructionId(6),
                                    kind: SelectedInstructionKind::ReturnUnit,
                                    constraint: keys.return_unit,
                                    operands: vec![],
                                    implicit_uses: vec![],
                                    implicit_defs: vec![],
                                    clobbers: vec![],
                                    provenance: SelectedInstructionProvenance::default(),
                                },
                                psi_return_edge: EdgeId::new(5).unwrap(),
                            },
                        },
                    ]
                    .into(),
                }
            };

        let mut entry_arm = make_func(true, false, 0, 0);
        assert!(
            !fold_branchless_float_minmax_diamonds(&mut entry_arm, &env),
            "must not fold and delete function.entry_block when it is an arm block"
        );
        assert!(entry_arm.blocks.iter().any(|b| b.id == SelectedBlockId(1)));

        let mut live_arm_copy = make_func(false, true, 0, 0);
        assert!(
            !fold_branchless_float_minmax_diamonds(&mut live_arm_copy, &env),
            "must not fold arm EdgeTransfer whose CopyI64 destination is used in the join block"
        );

        let mut unequal_work = make_func(false, false, 3, 5);
        assert!(
            !fold_branchless_float_minmax_diamonds(&mut unequal_work, &env),
            "must not fold diamond with unequal arm terminator work"
        );

        let mut equal_work = make_func(false, false, 3, 3);
        assert!(
            fold_branchless_float_minmax_diamonds(&mut equal_work, &env),
            "diamond with matching arm terminator work should fold"
        );
        let merged_work_units: u64 = terminator_instruction(&equal_work.blocks[0].terminator)
            .provenance
            .work
            .iter()
            .map(|w| w.units)
            .sum();
        assert_eq!(
            merged_work_units, 3,
            "folded jump must carry one arm's terminator work (3), not both arms summed (6)"
        );
    }

    #[test]
    fn cancel_float_bit_roundtrips_preserves_f32_zero_extension_and_loop_carried_defs() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let f32_to_bits_key = keys.float32_to_bits.expect("float32_to_bits");
        let bits_to_f32_key = keys.bits_to_float32.expect("bits_to_float32");
        let f64_to_bits_key = keys.float64_to_bits.expect("float64_to_bits");
        let bits_to_f64_key = keys.bits_to_float64.expect("bits_to_float64");
        let zext_u32_key = keys.extend_integer_word;
        let copy_key = keys.copy_i64;
        let f32_to_bits_row = env.constraint(f32_to_bits_key).unwrap();
        let bits_to_f32_row = env.constraint(bits_to_f32_key).unwrap();
        let f64_to_bits_row = env.constraint(f64_to_bits_key).unwrap();
        let bits_to_f64_row = env.constraint(bits_to_f64_key).unwrap();
        let gpr_class = f32_to_bits_row.operands[1].class;
        let f32_class = f32_to_bits_row.operands[0].class;
        let f64_class = f64_to_bits_row.operands[0].class;
        let f32_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        // Case 1: `Float32ToBits(BitsToFloat32(entry_u64))` must NOT cancel when `entry_u64`
        // may have non-zero upper 32 bits, whereas `ZeroExtendU32(entry_u64)` cancels cleanly.
        let make_f32_roundtrip = |pre_zero_extend: bool| {
            let mut vregs = vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    class: f32_class,
                    scalar_type: f32_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(3),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(4),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            let mut insts = vec![];
            let g_in = if pre_zero_extend {
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(4),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::ZeroExtendU32,
                    constraint: zext_u32_key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(4),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });
                VirtualRegisterId(4)
            } else {
                VirtualRegisterId(0)
            };
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::BitsToFloat32,
                constraint: bits_to_f32_key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: g_in,
                        access: RegisterOperandAccess::Use,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Def,
                        class: f32_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: bits_to_f32_row.implicit_uses.clone(),
                implicit_defs: bits_to_f32_row.implicit_defs.clone(),
                clobbers: bits_to_f32_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Float32ToBits,
                constraint: f32_to_bits_key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Use,
                        class: f32_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Def,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: f32_to_bits_row.implicit_uses.clone(),
                implicit_defs: f32_to_bits_row.implicit_defs.clone(),
                clobbers: f32_to_bits_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::CopyI64,
                constraint: copy_key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Use,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(3),
                        access: RegisterOperandAccess::Def,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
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
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(5),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut unnormalized = make_f32_roundtrip(false);
        cancel_float_bit_roundtrips(&mut unnormalized);
        assert_eq!(
            unnormalized.blocks[0].instructions.last().unwrap().operands[0].virtual_register,
            VirtualRegisterId(2),
            "Float32ToBits(BitsToFloat32(entry_u64)) must not bypass upper-32 zero-extension"
        );

        let mut normalized = make_f32_roundtrip(true);
        cancel_float_bit_roundtrips(&mut normalized);
        assert_eq!(
            normalized.blocks[0].instructions.last().unwrap().operands[0].virtual_register,
            VirtualRegisterId(4),
            "Float32ToBits(BitsToFloat32(ZeroExtendU32(entry_u64))) should cancel cleanly"
        );

        // Case 2: Intra-block pre-definition loop-carried use of `dst` must NOT be rewritten
        // to `g_orig` defined earlier in the same loop body.
        let mut loop_pre_def = SelectedFunction {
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
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: u64_ty,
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
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(3),
                        class: f64_class,
                        scalar_type: f64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(4),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 1,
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
                    // g_orig (v1) redefined every iteration before the use of dst (v4).
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: copy_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Pre-def use of dst (v4) from the previous iteration.
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: copy_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(4),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(2),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::BitsToFloat64,
                        constraint: bits_to_f64_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(3),
                                access: RegisterOperandAccess::Def,
                                class: f64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: bits_to_f64_row.implicit_uses.clone(),
                        implicit_defs: bits_to_f64_row.implicit_defs.clone(),
                        clobbers: bits_to_f64_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Float64ToBits,
                        constraint: f64_to_bits_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(3),
                                access: RegisterOperandAccess::Use,
                                class: f64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(4),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: f64_to_bits_row.implicit_uses.clone(),
                        implicit_defs: f64_to_bits_row.implicit_defs.clone(),
                        clobbers: f64_to_bits_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(0),
                        source_target: BlockId::new(1).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            }]
            .into(),
        };
        cancel_float_bit_roundtrips(&mut loop_pre_def);
        assert_eq!(
            loop_pre_def.blocks[0].instructions[1].operands[0].virtual_register,
            VirtualRegisterId(4),
            "use of dst before its definition in the same loop block must not be rewritten to g_orig"
        );

        // Case 3: Cross-block loop redefinition: `L1` defines `g_orig`, `L2` conditionally
        // computes `dst = Float64ToBits(BitsToFloat64(g_orig))`, `L3` either loops back to
        // `L1` or exits reading `dst`. Because `L1` is reachable from `L2` without passing
        // through `L2`, `L3` must keep reading `dst` rather than `g_orig`.
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let mut cross_block_loop = SelectedFunction {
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
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: u64_ty,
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
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: f64_class,
                        scalar_type: f64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(3),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(4),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                // L1: defines g_orig (v1) and branches to L2 or L3.
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: copy_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    }],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: vec![],
                            implicit_uses: br_row.implicit_uses.clone(),
                            implicit_defs: br_row.implicit_defs.clone(),
                            clobbers: br_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                // L2: computes dst (v3) = Float64ToBits(BitsToFloat64(v1)), jumps to L3.
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::BitsToFloat64,
                            constraint: bits_to_f64_key,
                            operands: vec![
                                SelectedOperand {
                                    operand: 0,
                                    virtual_register: VirtualRegisterId(1),
                                    access: RegisterOperandAccess::Use,
                                    class: gpr_class,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 1,
                                    virtual_register: VirtualRegisterId(2),
                                    access: RegisterOperandAccess::Def,
                                    class: f64_class,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                            ],
                            implicit_uses: bits_to_f64_row.implicit_uses.clone(),
                            implicit_defs: bits_to_f64_row.implicit_defs.clone(),
                            clobbers: bits_to_f64_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::Float64ToBits,
                            constraint: f64_to_bits_key,
                            operands: vec![
                                SelectedOperand {
                                    operand: 0,
                                    virtual_register: VirtualRegisterId(2),
                                    access: RegisterOperandAccess::Use,
                                    class: f64_class,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                                SelectedOperand {
                                    operand: 1,
                                    virtual_register: VirtualRegisterId(3),
                                    access: RegisterOperandAccess::Def,
                                    class: gpr_class,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                },
                            ],
                            implicit_uses: f64_to_bits_row.implicit_uses.clone(),
                            implicit_defs: f64_to_bits_row.implicit_defs.clone(),
                            clobbers: f64_to_bits_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(11),
                            kind: SelectedInstructionKind::Jump,
                            constraint: keys.jump,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                // L3: uses dst (v3) and loops back to L1 or exits.
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: copy_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(3),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(4),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    }],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(12),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: vec![],
                            implicit_uses: br_row.implicit_uses.clone(),
                            implicit_defs: br_row.implicit_defs.clone(),
                            clobbers: br_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(4).unwrap()),
                            block: SelectedBlockId(0),
                            source_target: BlockId::new(1).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(5).unwrap()),
                            block: SelectedBlockId(3),
                            source_target: BlockId::new(4).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(13),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(6).unwrap(),
                    },
                },
            ]
            .into(),
        };
        cancel_float_bit_roundtrips(&mut cross_block_loop);
        assert_eq!(
            cross_block_loop.blocks[2].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(3),
            "cross-block use of dst must not be rewritten to g_orig when g_orig's block is reachable in a loop without passing through dst's block"
        );
    }

    #[test]
    fn dead_float_bit_xfer_and_minmax_diamond_guard_inlined_obligations_and_unclaimed_work() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use semantic_vocabulary::{IeeeFloatFormat, ObligationId, OperationId};
        use std::sync::Arc;
        use target_vocabulary::TerminalPsiProvenance;

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let f2b_key = keys.float64_to_bits.unwrap();
        let f2b_row = env.constraint(f2b_key).unwrap();
        let farith_key = keys.ieee_float_arithmetic.unwrap();
        let farith_row = env.constraint(farith_key).unwrap();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let gpr_class = f2b_row.operands[1].class;
        let f64_class = f2b_row.operands[0].class;
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_op = |row: &register_model::RegisterInstructionConstraint,
                     idx: usize,
                     vreg: VirtualRegisterId| SelectedOperand {
            operand: row.operands[idx].operand,
            virtual_register: vreg,
            access: row.operands[idx].access,
            class: row.operands[idx].class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };

        // 1. Dead Float64ToBits from a cancelled BitsToFloat64 -> Float64ToBits roundtrip
        //    must NOT be deleted when it carries `inlined_obligations`.
        let b2f_key = keys.bits_to_float64.unwrap();
        let b2f_row = env.constraint(b2f_key).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let build_dead_xfer = |with_inlined_obl: bool| {
            let mut prov = SelectedInstructionProvenance::default();
            if with_inlined_obl {
                prov.push_inlined_obligation(
                    MachineId::new(9).unwrap(),
                    ObligationId::new(1).unwrap(),
                );
            }
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr_class,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: f64_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            class: gpr_class,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(3),
                            class: gpr_class,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 1,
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
                            kind: SelectedInstructionKind::BitsToFloat64,
                            constraint: b2f_key,
                            operands: vec![
                                mk_op(b2f_row, 0, VirtualRegisterId(0)),
                                mk_op(b2f_row, 1, VirtualRegisterId(1)),
                            ],
                            implicit_uses: b2f_row.implicit_uses.clone(),
                            implicit_defs: b2f_row.implicit_defs.clone(),
                            clobbers: b2f_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::Float64ToBits,
                            constraint: f2b_key,
                            operands: vec![
                                mk_op(f2b_row, 0, VirtualRegisterId(1)),
                                mk_op(f2b_row, 1, VirtualRegisterId(2)),
                            ],
                            implicit_uses: f2b_row.implicit_uses.clone(),
                            implicit_defs: f2b_row.implicit_defs.clone(),
                            clobbers: f2b_row.clobbers.clone(),
                            provenance: prov,
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::CopyI64,
                            constraint: keys.copy_i64,
                            operands: vec![
                                mk_op(copy_row, 0, VirtualRegisterId(2)),
                                mk_op(copy_row, 1, VirtualRegisterId(3)),
                            ],
                            implicit_uses: copy_row.implicit_uses.clone(),
                            implicit_defs: copy_row.implicit_defs.clone(),
                            clobbers: copy_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Vec::new(),
                            implicit_uses: Vec::new(),
                            implicit_defs: Vec::new(),
                            clobbers: Vec::new(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };
        let mut plain_xfer = build_dead_xfer(false);
        cancel_float_bit_roundtrips(&mut plain_xfer);
        assert!(
            !plain_xfer.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == SelectedInstructionKind::Float64ToBits),
            "plain dead Float64ToBits should be deleted after roundtrip cancellation"
        );

        let mut obl_xfer = build_dead_xfer(true);
        cancel_float_bit_roundtrips(&mut obl_xfer);
        assert!(
            obl_xfer.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == SelectedInstructionKind::Float64ToBits),
            "dead Float64ToBits carrying inlined_obligations must not be deleted"
        );

        // 2. Float min/max diamond folding guards `inlined_obligations` on cmp/branch
        //    and unclaimed work settlement sites on cmp/branch.
        let build_minmax = |cmp_prov: SelectedInstructionProvenance,
                            br_prov: SelectedInstructionProvenance| {
            let lhs = VirtualRegisterId(0);
            let rhs = VirtualRegisterId(1);
            let cmp_bool = VirtualRegisterId(2);
            let param = VirtualRegisterId(3);
            let bind =
                |arg: VirtualRegisterId, sv: u64| selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: ValueId::new(sv).unwrap(),
                        parameter: ValueId::new(10).unwrap(),
                        scalar_type: f64_ty,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: arg,
                        parameter: param,
                    },
                };
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: lhs,
                            class: farith_row.operands[0].class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: rhs,
                            class: farith_row.operands[1].class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: cmp_bool,
                            class: farith_row.operands[2].class,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: param,
                            class: farith_row.operands[2].class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::BlockParameter {
                                block: SelectedBlockId(3),
                                source_value: ValueId::new(10).unwrap(),
                                parameter_index: 0,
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
                        instructions: vec![
                            SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::NearestIeeeFloatArithmetic {
                                    form: selected_instructions::IeeeFloatArithmeticForm {
                                        format: IeeeFloatFormat::Binary64,
                                        operation: FloatOp::Compare(FloatCmp::Less),
                                    },
                                },
                                constraint: farith_key,
                                operands: vec![
                                    mk_op(farith_row, 0, lhs),
                                    mk_op(farith_row, 1, rhs),
                                    mk_op(farith_row, 2, cmp_bool),
                                ],
                                implicit_uses: farith_row.implicit_uses.clone(),
                                implicit_defs: farith_row.implicit_defs.clone(),
                                clobbers: farith_row.clobbers.clone(),
                                provenance: cmp_prov,
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::CompareI64Zero,
                                constraint: keys.compare_i64_zero,
                                operands: vec![mk_op(cmp0_row, 0, cmp_bool)],
                                implicit_uses: cmp0_row.implicit_uses.clone(),
                                implicit_defs: cmp0_row.implicit_defs.clone(),
                                clobbers: cmp0_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                        ],
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: keys.conditional_branch,
                                operands: Vec::new(),
                                implicit_uses: br_row.implicit_uses.clone(),
                                implicit_defs: br_row.implicit_defs.clone(),
                                clobbers: br_row.clobbers.clone(),
                                provenance: br_prov,
                            },
                            when_nonzero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                            when_zero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::EdgeTransfer {
                            edge: EdgeId::new(1).unwrap(),
                            target: BlockId::new(4).unwrap(),
                        },
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(4),
                                kind: SelectedInstructionKind::Jump,
                                constraint: keys.jump,
                                operands: Vec::new(),
                                implicit_uses: jump_row.implicit_uses.clone(),
                                implicit_defs: jump_row.implicit_defs.clone(),
                                clobbers: jump_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(3).unwrap()),
                                block: SelectedBlockId(3),
                                source_target: BlockId::new(4).unwrap(),
                                bindings: vec![bind(lhs, 1)],
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::EdgeTransfer {
                            edge: EdgeId::new(1).unwrap(),
                            target: BlockId::new(4).unwrap(),
                        },
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(5),
                                kind: SelectedInstructionKind::Jump,
                                constraint: keys.jump,
                                operands: Vec::new(),
                                implicit_uses: jump_row.implicit_uses.clone(),
                                implicit_defs: jump_row.implicit_defs.clone(),
                                clobbers: jump_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(4).unwrap()),
                                block: SelectedBlockId(3),
                                source_target: BlockId::new(4).unwrap(),
                                bindings: vec![bind(rhs, 2)],
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(3),
                        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(6),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: Vec::new(),
                                implicit_uses: Vec::new(),
                                implicit_defs: Vec::new(),
                                clobbers: Vec::new(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(5).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

        let mut ok_minmax = build_minmax(
            SelectedInstructionProvenance::default(),
            SelectedInstructionProvenance::default(),
        );
        fold_branchless_float_minmax_diamonds(&mut ok_minmax, &env);
        assert!(
            matches!(
                ok_minmax.blocks[0].terminator,
                SelectedTerminator::Jump { .. }
            ),
            "clean float min/max diamond should fold to Jump"
        );

        let mut obl_prov = SelectedInstructionProvenance::default();
        obl_prov.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(2).unwrap());
        let mut obl_cmp = build_minmax(obl_prov.clone(), SelectedInstructionProvenance::default());
        fold_branchless_float_minmax_diamonds(&mut obl_cmp, &env);
        assert!(
            matches!(
                obl_cmp.blocks[0].terminator,
                SelectedTerminator::ConditionalBranch { .. }
            ),
            "float compare with inlined_obligations must not fold"
        );

        let mut obl_br = build_minmax(SelectedInstructionProvenance::default(), obl_prov);
        fold_branchless_float_minmax_diamonds(&mut obl_br, &env);
        assert!(
            matches!(
                obl_br.blocks[0].terminator,
                SelectedTerminator::ConditionalBranch { .. }
            ),
            "conditional branch with inlined_obligations must not fold"
        );

        let mut unclaimed_work = SelectedInstructionProvenance::default();
        unclaimed_work.work.push(WorkSettlement {
            site: PsiProvenance::Operation(OperationId::new(7).unwrap()),
            units: 1,
        });
        let mut bad_work = build_minmax(unclaimed_work, SelectedInstructionProvenance::default());
        fold_branchless_float_minmax_diamonds(&mut bad_work, &env);
        assert!(
            matches!(
                bad_work.blocks[0].terminator,
                SelectedTerminator::ConditionalBranch { .. }
            ),
            "float compare with unclaimed work site must not fold"
        );
    }

    #[test]
    fn fold_edge_transfer_and_merge_blocks_guard_provenance_and_sinking() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use semantic_vocabulary::{ObligationId, OperationId};

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let gpr_class = copy_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let edge_copy_rows = EdgeCopyRows {
            copy_i64_row: copy_row,
            copy_i64_class: gpr_class,
            copy_128: None,
            copy_256: None,
            copy_512: None,
        };
        let edge1 = EdgeId::new(1).unwrap();
        let edge2 = EdgeId::new(2).unwrap();
        let make_jump = |id: u32, provenance: SelectedInstructionProvenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance,
        };
        let make_return = |id: u32| SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: keys.return_unit,
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: edge2,
        };

        // Helper for `fold_edge_transfer_chains` `FoldIntoA`: A -> E -> B with one binding `v1 <- v0`.
        let build_chain = |a_jump_prov: SelectedInstructionProvenance,
                           a_work: Vec<WorkSettlement>,
                           e_insts: Vec<SelectedInstruction>,
                           e_succ_work: Vec<WorkSettlement>| {
            SelectedFunction {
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
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr_class,
                            scalar_type: u64_ty,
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
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::BlockParameter {
                                source_value: ValueId::new(2).unwrap(),
                                block: SelectedBlockId(2),
                                parameter_index: 0,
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
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Jump {
                            instruction: make_jump(1, a_jump_prov),
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::EdgeTransferContinuation,
                                psi_edge: Some(edge1),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: a_work,
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::EdgeTransfer {
                            edge: edge1,
                            target: BlockId::new(2).unwrap(),
                        },
                        instructions: e_insts,
                        terminator: SelectedTerminator::Jump {
                            instruction: make_jump(2, SelectedInstructionProvenance::default()),
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(edge1),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: vec![SelectedValueBinding {
                                    semantic: ValueBinding {
                                        parameter: ValueId::new(2).unwrap(),
                                        argument: ValueId::new(1).unwrap(),
                                        scalar_type: u64_ty,
                                    },
                                    transport: SelectedValueTransport::Registers {
                                        argument: VirtualRegisterId(0),
                                        parameter: VirtualRegisterId(1),
                                    },
                                }],
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: e_succ_work,
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: Vec::new(),
                        terminator: make_return(3),
                    },
                ]
                .into(),
            }
        };

        let plain_e_copy = SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::CopyI64,
            constraint: keys.copy_i64,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Positive case: clean chain with edge work on A->E folds and preserves valid claimed work.
        let edge_work = vec![WorkSettlement {
            site: PsiProvenance::Edge(edge1),
            units: 1,
        }];
        let mut clean_chain = build_chain(
            SelectedInstructionProvenance::default(),
            edge_work.clone(),
            vec![plain_e_copy.clone()],
            Vec::new(),
        );
        fold_edge_transfer_chains(&mut clean_chain, &edge_copy_rows).unwrap();
        assert_eq!(clean_chain.blocks.len(), 1);
        assert!(
            clean_chain.blocks[0]
                .instructions
                .iter()
                .all(|inst| inst.provenance.work_settles_only_claimed_sites())
        );

        // Negative case 1: `e_succ.work` must not be silently dropped by `FoldIntoA`.
        let mut with_e_work = build_chain(
            SelectedInstructionProvenance::default(),
            Vec::new(),
            vec![plain_e_copy.clone()],
            edge_work.clone(),
        );
        fold_edge_transfer_chains(&mut with_e_work, &edge_copy_rows).unwrap();
        assert_eq!(
            with_e_work.blocks.len(),
            3,
            "FoldIntoA must not drop e_succ.work"
        );

        // Negative case 2: `a_jump` inlined obligation must not be silently dropped by `FoldIntoA`.
        let mut a_obl = SelectedInstructionProvenance::default();
        a_obl.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(3).unwrap());
        let mut with_a_obl = build_chain(a_obl, Vec::new(), vec![plain_e_copy.clone()], Vec::new());
        fold_edge_transfer_chains(&mut with_a_obl, &edge_copy_rows).unwrap();
        assert_eq!(
            with_a_obl.blocks.len(),
            3,
            "FoldIntoA must not drop a_jump inlined obligations"
        );

        // Negative case 3: `a_succ.work` must not sink across a barrier in `E`.
        let mut with_e_barrier = build_chain(
            SelectedInstructionProvenance::default(),
            edge_work.clone(),
            vec![SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::AtomicFence,
                constraint: keys.jump,
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            Vec::new(),
        );
        fold_edge_transfer_chains(&mut with_e_barrier, &edge_copy_rows).unwrap();
        assert_eq!(
            with_e_barrier.blocks.len(),
            3,
            "FoldIntoA must not sink a_succ.work across a barrier in E"
        );

        // Negative case 4: `a_succ.work` settling an unclaimed OperationId must not create invalid copy provenance.
        let mut with_op_work = build_chain(
            SelectedInstructionProvenance::default(),
            vec![WorkSettlement {
                site: PsiProvenance::Operation(OperationId::new(5).unwrap()),
                units: 1,
            }],
            vec![plain_e_copy],
            Vec::new(),
        );
        fold_edge_transfer_chains(&mut with_op_work, &edge_copy_rows).unwrap();
        assert_eq!(
            with_op_work.blocks.len(),
            3,
            "FoldIntoA must not attach unclaimed operation work onto edge copy"
        );

        // Helper for `merge_single_predecessor_blocks`: B0 -> B1 where B0->B1 carries work.
        let build_merge =
            |b1_insts: Vec<SelectedInstruction>,
             b1_settlement: Option<SelectedBoundarySettlement>| {
                SelectedFunction {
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
                        boundary_settlements: b1_settlement.into_iter().collect(),
                        structural_block_parameters: Vec::new(),
                        virtual_registers: Vec::new(),
                    }),
                    entry_block: SelectedBlockId(0),
                    blocks: vec![
                        SelectedBlock {
                            id: SelectedBlockId(0),
                            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                            instructions: Vec::new(),
                            terminator: SelectedTerminator::Jump {
                                instruction: make_jump(1, SelectedInstructionProvenance::default()),
                                successor: SelectedSuccessor {
                                    role: SelectedSuccessorRole::Semantic,
                                    psi_edge: Some(edge1),
                                    block: SelectedBlockId(1),
                                    source_target: BlockId::new(1).unwrap(),
                                    bindings: Vec::new(),
                                    structural_bindings: Vec::new(),
                                    structural_case: None,
                                    work: edge_work.clone(),
                                },
                            },
                        },
                        SelectedBlock {
                            id: SelectedBlockId(1),
                            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                            instructions: b1_insts,
                            terminator: make_return(2),
                        },
                    ]
                    .into(),
                }
            };

        // Positive case: pure B1 allows merging and sinks work onto Return.
        let mut merge_ok = build_merge(
            vec![SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::CopyI64,
                constraint: keys.copy_i64,
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            None,
        );
        merge_single_predecessor_blocks(&mut merge_ok);
        assert_eq!(merge_ok.blocks.len(), 1);

        // Negative case 5: B1 with a barrier blocks sinking B0's edge work onto B1's terminator.
        let mut merge_barrier = build_merge(
            vec![SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::AtomicFence,
                constraint: keys.jump,
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            None,
        );
        merge_single_predecessor_blocks(&mut merge_barrier);
        assert_eq!(
            merge_barrier.blocks.len(),
            2,
            "merge_single_predecessor_blocks must not sink work across a barrier"
        );

        // Negative case 6: B1 with a boundary settlement blocks sinking B0's edge work past it.
        let mut merge_settled = build_merge(
            Vec::new(),
            Some(SelectedBoundarySettlement {
                block: SelectedBlockId(1),
                instruction_index: 0,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: edge1,
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            }),
        );
        merge_single_predecessor_blocks(&mut merge_settled);
        assert_eq!(
            merge_settled.blocks.len(),
            2,
            "merge_single_predecessor_blocks must not sink work past a boundary settlement"
        );

        // Positive case 7: pure non-trapping instruction with a proved static obligation in B1
        // must NOT block sinking B0's edge work onto B1's terminator (preserves intra-block
        // vector fusion across merged inlined blocks).
        let mut pure_with_obl = SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::CopyI64,
            constraint: keys.copy_i64,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        };
        pure_with_obl
            .provenance
            .obligations
            .push(ObligationId::new(7).unwrap());
        let mut merge_pure_obl = build_merge(vec![pure_with_obl.clone()], None);
        merge_single_predecessor_blocks(&mut merge_pure_obl);
        assert_eq!(
            merge_pure_obl.blocks.len(),
            1,
            "pure non-trapping obligation-bearing instruction in B1 must allow work sinking"
        );
        assert!(
            merge_pure_obl.blocks[0].instructions[0]
                .provenance
                .has_any_obligations(),
            "B1 instruction obligation must be preserved"
        );
        let term_prov = &terminator_instruction(&merge_pure_obl.blocks[0].terminator).provenance;
        assert_eq!(term_prov.work.len(), 1);
        assert!(term_prov.work_settles_only_claimed_sites());

        // Negative case 8: B0 jump carrying an obligation must still refuse to cross an
        // obligation-bearing instruction in B1.
        let mut merge_obl_cross = build_merge(vec![pure_with_obl.clone()], None);
        if let SelectedTerminator::Jump { instruction, .. } =
            &mut merge_obl_cross.blocks[0].terminator
        {
            instruction
                .provenance
                .obligations
                .push(ObligationId::new(8).unwrap());
        }
        merge_single_predecessor_blocks(&mut merge_obl_cross);
        assert_eq!(
            merge_obl_cross.blocks.len(),
            2,
            "jump obligation must not cross an obligation-bearing instruction in B1"
        );

        // Positive case 9: `FoldIntoA` must also allow sinking `a_succ.work` past a pure
        // non-trapping obligation-bearing instruction in `E`.
        let mut fold_pure_obl = build_chain(
            SelectedInstructionProvenance::default(),
            edge_work.clone(),
            vec![pure_with_obl],
            Vec::new(),
        );
        fold_edge_transfer_chains(&mut fold_pure_obl, &edge_copy_rows).unwrap();
        assert_eq!(
            fold_pure_obl.blocks.len(),
            1,
            "FoldIntoA must allow sinking edge work past pure obligation-bearing instruction in E"
        );
        assert!(
            fold_pure_obl.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.provenance.has_any_obligations()),
            "E instruction obligation must be preserved after FoldIntoA"
        );
        assert!(
            fold_pure_obl.blocks[0]
                .instructions
                .iter()
                .any(|inst| !inst.provenance.work.is_empty()),
            "A->E edge work must be preserved on lowered copy after FoldIntoA"
        );
        assert!(
            fold_pure_obl.blocks[0]
                .instructions
                .iter()
                .all(|inst| inst.provenance.work_settles_only_claimed_sites())
        );
    }
}
