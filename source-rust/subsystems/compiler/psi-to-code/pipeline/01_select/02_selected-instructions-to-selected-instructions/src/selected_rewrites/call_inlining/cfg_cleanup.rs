// Support module for `call_inlining`: post-inlining CFG and peephole cleanups
// (edge-transfer chain folding, trivial jump threading, single-predecessor
// block merging, x86-64 float min/max diamond folding, and float-bit roundtrip
// cancellation).

use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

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
                || pred_counts[e_idx] != 1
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
            // Edge work attaches to the first parameter copy, so work needs at least one binding.
            if !e_jump.provenance.work.is_empty()
                || e_jump.provenance.has_any_obligations()
                || (!e_jump.provenance.edges.is_empty()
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
            // Require the edge to bind every parameter of `B`.
            bound.clear();
            for binding in &e_succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    parameter, ..
                } = binding.transport
                {
                    bound.insert(parameter.0);
                }
            }
            if function.virtual_registers.iter().enumerate().any(|(index, reg)| {
                matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { block, .. } if block == b.id)
                    && !bound.contains(index as u32)
            }) {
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
        let (a_edge, a_work) = {
            let SelectedTerminator::Jump { successor, .. } = &function.blocks[a_idx].terminator
            else {
                unreachable!("checked above")
            };
            (successor.psi_edge, successor.work.clone())
        };
        let (e_provenance, e_succ) = let_else_jump(&function.blocks[e_idx].terminator);
        let e_inlined_machine = e_provenance.inlined_machine();
        let e_inlined_call_chain = e_provenance.inlined_call_chain().to_vec();
        let (e_edge, bindings) = (e_succ.psi_edge, e_succ.bindings);
        let e_instructions = std::mem::take(&mut function.blocks[e_idx].instructions);
        let mut copies = Vec::with_capacity(bindings.len());
        let mut pending_work = Some(a_work);
        let mut pending_e_edges = Some(e_provenance.into_data().edges);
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
                provenance.work = work;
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
            for &is_reachable in &reachable {
                let is_dead = !is_reachable;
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
                }
            }
            for op in &terminator_instruction(&b.terminator).operands {
                *use_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
            }
            for succ in terminator_successors(&b.terminator) {
                successor_registers(succ, |role, reg| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) {
                        *use_counts.get_or_insert_with(reg.0, || 0) += 1;
                    }
                });
            }
        }

        let mut matched: Option<(
            usize,
            Vec<usize>,
            selected_instructions::IeeeFloatArithmeticForm,
            VirtualRegisterId,
            VirtualRegisterId,
            usize,
            VirtualRegisterId,
            selected_instructions::SelectedSuccessor,
            SelectedInstructionId,
            usize,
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
                if pred_counts[cur] != 1 || settlement_blocks.contains(function.blocks[cur].id.0) {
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
                            || inst
                                .operands
                                .iter()
                                .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                            || !inst.provenance.obligations.is_empty()
                            || origin_index.has_other(inst.id, inst.operands[1].virtual_register)
                        {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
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
                if !j_inst.provenance.obligations.is_empty()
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
                    return Some((chain, successor, copy_map));
                }
                if successor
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
                        && mat_inst.provenance.obligations.is_empty()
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
                || !cmp_inst.provenance.obligations.is_empty()
                || !cmpz_inst.provenance.edges.is_empty()
                || !cmpz_inst.provenance.obligations.is_empty()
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
            if t_succ.block != f_succ.block
                || t_succ.source_target != f_succ.source_target
                || t_succ.bindings.len() != f_succ.bindings.len()
                || work_units(&t_succ.work) != work_units(&f_succ.work)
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
            if param_vreg != f_param_vreg {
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
            merged_work.extend(merged_succ.work);
            merged_succ.work = merged_work;
            let minmax_form = selected_instructions::IeeeFloatArithmeticForm {
                operation: minmax_op,
                format: form.format,
            };
            let mut dead_blocks = t_chain;
            dead_blocks.extend(f_chain);
            matched = Some((
                c_idx,
                dead_blocks,
                minmax_form,
                op0,
                op1,
                diff_idx,
                param_vreg,
                merged_succ,
                br_inst.id,
                pop_count,
            ));
            break;
        }

        let Some((
            c_idx,
            dead_blocks,
            minmax_form,
            op0,
            op1,
            diff_idx,
            param_vreg,
            mut merged_succ,
            br_inst_id,
            pop_count,
        )) = matched
        else {
            break;
        };

        let mut popped = Vec::with_capacity(pop_count);
        for _ in 0..pop_count {
            popped.push(function.blocks[c_idx].instructions.pop().unwrap());
        }
        let cmp_inst = popped.pop().unwrap();
        let mut combined_prov = cmp_inst.provenance;
        for extra in popped.into_iter().rev() {
            combined_prov
                .operations
                .extend(extra.provenance.operations.iter().copied());
            combined_prov
                .work
                .extend(extra.provenance.work.iter().cloned());
        }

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

        let mut jump_prov = terminator_instruction(&function.blocks[c_idx].terminator)
            .provenance
            .clone();
        for &dead_idx in &dead_blocks {
            let dp = terminator_instruction(&function.blocks[dead_idx].terminator)
                .provenance
                .clone();
            jump_prov.operations.extend(dp.operations.iter().copied());
            jump_prov.work.extend(dp.work.iter().cloned());
        }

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
        for &dead_idx in &dead_blocks {
            removed[dead_idx] = true;
        }
        remove_blocks(&mut function.blocks, &removed);
        any_changed = true;
    }
    any_changed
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
    // Hoist loop-invariant `reg_class`, `origin_index`, and initial `def_counts`
    // (updated incrementally when dead transfers are deleted) outside the round loop.
    let mut def_counts: StampMap<usize> = StampMap::new();
    let mut reg_class: StampMap<RegisterClassId> = StampMap::new();
    let origin_index = OriginInstructionIndex::from_function(function);
    for reg in &function.virtual_registers {
        reg_class.insert(reg.id.0, reg.class);
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            *def_counts.get_or_insert_with(reg.id.0, || 0) += 1;
        }
    }
    for block in &function.blocks {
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

    let mut aliases: StampMap<VirtualRegisterId> = StampMap::new();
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
            for inst in &block.instructions {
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
                        if let Some(&f) = f32_to_bits.get(src.0) {
                            f32_to_bits.insert(dst.0, f);
                        }
                        if let Some(&f) = f64_to_bits.get(src.0) {
                            f64_to_bits.insert(dst.0, f);
                        }
                    }
                    SelectedInstructionKind::Float32ToBits => {
                        if let Some(&g_orig) = bits_to_f32.get(src.0)
                            && reg_class.get(g_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(dst.0, g_orig);
                            any_alias = true;
                        } else {
                            f32_to_bits.insert(dst.0, src);
                        }
                    }
                    SelectedInstructionKind::BitsToFloat32 => {
                        if let Some(&f_orig) = f32_to_bits.get(src.0)
                            && reg_class.get(f_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(dst.0, f_orig);
                            any_alias = true;
                        } else {
                            bits_to_f32.insert(dst.0, src);
                        }
                    }
                    SelectedInstructionKind::Float64ToBits => {
                        if let Some(&g_orig) = bits_to_f64.get(src.0)
                            && reg_class.get(g_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(dst.0, g_orig);
                            any_alias = true;
                        } else {
                            f64_to_bits.insert(dst.0, src);
                        }
                    }
                    SelectedInstructionKind::BitsToFloat64 => {
                        if let Some(&f_orig) = f64_to_bits.get(src.0)
                            && reg_class.get(f_orig.0) == reg_class.get(dst.0)
                        {
                            aliases.insert(dst.0, f_orig);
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

        let resolve = |mut v: VirtualRegisterId| -> VirtualRegisterId {
            for _ in 0..32 {
                if let Some(&next) = aliases.get(v.0) {
                    if next == v {
                        break;
                    }
                    v = next;
                } else {
                    break;
                }
            }
            v
        };

        // Fused pass: rewrite untied `Use` operands through `aliases` while
        // collecting post-rewrite `used` virtual registers in a single walk of the CFG.
        used.clear();
        let mut changed = false;
        for block in &mut function.blocks {
            for inst in &mut block.instructions {
                for op in &mut inst.operands {
                    match op.access {
                        RegisterOperandAccess::Use => {
                            if op.tied_to.is_none() {
                                let r = resolve(op.virtual_register);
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
                            let r = resolve(op.virtual_register);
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
                        let r = resolve(*argument);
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
                    && inst.provenance.obligations.is_empty()
                    && inst.provenance.work.is_empty()
                    && inst.provenance.edges.is_empty();
                let is_dead_xfer = is_xfer
                    && inst.operands.len() == 2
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
                        target_vocabulary::CompilerBuiltinExecution::ZeroedRun,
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
}
