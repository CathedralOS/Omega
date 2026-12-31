use super::vector_promotion::ScratchArena;
use crate::selected_rewrites::successors::{terminator_successors, terminator_successors_mut};
// Support module for `call_inlining`: post-inlining CFG and peephole cleanups
// (edge-transfer chain folding, trivial jump threading, single-predecessor
// block merging, x86-64 float min/max diamond folding, and float-bit roundtrip
// cancellation).

use crate::selected_rewrites::structural_rewrites::{StructuralRewriteError, instruction_from_row};
use register_model::{RegisterClassId, RegisterInstructionConstraint};
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegisterOrigin,
    terminator_instruction,
};
use semantic_vocabulary::BlockId;

fn merge_provenance_and_work(
    dst: &mut SelectedInstructionProvenance,
    source_provenance: SelectedInstructionProvenance,
    edge_work: Vec<operation_evidence::provenance::WorkSettlement>,
) {
    let inlined_obligations = source_provenance.inlined_obligations();
    let source = &source_provenance;
    if source.is_empty() && inlined_obligations.is_empty() && edge_work.is_empty() {
        return;
    }
    if !inlined_obligations.is_empty() {
        dst.extend_inlined_obligations(inlined_obligations.iter().copied());
    }
    // Prepend absorbed predecessor operations ahead of `dst`'s own operations so
    // `dst.operations.last()` stays the instruction's owning operation (required
    // by Stage 14 text placement for `TailCall` `CallSiteOwner::Operation` and
    // matching `vector_promotion::cleanup::merge_provenance_into`).
    let mut prefix_ops = Vec::new();
    for operation in source.operations_slice().iter().copied() {
        if !dst.operations_slice().contains(&operation) && !prefix_ops.contains(&operation) {
            prefix_ops.push(operation);
        }
    }
    for value in source.values_slice().iter().copied() {
        if !dst.values_slice().contains(&value) {
            dst.extend_values([value]);
        }
    }
    for obl in source.obligations_slice().iter().copied() {
        if !dst.obligations_slice().contains(&obl) {
            dst.extend_obligations([obl]);
        }
    }
    let mut edges_changed = !source.edges_slice().is_empty();
    dst.extend_edges(source.edges_slice().iter().copied());
    for w in source.work_slice().iter().copied().chain(edge_work) {
        if w.units == 0 {
            continue;
        }
        match w.site {
            operation_evidence::provenance::PsiProvenance::Operation(operation) => {
                if !dst.operations_slice().contains(&operation) && !prefix_ops.contains(&operation)
                {
                    prefix_ops.push(operation);
                }
            }
            operation_evidence::provenance::PsiProvenance::Edge(edge) => {
                if !dst.edges_slice().contains(&edge) {
                    dst.push_edge(edge);
                    edges_changed = true;
                }
            }
        }
        dst.merge_work(w);
    }
    if !prefix_ops.is_empty() {
        prefix_ops.extend(dst.operations_slice().iter().copied());
        dst.set_operations(prefix_ops);
    }
    if edges_changed {
        dst.canonicalize_edges();
    }
}

fn instruction_blocks_work_sinking(instruction: &SelectedInstruction) -> bool {
    instruction.kind.is_call_or_barrier() || instruction.kind.effect().may_trap
}

fn instruction_blocks_obligation_motion(instruction: &SelectedInstruction) -> bool {
    instruction_blocks_work_sinking(instruction) || instruction.provenance.has_any_obligations()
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

#[derive(Default)]
pub(crate) struct CfgCleanupScratch {
    /// Threading can only remove instructions and successor payloads.
    pub(super) removed_body_or_bindings: bool,
    settlement_term_blocks: ScratchArena<(selected_instructions::SelectedBlockId, usize)>,
    block_param_pairs: ScratchArena<(u32, u32)>,
    bypasses: ScratchArena<(usize, usize)>,
    trivial_keys: ScratchArena<SelectedBlockId>,
    stack: ScratchArena<usize>,
    block_origin_memory_access_blocks: ScratchArena<semantic_vocabulary::BlockId>,

    index_by_id: StampMap<usize>,
    pred_counts: StampMap<usize>,
    removed: StampSet,
    bound: StampSet,
    settlement_blocks: StampSet,
    block_param_blocks: StampSet,
    trivial_next: StampMap<SelectedBlockId>,
    resolved: StampMap<(SelectedBlockId, BlockId)>,
    visited: StampSet,
    fallthrough_pred_counts: StampMap<usize>,
    fallthrough_next: StampMap<SelectedBlockId>,
    reachable: StampSet,
    claimed_blocks: StampSet,
    pending_folds: ScratchArena<(usize, usize, usize)>,
    fold_copies: ScratchArena<SelectedInstruction>,
}

/// Folds `A -> E -> B` into `A` when `A` jumps unconditionally to edge-transfer block `E`,
/// `E` has single predecessor `A`, and `B` is entered only from `E`. Turns `B`'s block
/// parameters into explicit copies (usually coalesced during allocation) and moves edge work
/// onto those copies. Also bypasses `E` directly to `B` when `B` has multiple predecessors
/// and `E` holds only register bindings with no instructions or work.
pub(crate) fn fold_edge_transfer_chains_with_scratch(
    function: &mut SelectedFunction,
    copy_rows: &EdgeCopyRows<'_>,
    scratch: &mut CfgCleanupScratch,
) -> Result<bool, StructuralRewriteError> {
    if !function
        .blocks
        .iter()
        .any(|block| matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. }))
    {
        return Ok(false);
    }
    let mut changed = false;
    let index_by_id = &mut scratch.index_by_id;
    let pred_counts = &mut scratch.pred_counts;
    let removed = &mut scratch.removed;
    let bound = &mut scratch.bound;
    let settlement_blocks = &mut scratch.settlement_blocks;
    let settlement_term_blocks = scratch.settlement_term_blocks.reset();
    settlement_blocks.clear();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
        settlement_term_blocks.push((settlement.block, settlement.instruction_index as usize));
    }
    // Pre-index `BlockParameter` vreg indices by target block once (this pass
    // never adds/removes `virtual_registers`), eliminating the O(B^2 * V) scan.
    let block_param_pairs = scratch.block_param_pairs.reset();
    for (index, register) in function.virtual_registers.iter().enumerate() {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            block_param_pairs.push((block.0, index as u32));
        }
    }
    if block_param_pairs.len() > 1 {
        block_param_pairs.sort_unstable_by_key(|&(block_id, _)| block_id);
    }
    let bypasses = scratch.bypasses.reset();
    let pending_folds = scratch.pending_folds.reset();
    let claimed_blocks = &mut scratch.claimed_blocks;
    let fold_copies = scratch.fold_copies.reset();
    let mut next_inst_id: Option<u32> = None;
    loop {
        index_by_id.clear();
        for (block_index, block) in function.blocks.iter().enumerate() {
            index_by_id.insert(block.id.0, block_index);
        }
        pred_counts.clear();
        pred_counts.prepare_len(function.blocks.len());
        for block in function.blocks.iter() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&dst) = index_by_id.get(succ.block.0) {
                    *pred_counts.get_or_insert_with(dst as u32, || 0) += 1;
                }
            }
        }
        bypasses.clear();
        pending_folds.clear();
        claimed_blocks.clear();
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
            if !a_jump.provenance.work_slice().is_empty()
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
                || pred_counts.get(e_idx as u32).copied().unwrap_or(0) != 1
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
                bypasses.push((a_idx, e_idx));
                continue;
            }
            if !bypasses.is_empty()
                || claimed_blocks.contains(a_idx as u32)
                || claimed_blocks.contains(e_idx as u32)
                || claimed_blocks.contains(b_idx as u32)
            {
                continue;
            }
            let has_register_binding = e_succ.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { .. }
                )
            });
            let a_has_terminator_settlement = settlement_blocks.contains(a.id.0)
                && settlement_term_blocks
                    .iter()
                    .any(|&(blk, inst_idx)| blk == a.id && inst_idx >= a.instructions.len());
            let a_work_sinks_across_e_barrier = !a_succ.work.is_empty()
                && e.instructions.iter().any(instruction_blocks_work_sinking);
            let a_work_all_claimed_by_edges = a_succ.work.iter().all(|settlement| {
                matches!(
                    settlement.site,
                    operation_evidence::provenance::PsiProvenance::Edge(edge)
                        if a_succ.psi_edge == Some(edge)
                            || e_succ.psi_edge == Some(edge)
                            || a_jump.provenance.edges_slice().contains(&edge)
                            || e_jump.provenance.edges_slice().contains(&edge)
                )
            });
            // Edge work attaches to the first parameter copy, so work needs at least one binding.
            if a_has_terminator_settlement
                || a_jump.provenance.has_any_obligations()
                || !a_jump.provenance.operations_slice().is_empty()
                || !a_jump.provenance.values_slice().is_empty()
                || !e_succ.work.is_empty()
                || !e_jump.provenance.work_slice().is_empty()
                || !e_jump.provenance.operations_slice().is_empty()
                || !e_jump.provenance.values_slice().is_empty()
                || e_jump.provenance.has_any_obligations()
                || a_work_sinks_across_e_barrier
                || !a_work_all_claimed_by_edges
                || ((!e_jump.provenance.edges_slice().is_empty()
                    || !a_jump.provenance.edges_slice().is_empty())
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
                || pred_counts.get(b_idx as u32).copied().unwrap_or(0) != 1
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
            let missing_parameter = if duplicate_parameter || has_parallel_binding_hazard {
                true
            } else {
                let start = block_param_pairs.partition_point(|&(blk, _)| blk < b.id.0);
                block_param_pairs[start..]
                    .iter()
                    .take_while(|&&(blk, _)| blk == b.id.0)
                    .any(|&(_, param_idx)| !bound.contains(param_idx))
            };
            if missing_parameter {
                continue;
            }
            claimed_blocks.insert(a_idx as u32);
            claimed_blocks.insert(e_idx as u32);
            claimed_blocks.insert(b_idx as u32);
            pending_folds.push((a_idx, e_idx, b_idx));
        }
        if !bypasses.is_empty() {
            removed.clear();
            for &(a_idx, e_idx) in bypasses.iter() {
                let (e_provenance, mut new_succ) =
                    let_else_jump(&function.blocks[e_idx].terminator);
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
                removed.insert(e_idx as u32);
            }
            remove_blocks(&mut function.blocks, removed);
            changed = true;
            continue;
        }
        if pending_folds.is_empty() {
            return Ok(changed);
        }
        changed = true;
        let mut next_copy_id = *next_inst_id.get_or_insert_with(|| {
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
        removed.clear();
        for &(a_idx, e_idx, b_idx) in pending_folds.iter() {
            let a_id = function.blocks[a_idx].id;
            let b_id = function.blocks[b_idx].id;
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
                    instruction.provenance.edges_slice().to_vec(),
                )
            };
            let (e_provenance, e_succ) = let_else_jump(&function.blocks[e_idx].terminator);
            let e_inlined_machine = e_provenance.inlined_machine();
            let e_inlined_call_chain = e_provenance.inlined_call_chain().to_vec();
            let (e_edge, bindings) = (e_succ.psi_edge, e_succ.bindings);
            let e_instructions = std::mem::take(&mut function.blocks[e_idx].instructions);
            fold_copies.clear();
            let mut pending_work = Some(a_work);
            let mut combined_jump_edges = a_jump_edges;
            combined_jump_edges.extend(e_provenance.edges_slice().iter().copied());
            let mut pending_e_edges = Some(combined_jump_edges);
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
                    provenance.extend_edges(a_edge);
                    for settlement in work {
                        provenance.merge_work(settlement);
                    }
                }
                if let Some(extra_edges) = pending_e_edges.take() {
                    provenance.extend_edges(extra_edges);
                }
                provenance.extend_edges(e_edge);
                provenance.canonicalize_edges();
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
                fold_copies.push(instruction_from_row(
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
            debug_assert!(pending_work.is_none_or(|work| work.is_empty()));
            let a_len = (function.blocks[a_idx].instructions.len()
                + e_instructions.len()
                + fold_copies.len()) as u32;
            let b_instructions = std::mem::take(&mut function.blocks[b_idx].instructions);
            let mut b_terminator = function.blocks[b_idx].terminator.clone();
            if let Some(extra_edges) = pending_e_edges.take().filter(|edges| !edges.is_empty())
                && let SelectedTerminator::Jump { instruction, .. } = &mut b_terminator
            {
                let mut edges = extra_edges;
                edges.extend(instruction.provenance.edges_slice().iter().copied());
                edges.sort();
                edges.dedup();
                instruction.provenance.set_edges(edges);
            }
            let a_block = &mut function.blocks[a_idx];
            a_block.instructions.extend(e_instructions);
            a_block.instructions.append(fold_copies);
            a_block.instructions.extend(b_instructions);
            a_block.terminator = b_terminator;
            if settlement_blocks.contains(b_id.0) {
                for settlement in &mut function.boundary_settlements {
                    if settlement.block == b_id {
                        settlement.block = a_id;
                        settlement.instruction_index += a_len;
                        settlement_blocks.insert(a_id.0);
                    }
                }
            }
            removed.insert(e_idx as u32);
            removed.insert(b_idx as u32);
        }
        next_inst_id = Some(next_copy_id);
        remove_blocks(&mut function.blocks, removed);
    }
}

/// Removes blocks marked in `removed` in place while keeping surviving `Arc<BlockEntry>` intact.
fn remove_blocks(blocks: &mut SelectedBlocks, removed: &StampSet) {
    blocks.retain_indexed(|index, _| !removed.contains(index as u32));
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
    let mut scratch = CfgCleanupScratch::default();
    thread_trivial_jump_blocks_with_scratch(function, &mut scratch)
}

pub(crate) fn thread_trivial_jump_blocks_with_scratch(
    function: &mut SelectedFunction,
    scratch: &mut CfgCleanupScratch,
) -> bool {
    scratch.removed_body_or_bindings = false;
    if function.blocks.len() <= 1 {
        return false;
    }
    let mut changed = false;
    let block_param_blocks = &mut scratch.block_param_blocks;
    block_param_blocks.clear();
    for register in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            block_param_blocks.insert(block.0);
        }
    }
    let settlement_blocks = &mut scratch.settlement_blocks;
    settlement_blocks.clear();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
    }
    let by_id = &mut scratch.index_by_id;
    let trivial_next = &mut scratch.trivial_next;
    let trivial_keys = scratch.trivial_keys.reset();
    let resolved = &mut scratch.resolved;
    let visited = &mut scratch.visited;
    let fallthrough_pred_counts = &mut scratch.fallthrough_pred_counts;
    let fallthrough_next = &mut scratch.fallthrough_next;
    let reachable = &mut scratch.reachable;
    let stack = scratch.stack.reset();
    let removed = &mut scratch.removed;
    loop {
        by_id.clear();
        for (block_index, b) in function.blocks.iter().enumerate() {
            by_id.insert(b.id.0, block_index);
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
                || !j_inst.provenance.work_slice().is_empty()
                || !j_inst.provenance.edges_slice().is_empty()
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
        for &start in trivial_keys.iter() {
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
            let successors = terminator_successors_mut(&mut block.terminator);
            let total_succs = successors.len();
            for (ord, edge) in successors.into_iter().enumerate() {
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
                scratch.removed_body_or_bindings |= !edge.bindings.is_empty();
                edge.bindings.clear();
                step_changed = true;
            }
        }
        if !step_changed {
            break;
        }
        // Prune blocks now unreachable from `entry_block`.
        by_id.clear();
        for (block_index, b) in function.blocks.iter().enumerate() {
            by_id.insert(b.id.0, block_index);
        }
        reachable.clear();
        if let Some(&entry_idx) = by_id.get(function.entry_block.0) {
            stack.clear();
            stack.push(entry_idx);
            reachable.insert(entry_idx as u32);
            while let Some(idx) = stack.pop() {
                for succ in terminator_successors(&function.blocks[idx].terminator) {
                    if let Some(&next) = by_id.get(succ.block.0)
                        && reachable.insert(next as u32)
                    {
                        stack.push(next);
                    }
                }
            }
            removed.clear();
            let mut any_removed = false;
            for (idx, block) in function.blocks.iter().enumerate() {
                let is_dead =
                    !reachable.contains(idx as u32) && !settlement_blocks.contains(block.id.0);
                if is_dead {
                    scratch.removed_body_or_bindings |= !block.instructions.is_empty()
                        || terminator_successors(&block.terminator)
                            .into_iter()
                            .any(|edge| {
                                !edge.bindings.is_empty()
                                    || !edge.structural_bindings.is_empty()
                                    || edge.structural_case.is_some()
                            });
                    any_removed = true;
                    removed.insert(idx as u32);
                }
            }
            if any_removed {
                remove_blocks(&mut function.blocks, removed);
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
    let mut scratch = CfgCleanupScratch::default();
    merge_single_predecessor_blocks_with_scratch(function, &mut scratch);
}

pub(crate) fn merge_single_predecessor_blocks_with_scratch(
    function: &mut SelectedFunction,
    scratch: &mut CfgCleanupScratch,
) -> bool {
    if function.blocks.len() <= 1 {
        return false;
    }
    let mut merged_any = false;

    let block_param_blocks = &mut scratch.block_param_blocks;
    block_param_blocks.clear();
    for register in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            block_param_blocks.insert(block.0);
        }
    }
    let settlement_blocks = &mut scratch.settlement_blocks;
    settlement_blocks.clear();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
    }
    // Only Stage 09's `StructuralBlockParameter` view descriptors and `NormalizedForeignCall`
    // results match `SelectedMemoryAccessOrigin::Block(owner)` against `block.source_block()`.
    let block_origin_memory_access_blocks = scratch.block_origin_memory_access_blocks.reset();
    for access in &function.memory_accesses {
        if let (
            selected_instructions::SelectedMemoryAccessOrigin::Block(owner),
            selected_instructions::SelectedMemoryAccessRole::AddressLocal {
                slot:
                    selected_instructions::LocalStorageSlotId::StructuralBlockParameter { .. }
                    | selected_instructions::LocalStorageSlotId::StructuralParameter { .. }
                    | selected_instructions::LocalStorageSlotId::Structural { .. }
                    | selected_instructions::LocalStorageSlotId::Inlined { .. },
            },
        ) = (access.origin, access.role)
        {
            block_origin_memory_access_blocks.push(owner);
        }
    }
    if block_origin_memory_access_blocks.len() > 1 {
        if !block_origin_memory_access_blocks.is_sorted() {
            block_origin_memory_access_blocks.sort_unstable();
        }
        block_origin_memory_access_blocks.dedup();
    }

    // Merge intra-source-block chains first so multi-block inlined `OperationContinuation`
    // regions collapse to their enclosing `Semantic` terminator before cross-source merging.
    let index_by_id = &mut scratch.index_by_id;
    let fallthrough_next = &mut scratch.fallthrough_next;
    let removed = &mut scratch.removed;
    let pred_counts = &mut scratch.pred_counts;
    for same_source_only in [true, false] {
        removed.clear();
        let mut any_removed = false;
        index_by_id.clear();
        fallthrough_next.clear();
        let mut fallthrough_edges = 0usize;
        for (block_index, b) in function.blocks.iter().enumerate() {
            index_by_id.insert(b.id.0, block_index);
            if let Some(target) = conditional_fallthrough(&b.terminator)
                && fallthrough_next.insert(b.id.0, target).is_none()
            {
                fallthrough_edges += 1;
            }
        }
        pred_counts.clear();
        pred_counts.prepare_len(function.blocks.len());
        for block in function.blocks.iter() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&dst) = index_by_id.get(succ.block.0) {
                    *pred_counts.get_or_insert_with(dst as u32, || 0) += 1;
                }
            }
        }

        for b1_idx in 0..function.blocks.len() {
            if removed.contains(b1_idx as u32) {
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
                    if b1_idx == b2_idx || removed.contains(b2_idx as u32) {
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
                    let has_work_or_edge_payload = !jump_inst.provenance.work_slice().is_empty()
                        || !jump_inst.provenance.edges_slice().is_empty()
                        || jump_inst.provenance.has_any_obligations()
                        || !successor.work.is_empty();
                    let has_work_to_sink =
                        !jump_inst.provenance.work_slice().is_empty() || !successor.work.is_empty();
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
                        || pred_counts.get(b2_idx as u32).copied().unwrap_or(0) != 1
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

                let mut b2_instructions = std::mem::take(&mut function.blocks[b2_idx].instructions);
                let mut b2_terminator = function.blocks[b2_idx].terminator.clone();
                let mut b1_jump_prov = b1_jump_prov;
                let b2_is_conditional_branch = matches!(
                    b2_terminator,
                    SelectedTerminator::ConditionalBranch { .. }
                        | SelectedTerminator::ConditionalBranchZero { .. }
                        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                );
                // Keep merged jump obligations off conditional-branch terminators
                // whenever a surviving non-flag-setter host instruction exists (mirroring
                // DCE provenance transfer), so downstream `if_convert` is not blocked
                // from converting inlined scalar diamonds.
                if b2_is_conditional_branch && b1_jump_prov.has_any_obligations() {
                    let has_foreign = function.blocks[b1_idx]
                        .instructions
                        .iter()
                        .chain(b2_instructions.iter())
                        .any(|inst| {
                            matches!(
                                inst.kind,
                                SelectedInstructionKind::NormalizedForeignCall { .. }
                            )
                        });
                    let is_safe_host = |inst: &SelectedInstruction| {
                        !inst.kind.is_call_or_barrier()
                            && !matches!(
                                inst.kind,
                                SelectedInstructionKind::NormalizedForeignCall { .. }
                                    | SelectedInstructionKind::FrameAddress { .. }
                            )
                            && !inst.kind.is_pure_flag_setter()
                    };
                    if !has_foreign
                        && let Some(host) = function.blocks[b1_idx]
                            .instructions
                            .iter_mut()
                            .rev()
                            .find(|inst| is_safe_host(inst))
                            .or_else(|| {
                                b2_instructions
                                    .iter_mut()
                                    .rev()
                                    .find(|inst| is_safe_host(inst))
                            })
                    {
                        for obl in b1_jump_prov.obligations_slice().iter().copied() {
                            if !host.provenance.obligations_slice().contains(&obl) {
                                host.provenance.push_obligation(obl);
                            }
                        }
                        if !b1_jump_prov.inlined_obligations().is_empty() {
                            host.provenance.extend_inlined_obligations(
                                b1_jump_prov.inlined_obligations().iter().copied(),
                            );
                        }
                        b1_jump_prov.clear_obligations();
                        b1_jump_prov.clear_inlined_obligations();
                    }
                }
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
                removed.insert(b2_idx as u32);
                any_removed = true;
            }
        }

        if any_removed {
            remove_blocks(&mut function.blocks, removed);
            merged_any = true;
        }
    }
    merged_any
}

#[cfg(test)]
mod provenance_tests {
    use super::*;
    use semantic_vocabulary::OperationId;

    #[test]
    fn absorbed_operations_precede_the_call_owner_even_with_larger_ids() {
        let owner = OperationId::new(1).unwrap();
        let absorbed = OperationId::new(9).unwrap();
        let mut evidence = SelectedInstructionProvenance::from_operation(owner);
        merge_provenance_and_work(
            &mut evidence,
            SelectedInstructionProvenance::from_operation(absorbed),
            Vec::new(),
        );
        assert_eq!(evidence.operations_slice(), [absorbed, owner]);
    }
}
