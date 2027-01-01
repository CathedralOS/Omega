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

#[derive(Clone, Copy)]
struct CorrelatedDispatchTarget {
    condition: selected_instructions::VirtualRegisterId,
    when_nonzero: SelectedBlockId,
    when_nonzero_source: BlockId,
    when_zero: SelectedBlockId,
    when_zero_source: BlockId,
}

#[derive(Clone, Copy, Default)]
struct CorrelatedFactSet {
    entries: [Option<(selected_instructions::VirtualRegisterId, bool)>; 4],
}

impl CorrelatedFactSet {
    fn insert(&mut self, register: selected_instructions::VirtualRegisterId, is_nonzero: bool) {
        for slot in &mut self.entries {
            match *slot {
                Some((existing_register, _)) if existing_register == register => return,
                None => {
                    *slot = Some((register, is_nonzero));
                    return;
                }
                Some(_) => {}
            }
        }
    }

    fn lookup(&self, register: selected_instructions::VirtualRegisterId) -> Option<bool> {
        self.entries
            .iter()
            .flatten()
            .find_map(|&(entry_register, is_nonzero)| {
                (entry_register == register).then_some(is_nonzero)
            })
    }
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

    block_param_vregs: StampSet,
    mem_access_insts: StampSet,
    def_counts: StampMap<u32>,
    bool_vregs: StampSet,
    dispatch_blocks: StampMap<CorrelatedDispatchTarget>,
    fallthrough_pred_owner: StampMap<SelectedBlockId>,
    unique_pred: ScratchArena<
        Option<(
            usize,
            Option<(selected_instructions::VirtualRegisterId, bool)>,
        )>,
    >,
    block_facts: ScratchArena<CorrelatedFactSet>,
    planned_retargets: ScratchArena<(
        usize,
        usize,
        SelectedBlockId,
        SelectedBlockId,
        BlockId,
        bool,
    )>,
    remaining_preds: StampMap<usize>,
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

fn is_materialize_boolean_kind(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

fn is_integer_zero_immediate(immediate: selected_instructions::SelectedInt64Immediate) -> bool {
    matches!(
        immediate.into_integer_value(),
        semantic_vocabulary::IntegerValue::Unsigned(0)
            | semantic_vocabulary::IntegerValue::Signed(0)
    )
}

fn is_integer_one_immediate(immediate: selected_instructions::SelectedInt64Immediate) -> bool {
    matches!(
        immediate.into_integer_value(),
        semantic_vocabulary::IntegerValue::Unsigned(1)
            | semantic_vocabulary::IntegerValue::Signed(1)
    )
}

fn is_conditional_branch_terminator(terminator: &SelectedTerminator) -> bool {
    matches!(
        terminator,
        SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    )
}

fn last_flag_writer_compare_condition(
    instructions: &[SelectedInstruction],
    flag_units: &[register_model::RegisterUnitId],
    def_counts: &StampMap<u32>,
    block_param_vregs: &StampSet,
    bool_vregs: &StampSet,
) -> Option<(selected_instructions::VirtualRegisterId, bool)> {
    if flag_units.is_empty() {
        return None;
    }
    for instruction in instructions.iter().rev() {
        let writes_flags = instruction
            .implicit_defs
            .iter()
            .any(|unit| flag_units.contains(unit))
            || instruction
                .clobbers
                .iter()
                .any(|unit| flag_units.contains(unit));
        if !writes_flags {
            continue;
        }
        if (instruction.kind == SelectedInstructionKind::CompareI64Zero
            || matches!(
                instruction.kind,
                SelectedInstructionKind::CompareI64Immediate { immediate }
                    if is_integer_zero_immediate(immediate)
            ))
            && instruction.operands.len() == 1
        {
            let condition = instruction.operands[0].virtual_register;
            if def_counts.get(condition.0).copied().unwrap_or(0) <= 1
                && !block_param_vregs.contains(condition.0)
            {
                return Some((condition, false));
            }
            return None;
        }
        if let SelectedInstructionKind::CompareI64Immediate { immediate } = instruction.kind
            && instruction.operands.len() == 1
            && is_integer_one_immediate(immediate)
        {
            let condition = instruction.operands[0].virtual_register;
            if bool_vregs.contains(condition.0) {
                return Some((condition, true));
            }
            return None;
        }
        return None;
    }
    None
}

/// Returns `(condition_vreg, ord0_means_nonzero)` when successor 0 and successor 1
/// of `block` partition `condition_vreg != 0` vs `condition_vreg == 0`.
fn conditional_branch_condition(
    block: &selected_instructions::SelectedBlock,
    flag_units: &[register_model::RegisterUnitId],
    def_counts: &StampMap<u32>,
    block_param_vregs: &StampSet,
    bool_vregs: &StampSet,
) -> Option<(selected_instructions::VirtualRegisterId, bool)> {
    match &block.terminator {
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => {
            if when_nonzero.block == when_zero.block {
                return None;
            }
            if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                && instruction.operands.len() == 1
            {
                let condition = instruction.operands[0].virtual_register;
                if def_counts.get(condition.0).copied().unwrap_or(0) <= 1
                    && !block_param_vregs.contains(condition.0)
                {
                    return Some((condition, true));
                }
                return None;
            }
            if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero {
                let (condition, compare_is_eq_one) = last_flag_writer_compare_condition(
                    &block.instructions,
                    flag_units,
                    def_counts,
                    block_param_vregs,
                    bool_vregs,
                )?;
                return Some((condition, !compare_is_eq_one));
            }
            None
        }
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => {
            if when_zero.block == when_nonzero.block {
                return None;
            }
            if instruction.kind == SelectedInstructionKind::ConditionalBranchZero {
                let (condition, compare_is_eq_one) = last_flag_writer_compare_condition(
                    &block.instructions,
                    flag_units,
                    def_counts,
                    block_param_vregs,
                    bool_vregs,
                )?;
                return Some((condition, compare_is_eq_one));
            }
            None
        }
        SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Jump { .. }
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

/// Threads `Semantic` edges past trivial single-condition boolean-dispatch blocks
/// when the tested single-definition condition is already known zero or non-zero
/// along the incoming path (e.g., short-circuit `cond && check` whose exit block
/// re-tests `cond`), respecting Stage 12 fallthrough constraints and pruning
/// blocks rendered unreachable.
#[cfg(test)]
pub(crate) fn thread_correlated_boolean_branches(
    function: &mut SelectedFunction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> bool {
    let mut scratch = CfgCleanupScratch::default();
    thread_correlated_boolean_branches_with_scratch(function, environment, &mut scratch)
}

pub(crate) fn thread_correlated_boolean_branches_with_scratch(
    function: &mut SelectedFunction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    scratch: &mut CfgCleanupScratch,
) -> bool {
    if function.blocks.len() <= 2 {
        return false;
    }
    let flag_units = environment
        .constraint(environment.selected_keys().compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);

    let block_param_blocks = &mut scratch.block_param_blocks;
    let block_param_vregs = &mut scratch.block_param_vregs;
    block_param_blocks.clear();
    block_param_vregs.clear();
    for register in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            block_param_blocks.insert(block.0);
            block_param_vregs.insert(register.id.0);
        }
    }
    let settlement_blocks = &mut scratch.settlement_blocks;
    settlement_blocks.clear();
    for settlement in &function.boundary_settlements {
        settlement_blocks.insert(settlement.block.0);
    }
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let def_counts = &mut scratch.def_counts;
    def_counts.clear();
    for block in &function.blocks {
        for instruction in &block.instructions {
            for operand in &instruction.operands {
                if matches!(
                    operand.access,
                    register_model::RegisterOperandAccess::Def
                        | register_model::RegisterOperandAccess::UseDef
                ) {
                    *def_counts.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
                }
            }
        }
        for operand in &terminator_instruction(&block.terminator).operands {
            if matches!(
                operand.access,
                register_model::RegisterOperandAccess::Def
                    | register_model::RegisterOperandAccess::UseDef
            ) {
                *def_counts.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
            }
        }
    }
    let bool_vregs = &mut scratch.bool_vregs;
    bool_vregs.clear();
    for block in &function.blocks {
        for instruction in &block.instructions {
            if is_materialize_boolean_kind(&instruction.kind) && instruction.operands.len() == 1 {
                let destination = instruction.operands[0].virtual_register;
                if def_counts.get(destination.0).copied().unwrap_or(0) == 1
                    && !block_param_vregs.contains(destination.0)
                {
                    bool_vregs.insert(destination.0);
                }
            }
        }
    }

    let by_id = &mut scratch.index_by_id;
    let pred_counts = &mut scratch.pred_counts;
    let dispatch_blocks = &mut scratch.dispatch_blocks;
    let fallthrough_pred_counts = &mut scratch.fallthrough_pred_counts;
    let fallthrough_pred_owner = &mut scratch.fallthrough_pred_owner;
    let fallthrough_next = &mut scratch.fallthrough_next;
    let remaining_preds = &mut scratch.remaining_preds;
    let reachable = &mut scratch.reachable;
    let removed = &mut scratch.removed;
    let stack = scratch.stack.reset();
    let unique_pred = scratch.unique_pred.reset();
    let block_facts = scratch.block_facts.reset();
    let planned_retargets = scratch.planned_retargets.reset();

    let mut changed = false;
    for _round in 0..8 {
        let block_count = function.blocks.len();
        by_id.clear();
        for (block_index, block) in function.blocks.iter().enumerate() {
            by_id.insert(block.id.0, block_index);
        }

        dispatch_blocks.clear();
        let mut dispatch_count = 0usize;
        for block in &function.blocks {
            if block.id == function.entry_block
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
            let (condition, when_nonzero, when_zero, term_instruction) = match &block.terminator {
                SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero,
                    when_zero,
                } if block.instructions.is_empty()
                    && instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                    && instruction.operands.len() == 1 =>
                {
                    let condition = instruction.operands[0].virtual_register;
                    if def_counts.get(condition.0).copied().unwrap_or(0) > 1
                        || block_param_vregs.contains(condition.0)
                    {
                        continue;
                    }
                    (condition, when_nonzero, when_zero, instruction)
                }
                SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero,
                    when_zero,
                } if block.instructions.len() == 1
                    && instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero =>
                {
                    let compare = &block.instructions[0];
                    if !compare.provenance.work_slice().is_empty()
                        || !compare.provenance.edges_slice().is_empty()
                        || compare.provenance.has_any_obligations()
                        || mem_access_insts.contains(compare.id.0)
                    {
                        continue;
                    }
                    if (compare.kind == SelectedInstructionKind::CompareI64Zero
                        || matches!(
                            compare.kind,
                            SelectedInstructionKind::CompareI64Immediate { immediate }
                                if is_integer_zero_immediate(immediate)
                        ))
                        && compare.operands.len() == 1
                    {
                        let condition = compare.operands[0].virtual_register;
                        if def_counts.get(condition.0).copied().unwrap_or(0) > 1
                            || block_param_vregs.contains(condition.0)
                        {
                            continue;
                        }
                        (condition, when_nonzero, when_zero, instruction)
                    } else if let SelectedInstructionKind::CompareI64Immediate { immediate } =
                        compare.kind
                        && compare.operands.len() == 1
                        && is_integer_one_immediate(immediate)
                        && bool_vregs.contains(compare.operands[0].virtual_register.0)
                    {
                        let condition = compare.operands[0].virtual_register;
                        (condition, when_zero, when_nonzero, instruction)
                    } else {
                        continue;
                    }
                }
                SelectedTerminator::ConditionalBranchZero {
                    instruction,
                    when_zero,
                    when_nonzero,
                } if block.instructions.len() == 1
                    && instruction.kind == SelectedInstructionKind::ConditionalBranchZero =>
                {
                    let compare = &block.instructions[0];
                    if !compare.provenance.work_slice().is_empty()
                        || !compare.provenance.edges_slice().is_empty()
                        || compare.provenance.has_any_obligations()
                        || mem_access_insts.contains(compare.id.0)
                    {
                        continue;
                    }
                    if (compare.kind == SelectedInstructionKind::CompareI64Zero
                        || matches!(
                            compare.kind,
                            SelectedInstructionKind::CompareI64Immediate { immediate }
                                if is_integer_zero_immediate(immediate)
                        ))
                        && compare.operands.len() == 1
                    {
                        let condition = compare.operands[0].virtual_register;
                        if def_counts.get(condition.0).copied().unwrap_or(0) > 1
                            || block_param_vregs.contains(condition.0)
                        {
                            continue;
                        }
                        (condition, when_nonzero, when_zero, instruction)
                    } else if let SelectedInstructionKind::CompareI64Immediate { immediate } =
                        compare.kind
                        && compare.operands.len() == 1
                        && is_integer_one_immediate(immediate)
                        && bool_vregs.contains(compare.operands[0].virtual_register.0)
                    {
                        let condition = compare.operands[0].virtual_register;
                        (condition, when_zero, when_nonzero, instruction)
                    } else {
                        continue;
                    }
                }
                SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => continue,
            };

            if !term_instruction.provenance.work_slice().is_empty()
                || term_instruction.provenance.has_any_obligations()
            {
                continue;
            }
            let successor_is_clean = |successor: &SelectedSuccessor| -> Option<BlockId> {
                if successor.block == block.id
                    || successor.role != SelectedSuccessorRole::Semantic
                    || successor.bindings.iter().any(|binding| {
                        binding.transport != selected_instructions::SelectedValueTransport::Unused
                    })
                    || !successor.structural_bindings.is_empty()
                    || successor.structural_case.is_some()
                    || !successor.work.is_empty()
                {
                    return None;
                }
                let &target_index = by_id.get(successor.block.0)?;
                matches!(
                    function.blocks[target_index].origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                )
                .then_some(function.blocks[target_index].source_block())
            };
            let (Some(when_nonzero_source), Some(when_zero_source)) = (
                successor_is_clean(when_nonzero),
                successor_is_clean(when_zero),
            ) else {
                continue;
            };
            dispatch_blocks.insert(
                block.id.0,
                CorrelatedDispatchTarget {
                    condition,
                    when_nonzero: when_nonzero.block,
                    when_nonzero_source,
                    when_zero: when_zero.block,
                    when_zero_source,
                },
            );
            dispatch_count += 1;
        }
        if dispatch_count == 0 {
            break;
        }

        // Count predecessors and record unique incoming edges with their conditional facts.
        pred_counts.clear();
        pred_counts.prepare_len(block_count);
        unique_pred.clear();
        unique_pred.resize(block_count, None);
        for (source_index, block) in function.blocks.iter().enumerate() {
            let branch_fact = conditional_branch_condition(
                block,
                flag_units,
                def_counts,
                block_param_vregs,
                bool_vregs,
            );
            for (ordinal, successor) in terminator_successors(&block.terminator)
                .into_iter()
                .enumerate()
            {
                let Some(&target_index) = by_id.get(successor.block.0) else {
                    continue;
                };
                let count = pred_counts.get_or_insert_with(target_index as u32, || 0);
                *count += 1;
                if *count == 1 {
                    let edge_fact = branch_fact.map(|(condition, ord0_nonzero)| {
                        let is_nonzero = if ordinal == 0 {
                            ord0_nonzero
                        } else {
                            !ord0_nonzero
                        };
                        (condition, is_nonzero)
                    });
                    unique_pred[target_index] = Some((source_index, edge_fact));
                } else {
                    unique_pred[target_index] = None;
                }
            }
        }

        // Propagate correlated boolean facts along single-predecessor chains (depth <= 8).
        block_facts.clear();
        block_facts.resize(block_count, CorrelatedFactSet::default());
        for block_index in 0..block_count {
            if function.blocks[block_index].id == function.entry_block {
                continue;
            }
            let mut facts = CorrelatedFactSet::default();
            let mut cursor = block_index;
            for _depth in 0..8 {
                let Some((pred_index, edge_fact)) = unique_pred[cursor] else {
                    break;
                };
                if pred_index == block_index {
                    break;
                }
                if let Some((condition, is_nonzero)) = edge_fact {
                    facts.insert(condition, is_nonzero);
                }
                cursor = pred_index;
                if function.blocks[cursor].id == function.entry_block {
                    break;
                }
            }
            block_facts[block_index] = facts;
        }

        // Plan correlated retargets.
        planned_retargets.clear();
        for (source_index, block) in function.blocks.iter().enumerate() {
            if !matches!(
                block.origin,
                SelectedBlockOrigin::Source(_)
                    | SelectedBlockOrigin::CaseDispatch { .. }
                    | SelectedBlockOrigin::Operation { .. }
            ) {
                continue;
            }
            let source_accepts_dispatch_provenance = !matches!(
                block.terminator,
                SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
            ) && terminator_successors(&block.terminator)
                .into_iter()
                .all(|successor| successor.role == SelectedSuccessorRole::Semantic);
            let branch_fact = conditional_branch_condition(
                block,
                flag_units,
                def_counts,
                block_param_vregs,
                bool_vregs,
            );
            let is_cond = is_conditional_branch_terminator(&block.terminator);
            let successors = terminator_successors(&block.terminator);
            let total_successors = successors.len();
            for (ordinal, edge) in successors.into_iter().enumerate() {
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
                let Some(&dispatch) = dispatch_blocks.get(edge.block.0) else {
                    continue;
                };
                let Some(&dispatch_index) = by_id.get(edge.block.0) else {
                    continue;
                };
                let dispatch_block = &function.blocks[dispatch_index];
                let dispatch_has_provenance = !terminator_instruction(&dispatch_block.terminator)
                    .provenance
                    .is_empty()
                    || dispatch_block
                        .instructions
                        .iter()
                        .any(|instruction| !instruction.provenance.is_empty());
                if dispatch_has_provenance && !source_accepts_dispatch_provenance {
                    continue;
                }
                let edge_known = branch_fact.and_then(|(condition, ord0_nonzero)| {
                    (condition == dispatch.condition).then_some(if ordinal == 0 {
                        ord0_nonzero
                    } else {
                        !ord0_nonzero
                    })
                });
                let known_nonzero =
                    edge_known.or_else(|| block_facts[source_index].lookup(dispatch.condition));
                let Some(is_nonzero) = known_nonzero else {
                    continue;
                };
                let (target_block, target_source_block) = if is_nonzero {
                    (dispatch.when_nonzero, dispatch.when_nonzero_source)
                } else {
                    (dispatch.when_zero, dispatch.when_zero_source)
                };
                if target_block == edge.block {
                    continue;
                }
                let is_fallthrough = is_cond && total_successors == 2 && ordinal == 1;
                planned_retargets.push((
                    source_index,
                    ordinal,
                    edge.block,
                    target_block,
                    target_source_block,
                    is_fallthrough,
                ));
            }
        }
        if planned_retargets.is_empty() {
            break;
        }

        // Track fallthrough constraints and remaining predecessor counts per dispatch block
        // so retargeting the last edge out of a dying dispatch block can inherit its fallthrough slot.
        fallthrough_pred_counts.clear();
        fallthrough_pred_owner.clear();
        fallthrough_next.clear();
        let mut fallthrough_edges = 0usize;
        for block in &function.blocks {
            if let Some(target) = conditional_fallthrough(&block.terminator) {
                let count = fallthrough_pred_counts.get_or_insert_with(target.0, || 0);
                *count += 1;
                if *count == 1 {
                    fallthrough_pred_owner.insert(target.0, block.id);
                }
                if fallthrough_next.insert(block.id.0, target).is_none() {
                    fallthrough_edges += 1;
                }
            }
        }
        remaining_preds.clear();
        for (block_index, block) in function.blocks.iter().enumerate() {
            if dispatch_blocks.contains_key(block.id.0) {
                let count = pred_counts.get(block_index as u32).copied().unwrap_or(0);
                remaining_preds.insert(block.id.0, count);
            }
        }

        let entry_block = function.entry_block;
        let mut step_changed = false;
        // Apply non-fallthrough retargets first so `remaining_preds` drops before
        // fallthrough retargets check whether a dispatch block is dying.
        for apply_fallthrough in [false, true] {
            for &(
                source_index,
                ordinal,
                old_target,
                target_block,
                target_source_block,
                is_fallthrough,
            ) in planned_retargets.iter()
            {
                if is_fallthrough != apply_fallthrough {
                    continue;
                }
                let source_block_id = function.blocks[source_index].id;
                if is_fallthrough {
                    if target_block == entry_block || target_block == source_block_id {
                        continue;
                    }
                    let target_ft_count = fallthrough_pred_counts
                        .get(target_block.0)
                        .copied()
                        .unwrap_or(0);
                    let inherits_dying_dispatch_ft = target_ft_count == 1
                        && fallthrough_pred_owner.get(target_block.0).copied() == Some(old_target)
                        && remaining_preds.get(old_target.0).copied().unwrap_or(0) == 1;
                    if target_ft_count != 0 && !inherits_dying_dispatch_ft {
                        continue;
                    }
                    let mut cycle = false;
                    let mut cursor = Some(target_block);
                    for _ in 0..=fallthrough_edges {
                        let Some(next) = cursor else { break };
                        if next == source_block_id {
                            cycle = true;
                            break;
                        }
                        if inherits_dying_dispatch_ft && next == old_target {
                            break;
                        }
                        cursor = fallthrough_next.get(next.0).copied();
                    }
                    if cycle {
                        continue;
                    }
                    if let Some(count) = fallthrough_pred_counts.get_mut(old_target.0) {
                        *count = count.saturating_sub(1);
                    }
                    if inherits_dying_dispatch_ft {
                        fallthrough_pred_owner.insert(target_block.0, source_block_id);
                    } else {
                        let count =
                            fallthrough_pred_counts.get_or_insert_with(target_block.0, || 0);
                        *count += 1;
                        if *count == 1 {
                            fallthrough_pred_owner.insert(target_block.0, source_block_id);
                        }
                    }
                    if fallthrough_next
                        .insert(source_block_id.0, target_block)
                        .is_none()
                    {
                        fallthrough_edges += 1;
                    }
                }
                let dispatch_provenances: (
                    Option<SelectedInstructionProvenance>,
                    SelectedInstructionProvenance,
                ) = if let Some(&dispatch_index) = by_id.get(old_target.0) {
                    let dispatch_block = &function.blocks[dispatch_index];
                    (
                        dispatch_block
                            .instructions
                            .first()
                            .map(|instruction| instruction.provenance.clone()),
                        terminator_instruction(&dispatch_block.terminator)
                            .provenance
                            .clone(),
                    )
                } else {
                    (None, SelectedInstructionProvenance::default())
                };
                let retargeted = {
                    let successors =
                        terminator_successors_mut(&mut function.blocks[source_index].terminator);
                    if let Some(edge) = successors.into_iter().nth(ordinal) {
                        edge.block = target_block;
                        edge.source_target = target_source_block;
                        scratch.removed_body_or_bindings |= !edge.bindings.is_empty();
                        edge.bindings.clear();
                        if let Some(rem) = remaining_preds.get_mut(old_target.0) {
                            *rem = rem.saturating_sub(1);
                        }
                        step_changed = true;
                        true
                    } else {
                        false
                    }
                };
                if retargeted {
                    let source_term_prov = &mut selected_instructions::terminator_instruction_mut(
                        &mut function.blocks[source_index].terminator,
                    )
                    .provenance;
                    if let Some(compare_prov) = dispatch_provenances.0 {
                        merge_provenance_and_work(source_term_prov, compare_prov, Vec::new());
                    }
                    merge_provenance_and_work(source_term_prov, dispatch_provenances.1, Vec::new());
                }
            }
        }

        if !step_changed {
            break;
        }

        // Prune blocks now unreachable from `entry_block`.
        by_id.clear();
        for (block_index, block) in function.blocks.iter().enumerate() {
            by_id.insert(block.id.0, block_index);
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
                        || !terminator_instruction(&block.terminator)
                            .operands
                            .is_empty()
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

    #[test]
    fn correlated_boolean_jump_threading_bypasses_retest_block() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let cmp_zero_row = env.constraint(keys.compare_i64_zero).unwrap();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let branch_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr64 = cmp_zero_row.operands[0].class;

        let build_inst =
            |id: u32,
             kind: SelectedInstructionKind,
             row: &RegisterInstructionConstraint,
             vregs: &[selected_instructions::VirtualRegisterId]| {
                SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind,
                    constraint: row.key,
                    operands: row
                        .operands
                        .iter()
                        .zip(vregs.iter().copied())
                        .map(
                            |(spec, virtual_register)| selected_instructions::SelectedOperand {
                                operand: spec.operand,
                                virtual_register,
                                class: spec.class,
                                access: spec.access,
                                fixed_view: spec.fixed_view,
                                early_clobber: spec.early_clobber,
                                tied_to: spec.tied_to,
                            },
                        )
                        .collect::<Vec<_>>()
                        .into(),
                    implicit_uses: row.implicit_uses.as_slice().into(),
                    implicit_defs: row.implicit_defs.as_slice().into(),
                    clobbers: row.clobbers.as_slice().into(),
                    provenance: SelectedInstructionProvenance::default(),
                }
            };

        let source_block = BlockId::new(1).unwrap();
        let make_succ = |block_id: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(block_id),
            source_target: source_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        // Block 0: if is_miss != 0 -> block 1 (check bound), else -> block 2 (exit dispatch).
        // Block 1 (single pred = block 0, inherits is_miss != 0): if next < end -> block 3, else -> block 2.
        // Block 2 (exit dispatch): re-tests is_miss -> block 4 (miss) / block 5 (hit).
        let v_is_miss = selected_instructions::VirtualRegisterId(0);
        let v_next = selected_instructions::VirtualRegisterId(1);
        let v_end = selected_instructions::VirtualRegisterId(2);
        let b0 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![build_inst(
                1,
                SelectedInstructionKind::CompareI64Zero,
                cmp_zero_row,
                &[v_is_miss],
            )],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: build_inst(
                    2,
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    branch_row,
                    &[],
                ),
                when_nonzero: make_succ(1),
                when_zero: make_succ(2),
            },
        };
        let b1 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![build_inst(
                3,
                SelectedInstructionKind::CompareI64,
                cmp_row,
                &[v_next, v_end],
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: build_inst(
                    4,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    branch_row,
                    &[],
                ),
                when_less: make_succ(3),
                when_not_less: make_succ(2),
            },
        };
        let b2 = selected_instructions::SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![build_inst(
                5,
                SelectedInstructionKind::CompareI64Zero,
                cmp_zero_row,
                &[v_is_miss],
            )],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: build_inst(
                    6,
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    branch_row,
                    &[],
                ),
                when_nonzero: make_succ(4),
                when_zero: make_succ(5),
            },
        };
        let make_ret = |block_id: u32, inst_id: u32| selected_instructions::SelectedBlock {
            id: SelectedBlockId(block_id),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                instruction: build_inst(inst_id, SelectedInstructionKind::ReturnUnit, ret_row, &[]),
            },
        };
        let u64_ty = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let vreg = |id: u32, parameter_index: usize| selected_instructions::VirtualRegister {
            id: selected_instructions::VirtualRegisterId(id),
            class: gpr64,
            scalar_type: u64_ty,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index,
                source_value: semantic_vocabulary::ValueId::new(u64::from(id) + 1).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        };
        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                payloads: Default::default(),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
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
                virtual_registers: vec![vreg(0, 0), vreg(1, 1), vreg(2, 2)],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, b1, b2, make_ret(3, 7), make_ret(4, 8), make_ret(5, 9)].into(),
        };

        assert!(thread_correlated_boolean_branches(&mut function, &env));
        assert!(
            function
                .blocks
                .iter()
                .all(|block| block.id != SelectedBlockId(2)),
            "correlated exit-dispatch block 2 must be completely bypassed and pruned"
        );
        let b0_after = function
            .blocks
            .iter()
            .find(|block| block.id == SelectedBlockId(0))
            .unwrap();
        let SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } = &b0_after.terminator
        else {
            panic!("expected ConditionalBranch on b0");
        };
        assert_eq!(when_nonzero.block, SelectedBlockId(1));
        assert_eq!(when_zero.block, SelectedBlockId(5));
        let b1_after = function
            .blocks
            .iter()
            .find(|block| block.id == SelectedBlockId(1))
            .unwrap();
        let SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        } = &b1_after.terminator
        else {
            panic!("expected ConditionalBranchU64LessThan on b1");
        };
        assert_eq!(when_less.block, SelectedBlockId(3));
        assert_eq!(when_not_less.block, SelectedBlockId(4));
    }
}
