/*
We contract trivial single-predecessor unconditional `Jump` chains in Stage 05
instruction selection right before `view_descriptor_loads::cleanup`.

Lowering of domain-qualification blocks (such as `as + |numeric_policy|::Wrapping`)
and trivial `EdgeTransfer` blocks produces linear `A -> Jump -> B` chains where
`B` has only one predecessor and carries no structural transport. Leaving those
blocks separate emits consecutive fallthrough jumps (`b .+4` / `jmp +0`) on
every target and blocks within-block reuse passes across the artificial split.

When `A` ends with an unconditional `Jump` to a single-predecessor block `B`
(directly or through a single-predecessor `EdgeTransfer` block `E`), and all
contract invariants hold (no structural bindings/cases, no cross-source-block
`SelectedMemoryAccessOrigin::Block` or `OperationContinuation` mismatch, all
block parameters of `B` bound with copyable register classes, and edge
provenance/work preserved), we fold `B` (and `E`) into `A` and renumber once.
*/

use register_model::{PreparedRegisterConstraintCatalog, RegisterClassId};
use selected_instructions::{
    SelectedBlockId, SelectedBlockOrigin, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccessOrigin, SelectedSelectionConstraints, SelectedSuccessorRole,
    SelectedTerminator, SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction, terminator_instruction_mut, terminator_successors,
    terminator_successors_mut,
};
use semantic_vocabulary::BlockId;

use crate::instruction_selection::selection::constraints::{instruction, row};
use crate::instruction_selection::selection::model::SelectedInstructionError;

struct CopySpec {
    copy_i64_key: register_model::RegisterConstraintKey,
    copy_i64_class: RegisterClassId,
    copy_float64: Option<(register_model::RegisterConstraintKey, RegisterClassId)>,
    copy_128: Option<(register_model::RegisterConstraintKey, RegisterClassId)>,
}

impl CopySpec {
    fn from_constraints(
        constraints: &SelectedSelectionConstraints,
        catalog: &PreparedRegisterConstraintCatalog,
    ) -> Result<Self, SelectedInstructionError> {
        let copy_i64_key = constraints.keys.copy_i64;
        let copy_i64_class = row(catalog, copy_i64_key)?
            .operands
            .first()
            .ok_or_else(SelectedInstructionError::custody)?
            .class;
        let copy_float64 = constraints.keys.copy_float64.and_then(|key| {
            let class = row(catalog, key).ok()?.operands.first()?.class;
            Some((key, class))
        });
        let copy_128 = constraints.keys.packed_copy_128_reg.and_then(|key| {
            let class = row(catalog, key).ok()?.operands.first()?.class;
            Some((key, class))
        });
        Ok(Self {
            copy_i64_key,
            copy_i64_class,
            copy_float64,
            copy_128,
        })
    }

    fn supports(&self, class: RegisterClassId) -> bool {
        class == self.copy_i64_class
            || self.copy_float64.is_some_and(|(_, c)| c == class)
            || self.copy_128.is_some_and(|(_, c)| c == class)
    }

    fn kind_and_key(
        &self,
        class: RegisterClassId,
    ) -> Option<(
        SelectedInstructionKind,
        register_model::RegisterConstraintKey,
    )> {
        if class == self.copy_i64_class {
            Some((SelectedInstructionKind::CopyI64, self.copy_i64_key))
        } else if let Some((key, float_class)) = self.copy_float64
            && class == float_class
        {
            Some((SelectedInstructionKind::CopyFloat64, key))
        } else if let Some((key, vec_class)) = self.copy_128
            && class == vec_class
        {
            Some((SelectedInstructionKind::PackedCopy128Reg, key))
        } else {
            None
        }
    }
}

pub(crate) fn contract(
    function: &mut SelectedFunction,
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    if function.blocks.is_empty() {
        return Ok(());
    }
    let copy_spec = CopySpec::from_constraints(constraints, catalog)?;
    let mut any_changed = false;
    let mut any_pruned_vregs = false;

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![usize::MAX; max_block_id + 1];
    let mut pred_counts = vec![0u32; function.blocks.len()];
    let mut removed = vec![false; function.blocks.len()];

    let max_inst_id = next_inst_id as usize;
    let mut has_mem_access = vec![false; max_inst_id];
    let mut block_access_owner: Vec<Option<BlockId>> = vec![None; max_inst_id];
    for access in &function.memory_accesses {
        let idx = access.instruction.0 as usize;
        if idx < has_mem_access.len() {
            has_mem_access[idx] = true;
            if let SelectedMemoryAccessOrigin::Block(owner) = access.origin {
                block_access_owner[idx] = Some(owner);
            }
        }
    }

    loop {
        let mut round_changed = false;

        if function.blocks.len() > 1
            && thread_boolean_joins(function, &has_mem_access, &mut removed)
        {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
        }

        if function.blocks.len() > 1 {
            loop {
                id_to_pos.fill(usize::MAX);
                for (pos, block) in function.blocks.iter().enumerate() {
                    if !removed[pos] {
                        id_to_pos[block.id.0 as usize] = pos;
                    }
                }
                pred_counts.fill(0);
                let mut fallthrough_next = vec![None; function.blocks.len()];
                let mut fallthrough_claimed = vec![false; function.blocks.len()];
                for (pos, block) in function.blocks.iter().enumerate() {
                    if removed[pos] {
                        continue;
                    }
                    let succs = terminator_successors(&block.terminator);
                    for succ in &succs {
                        let dst = id_to_pos
                            .get(succ.block.0 as usize)
                            .copied()
                            .unwrap_or(usize::MAX);
                        if dst != usize::MAX {
                            pred_counts[dst] = pred_counts[dst].saturating_add(1);
                        }
                    }
                    if is_conditional_branch(&block.terminator)
                        && let Some(ft) = succs.get(1)
                    {
                        let dst = id_to_pos
                            .get(ft.block.0 as usize)
                            .copied()
                            .unwrap_or(usize::MAX);
                        if dst != usize::MAX {
                            fallthrough_next[pos] = Some(dst);
                            fallthrough_claimed[dst] = true;
                        }
                    }
                }

                enum Action {
                    FoldDirect {
                        a_pos: usize,
                        b_pos: usize,
                    },
                    FoldThroughEdge {
                        a_pos: usize,
                        e_pos: usize,
                        b_pos: usize,
                    },
                    BypassEmptyEdge {
                        a_pos: usize,
                        e_pos: usize,
                    },
                    BypassEmptyBranchEdge {
                        a_pos: usize,
                        succ_idx: usize,
                        e_pos: usize,
                    },
                }

                let mut action = None;
                for a_pos in 0..function.blocks.len() {
                    if removed[a_pos] {
                        continue;
                    }
                    let a = &function.blocks[a_pos];
                    if matches!(
                        a.origin,
                        SelectedBlockOrigin::EdgeTransfer { .. }
                            | SelectedBlockOrigin::CaseDispatch { .. }
                    ) {
                        continue;
                    }

                    // Check conditional branches targeting an empty `EdgeTransfer` block
                    // (for example after constant-boolean join threading removes `MaterializeI64`).
                    if is_conditional_branch(&a.terminator) {
                        for (succ_idx, a_succ) in
                            terminator_successors(&a.terminator).iter().enumerate()
                        {
                            if a_succ.role != SelectedSuccessorRole::Semantic
                                || has_live_value_bindings(a_succ)
                                || has_live_structural_bindings(a_succ)
                                || a_succ.structural_case.is_some()
                            {
                                continue;
                            }
                            let e_pos = id_to_pos
                                .get(a_succ.block.0 as usize)
                                .copied()
                                .unwrap_or(usize::MAX);
                            if e_pos == usize::MAX || e_pos == a_pos {
                                continue;
                            }
                            let e_block = &function.blocks[e_pos];
                            if e_block.id == function.entry_block
                                || pred_counts[e_pos] != 1
                                || !matches!(
                                    e_block.origin,
                                    SelectedBlockOrigin::EdgeTransfer { .. }
                                )
                                || !e_block.instructions.is_empty()
                                || function
                                    .boundary_settlements
                                    .iter()
                                    .any(|s| s.block == e_block.id)
                            {
                                continue;
                            }
                            let SelectedTerminator::Jump {
                                instruction: e_jump,
                                successor: e_succ,
                            } = &e_block.terminator
                            else {
                                continue;
                            };
                            if !jump_instruction_is_plain(e_jump, &has_mem_access)
                                || has_live_value_bindings(e_succ)
                                || has_live_structural_bindings(e_succ)
                                || e_succ.structural_case.is_some()
                            {
                                continue;
                            }
                            let b_pos = id_to_pos
                                .get(e_succ.block.0 as usize)
                                .copied()
                                .unwrap_or(usize::MAX);
                            if b_pos == usize::MAX || b_pos == e_pos {
                                continue;
                            }
                            // Redirecting the fallthrough edge (`succ_idx == 1`) must
                            // preserve `encoding-and-layout`'s unique acyclic
                            // fallthrough chain invariant.
                            if succ_idx == 1 {
                                if b_pos == a_pos
                                    || function.blocks[b_pos].id == function.entry_block
                                    || fallthrough_claimed[b_pos]
                                {
                                    continue;
                                }
                                let mut walk = fallthrough_next[b_pos];
                                let mut closes_cycle = false;
                                while let Some(next_ft) = walk {
                                    if next_ft == a_pos {
                                        closes_cycle = true;
                                        break;
                                    }
                                    walk = fallthrough_next[next_ft];
                                }
                                if closes_cycle {
                                    continue;
                                }
                            }
                            if matches!(
                                function.blocks[b_pos].origin,
                                SelectedBlockOrigin::Source(_)
                            ) {
                                action = Some(Action::BypassEmptyBranchEdge {
                                    a_pos,
                                    succ_idx,
                                    e_pos,
                                });
                                break;
                            }
                        }
                        if action.is_some() {
                            break;
                        }
                        continue;
                    }

                    let SelectedTerminator::Jump {
                        instruction: a_jump,
                        successor: a_succ,
                    } = &a.terminator
                    else {
                        continue;
                    };
                    if !jump_instruction_is_plain(a_jump, &has_mem_access)
                        || has_live_structural_bindings(a_succ)
                        || a_succ.structural_case.is_some()
                    {
                        continue;
                    }
                    let next_pos = id_to_pos
                        .get(a_succ.block.0 as usize)
                        .copied()
                        .unwrap_or(usize::MAX);
                    if next_pos == usize::MAX || next_pos == a_pos {
                        continue;
                    }
                    let next = &function.blocks[next_pos];
                    if next.id == function.entry_block || pred_counts[next_pos] != 1 {
                        continue;
                    }

                    // Case 1: Direct `A -> Jump -> B` where `B` is Source or Operation.
                    if matches!(
                        next.origin,
                        SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                    ) {
                        if can_fold_target(
                            function,
                            a,
                            next,
                            a_jump,
                            a_succ,
                            None,
                            &copy_spec,
                            &block_access_owner,
                        ) {
                            action = Some(Action::FoldDirect {
                                a_pos,
                                b_pos: next_pos,
                            });
                            break;
                        }
                        continue;
                    }

                    // Case 2: `A -> Jump -> E (EdgeTransfer) -> Jump -> B`.
                    if !matches!(next.origin, SelectedBlockOrigin::EdgeTransfer { .. }) {
                        continue;
                    }
                    if has_live_value_bindings(a_succ) {
                        continue;
                    }
                    let SelectedTerminator::Jump {
                        instruction: e_jump,
                        successor: e_succ,
                    } = &next.terminator
                    else {
                        continue;
                    };
                    if !jump_instruction_is_plain(e_jump, &has_mem_access)
                        || has_live_structural_bindings(e_succ)
                        || e_succ.structural_case.is_some()
                    {
                        continue;
                    }
                    let b_pos = id_to_pos
                        .get(e_succ.block.0 as usize)
                        .copied()
                        .unwrap_or(usize::MAX);
                    if b_pos == usize::MAX || b_pos == next_pos {
                        continue;
                    }
                    let b = &function.blocks[b_pos];

                    // If `E` is completely empty and carries no live bindings, bypass `E` directly
                    // to `B` even when `B` has multiple predecessors (e.g. join edges with no block params).
                    let e_has_live_bindings = has_live_value_bindings(e_succ);
                    if next.instructions.is_empty()
                        && !e_has_live_bindings
                        && matches!(b.origin, SelectedBlockOrigin::Source(_))
                    {
                        action = Some(Action::BypassEmptyEdge {
                            a_pos,
                            e_pos: next_pos,
                        });
                        break;
                    }

                    if b_pos != a_pos
                        && b.id != function.entry_block
                        && pred_counts[b_pos] == 1
                        && matches!(
                            b.origin,
                            SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                        )
                        && can_fold_target(
                            function,
                            a,
                            b,
                            e_jump,
                            e_succ,
                            Some((next, a_jump, a_succ)),
                            &copy_spec,
                            &block_access_owner,
                        )
                    {
                        action = Some(Action::FoldThroughEdge {
                            a_pos,
                            e_pos: next_pos,
                            b_pos,
                        });
                        break;
                    }
                }

                let Some(action) = action else {
                    break;
                };
                any_changed = true;
                round_changed = true;

                match action {
                    Action::BypassEmptyBranchEdge {
                        a_pos,
                        succ_idx,
                        e_pos,
                    } => {
                        let (mut e_prov, mut new_succ) = match &function.blocks[e_pos].terminator {
                            SelectedTerminator::Jump {
                                instruction,
                                successor,
                            } => (
                                instruction.provenance.clone().into_data(),
                                successor.clone(),
                            ),
                            _ => unreachable!(),
                        };
                        let e_jump_work = std::mem::take(&mut e_prov.work);
                        let e_edge = new_succ.psi_edge;
                        new_succ.role = SelectedSuccessorRole::Semantic;
                        let a_term = &mut function.blocks[a_pos].terminator;
                        let a_edge = {
                            let old_succ = &mut terminator_successors_mut(a_term)[succ_idx];
                            let a_edge = old_succ.psi_edge;
                            let mut combined_work = std::mem::take(&mut old_succ.work);
                            combined_work.extend(e_jump_work);
                            combined_work.extend(new_succ.work);
                            new_succ.work = combined_work;
                            **old_succ = new_succ;
                            a_edge
                        };
                        e_prov.edges.extend(a_edge);
                        e_prov.edges.extend(e_edge);
                        merge_provenance(
                            &mut terminator_instruction_mut(a_term).provenance,
                            e_prov,
                        );
                        removed[e_pos] = true;
                    }
                    Action::BypassEmptyEdge { a_pos, e_pos } => {
                        let (e_prov, mut new_succ) = match &function.blocks[e_pos].terminator {
                            SelectedTerminator::Jump {
                                instruction,
                                successor,
                            } => (
                                instruction.provenance.clone().into_data(),
                                successor.clone(),
                            ),
                            _ => unreachable!(),
                        };
                        let e_work = std::mem::take(&mut new_succ.work);
                        let e_edge = new_succ.psi_edge;
                        new_succ.role = SelectedSuccessorRole::Semantic;
                        if let SelectedTerminator::Jump {
                            instruction,
                            successor,
                        } = &mut function.blocks[a_pos].terminator
                        {
                            let a_work = std::mem::take(&mut successor.work);
                            let a_edge = successor.psi_edge;
                            let mut extra = e_prov;
                            extra.edges.extend(a_edge);
                            extra.edges.extend(e_edge);
                            extra.work.extend(a_work);
                            extra.work.extend(e_work);
                            merge_provenance(&mut instruction.provenance, extra);
                            *successor = new_succ;
                        }
                        removed[e_pos] = true;
                    }
                    Action::FoldDirect { a_pos, b_pos } => {
                        let a_id = function.blocks[a_pos].id;
                        let b_id = function.blocks[b_pos].id;
                        let (mut a_prov, a_edge, a_work, bindings) =
                            match &function.blocks[a_pos].terminator {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    instruction.provenance.clone().into_data(),
                                    successor.psi_edge,
                                    successor.work.clone(),
                                    successor.bindings.clone(),
                                ),
                                _ => unreachable!(),
                            };
                        a_prov.edges.extend(a_edge);
                        a_prov.work.extend(a_work);
                        let copies = emit_binding_copies(
                            function,
                            &bindings,
                            &copy_spec,
                            catalog,
                            &mut next_inst_id,
                            a_edge,
                            a_prov,
                        )?;
                        let a_prefix_len = (function.blocks[a_pos].instructions.len()
                            + copies.instructions.len())
                            as u32;
                        let mut b_instructions =
                            std::mem::take(&mut function.blocks[b_pos].instructions);
                        let mut b_terminator = function.blocks[b_pos].terminator.clone();
                        if let Some(leftover) = copies.leftover {
                            if let Some(first) = b_instructions.first_mut().filter(|inst| {
                                matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CopyI64
                                        | SelectedInstructionKind::CopyFloat64
                                        | SelectedInstructionKind::Float64ToVector128
                                        | SelectedInstructionKind::Vector128ToFloat64
                                )
                            }) {
                                merge_provenance(&mut first.provenance, leftover);
                            } else {
                                let term_inst = terminator_instruction_mut(&mut b_terminator);
                                merge_provenance(&mut term_inst.provenance, leftover);
                            }
                        }
                        let a_block = &mut function.blocks[a_pos];
                        a_block.instructions.extend(copies.instructions);
                        a_block.instructions.extend(b_instructions);
                        a_block.terminator = b_terminator;
                        shift_settlements(function, b_id, a_id, a_prefix_len);
                        removed[b_pos] = true;
                    }
                    Action::FoldThroughEdge {
                        a_pos,
                        e_pos,
                        b_pos,
                    } => {
                        let a_id = function.blocks[a_pos].id;
                        let b_id = function.blocks[b_pos].id;
                        let (mut combined, a_edge, a_work) =
                            match &function.blocks[a_pos].terminator {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    instruction.provenance.clone().into_data(),
                                    successor.psi_edge,
                                    successor.work.clone(),
                                ),
                                _ => unreachable!(),
                            };
                        let (e_prov, e_edge, e_work, bindings) =
                            match &function.blocks[e_pos].terminator {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    instruction.provenance.clone().into_data(),
                                    successor.psi_edge,
                                    successor.work.clone(),
                                    successor.bindings.clone(),
                                ),
                                _ => unreachable!(),
                            };
                        combined.operations.extend(e_prov.operations);
                        combined.values.extend(e_prov.values);
                        combined.edges.extend(a_edge);
                        combined.edges.extend(e_prov.edges);
                        combined.edges.extend(e_edge);
                        combined.work.extend(a_work);
                        combined.work.extend(e_prov.work);
                        combined.work.extend(e_work);
                        let e_instructions =
                            std::mem::take(&mut function.blocks[e_pos].instructions);
                        let copies = emit_binding_copies(
                            function,
                            &bindings,
                            &copy_spec,
                            catalog,
                            &mut next_inst_id,
                            a_edge,
                            combined,
                        )?;
                        let a_prefix_len = (function.blocks[a_pos].instructions.len()
                            + e_instructions.len()
                            + copies.instructions.len())
                            as u32;
                        let mut b_instructions =
                            std::mem::take(&mut function.blocks[b_pos].instructions);
                        let mut b_terminator = function.blocks[b_pos].terminator.clone();
                        if let Some(leftover) = copies.leftover {
                            if let Some(first) = b_instructions.first_mut().filter(|inst| {
                                matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CopyI64
                                        | SelectedInstructionKind::CopyFloat64
                                        | SelectedInstructionKind::Float64ToVector128
                                        | SelectedInstructionKind::Vector128ToFloat64
                                )
                            }) {
                                merge_provenance(&mut first.provenance, leftover);
                            } else {
                                let term_inst = terminator_instruction_mut(&mut b_terminator);
                                merge_provenance(&mut term_inst.provenance, leftover);
                            }
                        }
                        let a_block = &mut function.blocks[a_pos];
                        a_block.instructions.extend(e_instructions);
                        a_block.instructions.extend(copies.instructions);
                        a_block.instructions.extend(b_instructions);
                        a_block.terminator = b_terminator;
                        shift_settlements(function, b_id, a_id, a_prefix_len);
                        removed[e_pos] = true;
                        removed[b_pos] = true;
                    }
                }
            }
        }

        if fuse_materialized_boolean_branches(function, &removed) {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
        }

        if function.blocks.len() > 1
            && tail_duplicate_empty_returns(
                function,
                &has_mem_access,
                &mut removed,
                &mut next_inst_id,
            )
        {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
        }

        if !round_changed {
            break;
        }
    }

    if removed.iter().any(|&r| r) {
        remove_blocks(&mut function.blocks, &removed);
    }
    if any_pruned_vregs {
        selected_instructions::compaction::prune_dead_metadata(function);
    }
    if order_blocks_for_fallthrough(function) {
        any_changed = true;
    }
    if !any_changed {
        return Ok(());
    }

    selected_instructions::compaction::renumber_function(function);
    Ok(())
}

/// Tail-duplicate empty `ReturnUnit` / `ReturnScalar` blocks into `Jump`-terminated
/// predecessors in frameless leaf functions. Because a frameless leaf function has an
/// empty epilogue, replacing `b ret_block` with `ret` adds zero code bytes while
/// eliminating an unconditional taken branch on every early return (e.g., short-circuit
/// boolean predicates such as `is_whitespace`).
fn tail_duplicate_empty_returns(
    function: &mut SelectedFunction,
    has_mem_access: &[bool],
    removed: &mut [bool],
    next_inst_id: &mut u32,
) -> bool {
    use register_model::RegisterOperandAccess;

    if !function.local_storage_slots.is_empty()
        || !function.outgoing_arguments.is_empty()
        || !function.calls.is_empty()
        || !function.normalized_foreign_calls.is_empty()
        || !function.boundary_settlements.is_empty()
    {
        return false;
    }
    let has_non_leaf_control = function.blocks.iter().enumerate().any(|(pos, block)| {
        !removed[pos]
            && matches!(
                block.terminator,
                SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::TailCall { .. }
            )
    });
    if has_non_leaf_control {
        return false;
    }

    let max_block_id = function
        .blocks
        .iter()
        .map(|b| b.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![usize::MAX; max_block_id + 1];
    for (pos, block) in function.blocks.iter().enumerate() {
        if !removed[pos] {
            id_to_pos[block.id.0 as usize] = pos;
        }
    }

    // Count uses of each virtual register so we can fold a trailing single-use
    // `CopyI64` directly into the duplicated `ReturnScalar`.
    let vreg_count = function.virtual_registers.len();
    let mut vreg_uses = vec![0u32; vreg_count];
    for (pos, block) in function.blocks.iter().enumerate() {
        if removed[pos] {
            continue;
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) && let Some(slot) = vreg_uses.get_mut(op.virtual_register.0 as usize)
                {
                    *slot = slot.saturating_add(1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport
                    && let Some(slot) = vreg_uses.get_mut(argument.0 as usize)
                {
                    *slot = slot.saturating_add(1);
                }
            }
        }
    }

    // Identify `ReturnUnit` / `ReturnScalar` blocks with empty body (or a single
    // value-forwarding `CopyI64`/`CopyFloat64` feeding `ReturnScalar`) eligible for
    // duplication.
    struct ReturnCandidate {
        pos: usize,
        ret_inst: SelectedInstruction,
        /// Source virtual register read before any single-copy forwarding.
        source_vreg: Option<VirtualRegisterId>,
        copy_prov: Option<selected_instructions::SelectedInstructionProvenanceData>,
        psi_return_edge: semantic_vocabulary::EdgeId,
    }
    let mut candidates: Vec<ReturnCandidate> = Vec::new();
    for (pos, block) in function.blocks.iter().enumerate() {
        if removed[pos] || block.id == function.entry_block {
            continue;
        }
        let SelectedTerminator::Return {
            instruction,
            psi_return_edge,
        } = &block.terminator
        else {
            continue;
        };
        if !instruction.clobbers.is_empty()
            || has_mem_access
                .get(instruction.id.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        match (instruction.kind, block.instructions.as_slice()) {
            (SelectedInstructionKind::ReturnUnit, []) if instruction.operands.is_empty() => {
                candidates.push(ReturnCandidate {
                    pos,
                    ret_inst: instruction.clone(),
                    source_vreg: None,
                    copy_prov: None,
                    psi_return_edge: *psi_return_edge,
                });
            }
            (SelectedInstructionKind::ReturnScalar, []) if instruction.operands.len() == 1 => {
                candidates.push(ReturnCandidate {
                    pos,
                    ret_inst: instruction.clone(),
                    source_vreg: Some(instruction.operands[0].virtual_register),
                    copy_prov: None,
                    psi_return_edge: *psi_return_edge,
                });
            }
            (SelectedInstructionKind::ReturnScalar, [copy])
                if instruction.operands.len() == 1
                    && matches!(
                        copy.kind,
                        SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64
                    )
                    && copy.operands.len() == 2
                    && copy.operands[0].access == RegisterOperandAccess::Use
                    && copy.operands[1].access == RegisterOperandAccess::Def
                    && copy.operands[1].virtual_register
                        == instruction.operands[0].virtual_register
                    && copy.clobbers.is_empty()
                    && !has_mem_access
                        .get(copy.id.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    && vreg_uses
                        .get(copy.operands[1].virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(0)
                        == 1
                    && let Some(src_meta) = function
                        .virtual_registers
                        .get(copy.operands[0].virtual_register.0 as usize)
                    && let Some(dst_meta) = function
                        .virtual_registers
                        .get(copy.operands[1].virtual_register.0 as usize)
                    && src_meta.class == dst_meta.class
                    && dst_meta.entry_fixed_view.is_none() =>
            {
                candidates.push(ReturnCandidate {
                    pos,
                    ret_inst: instruction.clone(),
                    source_vreg: Some(copy.operands[0].virtual_register),
                    copy_prov: Some(copy.provenance.as_data().clone()),
                    psi_return_edge: *psi_return_edge,
                });
            }
            _ => {}
        }
    }
    if candidates.is_empty() {
        return false;
    }

    let mut changed = false;
    for a_pos in 0..function.blocks.len() {
        if removed[a_pos] {
            continue;
        }
        let SelectedTerminator::Jump {
            instruction: a_jump,
            successor: a_succ,
        } = &function.blocks[a_pos].terminator
        else {
            continue;
        };
        if !jump_instruction_is_plain(a_jump, has_mem_access)
            || has_live_structural_bindings(a_succ)
            || a_succ.structural_case.is_some()
        {
            continue;
        }
        let r_pos = id_to_pos
            .get(a_succ.block.0 as usize)
            .copied()
            .unwrap_or(usize::MAX);
        if r_pos == usize::MAX || r_pos == a_pos {
            continue;
        }
        let Some(candidate) = candidates.iter().find(|c| c.pos == r_pos) else {
            continue;
        };
        let r_id = function.blocks[r_pos].id;

        // Resolve the returned operand (if `ReturnScalar`) across `a_succ.bindings`.
        let resolved_operand = match candidate.source_vreg {
            None => {
                if has_live_value_bindings(a_succ) {
                    continue;
                }
                None
            }
            Some(ret_vreg) => {
                let Some(ret_reg_meta) = function.virtual_registers.get(ret_vreg.0 as usize) else {
                    continue;
                };
                let is_r_param = matches!(
                    ret_reg_meta.origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. } if block == r_id
                );
                if is_r_param {
                    let mut live = a_succ.bindings.iter().filter_map(|b| match b.transport {
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } => Some((argument, parameter)),
                        SelectedValueTransport::Unused => None,
                    });
                    let Some((argument, parameter)) = live.next() else {
                        continue;
                    };
                    if live.next().is_some() || parameter != ret_vreg {
                        continue;
                    }
                    let Some(arg_meta) = function.virtual_registers.get(argument.0 as usize) else {
                        continue;
                    };
                    if arg_meta.class != ret_reg_meta.class {
                        continue;
                    }
                    Some(argument)
                } else {
                    if has_live_value_bindings(a_succ) {
                        continue;
                    }
                    Some(ret_vreg)
                }
            }
        };

        let mut ret_clone = candidate.ret_inst.clone();
        ret_clone.id = SelectedInstructionId(*next_inst_id);
        *next_inst_id = next_inst_id.saturating_add(1);
        let mut combined = a_jump.provenance.as_data().clone();
        if let Some(edge) = a_succ.psi_edge {
            combined.edges.push(edge);
        }
        combined.work.extend(a_succ.work.iter().cloned());
        merge_provenance(&mut ret_clone.provenance, combined);
        if let Some(copy_prov) = &candidate.copy_prov {
            merge_provenance(&mut ret_clone.provenance, copy_prov.clone());
        }

        if let Some(mut arg_vreg) = resolved_operand {
            // Collapse trailing single-use forwarding copies (`EdgeTransfer`
            // snapshot + transfer `CopyI64`/`CopyFloat64`) directly into
            // `ReturnScalar(src)` so identical constant-return blocks expose a
            // clean `[MaterializeI64 -> v, ReturnScalar(v)]` shape.
            while let Some(last) = function.blocks[a_pos].instructions.last()
                && matches!(
                    last.kind,
                    SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64
                )
                && last.operands.len() == 2
                && last.operands[1].virtual_register == arg_vreg
                && last.clobbers.is_empty()
                && !has_mem_access
                    .get(last.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && vreg_uses.get(arg_vreg.0 as usize).copied().unwrap_or(0) == 1
                && let Some(dst_meta) = function.virtual_registers.get(arg_vreg.0 as usize)
                && dst_meta.entry_fixed_view.is_none()
                && !matches!(
                    dst_meta.origin,
                    VirtualRegisterOrigin::BlockParameter { .. }
                        | VirtualRegisterOrigin::SpillAddress { .. }
                        | VirtualRegisterOrigin::EntryParameter { .. }
                        | VirtualRegisterOrigin::StructuralParameter { .. }
                        | VirtualRegisterOrigin::ActivationOwner
                )
                && let src_vreg = last.operands[0].virtual_register
                && let Some(src_meta) = function.virtual_registers.get(src_vreg.0 as usize)
                && src_meta.class == dst_meta.class
            {
                let popped = function.blocks[a_pos].instructions.pop().unwrap();
                merge_provenance(&mut ret_clone.provenance, popped.provenance.into_data());
                arg_vreg = src_vreg;
            }
            ret_clone.operands[0].virtual_register = arg_vreg;
        }

        function.blocks[a_pos].terminator = SelectedTerminator::Return {
            instruction: ret_clone,
            psi_return_edge: candidate.psi_return_edge,
        };
        changed = true;
    }

    if !changed {
        return false;
    }

    // Remove any candidate return block whose incoming edges all vanished.
    let mut still_referenced = vec![false; function.blocks.len()];
    for (pos, block) in function.blocks.iter().enumerate() {
        if removed[pos] {
            continue;
        }
        for succ in terminator_successors(&block.terminator) {
            let dst = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if dst != usize::MAX {
                still_referenced[dst] = true;
            }
        }
    }
    for candidate in candidates {
        if !still_referenced[candidate.pos] {
            removed[candidate.pos] = true;
            let dead_block = function.blocks[candidate.pos].id;
            for vreg in &mut function.virtual_registers {
                if matches!(
                    vreg.origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. } if block == dead_block
                ) {
                    vreg.origin = VirtualRegisterOrigin::ActivationOwner;
                }
            }
        }
    }
    true
}

/// Place conditional-fallthrough chains in `function.blocks` order so an
/// unconditional `Jump` targeting an unplaced chain root (especially a
/// single-predecessor `EdgeTransfer` block that `edge_transfers::prepare`
/// appends at the end of the function) sits immediately before its target.
///
/// Stage 12 `ordinary::derive_order` visits roots in `function.blocks` index
/// order and emits each conditional-fallthrough chain contiguously, and
/// `geometry::resolve_baseline_branches` elides any unconditional `Jump` whose
/// destination begins at the jump's own byte offset to zero bytes. Placing a
/// chain immediately before its unconditional jump target therefore turns
/// double-hop `A -> b E -> mov -> b B` transfers into inline `mov; b B` (or
/// zero-jump straight-line fallthrough when `B` is also unplaced) without
/// disturbing `EdgeTransfer` ownership or spill-recovery invariants.
fn order_blocks_for_fallthrough(function: &mut SelectedFunction) -> bool {
    let count = function.blocks.len();
    if count <= 1 {
        return false;
    }
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![usize::MAX; max_block_id + 1];
    for (pos, block) in function.blocks.iter().enumerate() {
        let slot = &mut id_to_pos[block.id.0 as usize];
        if *slot != usize::MAX {
            return false;
        }
        *slot = pos;
    }
    let entry_pos = id_to_pos
        .get(function.entry_block.0 as usize)
        .copied()
        .unwrap_or(usize::MAX);
    if entry_pos == usize::MAX {
        return false;
    }

    let mut ft_next = vec![None; count];
    let mut ft_prev = vec![None; count];
    for (pos, block) in function.blocks.iter().enumerate() {
        if !is_conditional_branch(&block.terminator) {
            continue;
        }
        let succs = terminator_successors(&block.terminator);
        let Some(ft) = succs.get(1) else {
            return false;
        };
        let dst = id_to_pos
            .get(ft.block.0 as usize)
            .copied()
            .unwrap_or(usize::MAX);
        if dst == usize::MAX || dst == pos || dst == entry_pos || ft_prev[dst].is_some() {
            return false;
        }
        ft_next[pos] = Some(dst);
        ft_prev[dst] = Some(pos);
    }
    if ft_prev[entry_pos].is_some() {
        return false;
    }

    // Decompose into atomic conditional-fallthrough chains and verify every
    // block belongs to an acyclic chain (matching Stage 12 `derive_order`).
    let mut visited = vec![false; count];
    let mut chain_tail = vec![usize::MAX; count];
    let mut visited_count = 0usize;
    for root in 0..count {
        if ft_prev[root].is_some() {
            continue;
        }
        let mut cur = root;
        loop {
            if visited[cur] {
                return false;
            }
            visited[cur] = true;
            visited_count += 1;
            if let Some(next) = ft_next[cur] {
                cur = next;
            } else {
                chain_tail[root] = cur;
                break;
            }
        }
    }
    if visited_count != count {
        return false;
    }

    // Record each chain's preferred next root when its tail ends in an
    // unconditional `Jump` to another chain root.
    let mut jump_next_root = vec![None; count];
    let mut remaining_jump_preds = vec![0u32; count];
    for root in 0..count {
        if ft_prev[root].is_some() {
            continue;
        }
        let tail = chain_tail[root];
        if let SelectedTerminator::Jump { successor, .. } = &function.blocks[tail].terminator {
            let target = id_to_pos
                .get(successor.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if target != usize::MAX
                && target != entry_pos
                && target != root
                && ft_prev[target].is_none()
            {
                jump_next_root[root] = Some(target);
                remaining_jump_preds[target] = remaining_jump_preds[target].saturating_add(1);
            }
        }
    }

    let mut order = Vec::with_capacity(count);
    let mut root_placed = vec![false; count];
    let emit_chain = |start_root: usize,
                      order: &mut Vec<usize>,
                      root_placed: &mut [bool],
                      remaining_jump_preds: &mut [u32]| {
        let mut cur_root = start_root;
        loop {
            root_placed[cur_root] = true;
            let mut cursor = Some(cur_root);
            while let Some(pos) = cursor {
                order.push(pos);
                cursor = ft_next[pos];
            }
            if let Some(next_root) = jump_next_root[cur_root] {
                remaining_jump_preds[next_root] = remaining_jump_preds[next_root].saturating_sub(1);
                if !root_placed[next_root] {
                    cur_root = next_root;
                    continue;
                }
            }
            break;
        }
    };

    emit_chain(
        entry_pos,
        &mut order,
        &mut root_placed,
        &mut remaining_jump_preds,
    );
    while order.len() < count {
        // Prefer an unplaced root with no unplaced predecessor chain jumping
        // to it (so an `EdgeTransfer` block stays paired after its source).
        let next_root = (0..count)
            .find(|&r| ft_prev[r].is_none() && !root_placed[r] && remaining_jump_preds[r] == 0)
            .or_else(|| (0..count).find(|&r| ft_prev[r].is_none() && !root_placed[r]));
        let Some(next_root) = next_root else {
            return false;
        };
        emit_chain(
            next_root,
            &mut order,
            &mut root_placed,
            &mut remaining_jump_preds,
        );
    }

    if order
        .iter()
        .enumerate()
        .all(|(new_pos, &old_pos)| new_pos == old_pos)
    {
        return false;
    }

    // Apply `order` in-place via cycle decomposition (`new[i] = old[order[i]]`).
    let mut done = vec![false; count];
    let mut rows: Vec<&mut selected_instructions::SelectedBlock> =
        function.blocks.iter_mut().collect();
    for start in 0..count {
        if done[start] || order[start] == start {
            done[start] = true;
            continue;
        }
        let mut cur = start;
        done[cur] = true;
        loop {
            let next = order[cur];
            if next == start {
                break;
            }
            let (lo, hi) = if cur < next { (cur, next) } else { (next, cur) };
            let (left, right) = rows.split_at_mut(hi);
            std::mem::swap(&mut *left[lo], &mut *right[0]);
            done[next] = true;
            cur = next;
        }
    }
    true
}

/// Forward entry-block parameter copies (`CopyI64` / `CopyFloat64`) directly
/// from the original `entry_fixed_view` register into a matching fixed-view
/// call/return operand before the first call or clobber.
///
/// Entry parameters are immediately copied into unpinned virtual registers so
/// values live across calls can sit in callee-saved registers. When the same
/// parameter is passed unchanged to the first call in the same ABI register
/// (`x0 -> x20; x20 -> x0; bl`), rewriting the argument copy to read the entry
/// parameter lets Stage 07 assign identical views to both operands so Stage 12
/// elides the reload copy to zero bytes on both AArch64 and x86-64.
pub(crate) fn forward_entry_fixed_views(function: &mut SelectedFunction) {
    use register_model::{RegisterOperandAccess, RegisterViewId};
    use selected_instructions::{
        SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
        SelectedStructuralTransport,
    };

    let vreg_count = function.virtual_registers.len();
    if function.blocks.is_empty() || vreg_count == 0 {
        return;
    }
    if !function
        .virtual_registers
        .iter()
        .any(|vreg| vreg.entry_fixed_view.is_some())
    {
        return;
    }
    let Some(entry_idx) = function
        .blocks
        .iter()
        .position(|block| block.id == function.entry_block)
    else {
        return;
    };
    // Only forward when `entry_block` has no incoming CFG edges; a loop header
    // at entry cannot rely on `entry_fixed_view` across back-edges.
    for block in &function.blocks {
        if terminator_successors(&block.terminator)
            .iter()
            .any(|succ| succ.block == function.entry_block)
        {
            return;
        }
    }

    let mut total_uses = vec![0u32; vreg_count];
    let mut used_outside_entry = vec![false; vreg_count];
    let mut used_in_entry_term = vec![false; vreg_count];
    let mut max_entry_use_idx: Vec<Option<usize>> = vec![None; vreg_count];
    let mut single_entry_fixed_use: Vec<Option<(usize, RegisterViewId)>> = vec![None; vreg_count];
    let mut entry_use_ambiguous = vec![false; vreg_count];

    let bump = |counts: &mut [u32], reg: VirtualRegisterId, amount: u32| {
        if let Some(slot) = counts.get_mut(reg.0 as usize) {
            *slot = slot.saturating_add(amount);
        }
    };

    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            bump(&mut total_uses, register, 2);
            bump(&mut total_uses, vreg.id, 2);
            if let Some(slot) = used_outside_entry.get_mut(register.0 as usize) {
                *slot = true;
            }
        }
    }

    for (b_idx, block) in function.blocks.iter().enumerate() {
        let is_entry = b_idx == entry_idx;
        let term_idx = block.instructions.len();
        for (inst_idx, inst) in block
            .instructions
            .iter()
            .enumerate()
            .chain(std::iter::once((
                term_idx,
                terminator_instruction(&block.terminator),
            )))
        {
            for op in &inst.operands {
                if !matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    continue;
                }
                let idx = op.virtual_register.0 as usize;
                if idx >= vreg_count {
                    continue;
                }
                total_uses[idx] = total_uses[idx].saturating_add(1);
                if is_entry {
                    if inst_idx == term_idx {
                        used_in_entry_term[idx] = true;
                    } else {
                        max_entry_use_idx[idx] = Some(
                            max_entry_use_idx[idx].map_or(inst_idx, |prev| prev.max(inst_idx)),
                        );
                    }
                    if op.access == RegisterOperandAccess::Use
                        && op.tied_to.is_none()
                        && let Some(view) = op.fixed_view
                    {
                        if single_entry_fixed_use[idx].is_some() {
                            entry_use_ambiguous[idx] = true;
                        } else {
                            single_entry_fixed_use[idx] = Some((inst_idx, view));
                        }
                    } else {
                        entry_use_ambiguous[idx] = true;
                    }
                } else {
                    used_outside_entry[idx] = true;
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            let mut mark_edge_use = |reg: VirtualRegisterId| {
                let idx = reg.0 as usize;
                if idx < vreg_count {
                    total_uses[idx] = total_uses[idx].saturating_add(2);
                    used_outside_entry[idx] = true;
                }
            };
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    mark_edge_use(argument);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                        mark_edge_use(reg);
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    mark_edge_use(pointer);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        mark_edge_use(argument);
                    }
                }
            }
        }
    }

    #[derive(Clone, Copy)]
    struct EntryAlias {
        copy_reg: VirtualRegisterId,
        entry_reg: VirtualRegisterId,
        fixed_view: RegisterViewId,
        copy_inst_idx: usize,
    }

    const MAX_FORWARD_WINDOW: usize = 16;
    let entry_len = function.blocks[entry_idx].instructions.len();
    let mut aliases: Vec<EntryAlias> = Vec::new();
    let mut rewrites: Vec<(usize, VirtualRegisterId, VirtualRegisterId, usize)> = Vec::new();

    for idx in 0..entry_len {
        let inst = &function.blocks[entry_idx].instructions[idx];
        let is_pure_copy = matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64
        ) && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && inst.operands[0].fixed_view.is_none()
            && inst.operands[1].fixed_view.is_none()
            && inst.operands[0].tied_to.is_none()
            && inst.operands[1].tied_to.is_none()
            && inst.clobbers.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty();

        let mut forwarded_view: Option<RegisterViewId> = None;
        let mut recorded_copy_reg: Option<VirtualRegisterId> = None;
        if is_pure_copy {
            let src = inst.operands[0].virtual_register;
            let dst = inst.operands[1].virtual_register;
            let src_vreg = &function.virtual_registers[src.0 as usize];
            let dst_vreg = &function.virtual_registers[dst.0 as usize];

            if let Some(view) = src_vreg.entry_fixed_view {
                if dst_vreg.entry_fixed_view.is_none()
                    && src_vreg.class == dst_vreg.class
                    && src_vreg.scalar_type == dst_vreg.scalar_type
                    && !used_outside_entry[src.0 as usize]
                    && !used_in_entry_term[src.0 as usize]
                    && !aliases
                        .iter()
                        .any(|a| a.entry_reg == src || a.fixed_view == view)
                {
                    aliases.push(EntryAlias {
                        copy_reg: dst,
                        entry_reg: src,
                        fixed_view: view,
                        copy_inst_idx: idx,
                    });
                    recorded_copy_reg = Some(dst);
                }
            } else if let Some(alias_pos) = aliases.iter().position(|a| a.copy_reg == src) {
                let alias = aliases[alias_pos];
                let entry_vreg = &function.virtual_registers[alias.entry_reg.0 as usize];
                if total_uses[dst.0 as usize] == 1
                    && !entry_use_ambiguous[dst.0 as usize]
                    && let Some((use_idx, use_view)) = single_entry_fixed_use[dst.0 as usize]
                    && use_idx > idx
                    && use_view == alias.fixed_view
                    && idx.saturating_sub(alias.copy_inst_idx) <= MAX_FORWARD_WINDOW
                    && entry_vreg.class == dst_vreg.class
                    && entry_vreg.scalar_type == dst_vreg.scalar_type
                    && !used_outside_entry[alias.entry_reg.0 as usize]
                    && !used_in_entry_term[alias.entry_reg.0 as usize]
                    && max_entry_use_idx[alias.entry_reg.0 as usize].is_none_or(|m| m < idx)
                {
                    let path_clear = ((idx + 1)..use_idx.min(entry_len)).all(|mid| {
                        let mid_inst = &function.blocks[entry_idx].instructions[mid];
                        mid_inst.kind.call_target().is_none()
                            && !matches!(
                                mid_inst.kind,
                                SelectedInstructionKind::NormalizedForeignCall { .. }
                            )
                            && mid_inst.clobbers.is_empty()
                            && mid_inst.implicit_defs.is_empty()
                            && mid_inst
                                .operands
                                .iter()
                                .all(|op| op.fixed_view != Some(alias.fixed_view))
                    });
                    if path_clear {
                        rewrites.push((idx, src, alias.entry_reg, alias.copy_inst_idx));
                        total_uses[src.0 as usize] = total_uses[src.0 as usize].saturating_sub(1);
                        total_uses[alias.entry_reg.0 as usize] =
                            total_uses[alias.entry_reg.0 as usize].saturating_add(1);
                        max_entry_use_idx[alias.entry_reg.0 as usize] = Some(idx);
                        aliases.remove(alias_pos);
                        forwarded_view = Some(alias.fixed_view);
                    }
                }
            }
        }

        // Invalidate aliases on any call, clobber, implicit def, fixed-view
        // touch, or overwrite of an aliased register or its target fixed view.
        if inst.kind.call_target().is_some()
            || matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            )
            || !inst.clobbers.is_empty()
            || !inst.implicit_defs.is_empty()
        {
            aliases.clear();
            break;
        }
        for op in &inst.operands {
            if let Some(view) = op.fixed_view {
                aliases.retain(|a| a.fixed_view != view);
            }
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                let def_reg = op.virtual_register;
                if recorded_copy_reg != Some(def_reg) {
                    aliases.retain(|a| a.copy_reg != def_reg);
                }
                if let Some((_, dst_view)) = single_entry_fixed_use[def_reg.0 as usize]
                    && forwarded_view != Some(dst_view)
                {
                    aliases.retain(|a| a.fixed_view != dst_view);
                }
            }
        }
    }

    if rewrites.is_empty() {
        return;
    }

    let mut candidate_dead_copies: Vec<usize> = Vec::new();
    for (inst_idx, old_src, new_src, copy_inst_idx) in rewrites {
        function.blocks[entry_idx].instructions[inst_idx].operands[0].virtual_register = new_src;
        if total_uses[old_src.0 as usize] == 0 {
            candidate_dead_copies.push(copy_inst_idx);
        }
    }

    // Drop any entry-parameter save copy whose unpinned destination became
    // unused after forwarding (for example in a thin wrapper calling once).
    if candidate_dead_copies.is_empty() {
        return;
    }
    let entry_block_id = function.blocks[entry_idx].id;
    let has_mem_access = |inst_id: SelectedInstructionId| {
        function
            .memory_accesses
            .iter()
            .any(|access| access.instruction == inst_id)
    };
    let mut remove_indices = vec![false; entry_len];
    let mut any_removed = false;
    for copy_idx in candidate_dead_copies {
        let inst = &function.blocks[entry_idx].instructions[copy_idx];
        if inst.provenance.work.is_empty()
            && inst.provenance.obligations.is_empty()
            && inst.provenance.edges.is_empty()
            && !has_mem_access(inst.id)
        {
            remove_indices[copy_idx] = true;
            any_removed = true;
        }
    }
    if !any_removed {
        return;
    }
    let has_settlements = function
        .boundary_settlements
        .iter()
        .any(|s| s.block == entry_block_id);
    if has_settlements {
        let mut prefix = Vec::with_capacity(entry_len + 1);
        let mut kept = 0u32;
        for &gone in &remove_indices {
            prefix.push(kept);
            if !gone {
                kept += 1;
            }
        }
        prefix.push(kept);
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        for settlement in &mut contracts.boundary_settlements {
            if settlement.block == entry_block_id
                && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = mapped;
            }
        }
    }
    let mut cur = 0usize;
    function.blocks[entry_idx].instructions.retain(|_| {
        let keep = !remove_indices[cur];
        cur += 1;
        keep
    });
    selected_instructions::compaction::prune_dead_metadata(function);
    selected_instructions::compaction::renumber_function(function);
}

fn is_conditional_branch(terminator: &SelectedTerminator) -> bool {
    matches!(
        terminator,
        SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
    )
}

fn has_live_value_bindings(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.bindings
        .iter()
        .any(|binding| binding.transport != SelectedValueTransport::Unused)
}

/// Thread predecessors that jump to a boolean-branch join block `J` with a
/// compile-time constant (`MaterializeI64`) directly to `J`'s matching target
/// (`when_nonzero` for non-zero, `when_zero` for zero), deleting the dead
/// constant materialization.
///
/// Short-circuit `&&` / `||` chains lower each short-circuiting arm into an
/// `EdgeTransfer` block that materializes `0` or `1` and jumps to `ShortCircuitJoin`,
/// where `ShortCircuitJoin` only tests its boolean block parameter with
/// `CompareI64Zero` and branches. Threading those constant arms empties the
/// `EdgeTransfer` blocks (so `BypassEmptyBranchEdge` redirects the earlier
/// branches directly to the final target) and reduces `ShortCircuitJoin` to a
/// single predecessor (so jump contraction folds it into the final arm and
/// `fuse_materialized_boolean_branches` removes the remaining `cset` + `cmp #0`).
fn thread_boolean_joins(
    function: &mut SelectedFunction,
    has_mem_access: &[bool],
    removed: &mut [bool],
) -> bool {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
        SelectedInstructionProvenanceData, SelectedStructuralTransport, SelectedSuccessor,
    };

    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }

    // Fast pre-check: any non-removed source block ending in `CompareI64Zero` +
    // `ConditionalBranch{,Zero}`?
    let has_join_candidate = function.blocks.iter().enumerate().any(|(pos, block)| {
        !removed[pos]
            && block.id != function.entry_block
            && matches!(block.origin, SelectedBlockOrigin::Source(_))
            && matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
            )
            && block
                .instructions
                .last()
                .is_some_and(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
    });
    if !has_join_candidate {
        return false;
    }

    let max_block_id = function
        .blocks
        .iter()
        .map(|b| b.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![usize::MAX; max_block_id + 1];
    for (pos, block) in function.blocks.iter().enumerate() {
        if !removed[pos] {
            id_to_pos[block.id.0 as usize] = pos;
        }
    }

    let mut pred_counts = vec![0u32; function.blocks.len()];
    let mut block_param_counts = vec![0u32; function.blocks.len()];
    let mut uses = vec![0u32; vreg_count];
    let bump = |uses: &mut [u32], reg: VirtualRegisterId, amount: u32| {
        if let Some(slot) = uses.get_mut(reg.0 as usize) {
            *slot = slot.saturating_add(amount);
        }
    };

    for vreg in &function.virtual_registers {
        match vreg.origin {
            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                let pos = id_to_pos
                    .get(block.0 as usize)
                    .copied()
                    .unwrap_or(usize::MAX);
                if pos != usize::MAX {
                    block_param_counts[pos] = block_param_counts[pos].saturating_add(1);
                }
            }
            VirtualRegisterOrigin::SpillAddress { register, .. } => {
                bump(&mut uses, register, 2);
                bump(&mut uses, vreg.id, 2);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => {
                bump(&mut uses, vreg.id, 2);
            }
            _ => {}
        }
        if vreg.entry_fixed_view.is_some() {
            bump(&mut uses, vreg.id, 2);
        }
    }

    for (pos, block) in function.blocks.iter().enumerate() {
        if removed[pos] {
            continue;
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    bump(&mut uses, op.virtual_register, 1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            let dst = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if dst != usize::MAX {
                pred_counts[dst] = pred_counts[dst].saturating_add(1);
            }
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    bump(&mut uses, argument, 1);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                        bump(&mut uses, reg, 2);
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    bump(&mut uses, pointer, 2);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        bump(&mut uses, argument, 2);
                    }
                }
            }
        }
    }

    struct BooleanJoin {
        j_pos: usize,
        j_id: SelectedBlockId,
        param: VirtualRegisterId,
        when_true: SelectedSuccessor,
        when_false: SelectedSuccessor,
        prov_no_work: SelectedInstructionProvenanceData,
        work: Vec<operation_evidence::provenance::WorkSettlement>,
    }

    let mut joins: Vec<BooleanJoin> = Vec::new();
    for (j_pos, block) in function.blocks.iter().enumerate() {
        if removed[j_pos]
            || block.id == function.entry_block
            || !matches!(block.origin, SelectedBlockOrigin::Source(_))
            || block_param_counts[j_pos] != 1
            || pred_counts[j_pos] == 0
            || function
                .boundary_settlements
                .iter()
                .any(|s| s.block == block.id)
        {
            continue;
        }
        let (j_term, when_true, when_false) = match &block.terminator {
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            } => (instruction, when_nonzero, when_zero),
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } => (instruction, when_nonzero, when_zero),
            _ => continue,
        };
        if !j_term.operands.is_empty()
            || !j_term.clobbers.is_empty()
            || !j_term.provenance.obligations.is_empty()
            || has_mem_access
                .get(j_term.id.0 as usize)
                .copied()
                .unwrap_or(false)
            || when_true.block == block.id
            || when_false.block == block.id
            || when_true.role != SelectedSuccessorRole::Semantic
            || when_false.role != SelectedSuccessorRole::Semantic
            || has_live_structural_bindings(when_true)
            || has_live_structural_bindings(when_false)
            || when_true.structural_case.is_some()
            || when_false.structural_case.is_some()
        {
            continue;
        }
        let Some(cmp) = block.instructions.last() else {
            continue;
        };
        if cmp.kind != SelectedInstructionKind::CompareI64Zero
            || cmp.operands.len() != 1
            || cmp.operands[0].access != RegisterOperandAccess::Use
            || cmp.operands[0].fixed_view.is_some()
            || cmp.operands[0].tied_to.is_some()
            || !cmp.provenance.obligations.is_empty()
            || has_mem_access
                .get(cmp.id.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        // Walk backwards through any pure `CopyI64` chain covering the entire
        // block down to index 0, verifying every intermediate register has a
        // single use (inside `block`) and ends at `block`'s `BlockParameter`.
        let mut cur = cmp.operands[0].virtual_register;
        let mut valid_chain = true;
        for inst in block.instructions[..block.instructions.len() - 1]
            .iter()
            .rev()
        {
            if inst.kind == SelectedInstructionKind::CopyI64
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && inst.operands[1].virtual_register == cur
                && inst.provenance.obligations.is_empty()
                && !has_mem_access
                    .get(inst.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && uses.get(cur.0 as usize).copied().unwrap_or(2) == 1
            {
                cur = inst.operands[0].virtual_register;
            } else {
                valid_chain = false;
                break;
            }
        }
        if !valid_chain {
            continue;
        }
        let Some(vreg) = function.virtual_registers.get(cur.0 as usize) else {
            continue;
        };
        if !matches!(
            vreg.origin,
            VirtualRegisterOrigin::BlockParameter { block: b, .. } if b == block.id
        ) || uses.get(cur.0 as usize).copied().unwrap_or(2) != 1
        {
            continue;
        }

        let mut prov_no_work = SelectedInstructionProvenanceData::default();
        let mut work = Vec::new();
        for inst in block.instructions.iter().chain(std::iter::once(j_term)) {
            let data = inst.provenance.clone().into_data();
            prov_no_work.operations.extend(data.operations);
            prov_no_work.values.extend(data.values);
            prov_no_work.edges.extend(data.edges);
            work.extend(data.work);
        }
        joins.push(BooleanJoin {
            j_pos,
            j_id: block.id,
            param: cur,
            when_true: when_true.clone(),
            when_false: when_false.clone(),
            prov_no_work,
            work,
        });
    }

    if joins.is_empty() {
        return false;
    }

    // Index join candidates densely by block position for O(1) predecessor lookup.
    let mut join_at_pos = vec![usize::MAX; function.blocks.len()];
    for (idx, join) in joins.iter().enumerate() {
        join_at_pos[join.j_pos] = idx;
    }

    let mut any_threaded = false;
    for p_pos in 0..function.blocks.len() {
        if removed[p_pos] {
            continue;
        }
        let (j_idx, arg) = {
            let p_block = &function.blocks[p_pos];
            let SelectedTerminator::Jump {
                instruction: p_jump,
                successor: p_succ,
            } = &p_block.terminator
            else {
                continue;
            };
            if !jump_instruction_is_plain(p_jump, has_mem_access)
                || has_live_structural_bindings(p_succ)
                || p_succ.structural_case.is_some()
            {
                continue;
            }
            let target_pos = id_to_pos
                .get(p_succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if target_pos == usize::MAX || target_pos == p_pos {
                continue;
            }
            let j_idx = join_at_pos[target_pos];
            if j_idx == usize::MAX {
                continue;
            }
            let expected_param = joins[j_idx].param;
            let mut found_arg = None;
            let mut multiple_or_other = false;
            for binding in &p_succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if parameter == expected_param && found_arg.is_none() {
                        found_arg = Some(argument);
                    } else {
                        multiple_or_other = true;
                        break;
                    }
                }
            }
            let Some(arg) = found_arg else {
                continue;
            };
            if multiple_or_other {
                continue;
            }
            (j_idx, arg)
        };

        // Walk backwards through any trailing single-use `CopyI64` chain (such as
        // `edge_transfers`' snapshot/transfer copies) to reach `MaterializeI64`.
        let mut cur_reg = arg;
        let mut scan = function.blocks[p_pos].instructions.len();
        while scan > 0 {
            let prev = &function.blocks[p_pos].instructions[scan - 1];
            if prev.kind == SelectedInstructionKind::CopyI64
                && prev.operands.len() == 2
                && prev.operands[0].access == RegisterOperandAccess::Use
                && prev.operands[1].access == RegisterOperandAccess::Def
                && prev.operands[0].fixed_view.is_none()
                && prev.operands[1].fixed_view.is_none()
                && prev.operands[0].tied_to.is_none()
                && prev.operands[1].tied_to.is_none()
                && prev.operands[1].virtual_register == cur_reg
                && prev.provenance.obligations.is_empty()
                && !has_mem_access
                    .get(prev.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && uses.get(cur_reg.0 as usize).copied().unwrap_or(2) == 1
                && function
                    .virtual_registers
                    .get(cur_reg.0 as usize)
                    .is_some_and(|vreg| {
                        matches!(
                            vreg.origin,
                            VirtualRegisterOrigin::InstructionResult { instruction, .. }
                                | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                                if instruction == prev.id
                        )
                    })
            {
                cur_reg = prev.operands[0].virtual_register;
                scan -= 1;
            } else {
                break;
            }
        }
        let Some(mat_idx) = scan.checked_sub(1) else {
            continue;
        };
        let p_id = function.blocks[p_pos].id;
        if function
            .boundary_settlements
            .iter()
            .any(|s| s.block == p_id && s.instruction_index as usize >= mat_idx)
        {
            continue;
        }
        let is_true = {
            let mat = &function.blocks[p_pos].instructions[mat_idx];
            let SelectedInstructionKind::MaterializeI64 { value } = mat.kind else {
                continue;
            };
            if mat.operands.len() != 1
                || mat.operands[0].access != RegisterOperandAccess::Def
                || mat.operands[0].virtual_register != cur_reg
                || mat.operands[0].fixed_view.is_some()
                || mat.operands[0].tied_to.is_some()
                || !mat.provenance.obligations.is_empty()
                || has_mem_access
                    .get(mat.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                || uses.get(cur_reg.0 as usize).copied().unwrap_or(2) != 1
            {
                continue;
            }
            let Some(arg_vreg) = function.virtual_registers.get(cur_reg.0 as usize) else {
                continue;
            };
            if !matches!(
                arg_vreg.origin,
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                    | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                    if instruction == mat.id
            ) {
                continue;
            }
            match value {
                semantic_vocabulary::IntegerValue::Unsigned(v) => v != 0,
                semantic_vocabulary::IntegerValue::Signed(v) => v != 0,
            }
        };

        let mut removed_ops = Vec::new();
        let mut removed_vals = Vec::new();
        let mut removed_edges = Vec::new();
        let mut removed_work = Vec::new();
        for inst in function.blocks[p_pos].instructions.drain(mat_idx..) {
            let data = inst.provenance.into_data();
            removed_ops.extend(data.operations);
            removed_vals.extend(data.values);
            removed_edges.extend(data.edges);
            removed_work.extend(data.work);
        }
        let join = &joins[j_idx];
        let mut new_succ = if is_true {
            join.when_true.clone()
        } else {
            join.when_false.clone()
        };
        let target_edge = new_succ.psi_edge;
        let target_work = std::mem::take(&mut new_succ.work);
        new_succ.role = SelectedSuccessorRole::Semantic;

        if let SelectedTerminator::Jump {
            instruction: p_jump,
            successor: p_succ,
        } = &mut function.blocks[p_pos].terminator
        {
            let mut combined_work = std::mem::take(&mut p_succ.work);
            combined_work.extend(removed_work);
            combined_work.extend(join.work.iter().cloned());
            combined_work.extend(target_work);
            new_succ.work = combined_work;

            let mut extra = SelectedInstructionProvenanceData {
                operations: removed_ops,
                values: removed_vals,
                edges: removed_edges,
                obligations: Vec::new(),
                work: Vec::new(),
            };
            extra.edges.extend(p_succ.psi_edge);
            extra
                .operations
                .extend(join.prov_no_work.operations.iter().copied());
            extra
                .values
                .extend(join.prov_no_work.values.iter().copied());
            extra.edges.extend(join.prov_no_work.edges.iter().copied());
            extra.edges.extend(target_edge);
            merge_provenance(&mut p_jump.provenance, extra);
            *p_succ = new_succ;
        }
        let _ = join.j_id;
        pred_counts[join.j_pos] = pred_counts[join.j_pos].saturating_sub(1);
        any_threaded = true;
    }

    if any_threaded {
        for join in &joins {
            if pred_counts[join.j_pos] == 0 {
                removed[join.j_pos] = true;
                // Mark the deleted join block's unused `BlockParameter` so
                // `prune_dead_metadata` drops it cleanly before renumbering.
                if let Some(vreg) = function.virtual_registers.get_mut(join.param.0 as usize) {
                    vreg.origin = VirtualRegisterOrigin::ActivationOwner;
                }
            }
        }
    }
    any_threaded
}

/// Fuse `MaterializeBoolean* -> [CopyI64*] -> CompareI64Zero -> ConditionalBranch{Zero,NonZero}`
/// sequences within each block (especially those exposed by jump contraction of
/// short-circuit `&&` / `||` joins). `MaterializeBoolean*` and `CopyI64` leave
/// CPU flags untouched on both AArch64 and x86-64, so the branch can test the
/// original comparison's live flags directly and drop dead boolean materializations
/// and copies while preserving their provenance and work on the branch.
fn fuse_materialized_boolean_branches(function: &mut SelectedFunction, removed: &[bool]) -> bool {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
        SelectedInstructionProvenanceData, SelectedStructuralTransport,
    };

    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let has_candidate = function.blocks.iter().enumerate().any(|(pos, block)| {
        !removed[pos]
            && matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
            )
            && block
                .instructions
                .last()
                .is_some_and(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
    });
    if !has_candidate {
        return false;
    }

    let mut uses = vec![0u32; vreg_count];
    let bump = |uses: &mut [u32], reg: VirtualRegisterId, amount: u32| {
        if let Some(slot) = uses.get_mut(reg.0 as usize) {
            *slot = slot.saturating_add(amount);
        }
    };
    let mut result_origin_inst: Vec<Option<SelectedInstructionId>> = vec![None; vreg_count];
    for vreg in &function.virtual_registers {
        match vreg.origin {
            VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                if let Some(slot) = result_origin_inst.get_mut(vreg.id.0 as usize) {
                    *slot = Some(instruction);
                }
            }
            VirtualRegisterOrigin::SpillAddress { register, .. } => {
                bump(&mut uses, register, 2);
                bump(&mut uses, vreg.id, 2);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {
                bump(&mut uses, vreg.id, 2);
            }
            _ => {}
        }
        if vreg.entry_fixed_view.is_some() {
            bump(&mut uses, vreg.id, 2);
        }
    }
    for (pos, block) in function.blocks.iter().enumerate() {
        if removed[pos] {
            continue;
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    bump(&mut uses, op.virtual_register, 1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    bump(&mut uses, argument, 2);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                        bump(&mut uses, reg, 2);
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    bump(&mut uses, pointer, 2);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        bump(&mut uses, argument, 2);
                    }
                }
            }
        }
    }

    let max_inst_id = function
        .instructions_and_terminators()
        .map(|i| i.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut has_mem = vec![false; max_inst_id];
    for access in &function.memory_accesses {
        if let Some(slot) = has_mem.get_mut(access.instruction.0 as usize) {
            *slot = true;
        }
    }
    let settlement_blocks: Vec<(SelectedBlockId, u32)> = function
        .boundary_settlements
        .iter()
        .map(|s| (s.block, s.instruction_index))
        .collect();

    let mut any_fused = false;
    for (pos, block) in function.blocks.iter_mut().enumerate() {
        if removed[pos] {
            continue;
        }
        if !matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
        ) {
            continue;
        }
        let Some(cmp_zero_idx) = block.instructions.len().checked_sub(1) else {
            continue;
        };
        let cmp_zero = &block.instructions[cmp_zero_idx];
        if cmp_zero.kind != SelectedInstructionKind::CompareI64Zero
            || cmp_zero.operands.len() != 1
            || cmp_zero.operands[0].access != RegisterOperandAccess::Use
            || cmp_zero.operands[0].fixed_view.is_some()
            || cmp_zero.operands[0].tied_to.is_some()
            || has_mem
                .get(cmp_zero.id.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        let mut cur_reg = cmp_zero.operands[0].virtual_register;
        let mut copy_chain: Vec<(usize, SelectedInstructionId, VirtualRegisterId)> = Vec::new();
        let mut scan = cmp_zero_idx;
        while scan > 0 {
            let prev = &block.instructions[scan - 1];
            if prev.kind == SelectedInstructionKind::CopyI64
                && prev.operands.len() == 2
                && prev.operands[0].access == RegisterOperandAccess::Use
                && prev.operands[1].access == RegisterOperandAccess::Def
                && prev.operands[0].fixed_view.is_none()
                && prev.operands[1].fixed_view.is_none()
                && prev.operands[0].tied_to.is_none()
                && prev.operands[1].tied_to.is_none()
                && prev.operands[1].virtual_register == cur_reg
                && !has_mem.get(prev.id.0 as usize).copied().unwrap_or(false)
            {
                let src = prev.operands[0].virtual_register;
                let dst = prev.operands[1].virtual_register;
                copy_chain.push((scan - 1, prev.id, dst));
                cur_reg = src;
                scan -= 1;
            } else {
                break;
            }
        }
        let Some(mat_idx) = scan.checked_sub(1) else {
            continue;
        };
        if settlement_blocks
            .iter()
            .any(|&(b, idx)| b == block.id && idx as usize >= mat_idx)
        {
            continue;
        }
        let mat = &block.instructions[mat_idx];
        if !matches!(
            mat.kind,
            SelectedInstructionKind::MaterializeBooleanEqual
                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan
                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
        ) || mat.operands.len() != 1
            || mat.operands[0].access != RegisterOperandAccess::Def
            || mat.operands[0].fixed_view.is_some()
            || mat.operands[0].tied_to.is_some()
            || mat.operands[0].virtual_register != cur_reg
            || has_mem.get(mat.id.0 as usize).copied().unwrap_or(false)
        {
            continue;
        }
        let mat_kind = mat.kind;
        let mat_inst_id = mat.id;

        // Determine which trailing `CopyI64`s and `MaterializeBoolean*` become
        // dead once `CompareI64Zero` is removed. `copy_chain` is ordered from
        // closest to `CompareI64Zero` back toward `mat_idx`.
        let mut dead_copies = 0usize;
        for &(_, copy_inst_id, dst) in &copy_chain {
            if uses.get(dst.0 as usize).copied().unwrap_or(2) == 1
                && result_origin_inst.get(dst.0 as usize).copied().flatten() == Some(copy_inst_id)
            {
                dead_copies += 1;
            } else {
                break;
            }
        }
        let mat_is_dead = dead_copies == copy_chain.len()
            && uses.get(cur_reg.0 as usize).copied().unwrap_or(2) == 1
            && result_origin_inst
                .get(cur_reg.0 as usize)
                .copied()
                .flatten()
                == Some(mat_inst_id);

        enum RewritePlan {
            Branch(SelectedInstructionKind),
            SwapCompareAndBranch(SelectedInstructionKind),
            BumpImmediateAndBranch(u128, SelectedInstructionKind),
        }

        let plan = match mat_kind {
            SelectedInstructionKind::MaterializeBooleanEqual => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchZero)
            }
            SelectedInstructionKind::MaterializeBooleanU64LessThan => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchU64LessThan)
            }
            SelectedInstructionKind::MaterializeBooleanI64LessThan => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchI64LessThan)
            }
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => {
                if !mat_is_dead || mat_idx == 0 {
                    continue;
                }
                let signed = mat_kind == SelectedInstructionKind::MaterializeBooleanI64LessOrEqual;
                let cmp = &block.instructions[mat_idx - 1];
                match cmp.kind {
                    SelectedInstructionKind::CompareI64
                        if cmp.operands.len() == 2
                            && cmp.operands[0].access == RegisterOperandAccess::Use
                            && cmp.operands[1].access == RegisterOperandAccess::Use
                            && cmp.operands[0].fixed_view.is_none()
                            && cmp.operands[1].fixed_view.is_none()
                            && cmp.operands[0].tied_to.is_none()
                            && cmp.operands[1].tied_to.is_none() =>
                    {
                        RewritePlan::SwapCompareAndBranch(if signed {
                            SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                        } else {
                            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                        })
                    }
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: semantic_vocabulary::IntegerValue::Unsigned(k),
                    } if k < 4095 => RewritePlan::BumpImmediateAndBranch(
                        k + 1,
                        if signed {
                            SelectedInstructionKind::ConditionalBranchI64LessThan
                        } else {
                            SelectedInstructionKind::ConditionalBranchU64LessThan
                        },
                    ),
                    SelectedInstructionKind::CompareI64Zero if !signed => {
                        RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchZero)
                    }
                    _ => continue,
                }
            }
            _ => continue,
        };

        let new_branch_kind = match plan {
            RewritePlan::Branch(kind) => kind,
            RewritePlan::SwapCompareAndBranch(kind) => {
                let ops = &mut block.instructions[mat_idx - 1].operands;
                let (first, rest) = ops.split_at_mut(1);
                std::mem::swap(
                    &mut first[0].virtual_register,
                    &mut rest[0].virtual_register,
                );
                kind
            }
            RewritePlan::BumpImmediateAndBranch(next_imm, kind) => {
                block.instructions[mat_idx - 1].kind =
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: semantic_vocabulary::IntegerValue::Unsigned(next_imm),
                    };
                kind
            }
        };

        // Remove `CompareI64Zero`, dead `CopyI64`s, and dead `MaterializeBoolean*`
        // from the tail of `block.instructions`, preserving their provenance on
        // the branch terminator.
        let mut remove_from = cmp_zero_idx;
        if dead_copies > 0 {
            remove_from = copy_chain[dead_copies - 1].0;
            if mat_is_dead {
                remove_from = mat_idx;
            }
        } else if mat_is_dead {
            remove_from = mat_idx;
        }
        let mut merged_prov = SelectedInstructionProvenanceData::default();
        for inst in block.instructions.drain(remove_from..) {
            let extra = inst.provenance.into_data();
            merged_prov.operations.extend(extra.operations);
            merged_prov.values.extend(extra.values);
            merged_prov.edges.extend(extra.edges);
            merged_prov.obligations.extend(extra.obligations);
            merged_prov.work.extend(extra.work);
        }

        // Replace terminator with the fused condition preserving `when_true`
        // (`when_nonzero` of the original `CompareI64Zero` branch) and `when_false`.
        let placeholder_inst = terminator_instruction(&block.terminator).clone();
        let old_term = std::mem::replace(
            &mut block.terminator,
            SelectedTerminator::Return {
                instruction: placeholder_inst,
                psi_return_edge: semantic_vocabulary::EdgeId::new(1)
                    .expect("placeholder return edge is non-zero"),
            },
        );
        let (mut term_inst, when_true, when_false, fallthrough_is_true) = match old_term {
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            } => (instruction, when_nonzero, when_zero, false),
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } => (instruction, when_nonzero, when_zero, true),
            _ => unreachable!(),
        };
        // Preserve the original fallthrough target block so we never disturb
        // `encoding-and-layout`'s unique-fallthrough invariant.
        let fused_kind = if fallthrough_is_true {
            match new_branch_kind {
                SelectedInstructionKind::ConditionalBranchZero => {
                    SelectedInstructionKind::ConditionalBranchNonZero
                }
                SelectedInstructionKind::ConditionalBranchU64LessThan => {
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                }
                SelectedInstructionKind::ConditionalBranchI64LessThan => {
                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                }
                SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
                    SelectedInstructionKind::ConditionalBranchU64LessThan
                }
                SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
                    SelectedInstructionKind::ConditionalBranchI64LessThan
                }
                _ => unreachable!(),
            }
        } else {
            new_branch_kind
        };
        term_inst.kind = fused_kind;
        merge_provenance(&mut term_inst.provenance, merged_prov);
        block.terminator = match (fused_kind, fallthrough_is_true) {
            (SelectedInstructionKind::ConditionalBranchZero, false) => {
                SelectedTerminator::ConditionalBranchZero {
                    instruction: term_inst,
                    when_zero: when_true,
                    when_nonzero: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchNonZero, true) => {
                SelectedTerminator::ConditionalBranch {
                    instruction: term_inst,
                    when_nonzero: when_false,
                    when_zero: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64LessThan, false) => {
                SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: term_inst,
                    when_less: when_true,
                    when_not_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual, true) => {
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_false,
                    when_less: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64LessThan, false) => {
                SelectedTerminator::ConditionalBranchI64LessThan {
                    instruction: term_inst,
                    when_less: when_true,
                    when_not_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual, true) => {
                SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_false,
                    when_less: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual, false) => {
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_true,
                    when_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64LessThan, true) => {
                SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: term_inst,
                    when_less: when_false,
                    when_not_less: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual, false) => {
                SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_true,
                    when_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64LessThan, true) => {
                SelectedTerminator::ConditionalBranchI64LessThan {
                    instruction: term_inst,
                    when_less: when_false,
                    when_not_less: when_true,
                }
            }
            _ => unreachable!(),
        };
        any_fused = true;
    }
    any_fused
}

fn remove_blocks(blocks: &mut selected_instructions::SelectedBlocks, removed: &[bool]) {
    let mut rows: Vec<&mut selected_instructions::SelectedBlock> = blocks.iter_mut().collect();
    let mut kept = 0usize;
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

fn has_live_structural_bindings(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.structural_bindings.iter().any(|binding| {
        !matches!(
            binding.transport,
            selected_instructions::SelectedStructuralTransport::Unused
        )
    })
}

fn jump_instruction_is_plain(inst: &SelectedInstruction, has_mem_access: &[bool]) -> bool {
    inst.kind == SelectedInstructionKind::Jump
        && inst.operands.is_empty()
        && inst.clobbers.is_empty()
        && inst.provenance.obligations.is_empty()
        && !has_mem_access
            .get(inst.id.0 as usize)
            .copied()
            .unwrap_or(false)
}

fn terminator_accepts_merged_edges(terminator: &SelectedTerminator) -> bool {
    matches!(
        terminator,
        SelectedTerminator::Jump { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
    )
}

#[allow(clippy::too_many_arguments)]
fn can_fold_target(
    function: &SelectedFunction,
    a: &selected_instructions::SelectedBlock,
    b: &selected_instructions::SelectedBlock,
    jump_to_b: &SelectedInstruction,
    edge_to_b: &selected_instructions::SelectedSuccessor,
    via_edge: Option<(
        &selected_instructions::SelectedBlock,
        &SelectedInstruction,
        &selected_instructions::SelectedSuccessor,
    )>,
    copy_spec: &CopySpec,
    block_access_owner: &[Option<BlockId>],
) -> bool {
    if matches!(
        b.terminator,
        SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
    ) {
        return false;
    }
    if matches!(b.terminator, SelectedTerminator::TailCall { .. })
        && (!jump_to_b.provenance.operations.is_empty()
            || via_edge.is_some_and(|(_, e_jump, _)| !e_jump.provenance.operations.is_empty()))
    {
        return false;
    }

    // Preserve `OperationContinuation` ownership and `SelectedMemoryAccessOrigin::Block`
    // correspondence (`established_views`) when crossing source-block boundaries.
    let a_source = a.source_block();
    if b.source_block() != a_source {
        if terminator_successors(&b.terminator).iter().any(|next| {
            matches!(
                next.role,
                SelectedSuccessorRole::OperationContinuation { .. }
            )
        }) {
            return false;
        }
        if b.instructions.iter().any(|inst| {
            block_access_owner
                .get(inst.id.0 as usize)
                .copied()
                .flatten()
                .is_some_and(|owner| owner != a_source)
        }) {
            return false;
        }
        let b_term_id = terminator_instruction(&b.terminator).id.0 as usize;
        if block_access_owner
            .get(b_term_id)
            .copied()
            .flatten()
            .is_some_and(|owner| owner != a_source)
        {
            return false;
        }
    }
    if let Some((e, _, _)) = via_edge
        && e.instructions.iter().any(|inst| {
            block_access_owner
                .get(inst.id.0 as usize)
                .copied()
                .flatten()
                .is_some_and(|owner| owner != a_source)
        })
    {
        return false;
    }

    let mut has_live_binding = false;
    let mut bound_params: Vec<VirtualRegisterId> = Vec::new();
    for binding in &edge_to_b.bindings {
        match binding.transport {
            SelectedValueTransport::Registers { parameter, .. } => {
                let Some(reg) = function.virtual_registers.get(parameter.0 as usize) else {
                    return false;
                };
                if !copy_spec.supports(reg.class) {
                    return false;
                }
                has_live_binding = true;
                bound_params.push(parameter);
            }
            SelectedValueTransport::Unused => {}
        }
    }
    bound_params.sort_unstable();

    // Every `BlockParameter` of `B` must be bound by this single incoming edge.
    for reg in &function.virtual_registers {
        if matches!(
            reg.origin,
            VirtualRegisterOrigin::BlockParameter { block, .. } if block == b.id
        ) && bound_params.binary_search(&reg.id).is_err()
        {
            return false;
        }
    }

    let has_merged_provenance = !edge_to_b.work.is_empty()
        || !jump_to_b.provenance.work.is_empty()
        || !jump_to_b.provenance.edges.is_empty()
        || !jump_to_b.provenance.operations.is_empty()
        || !jump_to_b.provenance.values.is_empty()
        || via_edge.is_some_and(|(_, a_jump, a_succ)| {
            !a_succ.work.is_empty()
                || !a_jump.provenance.work.is_empty()
                || !a_jump.provenance.edges.is_empty()
                || !a_jump.provenance.operations.is_empty()
                || !a_jump.provenance.values.is_empty()
        });
    !(has_merged_provenance && !has_live_binding && !terminator_accepts_merged_edges(&b.terminator))
}

struct EmittedCopies {
    instructions: Vec<SelectedInstruction>,
    leftover: Option<selected_instructions::SelectedInstructionProvenanceData>,
}

#[allow(clippy::too_many_arguments)]
fn emit_binding_copies(
    function: &mut SelectedFunction,
    bindings: &[selected_instructions::SelectedValueBinding],
    copy_spec: &CopySpec,
    catalog: &PreparedRegisterConstraintCatalog,
    next_inst_id: &mut u32,
    source_edge: Option<semantic_vocabulary::EdgeId>,
    pending: selected_instructions::SelectedInstructionProvenanceData,
) -> Result<EmittedCopies, SelectedInstructionError> {
    let mut copies = Vec::new();
    let mut pending = Some(pending);

    for binding in bindings {
        let SelectedValueTransport::Registers {
            argument,
            parameter,
        } = binding.transport
        else {
            continue;
        };
        let id = SelectedInstructionId(*next_inst_id);
        *next_inst_id = next_inst_id
            .checked_add(1)
            .ok_or_else(SelectedInstructionError::custody)?;
        let mut data = pending.take().unwrap_or_default();
        data.values.push(binding.semantic.parameter);
        data.edges.extend(source_edge);
        sort_dedup_provenance(&mut data);
        let provenance = SelectedInstructionProvenance::from_data(data);

        let class = function.virtual_registers[parameter.0 as usize].class;
        let (kind, key) = copy_spec
            .kind_and_key(class)
            .ok_or_else(SelectedInstructionError::custody)?;
        copies.push(instruction(
            id,
            kind,
            key,
            &[argument, parameter],
            provenance,
            catalog,
        )?);
        function.virtual_registers[parameter.0 as usize].origin =
            VirtualRegisterOrigin::InstructionResult {
                instruction: id,
                source_value: binding.semantic.parameter,
            };
    }

    let leftover = pending.filter(|data| {
        !data.operations.is_empty()
            || !data.values.is_empty()
            || !data.edges.is_empty()
            || !data.work.is_empty()
    });
    Ok(EmittedCopies {
        instructions: copies,
        leftover,
    })
}

fn sort_dedup_provenance(data: &mut selected_instructions::SelectedInstructionProvenanceData) {
    data.operations.sort();
    data.operations.dedup();
    data.values.sort();
    data.values.dedup();
    data.edges.sort();
    data.edges.dedup();
}

fn merge_provenance(
    target: &mut SelectedInstructionProvenance,
    extra: selected_instructions::SelectedInstructionProvenanceData,
) {
    let mut data = target.clone().into_data();
    data.operations.extend(extra.operations);
    data.values.extend(extra.values);
    data.edges.extend(extra.edges);
    data.obligations.extend(extra.obligations);
    data.work.extend(extra.work);
    sort_dedup_provenance(&mut data);
    data.obligations.sort();
    data.obligations.dedup();
    *target = SelectedInstructionProvenance::from_data(data);
}

fn shift_settlements(
    function: &mut SelectedFunction,
    from: SelectedBlockId,
    to: SelectedBlockId,
    offset: u32,
) {
    if function.boundary_settlements.is_empty() {
        return;
    }
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    for settlement in &mut contracts.boundary_settlements {
        if settlement.block == from {
            settlement.block = to;
            settlement.instruction_index += offset;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::contract;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedSelectionConstraints,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId};

    fn jump_inst(
        id: u32,
        key: register_model::RegisterConstraintKey,
        catalog: &register_model::PreparedRegisterConstraintCatalog,
    ) -> SelectedInstruction {
        let row = crate::instruction_selection::selection::constraints::row(catalog, key)
            .expect("jump constraint row");
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: key,
            operands: Vec::new(),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn ret_inst(id: u32, key: register_model::RegisterConstraintKey) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: key,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn jump_edge(target: u32, source_target: u64, edge: u64) -> SelectedSuccessor {
        let psi_edge = EdgeId::new(edge).unwrap();
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(psi_edge),
            block: SelectedBlockId(target),
            source_target: BlockId::new(source_target).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: vec![WorkSettlement {
                site: PsiProvenance::Edge(psi_edge),
                units: 1,
            }],
        }
    }

    #[test]
    fn contracts_single_predecessor_jump_chain_preserving_work_and_edges() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::macos_arm64(),
        )
        .expect("baseline target register environment");
        let constraints = SelectedSelectionConstraints {
            keys: env.selected_keys(),
            fixed_inputs: Vec::new(),
        };
        let keys = &constraints.keys;
        let catalog = env.constraints();
        let blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(0, keys.jump, catalog),
                    successor: jump_edge(1, 2, 10),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(1, keys.jump, catalog),
                    successor: jump_edge(2, 3, 11),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(2, keys.return_unit),
                    psi_return_edge: EdgeId::new(12).unwrap(),
                },
            },
        ];
        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };

        contract(&mut function, &constraints, catalog).expect("contraction succeeds");

        assert_eq!(function.blocks.len(), 1);
        assert!(function.ids_are_positions());
        let SelectedTerminator::Return { instruction, .. } = &function.blocks[0].terminator else {
            panic!("expected contracted Return terminator");
        };
        assert_eq!(
            instruction.provenance.edges,
            vec![EdgeId::new(10).unwrap(), EdgeId::new(11).unwrap()]
        );
        assert_eq!(instruction.provenance.work.len(), 2);
        assert!(instruction.provenance.work_settles_only_claimed_sites());
    }

    #[test]
    fn threads_short_circuit_boolean_join_and_fuses_trailing_materialized_branch() {
        use operation_operands::values::ValueBinding;
        use selected_instructions::{
            SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{IntegerValue, ScalarType, ValueId};

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::macos_arm64(),
        )
        .expect("baseline target register environment");
        let constraints = SelectedSelectionConstraints {
            keys: env.selected_keys(),
            fixed_inputs: Vec::new(),
        };
        let keys = &constraints.keys;
        let catalog = env.constraints();
        let gpr_class =
            crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
                .unwrap()
                .operands[0]
                .class;
        let inst = |id: u32,
                    kind: SelectedInstructionKind,
                    key: register_model::RegisterConstraintKey,
                    ops: &[VirtualRegisterId]| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                kind,
                key,
                ops,
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .unwrap()
        };

        // v0: entry parameter `c`
        // v1: MaterializeI64(1) in E1 (id=2)
        // v2: CopyI64(v1 -> v2) in E1 (id=3)
        // v3: MaterializeBooleanEqual in arm2 (id=6)
        // v4: BlockParameter of J (block 3)
        let v0 = VirtualRegisterId(0);
        let v1 = VirtualRegisterId(1);
        let v2 = VirtualRegisterId(2);
        let v3 = VirtualRegisterId(3);
        let v4 = VirtualRegisterId(4);
        let vregs = vec![
            VirtualRegister {
                id: v0,
                scalar_type: ScalarType::Boolean,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v1,
                scalar_type: ScalarType::Boolean,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v2,
                scalar_type: ScalarType::Boolean,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v3,
                scalar_type: ScalarType::Boolean,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v4,
                scalar_type: ScalarType::Boolean,
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: ValueId::new(4).unwrap(),
                    block: SelectedBlockId(3),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let mut e1_to_j = jump_edge(3, 4, 12);
        e1_to_j.role = SelectedSuccessorRole::EdgeTransferContinuation;
        e1_to_j.bindings.push(SelectedValueBinding {
            semantic: ValueBinding {
                parameter: ValueId::new(4).unwrap(),
                argument: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Boolean,
            },
            transport: SelectedValueTransport::Registers {
                argument: v2,
                parameter: v4,
            },
        });
        let mut arm2_to_j = jump_edge(3, 4, 13);
        arm2_to_j.bindings.push(SelectedValueBinding {
            semantic: ValueBinding {
                parameter: ValueId::new(4).unwrap(),
                argument: ValueId::new(3).unwrap(),
                scalar_type: ScalarType::Boolean,
            },
            transport: SelectedValueTransport::Registers {
                argument: v3,
                parameter: v4,
            },
        });

        let blocks = vec![
            // Block 0 (arm1): cmp c, #32; b.eq E1 (block 1) else arm2 (block 2)
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![inst(
                    0,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(32),
                    },
                    keys.compare_i64_immediate,
                    &[v0],
                )],
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: inst(
                        1,
                        SelectedInstructionKind::ConditionalBranchZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_zero: jump_edge(1, 4, 10),
                    when_nonzero: jump_edge(2, 2, 11),
                },
            },
            // Block 1 (E1): EdgeTransfer materializing `true` -> CopyI64 -> Jump J
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(10).unwrap(),
                    target: BlockId::new(4).unwrap(),
                },
                instructions: vec![
                    inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        &[v1],
                    ),
                    inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        &[v1, v2],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(4, keys.jump, catalog),
                    successor: e1_to_j,
                },
            },
            // Block 2 (arm2): cmp c, #13; cset eq v3; Jump J(v3 -> v4)
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![
                    inst(
                        5,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(13),
                        },
                        keys.compare_i64_immediate,
                        &[v0],
                    ),
                    inst(
                        6,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[v3],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(7, keys.jump, catalog),
                    successor: arm2_to_j,
                },
            },
            // Block 3 (J): cmp v4, #0; b.ne T (block 4) else F (block 5)
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![inst(
                    8,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[v4],
                )],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: inst(
                        9,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_nonzero: jump_edge(4, 5, 14),
                    when_zero: jump_edge(5, 6, 15),
                },
            },
            // Block 4 (T)
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(10, keys.return_unit),
                    psi_return_edge: EdgeId::new(16).unwrap(),
                },
            },
            // Block 5 (F)
            SelectedBlock {
                id: SelectedBlockId(5),
                origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(11, keys.return_unit),
                    psi_return_edge: EdgeId::new(17).unwrap(),
                },
            },
        ];

        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };

        contract(&mut function, &constraints, catalog).expect("contraction succeeds");

        // E1 and J are eliminated; fallthrough ordering places arm1 (0) -> arm2 (1) -> F (2), then T (3).
        assert_eq!(function.blocks.len(), 4);
        assert!(function.ids_are_positions());
        // arm1 jumps straight to T (block 3) with all three edge-work items kept on the taken edge.
        let SelectedTerminator::ConditionalBranchZero {
            instruction: arm1_term,
            when_zero: arm1_taken,
            when_nonzero: arm1_fallthrough,
        } = &function.blocks[0].terminator
        else {
            panic!("expected arm1 ConditionalBranchZero");
        };
        assert_eq!(arm1_taken.block, SelectedBlockId(3));
        assert_eq!(arm1_fallthrough.block, SelectedBlockId(1));
        assert!(arm1_term.provenance.work.is_empty());
        assert_eq!(arm1_taken.work.len(), 3);

        // arm2 fused away MaterializeBooleanEqual + CopyI64 + CompareI64Zero into ConditionalBranchZero.
        assert_eq!(function.blocks[1].instructions.len(), 1);
        assert!(matches!(
            function.blocks[1].instructions[0].kind,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(13)
            }
        ));
        let SelectedTerminator::ConditionalBranchZero {
            when_zero: arm2_taken,
            when_nonzero: arm2_fallthrough,
            ..
        } = &function.blocks[1].terminator
        else {
            panic!(
                "expected fused arm2 ConditionalBranchZero, got {:?}",
                function.blocks[1].terminator
            );
        };
        assert_eq!(arm2_taken.block, SelectedBlockId(3));
        assert_eq!(arm2_fallthrough.block, SelectedBlockId(2));
        // Dead temporary vregs (v1, v2, v3, v4) were pruned cleanly, leaving only entry parameter v0.
        assert_eq!(function.virtual_registers.len(), 1);
    }

    #[test]
    fn preserves_fallthrough_polarity_and_live_boolean_uses_when_fusing() {
        use operation_operands::values::ValueBinding;
        use selected_instructions::{
            SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{IntegerValue, ScalarType, ValueId};

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::macos_arm64(),
        )
        .expect("baseline target register environment");
        let constraints = SelectedSelectionConstraints {
            keys: env.selected_keys(),
            fixed_inputs: Vec::new(),
        };
        let keys = &constraints.keys;
        let catalog = env.constraints();
        let gpr_class =
            crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
                .unwrap()
                .operands[0]
                .class;
        let inst = |id: u32,
                    kind: SelectedInstructionKind,
                    key: register_model::RegisterConstraintKey,
                    ops: &[VirtualRegisterId]| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                kind,
                key,
                ops,
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .unwrap()
        };

        // Case 1 (positive): `x <= 5` with `ConditionalBranchZero` (fallthrough = T)
        // must bump immediate to `6` and invert to `ConditionalBranchU64GreaterOrEqual`
        // so `T` stays in the fallthrough slot (`when_less`).
        let v0 = VirtualRegisterId(0);
        let v1 = VirtualRegisterId(1);
        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: v0,
                        scalar_type: ScalarType::Boolean,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v1,
                        scalar_type: ScalarType::Boolean,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(2).unwrap(),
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
                        inst(
                            0,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(5),
                            },
                            keys.compare_i64_immediate,
                            &[v0],
                        ),
                        inst(
                            1,
                            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                            keys.materialize_boolean,
                            &[v1],
                        ),
                        inst(
                            2,
                            SelectedInstructionKind::CompareI64Zero,
                            keys.compare_i64_zero,
                            &[v1],
                        ),
                    ],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: inst(
                            3,
                            SelectedInstructionKind::ConditionalBranchZero,
                            keys.conditional_branch,
                            &[],
                        ),
                        when_zero: jump_edge(2, 3, 10),
                        when_nonzero: jump_edge(1, 2, 11),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(4, keys.return_unit),
                        psi_return_edge: EdgeId::new(12).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(5, keys.return_unit),
                        psi_return_edge: EdgeId::new(13).unwrap(),
                    },
                },
            ]
            .into(),
        };

        contract(&mut function, &constraints, catalog).expect("contraction succeeds");
        assert!(function.ids_are_positions());
        assert_eq!(function.blocks[0].instructions.len(), 1);
        assert!(matches!(
            function.blocks[0].instructions[0].kind,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(6)
            }
        ));
        let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less: taken_false,
            when_less: fallthrough_true,
            ..
        } = &function.blocks[0].terminator
        else {
            panic!(
                "expected inverted ConditionalBranchU64GreaterOrEqual preserving fallthrough, got {:?}",
                function.blocks[0].terminator
            );
        };
        assert_eq!(taken_false.block, SelectedBlockId(2));
        assert_eq!(fallthrough_true.block, SelectedBlockId(1));

        // Case 2 (negative): when the materialized boolean `v1` has a live edge use,
        // `MaterializeBooleanEqual` must be preserved while only `CompareI64Zero` is removed.
        let v2 = VirtualRegisterId(2);
        let mut live_edge = jump_edge(1, 2, 20);
        live_edge.bindings.push(SelectedValueBinding {
            semantic: ValueBinding {
                parameter: ValueId::new(3).unwrap(),
                argument: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Boolean,
            },
            transport: SelectedValueTransport::Registers {
                argument: v1,
                parameter: v2,
            },
        });
        let mut live_fn = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: v0,
                        scalar_type: ScalarType::Boolean,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v1,
                        scalar_type: ScalarType::Boolean,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v2,
                        scalar_type: ScalarType::Boolean,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value: ValueId::new(3).unwrap(),
                            block: SelectedBlockId(1),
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
                        inst(
                            0,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(7),
                            },
                            keys.compare_i64_immediate,
                            &[v0],
                        ),
                        inst(
                            1,
                            SelectedInstructionKind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            &[v1],
                        ),
                        inst(
                            2,
                            SelectedInstructionKind::CompareI64Zero,
                            keys.compare_i64_zero,
                            &[v1],
                        ),
                    ],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: inst(
                            3,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            keys.conditional_branch,
                            &[],
                        ),
                        when_nonzero: live_edge,
                        when_zero: jump_edge(2, 3, 21),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(4, keys.return_unit),
                        psi_return_edge: EdgeId::new(22).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(5, keys.return_unit),
                        psi_return_edge: EdgeId::new(23).unwrap(),
                    },
                },
            ]
            .into(),
        };

        contract(&mut live_fn, &constraints, catalog).expect("contraction succeeds");
        assert!(live_fn.ids_are_positions());
        assert_eq!(live_fn.blocks[0].instructions.len(), 2);
        assert_eq!(
            live_fn.blocks[0].instructions[1].kind,
            SelectedInstructionKind::MaterializeBooleanEqual
        );
        assert!(matches!(
            live_fn.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchZero { .. }
        ));
    }

    #[test]
    fn orders_edge_transfer_immediately_after_unconditional_jump_predecessor() {
        use std::sync::Arc;

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::macos_arm64(),
        )
        .expect("aarch64 env");
        let constraints = SelectedSelectionConstraints {
            keys: env.selected_keys(),
            fixed_inputs: Vec::new(),
        };
        let keys = &constraints.keys;
        let catalog = env.constraints();

        let branch = |id: u32| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::ConditionalBranchNonZero,
                keys.conditional_branch,
                &[],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("branch")
        };

        // Entry (0) branches to Taken (1) or falls through to Fall (2).
        // Taken (1) unconditionally jumps to EdgeTransfer (4) -> Join (3).
        // Fall (2) unconditionally jumps to EdgeTransfer (5) -> Join (3).
        // `edge_transfers::prepare` appends EdgeTransfer blocks (4, 5) at the end,
        // forcing double-hop jumps unless `order_blocks_for_fallthrough` pairs
        // each EdgeTransfer right after its unconditional-jump predecessor.
        let mut e4_succ = jump_edge(3, 4, 14);
        e4_succ.role = SelectedSuccessorRole::EdgeTransferContinuation;
        let mut e5_succ = jump_edge(3, 4, 15);
        e5_succ.role = SelectedSuccessorRole::EdgeTransferContinuation;

        let mut function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                // 0: Entry -> taken=1, fallthrough=2
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: branch(0),
                        when_nonzero: jump_edge(1, 2, 10),
                        when_zero: jump_edge(2, 3, 11),
                    },
                },
                // 1: Taken -> Jump -> 4 (EdgeTransfer)
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(1, keys.jump, catalog),
                        successor: jump_edge(4, 4, 12),
                    },
                },
                // 2: Fall -> Jump -> 5 (EdgeTransfer)
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(2, keys.jump, catalog),
                        successor: jump_edge(5, 4, 13),
                    },
                },
                // 3: Join -> Return
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(3, keys.return_unit),
                        psi_return_edge: EdgeId::new(16).unwrap(),
                    },
                },
                // 4: EdgeTransfer for Taken
                SelectedBlock {
                    id: SelectedBlockId(4),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(14).unwrap(),
                        target: BlockId::new(4).unwrap(),
                    },
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(4, keys.jump, catalog),
                        successor: e4_succ,
                    },
                },
                // 5: EdgeTransfer for Fall
                SelectedBlock {
                    id: SelectedBlockId(5),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(15).unwrap(),
                        target: BlockId::new(4).unwrap(),
                    },
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(5, keys.jump, catalog),
                        successor: e5_succ,
                    },
                },
            ]
            .into(),
        };

        assert!(super::order_blocks_for_fallthrough(&mut function));
        selected_instructions::compaction::renumber_function(&mut function);
        assert!(function.ids_are_positions());
        // Expected order: Entry(0) -> Fall(1) -> E5(2) -> Join(3), then Taken(4) -> E4(5).
        assert_eq!(function.blocks.len(), 6);
        assert!(matches!(
            function.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch {
                ref when_nonzero,
                ref when_zero,
                ..
            } if when_zero.block == SelectedBlockId(1) && when_nonzero.block == SelectedBlockId(4)
        ));
        assert!(matches!(
            function.blocks[1].terminator,
            SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(2)
        ));
        assert!(matches!(
            function.blocks[2].origin,
            SelectedBlockOrigin::EdgeTransfer { .. }
        ));
        assert!(matches!(
            function.blocks[2].terminator,
            SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(3)
        ));
        assert!(matches!(
            function.blocks[3].terminator,
            SelectedTerminator::Return { .. }
        ));
        assert!(matches!(
            function.blocks[4].terminator,
            SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(5)
        ));
        assert!(matches!(
            function.blocks[5].origin,
            SelectedBlockOrigin::EdgeTransfer { .. }
        ));
        assert!(matches!(
            function.blocks[5].terminator,
            SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(3)
        ));
    }

    #[test]
    fn forwards_entry_fixed_view_into_matching_first_call_and_respects_clobbers() {
        use register_model::{RegisterOperandAccess, RegisterViewId};
        use selected_instructions::{
            SelectedOperand, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
        use std::sync::Arc;

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::macos_arm64(),
        )
        .expect("aarch64 env");
        let constraints = SelectedSelectionConstraints {
            keys: env.selected_keys(),
            fixed_inputs: Vec::new(),
        };
        let keys = &constraints.keys;
        let catalog = env.constraints();
        let gpr_class =
            crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
                .unwrap()
                .operands[0]
                .class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let fixed_x0 = RegisterViewId(0);
        let fixed_x1 = RegisterViewId(1);

        let build_case = |target_view: RegisterViewId, add_post_use: bool| {
            let v_entry = VirtualRegisterId(0);
            let v_saved = VirtualRegisterId(1);
            let v_arg = VirtualRegisterId(2);
            let v_post = VirtualRegisterId(3);
            let copy_entry = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(0),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_entry, v_saved],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("copy entry");
            let copy_arg = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(1),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_saved, v_arg],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("copy arg");
            // Synthetic call-like fixed-view consumer with a clobber.
            let mut consumer = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_arg, v_post],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("consumer");
            consumer.operands[0].fixed_view = Some(target_view);
            consumer.clobbers.push(env.physical().model().units[0].id);

            let mut insts = vec![copy_entry, copy_arg, consumer];
            let mut vregs = vec![
                VirtualRegister {
                    id: v_entry,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(fixed_x0),
                },
                VirtualRegister {
                    id: v_saved,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_arg,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_post,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            let ret_id = if add_post_use {
                let v_after = VirtualRegisterId(4);
                let after = crate::instruction_selection::selection::constraints::instruction(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[v_saved, v_after],
                    SelectedInstructionProvenance::default(),
                    catalog,
                )
                .expect("after");
                insts.push(after);
                vregs.push(VirtualRegister {
                    id: v_after,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                4
            } else {
                3
            };
            let mut ret = ret_inst(ret_id, keys.return_unit);
            ret.operands.push(SelectedOperand {
                operand: 0,
                virtual_register: v_post,
                class: gpr_class,
                access: RegisterOperandAccess::Use,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            });
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    local_storage_slots: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: ret,
                        psi_return_edge: EdgeId::new(10).unwrap(),
                    },
                }]
                .into(),
            }
        };

        // Positive case (with post-call use of `v_saved`): rewrites `copy_arg` to
        // read `v_entry` directly while keeping `copy_entry` for the post-call use.
        let mut positive = build_case(fixed_x0, true);
        super::forward_entry_fixed_views(&mut positive);
        assert_eq!(positive.blocks[0].instructions.len(), 4);
        assert_eq!(
            positive.blocks[0].instructions[1].operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        // Post-call copy still reads `v_saved` (clobber stopped forwarding).
        assert_eq!(
            positive.blocks[0].instructions[3].operands[0].virtual_register,
            VirtualRegisterId(1)
        );

        // Positive case (no post-call use): forwards AND drops the dead entry save copy.
        let mut wrapper = build_case(fixed_x0, false);
        super::forward_entry_fixed_views(&mut wrapper);
        assert!(wrapper.ids_are_positions());
        assert_eq!(wrapper.blocks[0].instructions.len(), 2);
        assert_eq!(
            wrapper.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );

        // Negative case: consumer requires a different fixed view (`fixed_x1 != fixed_x0`),
        // so `copy_arg` must keep reading `v_saved`.
        let mut mismatched = build_case(fixed_x1, true);
        super::forward_entry_fixed_views(&mut mismatched);
        assert_eq!(
            mismatched.blocks[0].instructions[1].operands[0].virtual_register,
            VirtualRegisterId(1)
        );
    }

    #[test]
    fn tail_duplicates_empty_return_in_leaf_function_and_skips_framed_function() {
        use operation_operands::values::ValueBinding;
        use register_model::RegisterOperandAccess;
        use selected_instructions::{
            LocalStorageSlotId, SelectedInstructionProvenanceData, SelectedLocalStorageSlot,
            SelectedOperand, SelectedValueBinding, SelectedValueTransport, VirtualRegister,
            VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, ValueId,
        };
        use std::sync::Arc;

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::host(),
        )
        .expect("baseline target register environment");
        let constraints = SelectedSelectionConstraints {
            keys: env.selected_keys(),
            fixed_inputs: Vec::new(),
        };
        let keys = &constraints.keys;
        let catalog = env.constraints();
        let gpr_class =
            crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
                .unwrap()
                .operands[0]
                .class;
        let inst = |id: u32,
                    kind: SelectedInstructionKind,
                    key: register_model::RegisterConstraintKey,
                    ops: &[VirtualRegisterId]| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                kind,
                key,
                ops,
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .unwrap()
        };
        let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let build_case = |has_local_slot: bool| -> SelectedFunction {
            let b0 = SelectedBlockId(0);
            let b1 = SelectedBlockId(1);
            let b2 = SelectedBlockId(2);
            let b3 = SelectedBlockId(3);

            let v_in = VirtualRegisterId(0);
            let v_c1 = VirtualRegisterId(1);
            let v_c0 = VirtualRegisterId(2);
            let v_param = VirtualRegisterId(3);
            let v_ret = VirtualRegisterId(4);

            let vregs = vec![
                VirtualRegister {
                    id: v_in,
                    scalar_type: i64_scalar,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_c1,
                    scalar_type: i64_scalar,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_c0,
                    scalar_type: i64_scalar,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_param,
                    scalar_type: i64_scalar,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: b3,
                        parameter_index: 0,
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_ret,
                    scalar_type: i64_scalar,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(6),
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];

            let cmp_zero = inst(
                0,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                &[v_in],
            );
            let branch = inst(
                1,
                SelectedInstructionKind::ConditionalBranchZero,
                keys.conditional_branch,
                &[],
            );
            let mat1 = inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                keys.materialize_i64,
                &[v_c1],
            );
            let jmp1 = jump_inst(3, keys.jump, catalog);
            let mat0 = inst(
                4,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                keys.materialize_i64,
                &[v_c0],
            );
            let jmp0 = jump_inst(5, keys.jump, catalog);
            let copy_ret = inst(
                6,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_param, v_ret],
            );
            let ret_edge = EdgeId::new(30).unwrap();
            let ret = SelectedInstruction {
                id: SelectedInstructionId(7),
                kind: SelectedInstructionKind::ReturnScalar,
                constraint: keys.return_i64,
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: v_ret,
                    class: gpr_class,
                    access: RegisterOperandAccess::Use,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }],
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::from_data(
                    SelectedInstructionProvenanceData {
                        edges: vec![ret_edge],
                        work: vec![WorkSettlement {
                            site: PsiProvenance::Edge(ret_edge),
                            units: 1,
                        }],
                        ..Default::default()
                    },
                ),
            };

            let make_join_succ = |edge_id: u64, arg_val: u64, arg_vreg: VirtualRegisterId| {
                let mut succ = jump_edge(3, 4, edge_id);
                succ.bindings.push(SelectedValueBinding {
                    semantic: ValueBinding {
                        parameter: ValueId::new(4).unwrap(),
                        argument: ValueId::new(arg_val).unwrap(),
                        scalar_type: i64_scalar,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: arg_vreg,
                        parameter: v_param,
                    },
                });
                succ
            };

            let local_storage_slots = if has_local_slot {
                vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Structural {
                        operation: OperationId::new(1).unwrap(),
                        place: PlaceId::new(1).unwrap(),
                    },
                    byte_size: 16,
                    alignment: 8,
                }]
            } else {
                Vec::new()
            };

            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    local_storage_slots,
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vregs,
                }),
                entry_block: b0,
                blocks: vec![
                    SelectedBlock {
                        id: b0,
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![cmp_zero],
                        terminator: SelectedTerminator::ConditionalBranchZero {
                            instruction: branch,
                            when_zero: SelectedSuccessor {
                                block: b1,
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(10).unwrap()),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                            when_nonzero: SelectedSuccessor {
                                block: b2,
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(11).unwrap()),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: b1,
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![mat1],
                        terminator: SelectedTerminator::Jump {
                            instruction: jmp1,
                            successor: make_join_succ(20, 2, v_c1),
                        },
                    },
                    SelectedBlock {
                        id: b2,
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![mat0],
                        terminator: SelectedTerminator::Jump {
                            instruction: jmp0,
                            successor: make_join_succ(21, 3, v_c0),
                        },
                    },
                    SelectedBlock {
                        id: b3,
                        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                        instructions: vec![copy_ret],
                        terminator: SelectedTerminator::Return {
                            instruction: ret,
                            psi_return_edge: ret_edge,
                        },
                    },
                ]
                .into(),
            }
        };

        // Positive: frameless leaf function duplicates the shared `[CopyI64, ReturnScalar]`
        // block directly into both arms, eliminates the dead join block and its BlockParameter,
        // and preserves work provenance on every surviving return.
        let mut leaf = build_case(false);
        contract(&mut leaf, &constraints, catalog).expect("leaf contraction succeeds");
        assert!(leaf.ids_are_positions());
        assert_eq!(leaf.blocks.len(), 3);
        for arm in leaf.blocks.iter().skip(1) {
            let SelectedTerminator::Return { instruction, .. } = &arm.terminator else {
                panic!("expected arm to end directly in Return");
            };
            assert_eq!(instruction.kind, SelectedInstructionKind::ReturnScalar);
            assert!(instruction.provenance.work_settles_only_claimed_sites());
            assert_eq!(instruction.provenance.work.len(), 2);
        }

        // Negative: function with local storage keeps the shared return block so
        // epilogue code is not duplicated.
        let mut framed = build_case(true);
        contract(&mut framed, &constraints, catalog).expect("framed contraction succeeds");
        assert!(framed.ids_are_positions());
        assert_eq!(framed.blocks.len(), 4);
    }
}
