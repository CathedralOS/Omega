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
    if function.blocks.len() <= 1 {
        return Ok(());
    }
    let copy_spec = CopySpec::from_constraints(constraints, catalog)?;
    let mut any_changed = false;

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
        id_to_pos.fill(usize::MAX);
        for (pos, block) in function.blocks.iter().enumerate() {
            if !removed[pos] {
                id_to_pos[block.id.0 as usize] = pos;
            }
        }
        pred_counts.fill(0);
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
                    pred_counts[dst] = pred_counts[dst].saturating_add(1);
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
        }

        let mut action = None;
        for a_pos in 0..function.blocks.len() {
            if removed[a_pos] {
                continue;
            }
            let a = &function.blocks[a_pos];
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
            if a_succ
                .bindings
                .iter()
                .any(|b| b.transport != SelectedValueTransport::Unused)
            {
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
            let e_has_live_bindings = e_succ
                .bindings
                .iter()
                .any(|binding| binding.transport != SelectedValueTransport::Unused);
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

        match action {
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
                let a_prefix_len =
                    (function.blocks[a_pos].instructions.len() + copies.instructions.len()) as u32;
                let mut b_instructions = std::mem::take(&mut function.blocks[b_pos].instructions);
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
                let (mut combined, a_edge, a_work) = match &function.blocks[a_pos].terminator {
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
                let (e_prov, e_edge, e_work, bindings) = match &function.blocks[e_pos].terminator {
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
                let e_instructions = std::mem::take(&mut function.blocks[e_pos].instructions);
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
                    + copies.instructions.len()) as u32;
                let mut b_instructions = std::mem::take(&mut function.blocks[b_pos].instructions);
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

    if !any_changed {
        return Ok(());
    }

    remove_blocks(&mut function.blocks, &removed);
    selected_instructions::compaction::renumber_function(function);
    Ok(())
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
}
