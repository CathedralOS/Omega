// We contract trivial single-predecessor unconditional `Jump` chains and run
// late post-selection CFG/peephole cleanups right before `view_descriptor_loads::cleanup`.
//
// Lowering of domain-qualification blocks (such as `as + |numeric_policy|::Wrapping`)
// and trivial `EdgeTransfer` blocks produces linear `A -> Jump -> B` chains where
// `B` has only one predecessor and carries no structural transport. Leaving those
// blocks separate emits consecutive fallthrough jumps (`b .+4` / `jmp +0`) on
// every target and blocks within-block reuse passes across the artificial split.
//
// `contract_inner` iterates to a fixed point:
//   1. `boolean_branch_fusion::thread_boolean_joins` threads constant-boolean
//      predecessors directly past short-circuit join blocks.
//   2. Direct `A -> B`, `A -> E -> B`, and empty-edge bypasses fold blocks into
//      `A` while maintaining `id_to_pos`, `pred_counts`, and acyclic fallthrough
//      chains in O(1), converting bound block parameters into explicit copies and
//      preserving all provenance, work, and boundary-settlement offsets.
//   3. `boolean_branch_fusion::fuse_materialized_boolean_branches` folds
//      `MaterializeBoolean* -> CompareI64Zero -> Branch` back onto live flags.
//   4. `tail_duplicate_empty_returns` duplicates frameless leaf returns into
//      `Jump` predecessors, and `order_blocks_for_fallthrough` lays out chains
//      so Stage 12 elides fallthrough jumps to zero bytes.
//
// Sibling entry points in this file (`fuse_compare_zero_branches`,
// `fuse_multiply_add`, `fuse_rotate_right`) and `forward_fixed_views` handle
// target-specific single-block instruction fusions and ABI copy forwarding.

// Scope boundary: this module rewrites selected CFG edges, block order, and
// local peepholes without touching structural memory layouts or register
// allocation. Register assignment and physical move elision belong to Stages 07 and 12.

use register_model::{PreparedRegisterConstraintCatalog, RegisterClassId};
use selected_instructions::{
    SelectedBlockId, SelectedBlockOrigin, SelectedConstraintKeys, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccessOrigin, SelectedSuccessorRole,
    SelectedTerminator, SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction, terminator_instruction_mut, terminator_successors_mut,
};
use semantic_vocabulary::BlockId;

use crate::instruction_selection::selection::constraints::{instruction, row};
use crate::instruction_selection::selection::model::SelectedInstructionError;

struct CopySpec {
    copy_i64_key: register_model::RegisterConstraintKey, // Constraint key for GPR `CopyI64`.
    copy_i64_class: RegisterClassId,                     // Register class served by `copy_i64_key`.
    copy_float64: Option<(register_model::RegisterConstraintKey, RegisterClassId)>, // Optional FP copy key and class.
    copy_128: Option<(register_model::RegisterConstraintKey, RegisterClassId)>, // Optional 128-bit vector copy key and class.
    copy_256: Option<(register_model::RegisterConstraintKey, RegisterClassId)>, // Optional 256-bit vector copy key and class.
    copy_512: Option<(register_model::RegisterConstraintKey, RegisterClassId)>, // Optional 512-bit vector copy key and class.
}

impl CopySpec {
    fn from_constraints(
        constraints: &SelectedConstraintKeys,
        catalog: &PreparedRegisterConstraintCatalog,
    ) -> Result<Self, SelectedInstructionError> {
        let copy_i64_key = constraints.copy_i64;
        let copy_i64_class = row(catalog, copy_i64_key)?
            .operands
            .first()
            .ok_or_else(SelectedInstructionError::custody)?
            .class;
        let copy_float64 = constraints.copy_float64.and_then(|key| {
            let class = row(catalog, key).ok()?.operands.first()?.class;
            Some((key, class))
        });
        let copy_128 = constraints.packed_copy_128_reg.and_then(|key| {
            let class = row(catalog, key).ok()?.operands.first()?.class;
            Some((key, class))
        });
        let copy_256 = constraints.packed_copy_256_reg.and_then(|key| {
            let class = row(catalog, key).ok()?.operands.first()?.class;
            Some((key, class))
        });
        let copy_512 = constraints.packed_copy_512_reg.and_then(|key| {
            let class = row(catalog, key).ok()?.operands.first()?.class;
            Some((key, class))
        });
        Ok(Self {
            copy_i64_key,
            copy_i64_class,
            copy_float64,
            copy_128,
            copy_256,
            copy_512,
        })
    }

    fn supports(&self, class: RegisterClassId) -> bool {
        class == self.copy_i64_class
            || self
                .copy_float64
                .is_some_and(|(_, reg_class)| reg_class == class)
            || self
                .copy_128
                .is_some_and(|(_, reg_class)| reg_class == class)
            || self
                .copy_256
                .is_some_and(|(_, reg_class)| reg_class == class)
            || self
                .copy_512
                .is_some_and(|(_, reg_class)| reg_class == class)
    }

    fn kind_and_key(
        &self,
        class: RegisterClassId,
        scalar_type: semantic_vocabulary::ScalarType,
    ) -> Option<(
        SelectedInstructionKind,
        register_model::RegisterConstraintKey,
    )> {
        if class == self.copy_i64_class {
            Some((SelectedInstructionKind::CopyI64, self.copy_i64_key))
        } else if let Some((key, vec_class)) = self.copy_512
            && class == vec_class
        {
            Some((SelectedInstructionKind::PackedCopy512Reg, key))
        } else if let Some((key, vec_class)) = self.copy_256
            && class == vec_class
        {
            Some((SelectedInstructionKind::PackedCopy256Reg, key))
        } else if let Some((key, vec_class)) = self.copy_128
            && class == vec_class
            && !matches!(scalar_type, semantic_vocabulary::ScalarType::IeeeFloat(_))
        {
            Some((SelectedInstructionKind::PackedCopy128Reg, key))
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

/// Removes blocks unreachable from `function.entry_block` (for example dead
/// arms after folding a statically-decided branch comparison to `Jump`),
/// dropping their calls, memory accesses, boundary settlements, and block
/// parameter virtual registers before compacting and renumbering.
#[derive(Default)]
pub(crate) struct JumpContractionScratch {
    id_to_pos: Vec<usize>,
    reachable: Vec<bool>,
    worklist: Vec<usize>,
    live_blocks: Vec<bool>,
    live_insts: Vec<bool>,
    pred_counts: Vec<u32>,
    removed: Vec<bool>,
    fallthrough_next: Vec<u32>,
    fallthrough_claimed: Vec<bool>,
    has_mem_access: Vec<bool>,
    block_access_owner: Vec<Option<BlockId>>,
    has_boundary_settlement: Vec<bool>,
    block_param_offsets: Vec<u32>,
    block_param_vregs: Vec<VirtualRegisterId>,
    block_param_cursor_scratch: Vec<u32>,
    bound_param_scratch: Vec<VirtualRegisterId>,
}

fn prune_unreachable_blocks(
    function: &mut SelectedFunction,
    register_flags: Option<&mut Vec<bool>>,
    scratch: &mut JumpContractionScratch,
) -> (bool, usize) {
    if function.blocks.len() <= 1 {
        scratch.id_to_pos.clear();
        return (false, 0);
    }
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    scratch.id_to_pos.clear();
    scratch.id_to_pos.resize(max_block_id + 1, usize::MAX);
    let id_to_pos = &mut scratch.id_to_pos;
    for (block_pos, block) in function.blocks.iter().enumerate() {
        id_to_pos[block.id.0 as usize] = block_pos;
    }
    let Some(&entry_pos) = id_to_pos.get(function.entry_block.0 as usize) else {
        return (false, max_block_id);
    };
    if entry_pos == usize::MAX {
        return (false, max_block_id);
    }
    scratch.reachable.clear();
    scratch.reachable.resize(function.blocks.len(), false);
    let reachable = &mut scratch.reachable;
    scratch.worklist.clear();
    let worklist = &mut scratch.worklist;
    reachable[entry_pos] = true;
    worklist.push(entry_pos);
    let mut reachable_count = 1usize;
    while let Some(block_pos) = worklist.pop() {
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&function.blocks[block_pos].terminator) {
            let dest_pos = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if dest_pos != usize::MAX && !reachable[dest_pos] {
                reachable[dest_pos] = true;
                reachable_count += 1;
                worklist.push(dest_pos);
            }
        }
    }
    if reachable_count == function.blocks.len() {
        return (false, max_block_id);
    }
    scratch.live_blocks.clear();
    scratch.live_blocks.resize(max_block_id + 1, false);
    let live_blocks = &mut scratch.live_blocks;
    let max_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0 as usize)
        .max()
        .unwrap_or(0);
    scratch.live_insts.clear();
    scratch.live_insts.resize(max_inst_id + 1, false);
    let live_insts = &mut scratch.live_insts;
    scratch.removed.clear();
    scratch.removed.resize(function.blocks.len(), false);
    let removed = &mut scratch.removed;
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if reachable[block_pos] {
            live_blocks[block.id.0 as usize] = true;
            for inst in selected_instructions::compaction::block_instructions(block) {
                live_insts[inst.id.0 as usize] = true;
            }
        } else {
            removed[block_pos] = true;
        }
    }
    remove_blocks(&mut function.blocks, removed);
    function.calls.retain(|call| {
        live_insts
            .get(call.instruction.0 as usize)
            .copied()
            .unwrap_or(false)
    });
    function.normalized_foreign_calls.retain(|call| {
        live_insts
            .get(call.instruction.0 as usize)
            .copied()
            .unwrap_or(false)
    });
    function.memory_accesses.retain(|access| {
        live_insts
            .get(access.instruction.0 as usize)
            .copied()
            .unwrap_or(false)
    });
    function.boundary_settlements.retain(|settlement| {
        live_blocks
            .get(settlement.block.0 as usize)
            .copied()
            .unwrap_or(false)
    });
    function.virtual_registers.retain(|reg| match reg.origin {
        VirtualRegisterOrigin::BlockParameter { block, .. } => {
            live_blocks.get(block.0 as usize).copied().unwrap_or(false)
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::InstructionResult { .. } => true,
    });
    if let Some(flags) = register_flags {
        selected_instructions::compaction::prune_dead_metadata_with_register_flags(function, flags);
    } else {
        selected_instructions::compaction::prune_dead_metadata(function);
    }
    selected_instructions::compaction::renumber_function(function);
    (true, 0)
}

#[cfg(test)]
pub(crate) fn contract(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    let mut scratch = JumpContractionScratch::default();
    contract_inner(function, constraints, catalog, None, &mut scratch)
}

#[allow(dead_code)]
pub(crate) fn contract_with_tracking(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    tracking: &mut crate::instruction_selection::selection::scalar_graph::fact_transport::SelectionFactTracking,
) -> Result<(), SelectedInstructionError> {
    let mut scratch = JumpContractionScratch::default();
    contract_inner(function, constraints, catalog, Some(tracking), &mut scratch)
}

pub(crate) fn contract_with_tracking_and_scratch(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    tracking: &mut crate::instruction_selection::selection::scalar_graph::fact_transport::SelectionFactTracking,
    scratch: &mut JumpContractionScratch,
) -> Result<(), SelectedInstructionError> {
    contract_inner(function, constraints, catalog, Some(tracking), scratch)
}

fn contract_inner(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    mut tracking: Option<
        &mut crate::instruction_selection::selection::scalar_graph::fact_transport::SelectionFactTracking,
    >,
    scratch: &mut JumpContractionScratch,
) -> Result<(), SelectedInstructionError> {
    if function.blocks.len() <= 1 {
        return Ok(());
    }
    let (pruned_unreachable, pruned_max_block_id) = prune_unreachable_blocks(
        function,
        tracking
            .as_deref_mut()
            .map(|state| &mut state.canonical_registers),
        scratch,
    );
    let copy_spec = CopySpec::from_constraints(constraints, catalog)?;
    if function.blocks.len() <= 1 {
        return Ok(());
    }
    let mut any_changed = false;
    let mut any_pruned_vregs = false;

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    let max_block_id = if !pruned_unreachable && !scratch.id_to_pos.is_empty() {
        pruned_max_block_id
    } else {
        function
            .blocks
            .iter()
            .map(|block| block.id.0 as usize)
            .max()
            .unwrap_or(0)
    };
    const NONE_FALLTHROUGH: u32 = u32::MAX;
    if function.blocks.len() >= NONE_FALLTHROUGH as usize {
        return Ok(());
    }
    if scratch.id_to_pos.len() != max_block_id + 1 {
        scratch.id_to_pos.resize(max_block_id + 1, usize::MAX);
    }
    let id_to_pos = &mut scratch.id_to_pos;
    scratch.pred_counts.clear();
    scratch.pred_counts.resize(function.blocks.len(), 0);
    let pred_counts = &mut scratch.pred_counts;
    scratch.removed.clear();
    scratch.removed.resize(function.blocks.len(), false);
    let removed = &mut scratch.removed;
    scratch.fallthrough_next.clear();
    scratch
        .fallthrough_next
        .resize(function.blocks.len(), NONE_FALLTHROUGH);
    let fallthrough_next = &mut scratch.fallthrough_next;
    scratch.fallthrough_claimed.clear();
    scratch
        .fallthrough_claimed
        .resize(function.blocks.len(), false);
    let fallthrough_claimed = &mut scratch.fallthrough_claimed;
    let mut tables_clean = true;

    let max_inst_id = next_inst_id as usize;
    let (has_mem_access, block_access_owner): (&mut Vec<bool>, &mut Vec<Option<BlockId>>) =
        if function.memory_accesses.is_empty() {
            scratch.has_mem_access.clear();
            scratch.block_access_owner.clear();
            (&mut scratch.has_mem_access, &mut scratch.block_access_owner)
        } else {
            scratch.has_mem_access.clear();
            scratch.has_mem_access.resize(max_inst_id, false);
            let mut has_block_owner = false;
            for access in &function.memory_accesses {
                let inst_index = access.instruction.0 as usize;
                if inst_index < scratch.has_mem_access.len() {
                    scratch.has_mem_access[inst_index] = true;
                    if matches!(access.origin, SelectedMemoryAccessOrigin::Block(_)) {
                        has_block_owner = true;
                    }
                }
            }
            if has_block_owner {
                scratch.block_access_owner.clear();
                scratch.block_access_owner.resize(max_inst_id, None);
                for access in &function.memory_accesses {
                    let inst_index = access.instruction.0 as usize;
                    if inst_index < scratch.block_access_owner.len()
                        && let SelectedMemoryAccessOrigin::Block(owner) = access.origin
                    {
                        scratch.block_access_owner[inst_index] = Some(owner);
                    }
                }
            } else {
                scratch.block_access_owner.clear();
            }
            (&mut scratch.has_mem_access, &mut scratch.block_access_owner)
        };

    if function.boundary_settlements.is_empty() {
        scratch.has_boundary_settlement.clear();
    } else {
        scratch.has_boundary_settlement.clear();
        scratch
            .has_boundary_settlement
            .resize(max_block_id + 1, false);
        for settlement in &function.boundary_settlements {
            let block_index = settlement.block.0 as usize;
            if block_index < scratch.has_boundary_settlement.len() {
                scratch.has_boundary_settlement[block_index] = true;
            }
        }
    }
    let has_boundary_settlement = &mut scratch.has_boundary_settlement;
    scratch.block_param_offsets.clear();
    scratch.block_param_offsets.resize(max_block_id + 2, 0);
    let block_param_offsets = &mut scratch.block_param_offsets;
    scratch.block_param_vregs.clear();
    let block_param_vregs = &mut scratch.block_param_vregs;
    scratch.block_param_cursor_scratch.clear();
    let block_param_cursor_scratch = &mut scratch.block_param_cursor_scratch;
    let mut block_params_dirty = true;
    scratch.bound_param_scratch.clear();
    let bound_param_scratch = &mut scratch.bound_param_scratch;

    loop {
        let mut round_changed = false;

        if function.blocks.len() > 1 && thread_boolean_joins(function, has_mem_access, removed) {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
            block_params_dirty = true;
        }

        if function.blocks.len() > 1 {
            if block_params_dirty {
                rebuild_block_param_table(
                    &function.virtual_registers,
                    block_param_offsets,
                    block_param_vregs,
                    block_param_cursor_scratch,
                );
                block_params_dirty = false;
            }
            // Build lookup, predecessor-count, and fallthrough-chain tables once per
            // contraction phase and maintain them in O(1) as each action folds or
            // bypasses blocks (avoiding O(B^2) full-table rebuilds on long jump chains).
            if !tables_clean {
                id_to_pos.fill(usize::MAX);
                pred_counts.fill(0);
                fallthrough_next.resize(function.blocks.len(), NONE_FALLTHROUGH);
                fallthrough_next.fill(NONE_FALLTHROUGH);
                fallthrough_claimed.resize(function.blocks.len(), false);
                fallthrough_claimed.fill(false);
            }
            tables_clean = false;
            for (block_pos, block) in function.blocks.iter().enumerate() {
                if !removed[block_pos] {
                    id_to_pos[block.id.0 as usize] = block_pos;
                }
            }
            for (block_pos, block) in function.blocks.iter().enumerate() {
                if removed[block_pos] {
                    continue;
                }
                let succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator);
                for succ in &succs {
                    let dest_pos = id_to_pos
                        .get(succ.block.0 as usize)
                        .copied()
                        .unwrap_or(usize::MAX);
                    if dest_pos != usize::MAX {
                        pred_counts[dest_pos] = pred_counts[dest_pos].saturating_add(1);
                    }
                }
                if is_conditional_branch(&block.terminator)
                    && let Some(ft) = succs.get(1)
                {
                    let dest_pos = id_to_pos
                        .get(ft.block.0 as usize)
                        .copied()
                        .unwrap_or(usize::MAX);
                    if dest_pos != usize::MAX {
                        fallthrough_next[block_pos] = dest_pos as u32;
                        fallthrough_claimed[dest_pos] = true;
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

            loop {
                let mut sweep_changed = false;
                let mut a_pos = 0usize;
                while a_pos < function.blocks.len() {
                    if removed[a_pos] {
                        a_pos += 1;
                        continue;
                    }
                    let first_block = &function.blocks[a_pos];
                    if matches!(
                        first_block.origin,
                        SelectedBlockOrigin::EdgeTransfer { .. }
                            | SelectedBlockOrigin::CaseDispatch { .. }
                    ) {
                        a_pos += 1;
                        continue;
                    }

                    let mut action = None;

                    // Check conditional branches targeting an empty `EdgeTransfer` block
                    // (for example after constant-boolean join threading removes `MaterializeI64`).
                    if is_conditional_branch(&first_block.terminator) {
                        for (succ_idx, a_succ) in
                            crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&first_block.terminator).iter().enumerate()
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
                                || has_boundary_settlement
                                    .get(e_block.id.0 as usize)
                                    .copied()
                                    .unwrap_or(false)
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
                            if !jump_instruction_is_plain(e_jump, has_mem_access)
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
                                while walk != NONE_FALLTHROUGH {
                                    let next_ft = walk as usize;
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
                    } else if let SelectedTerminator::Jump {
                        instruction: a_jump,
                        successor: a_succ,
                    } = &first_block.terminator
                        && jump_instruction_is_plain(a_jump, has_mem_access)
                        && !has_live_structural_bindings(a_succ)
                        && a_succ.structural_case.is_none()
                    {
                        let next_pos = id_to_pos
                            .get(a_succ.block.0 as usize)
                            .copied()
                            .unwrap_or(usize::MAX);
                        if next_pos != usize::MAX && next_pos != a_pos {
                            let next = &function.blocks[next_pos];
                            if next.id != function.entry_block && pred_counts[next_pos] == 1 {
                                // Case 1: Direct `A -> Jump -> B` where `B` is Source or Operation.
                                if matches!(
                                    next.origin,
                                    SelectedBlockOrigin::Source(_)
                                        | SelectedBlockOrigin::Operation { .. }
                                ) {
                                    if can_fold_target(
                                        function,
                                        first_block,
                                        next,
                                        a_jump,
                                        a_succ,
                                        None,
                                        &copy_spec,
                                        has_boundary_settlement,
                                        block_access_owner,
                                        block_param_offsets,
                                        block_param_vregs,
                                        bound_param_scratch,
                                    ) {
                                        action = Some(Action::FoldDirect {
                                            a_pos,
                                            b_pos: next_pos,
                                        });
                                    }
                                } else if matches!(
                                    next.origin,
                                    SelectedBlockOrigin::EdgeTransfer { .. }
                                ) && !has_live_value_bindings(a_succ)
                                    && let SelectedTerminator::Jump {
                                        instruction: e_jump,
                                        successor: e_succ,
                                    } = &next.terminator
                                    && jump_instruction_is_plain(e_jump, has_mem_access)
                                    && !has_live_structural_bindings(e_succ)
                                    && e_succ.structural_case.is_none()
                                {
                                    // Case 2: `A -> Jump -> E (EdgeTransfer) -> Jump -> B`.
                                    let b_pos = id_to_pos
                                        .get(e_succ.block.0 as usize)
                                        .copied()
                                        .unwrap_or(usize::MAX);
                                    if b_pos != usize::MAX && b_pos != next_pos {
                                        let second_block = &function.blocks[b_pos];
                                        // If `E` is completely empty and carries no live bindings, bypass `E`
                                        // directly to `B` even when `B` has multiple predecessors.
                                        let e_has_live_bindings = has_live_value_bindings(e_succ);
                                        let e_has_settlement = has_boundary_settlement
                                            .get(next.id.0 as usize)
                                            .copied()
                                            .unwrap_or(false);
                                        if next.instructions.is_empty()
                                            && !e_has_live_bindings
                                            && !e_has_settlement
                                            && matches!(
                                                second_block.origin,
                                                SelectedBlockOrigin::Source(_)
                                            )
                                            && bypass_empty_edge_work_ok(
                                                a_jump, a_succ, e_jump, e_succ,
                                            )
                                        {
                                            action = Some(Action::BypassEmptyEdge {
                                                a_pos,
                                                e_pos: next_pos,
                                            });
                                        } else if b_pos != a_pos
                                            && second_block.id != function.entry_block
                                            && pred_counts[b_pos] == 1
                                            && matches!(
                                                second_block.origin,
                                                SelectedBlockOrigin::Source(_)
                                                    | SelectedBlockOrigin::Operation { .. }
                                            )
                                            && can_fold_target(
                                                function,
                                                first_block,
                                                second_block,
                                                e_jump,
                                                e_succ,
                                                Some((next, a_jump, a_succ)),
                                                &copy_spec,
                                                has_boundary_settlement,
                                                block_access_owner,
                                                block_param_offsets,
                                                block_param_vregs,
                                                bound_param_scratch,
                                            )
                                        {
                                            action = Some(Action::FoldThroughEdge {
                                                a_pos,
                                                e_pos: next_pos,
                                                b_pos,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }

                    let Some(action) = action else {
                        a_pos += 1;
                        continue;
                    };
                    any_changed = true;
                    round_changed = true;
                    sweep_changed = true;

                    match action {
                        Action::BypassEmptyBranchEdge {
                            a_pos,
                            succ_idx,
                            e_pos,
                        } => {
                            let e_id = function.blocks[e_pos].id;
                            let (mut e_prov, mut new_succ) = match &function.blocks[e_pos]
                                .terminator
                            {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (instruction.provenance.clone(), successor.clone()),
                                SelectedTerminator::EliminateEmpty { .. }
                                | SelectedTerminator::InvokeNoNormal { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                                | SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::Crash { .. }
                                | SelectedTerminator::PrivilegeExit { .. }
                                | SelectedTerminator::HostedExitProcess { .. }
                                | SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                                | SelectedTerminator::Return { .. }
                                | SelectedTerminator::TailCall { .. } => unreachable!(),
                            };
                            let b_pos = id_to_pos
                                .get(new_succ.block.0 as usize)
                                .copied()
                                .unwrap_or(usize::MAX);
                            let e_jump_work = std::mem::take(&mut e_prov.work);
                            let e_edge = new_succ.psi_edge;
                            new_succ.role = SelectedSuccessorRole::Semantic;
                            let a_term = &mut function.blocks[a_pos].terminator;
                            let a_edge = {
                                let old_succ = &mut terminator_successors_mut(a_term)[succ_idx];
                                let a_edge = old_succ.psi_edge;
                                let mut combined_work = std::mem::take(&mut old_succ.work);
                                merge_work_settlements(&mut combined_work, e_jump_work);
                                merge_work_settlements(&mut combined_work, new_succ.work);
                                new_succ.work = combined_work;
                                **old_succ = new_succ;
                                a_edge
                            };
                            e_prov.edges.extend(a_edge);
                            e_prov.edges.extend(e_edge);
                            merge_provenance(
                                &mut terminator_instruction_mut(a_term).provenance,
                                &e_prov,
                            );
                            removed[e_pos] = true;
                            id_to_pos[e_id.0 as usize] = usize::MAX;
                            pred_counts[e_pos] = 0;
                            if succ_idx == 1 {
                                fallthrough_claimed[e_pos] = false;
                                if b_pos != usize::MAX {
                                    fallthrough_next[a_pos] = b_pos as u32;
                                    fallthrough_claimed[b_pos] = true;
                                } else {
                                    fallthrough_next[a_pos] = NONE_FALLTHROUGH;
                                }
                            }
                        }
                        Action::BypassEmptyEdge { a_pos, e_pos } => {
                            let e_id = function.blocks[e_pos].id;
                            let (e_prov, mut new_succ) = match &function.blocks[e_pos].terminator {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (instruction.provenance.clone(), successor.clone()),
                                SelectedTerminator::EliminateEmpty { .. }
                                | SelectedTerminator::InvokeNoNormal { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                                | SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::Crash { .. }
                                | SelectedTerminator::PrivilegeExit { .. }
                                | SelectedTerminator::HostedExitProcess { .. }
                                | SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                                | SelectedTerminator::Return { .. }
                                | SelectedTerminator::TailCall { .. } => unreachable!(),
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
                                merge_work_settlements(&mut extra.work, a_work);
                                merge_work_settlements(&mut extra.work, e_work);
                                merge_provenance(&mut instruction.provenance, &extra);
                                *successor = new_succ;
                            }
                            removed[e_pos] = true;
                            id_to_pos[e_id.0 as usize] = usize::MAX;
                            pred_counts[e_pos] = 0;
                        }
                        Action::FoldDirect { a_pos, b_pos } => {
                            let a_id = function.blocks[a_pos].id;
                            let b_id = function.blocks[b_pos].id;
                            let (mut a_prov, a_edge, a_work, bindings) = match &function.blocks
                                [a_pos]
                                .terminator
                            {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    instruction.provenance.clone(),
                                    successor.psi_edge,
                                    successor.work.clone(),
                                    successor.bindings.clone(),
                                ),
                                SelectedTerminator::EliminateEmpty { .. }
                                | SelectedTerminator::InvokeNoNormal { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                                | SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::Crash { .. }
                                | SelectedTerminator::PrivilegeExit { .. }
                                | SelectedTerminator::HostedExitProcess { .. }
                                | SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                                | SelectedTerminator::Return { .. }
                                | SelectedTerminator::TailCall { .. } => unreachable!(),
                            };
                            a_prov.edges.extend(a_edge);
                            merge_work_settlements(&mut a_prov.work, a_work);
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
                                    merge_provenance(&mut first.provenance, &leftover);
                                } else {
                                    let term_inst = terminator_instruction_mut(&mut b_terminator);
                                    merge_provenance(&mut term_inst.provenance, &leftover);
                                }
                            }
                            let a_source_origin = function.blocks[a_pos].origin;
                            let b_source_origin = function.blocks[b_pos].origin;
                            let a_block = &mut function.blocks[a_pos];
                            a_block.instructions.extend(copies.instructions);
                            a_block.instructions.extend(b_instructions);
                            a_block.terminator = b_terminator;
                            if let (
                                Some(state),
                                SelectedBlockOrigin::Source(host_source_block),
                                SelectedBlockOrigin::Source(folded_source_block),
                            ) = (tracking.as_deref_mut(), a_source_origin, b_source_origin)
                            {
                                state.record_folded_terminator_source(
                                    host_source_block,
                                    folded_source_block,
                                );
                            }
                            shift_settlements(
                                function,
                                b_id,
                                a_id,
                                a_prefix_len,
                                has_boundary_settlement,
                            );
                            removed[b_pos] = true;
                            id_to_pos[b_id.0 as usize] = usize::MAX;
                            pred_counts[b_pos] = 0;
                            fallthrough_next[a_pos] =
                                std::mem::replace(&mut fallthrough_next[b_pos], NONE_FALLTHROUGH);
                        }
                        Action::FoldThroughEdge {
                            a_pos,
                            e_pos,
                            b_pos,
                        } => {
                            let a_id = function.blocks[a_pos].id;
                            let e_id = function.blocks[e_pos].id;
                            let b_id = function.blocks[b_pos].id;
                            let (mut combined, a_edge, a_work) = match &function.blocks[a_pos]
                                .terminator
                            {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    instruction.provenance.clone(),
                                    successor.psi_edge,
                                    successor.work.clone(),
                                ),
                                SelectedTerminator::EliminateEmpty { .. }
                                | SelectedTerminator::InvokeNoNormal { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                                | SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::Crash { .. }
                                | SelectedTerminator::PrivilegeExit { .. }
                                | SelectedTerminator::HostedExitProcess { .. }
                                | SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                                | SelectedTerminator::Return { .. }
                                | SelectedTerminator::TailCall { .. } => unreachable!(),
                            };
                            let (e_prov, e_edge, e_work, bindings) = match &function.blocks[e_pos]
                                .terminator
                            {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    instruction.provenance.clone(),
                                    successor.psi_edge,
                                    successor.work.clone(),
                                    successor.bindings.clone(),
                                ),
                                SelectedTerminator::EliminateEmpty { .. }
                                | SelectedTerminator::InvokeNoNormal { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                                | SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::Crash { .. }
                                | SelectedTerminator::PrivilegeExit { .. }
                                | SelectedTerminator::HostedExitProcess { .. }
                                | SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                    ..
                                }
                                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                                | SelectedTerminator::Return { .. }
                                | SelectedTerminator::TailCall { .. } => unreachable!(),
                            };
                            merge_provenance(&mut combined, &e_prov);
                            combined.edges.extend(a_edge);
                            combined.edges.extend(e_edge);
                            merge_work_settlements(&mut combined.work, a_work);
                            merge_work_settlements(&mut combined.work, e_work);
                            let a_orig_len = function.blocks[a_pos].instructions.len() as u32;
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
                            let a_prefix_len = (a_orig_len as usize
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
                                    merge_provenance(&mut first.provenance, &leftover);
                                } else {
                                    let term_inst = terminator_instruction_mut(&mut b_terminator);
                                    merge_provenance(&mut term_inst.provenance, &leftover);
                                }
                            }
                            let a_source_origin = function.blocks[a_pos].origin;
                            let b_source_origin = function.blocks[b_pos].origin;
                            let a_block = &mut function.blocks[a_pos];
                            a_block.instructions.extend(e_instructions);
                            a_block.instructions.extend(copies.instructions);
                            a_block.instructions.extend(b_instructions);
                            a_block.terminator = b_terminator;
                            if let (
                                Some(state),
                                SelectedBlockOrigin::Source(host_source_block),
                                SelectedBlockOrigin::Source(folded_source_block),
                            ) = (tracking.as_deref_mut(), a_source_origin, b_source_origin)
                            {
                                state.record_folded_terminator_source(
                                    host_source_block,
                                    folded_source_block,
                                );
                            }
                            shift_settlements(
                                function,
                                e_id,
                                a_id,
                                a_orig_len,
                                has_boundary_settlement,
                            );
                            shift_settlements(
                                function,
                                b_id,
                                a_id,
                                a_prefix_len,
                                has_boundary_settlement,
                            );
                            removed[e_pos] = true;
                            id_to_pos[e_id.0 as usize] = usize::MAX;
                            pred_counts[e_pos] = 0;
                            removed[b_pos] = true;
                            id_to_pos[b_id.0 as usize] = usize::MAX;
                            pred_counts[b_pos] = 0;
                            fallthrough_next[a_pos] =
                                std::mem::replace(&mut fallthrough_next[b_pos], NONE_FALLTHROUGH);
                        }
                    }
                    // Keep `a_pos` unchanged so newly exposed outgoing chains
                    // from `a_pos` collapse in O(chain_len) without rescanning `0..a_pos`.
                }
                if !sweep_changed {
                    break;
                }
            }
        }

        if fuse_materialized_boolean_branches(function, removed) {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
        }

        if function.blocks.len() > 1
            && tail_duplicate_empty_returns(function, has_mem_access, removed, &mut next_inst_id)
        {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
        }

        if !round_changed {
            break;
        }
    }

    if removed.iter().any(|&is_removed| is_removed) {
        remove_blocks(&mut function.blocks, removed);
    }
    // `thread_boolean_joins` can retarget an `EdgeTransfer` block onto a
    // `Semantic` successor (for example when the threaded target carries live
    // block parameter bindings so `BypassEmptyBranchEdge` cannot eliminate it).
    // Promote any surviving block in that state to `Source(target)` so
    // `validate_transports` sees a valid `(Source, Semantic)` edge.
    for block in function.blocks.iter_mut() {
        if let SelectedBlockOrigin::EdgeTransfer { target, .. } = block.origin
            && matches!(
                &block.terminator,
                SelectedTerminator::Jump { successor, .. }
                    if successor.role == SelectedSuccessorRole::Semantic
            )
        {
            block.origin = SelectedBlockOrigin::Source(target);
            if let Some(state) = tracking.as_deref_mut() {
                state.disqualify_refinement_block(target);
            }
            any_changed = true;
        }
    }
    if any_pruned_vregs {
        if let Some(state) = tracking {
            selected_instructions::compaction::prune_dead_metadata_with_register_flags(
                function,
                &mut state.canonical_registers,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata(function);
        }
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

mod peephole_fusion;
mod tail_dup_and_layout;
pub(crate) use peephole_fusion::{
    fuse_compare_zero_branches, fuse_multiply_add_with_register_flags,
    fuse_rotate_right_with_register_flags,
};
#[cfg(test)]
pub(crate) use peephole_fusion::{fuse_multiply_add, fuse_rotate_right};
use tail_dup_and_layout::{order_blocks_for_fallthrough, tail_duplicate_empty_returns};

pub(crate) mod forward_fixed_views;
#[cfg(test)]
pub(crate) use forward_fixed_views::forward_fixed_views;
#[allow(unused_imports)]
pub(crate) use forward_fixed_views::forward_fixed_views_with_register_flags;
pub(crate) use forward_fixed_views::{ForwardFixedViewsScratch, forward_fixed_views_with_scratch};

mod boolean_branch_fusion;
use boolean_branch_fusion::{
    fuse_materialized_boolean_branches, has_live_value_bindings, is_conditional_branch,
    thread_boolean_joins,
};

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
        && !inst.provenance.has_any_obligations()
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
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    )
}

fn rebuild_block_param_table(
    virtual_registers: &[selected_instructions::VirtualRegister],
    offsets: &mut [u32],
    vregs: &mut Vec<VirtualRegisterId>,
    cursors: &mut Vec<u32>,
) {
    let block_slot_count = offsets.len().saturating_sub(1);
    offsets.fill(0);
    let mut total = 0usize;
    for reg in virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            let block_index = block.0 as usize;
            if block_index < block_slot_count {
                offsets[block_index + 1] = offsets[block_index + 1].saturating_add(1);
                total += 1;
            }
        }
    }
    let mut running = 0u32;
    for slot in offsets.iter_mut() {
        running = running.saturating_add(*slot);
        *slot = running;
    }
    vregs.resize(total, VirtualRegisterId(0));
    if total == 0 {
        return;
    }
    cursors.clear();
    cursors.extend_from_slice(&offsets[..block_slot_count]);
    for reg in virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            let block_index = block.0 as usize;
            if block_index < block_slot_count {
                let write_pos = cursors[block_index] as usize;
                vregs[write_pos] = reg.id;
                cursors[block_index] += 1;
            }
        }
    }
}

fn bypass_empty_edge_work_ok(
    a_jump: &SelectedInstruction,
    a_succ: &selected_instructions::SelectedSuccessor,
    e_jump: &SelectedInstruction,
    e_succ: &selected_instructions::SelectedSuccessor,
) -> bool {
    if a_jump.provenance.work.is_empty()
        && a_succ.work.is_empty()
        && e_jump.provenance.work.is_empty()
        && e_succ.work.is_empty()
    {
        return true;
    }
    let mut merged = a_jump.provenance.clone();
    let mut extra = e_jump.provenance.clone();
    extra.edges.extend(a_succ.psi_edge);
    extra.edges.extend(e_succ.psi_edge);
    merge_work_settlements(&mut extra.work, a_succ.work.iter().copied());
    merge_work_settlements(&mut extra.work, e_succ.work.iter().copied());
    merge_provenance(&mut merged, &extra);
    merged.work_settles_only_claimed_sites()
}

fn block_has_terminator_settlement(
    function: &SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    has_boundary_settlement: &[bool],
) -> bool {
    if !has_boundary_settlement
        .get(block.id.0 as usize)
        .copied()
        .unwrap_or(false)
    {
        return false;
    }
    let inst_len = block.instructions.len();
    function.boundary_settlements.iter().any(|settlement| {
        settlement.block == block.id && (settlement.instruction_index as usize) >= inst_len
    })
}

#[allow(clippy::too_many_arguments)]
fn can_fold_target(
    function: &SelectedFunction,
    first_block: &selected_instructions::SelectedBlock,
    second_block: &selected_instructions::SelectedBlock,
    jump_to_b: &SelectedInstruction,
    edge_to_b: &selected_instructions::SelectedSuccessor,
    via_edge: Option<(
        &selected_instructions::SelectedBlock,
        &SelectedInstruction,
        &selected_instructions::SelectedSuccessor,
    )>,
    copy_spec: &CopySpec,
    has_boundary_settlement: &[bool],
    block_access_owner: &[Option<BlockId>],
    block_param_offsets: &[u32],
    block_param_vregs: &[VirtualRegisterId],
    bound_params: &mut Vec<VirtualRegisterId>,
) -> bool {
    if matches!(
        second_block.terminator,
        SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
    ) {
        return false;
    }
    if block_has_terminator_settlement(function, first_block, has_boundary_settlement)
        || via_edge.is_some_and(|(edge, _, _)| {
            block_has_terminator_settlement(function, edge, has_boundary_settlement)
        })
    {
        return false;
    }
    if matches!(second_block.terminator, SelectedTerminator::TailCall { .. })
        && (!jump_to_b.provenance.operations.is_empty()
            || via_edge.is_some_and(|(_, e_jump, _)| !e_jump.provenance.operations.is_empty()))
    {
        return false;
    }

    // Preserve `OperationContinuation` ownership and `SelectedMemoryAccessOrigin::Block`
    // correspondence (`established_views`) when crossing source-block boundaries.
    let a_source = first_block.source_block();
    if second_block.source_block() != a_source {
        if crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&second_block.terminator).iter().any(|next| {
            matches!(
                next.role,
                SelectedSuccessorRole::OperationContinuation { .. }
            )
        }) {
            return false;
        }
        if second_block.instructions.iter().any(|inst| {
            block_access_owner
                .get(inst.id.0 as usize)
                .copied()
                .flatten()
                .is_some_and(|owner| owner != a_source)
        }) {
            return false;
        }
        let b_term_id = terminator_instruction(&second_block.terminator).id.0 as usize;
        if block_access_owner
            .get(b_term_id)
            .copied()
            .flatten()
            .is_some_and(|owner| owner != a_source)
        {
            return false;
        }
    }
    if let Some((edge, _, _)) = via_edge
        && edge.instructions.iter().any(|inst| {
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
    let mut first_binding_param_value = None;
    bound_params.clear();
    for binding in &edge_to_b.bindings {
        match binding.transport {
            SelectedValueTransport::Registers {
                argument,
                parameter,
            } => {
                let Some(arg_reg) = function.virtual_registers.get(argument.0 as usize) else {
                    return false;
                };
                let Some(param_reg) = function.virtual_registers.get(parameter.0 as usize) else {
                    return false;
                };
                if arg_reg.class != param_reg.class
                    || param_reg.entry_fixed_view.is_some()
                    || !copy_spec.supports(param_reg.class)
                {
                    return false;
                }
                if bound_params.contains(&parameter) || bound_params.contains(&argument) {
                    return false;
                }
                if first_binding_param_value.is_none() {
                    first_binding_param_value = Some(binding.semantic.parameter);
                }
                has_live_binding = true;
                bound_params.push(parameter);
            }
            SelectedValueTransport::Unused => {}
        }
    }

    // Every `BlockParameter` of `B` must be bound by this single incoming edge.
    let b_idx = second_block.id.0 as usize;
    let b_params = if b_idx + 1 < block_param_offsets.len() {
        let start = block_param_offsets[b_idx] as usize;
        let end = block_param_offsets[b_idx + 1] as usize;
        &block_param_vregs[start..end]
    } else {
        &[]
    };
    if !b_params.is_empty() {
        if bound_params.len() > 8 {
            if !bound_params.is_sorted() {
                bound_params.sort_unstable();
            }
            for &param_id in b_params {
                if bound_params.binary_search(&param_id).is_err() {
                    return false;
                }
            }
        } else {
            for &param_id in b_params {
                if !bound_params.contains(&param_id) {
                    return false;
                }
            }
        }
    }

    let has_merged_provenance = edge_to_b.psi_edge.is_some()
        || !edge_to_b.work.is_empty()
        || !jump_to_b.provenance.work.is_empty()
        || !jump_to_b.provenance.edges.is_empty()
        || !jump_to_b.provenance.operations.is_empty()
        || !jump_to_b.provenance.values.is_empty()
        || jump_to_b.provenance.has_any_obligations()
        || via_edge.is_some_and(|(_, a_jump, a_succ)| {
            a_succ.psi_edge.is_some()
                || !a_succ.work.is_empty()
                || !a_jump.provenance.work.is_empty()
                || !a_jump.provenance.edges.is_empty()
                || !a_jump.provenance.operations.is_empty()
                || !a_jump.provenance.values.is_empty()
                || a_jump.provenance.has_any_obligations()
        });
    if has_merged_provenance
        && !has_live_binding
        && !terminator_accepts_merged_edges(&second_block.terminator)
    {
        return false;
    }
    let has_any_work = !edge_to_b.work.is_empty()
        || !jump_to_b.provenance.work.is_empty()
        || via_edge.is_some_and(|(_, a_jump, a_succ)| {
            !a_succ.work.is_empty() || !a_jump.provenance.work.is_empty()
        });
    if has_any_work {
        let mut combined = match via_edge {
            Some((_, a_jump, a_succ)) => {
                let mut prov = a_jump.provenance.clone();
                merge_provenance(&mut prov, &jump_to_b.provenance);
                prov.edges.extend(a_succ.psi_edge);
                prov.edges.extend(edge_to_b.psi_edge);
                merge_work_settlements(&mut prov.work, a_succ.work.iter().copied());
                merge_work_settlements(&mut prov.work, edge_to_b.work.iter().copied());
                prov
            }
            None => {
                let mut prov = jump_to_b.provenance.clone();
                prov.edges.extend(edge_to_b.psi_edge);
                merge_work_settlements(&mut prov.work, edge_to_b.work.iter().copied());
                prov
            }
        };
        if has_live_binding {
            if let Some(param_val) = first_binding_param_value {
                combined.values.push(param_val);
            }
            if !combined.work_settles_only_claimed_sites() {
                return false;
            }
        } else {
            let host_prov = second_block
                .instructions
                .first()
                .filter(|inst| {
                    matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::CopyFloat64
                            | SelectedInstructionKind::Float64ToVector128
                            | SelectedInstructionKind::Vector128ToFloat64
                    )
                })
                .map_or_else(
                    || &terminator_instruction(&second_block.terminator).provenance,
                    |inst| &inst.provenance,
                );
            let mut merged = host_prov.clone();
            merge_provenance(&mut merged, &combined);
            if !merged.work_settles_only_claimed_sites() {
                return false;
            }
        }
    }
    true
}

struct EmittedCopies {
    instructions: Vec<SelectedInstruction>,
    leftover: Option<SelectedInstructionProvenance>,
}

fn emit_binding_copies(
    function: &mut SelectedFunction,
    bindings: &[selected_instructions::SelectedValueBinding],
    copy_spec: &CopySpec,
    catalog: &PreparedRegisterConstraintCatalog,
    next_inst_id: &mut u32,
    source_edge: Option<semantic_vocabulary::EdgeId>,
    pending: SelectedInstructionProvenance,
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
        let mut provenance = pending.take().unwrap_or_default();
        provenance.values.push(binding.semantic.parameter);
        provenance.edges.extend(source_edge);
        sort_dedup_provenance(&mut provenance);

        let target_reg = &function.virtual_registers[parameter.0 as usize];
        let (kind, key) = copy_spec
            .kind_and_key(target_reg.class, target_reg.scalar_type)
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

    let leftover = pending.filter(|prov| {
        !prov.operations.is_empty()
            || !prov.values.is_empty()
            || !prov.edges.is_empty()
            || prov.has_any_obligations()
            || !prov.work.is_empty()
    });
    Ok(EmittedCopies {
        instructions: copies,
        leftover,
    })
}

fn sort_dedup_provenance(data: &mut selected_instructions::SelectedInstructionProvenanceData) {
    if data.operations.len() > 1 {
        if !data.operations.is_sorted() {
            data.operations.sort_unstable();
        }
        data.operations.dedup();
    }
    if data.values.len() > 1 {
        if !data.values.is_sorted() {
            data.values.sort_unstable();
        }
        data.values.dedup();
    }
    if data.edges.len() > 1 {
        if !data.edges.is_sorted() {
            data.edges.sort_unstable();
        }
        data.edges.dedup();
    }
    if data.obligations.len() > 1 {
        if !data.obligations.is_sorted() {
            data.obligations.sort_unstable();
        }
        data.obligations.dedup();
    }
}

fn merge_work_settlements(
    target: &mut Vec<operation_evidence::provenance::WorkSettlement>,
    extra: impl IntoIterator<Item = operation_evidence::provenance::WorkSettlement>,
) {
    for item in extra {
        if let Some(existing) = target
            .iter_mut()
            .find(|work_item| work_item.site == item.site)
        {
            existing.units = existing.units.saturating_add(item.units);
        } else {
            target.push(item);
        }
    }
}

fn merge_provenance(
    target: &mut SelectedInstructionProvenance,
    extra: &SelectedInstructionProvenance,
) {
    if extra.operations.is_empty()
        && extra.values.is_empty()
        && extra.edges.is_empty()
        && !extra.has_any_obligations()
        && extra.work.is_empty()
    {
        return;
    }
    if !extra.operations.is_empty() {
        target.operations.extend(extra.operations.iter().copied());
        if target.operations.len() > 1 {
            if !target.operations.is_sorted() {
                target.operations.sort_unstable();
            }
            target.operations.dedup();
        }
    }
    if !extra.values.is_empty() {
        target.values.extend(extra.values.iter().copied());
        if target.values.len() > 1 {
            if !target.values.is_sorted() {
                target.values.sort_unstable();
            }
            target.values.dedup();
        }
    }
    if !extra.edges.is_empty() {
        target.edges.extend(extra.edges.iter().copied());
        if target.edges.len() > 1 {
            if !target.edges.is_sorted() {
                target.edges.sort_unstable();
            }
            target.edges.dedup();
        }
    }
    if !extra.obligations.is_empty() {
        target.obligations.extend(extra.obligations.iter().copied());
        if target.obligations.len() > 1 {
            if !target.obligations.is_sorted() {
                target.obligations.sort_unstable();
            }
            target.obligations.dedup();
        }
    }
    if !extra.work.is_empty() {
        merge_work_settlements(&mut target.work, extra.work.iter().copied());
    }
    if !extra.inlined_obligations().is_empty() {
        target.extend_inlined_obligations(extra.inlined_obligations().iter().copied());
    }
}

fn shift_settlements(
    function: &mut SelectedFunction,
    from: SelectedBlockId,
    to: SelectedBlockId,
    offset: u32,
    has_boundary_settlement: &mut [bool],
) {
    let from_idx = from.0 as usize;
    if function.boundary_settlements.is_empty()
        || !has_boundary_settlement
            .get(from_idx)
            .copied()
            .unwrap_or(false)
    {
        return;
    }
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    for settlement in &mut contracts.boundary_settlements {
        if settlement.block == from {
            settlement.block = to;
            settlement.instruction_index += offset;
        }
    }
    has_boundary_settlement[from_idx] = false;
    if let Some(slot) = has_boundary_settlement.get_mut(to.0 as usize) {
        *slot = true;
    }
}

#[cfg(test)]
mod tests;
