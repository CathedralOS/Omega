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
            || self.copy_float64.is_some_and(|(_, c)| c == class)
            || self.copy_128.is_some_and(|(_, c)| c == class)
            || self.copy_256.is_some_and(|(_, c)| c == class)
            || self.copy_512.is_some_and(|(_, c)| c == class)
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
    for (pos, block) in function.blocks.iter().enumerate() {
        id_to_pos[block.id.0 as usize] = pos;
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
    while let Some(pos) = worklist.pop() {
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&function.blocks[pos].terminator) {
            let dst = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if dst != usize::MAX && !reachable[dst] {
                reachable[dst] = true;
                reachable_count += 1;
                worklist.push(dst);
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
    for (pos, block) in function.blocks.iter().enumerate() {
        if reachable[pos] {
            live_blocks[block.id.0 as usize] = true;
            for inst in selected_instructions::compaction::block_instructions(block) {
                live_insts[inst.id.0 as usize] = true;
            }
        } else {
            removed[pos] = true;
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
                let idx = access.instruction.0 as usize;
                if idx < scratch.has_mem_access.len() {
                    scratch.has_mem_access[idx] = true;
                    if matches!(access.origin, SelectedMemoryAccessOrigin::Block(_)) {
                        has_block_owner = true;
                    }
                }
            }
            if has_block_owner {
                scratch.block_access_owner.clear();
                scratch.block_access_owner.resize(max_inst_id, None);
                for access in &function.memory_accesses {
                    let idx = access.instruction.0 as usize;
                    if idx < scratch.block_access_owner.len()
                        && let SelectedMemoryAccessOrigin::Block(owner) = access.origin
                    {
                        scratch.block_access_owner[idx] = Some(owner);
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
            let idx = settlement.block.0 as usize;
            if idx < scratch.has_boundary_settlement.len() {
                scratch.has_boundary_settlement[idx] = true;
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
            for (pos, block) in function.blocks.iter().enumerate() {
                if !removed[pos] {
                    id_to_pos[block.id.0 as usize] = pos;
                }
            }
            for (pos, block) in function.blocks.iter().enumerate() {
                if removed[pos] {
                    continue;
                }
                let succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator);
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
                        fallthrough_next[pos] = dst as u32;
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

            loop {
                let mut sweep_changed = false;
                let mut a_pos = 0usize;
                while a_pos < function.blocks.len() {
                    if removed[a_pos] {
                        a_pos += 1;
                        continue;
                    }
                    let a = &function.blocks[a_pos];
                    if matches!(
                        a.origin,
                        SelectedBlockOrigin::EdgeTransfer { .. }
                            | SelectedBlockOrigin::CaseDispatch { .. }
                    ) {
                        a_pos += 1;
                        continue;
                    }

                    let mut action = None;

                    // Check conditional branches targeting an empty `EdgeTransfer` block
                    // (for example after constant-boolean join threading removes `MaterializeI64`).
                    if is_conditional_branch(&a.terminator) {
                        for (succ_idx, a_succ) in
                            crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&a.terminator).iter().enumerate()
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
                    } = &a.terminator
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
                                        a,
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
                                        let b = &function.blocks[b_pos];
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
                                            && matches!(b.origin, SelectedBlockOrigin::Source(_))
                                            && bypass_empty_edge_work_ok(
                                                a_jump, a_succ, e_jump, e_succ,
                                            )
                                        {
                                            action = Some(Action::BypassEmptyEdge {
                                                a_pos,
                                                e_pos: next_pos,
                                            });
                                        } else if b_pos != a_pos
                                            && b.id != function.entry_block
                                            && pred_counts[b_pos] == 1
                                            && matches!(
                                                b.origin,
                                                SelectedBlockOrigin::Source(_)
                                                    | SelectedBlockOrigin::Operation { .. }
                                            )
                                            && can_fold_target(
                                                function,
                                                a,
                                                b,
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

    if removed.iter().any(|&r| r) {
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

    // Fast pre-check: avoid allocating `id_to_pos` and scanning all instructions
    // for virtual register uses unless at least one non-entry block is a
    // candidate empty or single-copy `ReturnUnit`/`ReturnScalar` block AND at
    // least one live block ends in a plain `Jump`.
    let mut has_return_block_candidate = false;
    let mut has_return_scalar_candidate = false;
    let mut has_plain_jump = false;
    for (pos, block) in function.blocks.iter().enumerate() {
        if removed[pos] {
            continue;
        }
        match &block.terminator {
            SelectedTerminator::Jump { instruction, .. }
                if jump_instruction_is_plain(instruction, has_mem_access) =>
            {
                has_plain_jump = true;
            }
            SelectedTerminator::Return { instruction, .. }
                if block.id != function.entry_block
                    && block.instructions.len() <= 1
                    && matches!(
                        instruction.kind,
                        SelectedInstructionKind::ReturnUnit | SelectedInstructionKind::ReturnScalar
                    )
                    && instruction.clobbers.is_empty()
                    && !has_mem_access
                        .get(instruction.id.0 as usize)
                        .copied()
                        .unwrap_or(false) =>
            {
                has_return_block_candidate = true;
                if instruction.kind == SelectedInstructionKind::ReturnScalar {
                    has_return_scalar_candidate = true;
                }
            }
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
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => {}
        }
        if has_return_scalar_candidate && has_plain_jump {
            break;
        }
    }
    if !has_return_block_candidate || !has_plain_jump {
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

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum FixedViewState {
        None,
        Single(register_model::RegisterViewId),
        Conflict,
    }
    let record_fixed_view = |states: &mut [FixedViewState],
                             reg: VirtualRegisterId,
                             view: register_model::RegisterViewId| {
        let Some(slot) = states.get_mut(reg.0 as usize) else {
            return;
        };
        *slot = match *slot {
            FixedViewState::None => FixedViewState::Single(view),
            FixedViewState::Single(existing) if existing == view => FixedViewState::Single(view),
            FixedViewState::Single(_) | FixedViewState::Conflict => FixedViewState::Conflict,
        };
    };

    // Only scan virtual-register use/def/fixed-view counts when at least one
    // `ReturnScalar` candidate exists; `ReturnUnit` tail duplication never reads them.
    let (vreg_uses, vreg_defs, vreg_fixed_view) = if has_return_scalar_candidate {
        let vreg_count = function.virtual_registers.len();
        let mut uses = vec![0u32; vreg_count];
        let mut defs = vec![0u32; vreg_count];
        let mut fixed_views = vec![FixedViewState::None; vreg_count];
        for vreg in &function.virtual_registers {
            let idx = vreg.id.0 as usize;
            if let Some(view) = vreg.entry_fixed_view {
                record_fixed_view(&mut fixed_views, vreg.id, view);
            }
            if (vreg.origin.is_entry_defined() || vreg.entry_fixed_view.is_some())
                && idx < vreg_count
            {
                defs[idx] = defs[idx].saturating_add(1);
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
                if let Some(slot) = uses.get_mut(register.0 as usize) {
                    *slot = slot.saturating_add(2);
                }
                if let Some(slot) = uses.get_mut(idx) {
                    *slot = slot.saturating_add(2);
                }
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
                    if let Some(view) = op.fixed_view {
                        record_fixed_view(&mut fixed_views, op.virtual_register, view);
                    }
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && let Some(slot) = defs.get_mut(op.virtual_register.0 as usize)
                    {
                        *slot = slot.saturating_add(1);
                    }
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && let Some(slot) = uses.get_mut(op.virtual_register.0 as usize)
                    {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if let Some(slot) = uses.get_mut(argument.0 as usize) {
                            *slot = slot.saturating_add(1);
                        }
                        if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                            *slot = slot.saturating_add(1);
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Register(reg),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Register(reg),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::WholeValue {
                            argument: reg,
                            ..
                        } => {
                            if let Some(slot) = uses.get_mut(reg.0 as usize) {
                                *slot = slot.saturating_add(2);
                            }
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
                        pointer,
                        ..
                    } = case.source
                        && let Some(slot) = uses.get_mut(pointer.0 as usize)
                    {
                        *slot = slot.saturating_add(2);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            selected_instructions::SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if let Some(slot) = uses.get_mut(argument.0 as usize) {
                                    *slot = slot.saturating_add(2);
                                }
                                if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                                    *slot = slot.saturating_add(1);
                                }
                            }
                            selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                                parameter,
                            } => {
                                if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                                    *slot = slot.saturating_add(1);
                                }
                            }
                            selected_instructions::SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }
        (uses, defs, fixed_views)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };

    let return_operand_compatible = |function: &SelectedFunction,
                                     reg: VirtualRegisterId,
                                     ret_view: Option<register_model::RegisterViewId>|
     -> bool {
        let Some(ret_view) = ret_view else {
            return true;
        };
        let idx = reg.0 as usize;
        let Some(meta) = function.virtual_registers.get(idx) else {
            return false;
        };
        if matches!(
            meta.origin,
            VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::ActivationOwner
        ) {
            return false;
        }
        if meta.entry_fixed_view.is_some_and(|view| view != ret_view) {
            return false;
        }
        let state = vreg_fixed_view
            .get(idx)
            .copied()
            .unwrap_or(FixedViewState::None);
        if state == FixedViewState::Conflict {
            return false;
        }
        if let FixedViewState::Single(view) = state {
            return view == ret_view;
        }
        true
    };

    let origin_index = if has_return_scalar_candidate {
        selected_instructions::compaction::OriginInstructionIndex::from_function(function)
    } else {
        selected_instructions::compaction::OriginInstructionIndex::default()
    };

    // Identify `ReturnUnit` / `ReturnScalar` blocks with empty body (or a single
    // value-forwarding `CopyI64`/`CopyFloat64` feeding `ReturnScalar`) eligible for
    // duplication.
    struct ReturnCandidate {
        pos: usize,
        ret_inst: SelectedInstruction,
        /// Source virtual register read before any single-copy forwarding.
        source_vreg: Option<VirtualRegisterId>,
        copy_prov: Option<SelectedInstructionProvenance>,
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
                    && copy.operands[0].fixed_view.is_none()
                    && copy.operands[1].fixed_view.is_none()
                    && copy.operands[0].tied_to.is_none()
                    && copy.operands[1].tied_to.is_none()
                    && !copy.operands[0].early_clobber
                    && !copy.operands[1].early_clobber
                    && copy.operands[1].virtual_register
                        == instruction.operands[0].virtual_register
                    && copy.clobbers.is_empty()
                    && copy.implicit_uses.is_empty()
                    && copy.implicit_defs.is_empty()
                    && !has_mem_access
                        .get(copy.id.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    && !origin_index.has_other(copy.id, copy.operands[1].virtual_register)
                    && vreg_uses
                        .get(copy.operands[1].virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(0)
                        == 1
                    && vreg_defs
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
                    && src_meta.scalar_type == dst_meta.scalar_type
                    && dst_meta.entry_fixed_view.is_none() =>
            {
                candidates.push(ReturnCandidate {
                    pos,
                    ret_inst: instruction.clone(),
                    source_vreg: Some(copy.operands[0].virtual_register),
                    copy_prov: Some(copy.provenance.clone()),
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
        let Ok(candidate_index) = candidates.binary_search_by_key(&r_pos, |c| c.pos) else {
            continue;
        };
        let candidate = &candidates[candidate_index];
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
                    if arg_meta.class != ret_reg_meta.class
                        || arg_meta.scalar_type != ret_reg_meta.scalar_type
                        || !return_operand_compatible(
                            function,
                            argument,
                            candidate.ret_inst.operands[0].fixed_view,
                        )
                    {
                        continue;
                    }
                    Some(argument)
                } else {
                    if has_live_value_bindings(a_succ)
                        || (candidate.copy_prov.is_some()
                            && !return_operand_compatible(
                                function,
                                ret_vreg,
                                candidate.ret_inst.operands[0].fixed_view,
                            ))
                    {
                        continue;
                    }
                    Some(ret_vreg)
                }
            }
        };

        let mut ret_clone = candidate.ret_inst.clone();
        let mut combined = a_jump.provenance.clone();
        if let Some(edge) = a_succ.psi_edge {
            combined.edges.push(edge);
        }
        merge_work_settlements(&mut combined.work, a_succ.work.iter().copied());
        merge_provenance(&mut ret_clone.provenance, &combined);
        if let Some(copy_prov) = &candidate.copy_prov {
            merge_provenance(&mut ret_clone.provenance, copy_prov);
        }
        if !ret_clone.provenance.work_settles_only_claimed_sites() {
            continue;
        }
        ret_clone.id = SelectedInstructionId(*next_inst_id);
        *next_inst_id = next_inst_id.saturating_add(1);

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
                && last.operands[0].access == RegisterOperandAccess::Use
                && last.operands[1].access == RegisterOperandAccess::Def
                && last.operands[0].fixed_view.is_none()
                && last.operands[1].fixed_view.is_none()
                && last.operands[0].tied_to.is_none()
                && last.operands[1].tied_to.is_none()
                && !last.operands[0].early_clobber
                && !last.operands[1].early_clobber
                && last.operands[1].virtual_register == arg_vreg
                && last.operands[0].virtual_register != arg_vreg
                && last.clobbers.is_empty()
                && last.implicit_uses.is_empty()
                && last.implicit_defs.is_empty()
                && !has_mem_access
                    .get(last.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && !origin_index.has_other(last.id, arg_vreg)
                && vreg_uses.get(arg_vreg.0 as usize).copied().unwrap_or(0) == 1
                && vreg_defs.get(arg_vreg.0 as usize).copied().unwrap_or(0) == 1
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
                && src_meta.scalar_type == dst_meta.scalar_type
                && return_operand_compatible(function, src_vreg, ret_clone.operands[0].fixed_view)
            {
                let mut next_prov = ret_clone.provenance.clone();
                merge_provenance(&mut next_prov, &last.provenance);
                if !next_prov.work_settles_only_claimed_sites() {
                    break;
                }
                let _ = function.blocks[a_pos].instructions.pop().unwrap();
                ret_clone.provenance = next_prov;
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
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            let dst = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if dst != usize::MAX {
                still_referenced[dst] = true;
            }
        }
    }
    let mut dead_return_blocks: Vec<SelectedBlockId> = Vec::new();
    for candidate in candidates {
        if !still_referenced[candidate.pos] {
            removed[candidate.pos] = true;
            dead_return_blocks.push(function.blocks[candidate.pos].id);
        }
    }
    if !dead_return_blocks.is_empty() {
        if dead_return_blocks.len() > 1 && !dead_return_blocks.is_sorted() {
            dead_return_blocks.sort_unstable();
        }
        for vreg in &mut function.virtual_registers {
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = vreg.origin
                && dead_return_blocks.binary_search(&block).is_ok()
            {
                vreg.origin = VirtualRegisterOrigin::ActivationOwner;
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
    const NONE_POS: u32 = u32::MAX;
    let count = function.blocks.len();
    if count <= 1 || count >= NONE_POS as usize {
        return false;
    }
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![NONE_POS; max_block_id + 1];
    for (pos, block) in function.blocks.iter().enumerate() {
        let slot = &mut id_to_pos[block.id.0 as usize];
        if *slot != NONE_POS {
            return false;
        }
        *slot = pos as u32;
    }
    let entry_pos_u32 = id_to_pos
        .get(function.entry_block.0 as usize)
        .copied()
        .unwrap_or(NONE_POS);
    if entry_pos_u32 == NONE_POS {
        return false;
    }
    let entry_pos = entry_pos_u32 as usize;

    let mut ft_next = vec![NONE_POS; count];
    let mut ft_prev = vec![NONE_POS; count];
    for (pos, block) in function.blocks.iter().enumerate() {
        if !is_conditional_branch(&block.terminator) {
            continue;
        }
        let succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator);
        let Some(ft) = succs.get(1) else {
            return false;
        };
        let dst_u32 = id_to_pos
            .get(ft.block.0 as usize)
            .copied()
            .unwrap_or(NONE_POS);
        if dst_u32 == NONE_POS
            || dst_u32 as usize == pos
            || dst_u32 == entry_pos_u32
            || ft_prev[dst_u32 as usize] != NONE_POS
        {
            return false;
        }
        ft_next[pos] = dst_u32;
        ft_prev[dst_u32 as usize] = pos as u32;
    }
    if ft_prev[entry_pos] != NONE_POS {
        return false;
    }

    // Decompose into atomic conditional-fallthrough chains and verify every
    // block belongs to an acyclic chain (matching Stage 12 `derive_order`).
    let mut visited = vec![false; count];
    let mut chain_tail = vec![NONE_POS; count];
    let mut visited_count = 0usize;
    for root in 0..count {
        if ft_prev[root] != NONE_POS {
            continue;
        }
        let mut cur = root;
        loop {
            if visited[cur] {
                return false;
            }
            visited[cur] = true;
            visited_count += 1;
            let next = ft_next[cur];
            if next != NONE_POS {
                cur = next as usize;
            } else {
                chain_tail[root] = cur as u32;
                break;
            }
        }
    }
    if visited_count != count {
        return false;
    }

    // Record each chain's preferred next root when its tail ends in an
    // unconditional `Jump` to another chain root.
    let mut jump_next_root = vec![NONE_POS; count];
    let mut remaining_jump_preds = vec![0u32; count];
    for root in 0..count {
        if ft_prev[root] != NONE_POS {
            continue;
        }
        let tail = chain_tail[root] as usize;
        if let SelectedTerminator::Jump { successor, .. } = &function.blocks[tail].terminator {
            let target_u32 = id_to_pos
                .get(successor.block.0 as usize)
                .copied()
                .unwrap_or(NONE_POS);
            if target_u32 != NONE_POS
                && target_u32 != entry_pos_u32
                && target_u32 as usize != root
                && ft_prev[target_u32 as usize] == NONE_POS
            {
                jump_next_root[root] = target_u32;
                let target = target_u32 as usize;
                remaining_jump_preds[target] = remaining_jump_preds[target].saturating_add(1);
            }
        }
    }

    let mut order = Vec::with_capacity(count);
    let mut root_placed = vec![false; count];
    // Whenever `emit_chain` decrements `remaining_jump_preds[next_root]`, it
    // immediately places `next_root` if unplaced, so no unplaced root behind
    // `min_ready_root_hint` can ever transition to `remaining_jump_preds == 0`.
    let mut min_ready_root_hint = 0usize;
    let mut min_unplaced_root_hint = 0usize;
    let emit_chain = |start_root: usize,
                      order: &mut Vec<usize>,
                      root_placed: &mut [bool],
                      remaining_jump_preds: &mut [u32]| {
        let mut cur_root = start_root;
        loop {
            root_placed[cur_root] = true;
            let mut cursor = cur_root as u32;
            while cursor != NONE_POS {
                let pos = cursor as usize;
                order.push(pos);
                cursor = ft_next[pos];
            }
            let next_root_u32 = jump_next_root[cur_root];
            if next_root_u32 != NONE_POS {
                let next_root = next_root_u32 as usize;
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
        let next_root = if let Some(ready) = (min_ready_root_hint..count)
            .find(|&r| ft_prev[r] == NONE_POS && !root_placed[r] && remaining_jump_preds[r] == 0)
        {
            min_ready_root_hint = ready + 1;
            Some(ready)
        } else {
            let fallback = (min_unplaced_root_hint..count)
                .find(|&r| ft_prev[r] == NONE_POS && !root_placed[r]);
            if let Some(r) = fallback {
                min_unplaced_root_hint = r + 1;
            }
            fallback
        };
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
    function
        .boundary_settlements
        .iter()
        .any(|s| s.block == block.id && (s.instruction_index as usize) >= inst_len)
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
    has_boundary_settlement: &[bool],
    block_access_owner: &[Option<BlockId>],
    block_param_offsets: &[u32],
    block_param_vregs: &[VirtualRegisterId],
    bound_params: &mut Vec<VirtualRegisterId>,
) -> bool {
    if matches!(
        b.terminator,
        SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
    ) {
        return false;
    }
    if block_has_terminator_settlement(function, a, has_boundary_settlement)
        || via_edge.is_some_and(|(e, _, _)| {
            block_has_terminator_settlement(function, e, has_boundary_settlement)
        })
    {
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
        if crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&b.terminator).iter().any(|next| {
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
    let b_idx = b.id.0 as usize;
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
    if has_merged_provenance && !has_live_binding && !terminator_accepts_merged_edges(&b.terminator)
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
            let host_prov = b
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
                    || &terminator_instruction(&b.terminator).provenance,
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
        if let Some(existing) = target.iter_mut().find(|w| w.site == item.site) {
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

/// Fuse trailing `CompareI64Zero(v)` or `CompareI64Immediate(v, 0)` followed by
/// `ConditionalBranchNonZero` / `ConditionalBranchZero` into a single-instruction
/// `BranchIfNonZeroI64(v)` (`cbnz`) / `BranchIfZeroI64(v)` (`cbz`) when the
/// target constraint catalog supplies `keys.branch_if_zero`.
pub(crate) fn fuse_compare_zero_branches(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    let Some(branch_if_zero_key) = constraints.branch_if_zero else {
        return Ok(());
    };
    let has_compare_branch_candidate = function.blocks.iter().any(|block| {
        let Some(last) = block.instructions.last() else {
            return false;
        };
        matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: semantic_vocabulary::IntegerValue::Unsigned(0)
                        | semantic_vocabulary::IntegerValue::Signed(0),
                }
        ) && match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. } => {
                instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. } => {
                instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
            }
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => false,
        }
    });
    if !has_compare_branch_candidate {
        return Ok(());
    }
    let constraint_row = row(catalog, branch_if_zero_key)?;
    if constraint_row.operands.len() != 1
        || constraint_row.operands[0].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[0].fixed_view.is_some()
        || constraint_row.operands[0].tied_to.is_some()
        || constraint_row.operands[0].early_clobber
    {
        return Ok(());
    }
    let implicit_uses = constraint_row.implicit_uses.clone();
    let implicit_defs = constraint_row.implicit_defs.clone();
    let clobbers = constraint_row.clobbers.clone();
    let expected_class = constraint_row.operands[0].class;
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let mut any_fused = false;
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    let settlements = &contracts_ref.boundary_settlements;
    for block in function.blocks.iter_mut() {
        let Some(last) = block.instructions.last() else {
            continue;
        };
        if !matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: semantic_vocabulary::IntegerValue::Unsigned(0)
                        | semantic_vocabulary::IntegerValue::Signed(0),
                }
        ) || last.operands.len() != 1
            || last.operands[0].access != register_model::RegisterOperandAccess::Use
            || last.operands[0].fixed_view.is_some()
            || last.operands[0].tied_to.is_some()
            || last.operands[0].early_clobber
            || last.operands[0].class != expected_class
            || !last.implicit_uses.is_empty()
            || last.provenance.has_any_obligations()
            || mem_inst_ids.binary_search(&last.id).is_ok()
            || origin_index.has_any(last.id)
        {
            continue;
        }
        let last_index = block.instructions.len() - 1;
        if settlements
            .iter()
            .any(|s| s.block == block.id && (s.instruction_index as usize) >= last_index)
        {
            continue;
        }
        let src_reg = last.operands[0].virtual_register;
        if !is_expected_class
            .get(src_reg.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        let new_kind = match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && mem_inst_ids.binary_search(&instruction.id).is_err() =>
            {
                SelectedInstructionKind::BranchIfNonZeroI64
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && mem_inst_ids.binary_search(&instruction.id).is_err() =>
            {
                SelectedInstructionKind::BranchIfZeroI64
            }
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
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => continue,
        };
        let mut merged_prov = terminator_instruction(&block.terminator).provenance.clone();
        merge_provenance(&mut merged_prov, &last.provenance);
        if !merged_prov.work_settles_only_claimed_sites() {
            continue;
        }
        let cmp = block.instructions.pop().expect("checked last above");
        let term = terminator_instruction_mut(&mut block.terminator);
        term.kind = new_kind;
        term.constraint = branch_if_zero_key;
        term.operands = cmp.operands;
        term.implicit_uses = (implicit_uses.clone()).into();
        term.implicit_defs = (implicit_defs.clone()).into();
        term.clobbers = (clobbers.clone()).into();
        term.provenance = merged_prov;
        any_fused = true;
    }
    drop(contracts_ref);
    if any_fused {
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

fn block_has_mul_before_add(instructions: &[SelectedInstruction]) -> bool {
    if instructions.len() < 2 {
        return false;
    }
    let mut seen_mul = false;
    for inst in instructions {
        if matches!(
            inst.kind,
            SelectedInstructionKind::WrappingMultiplyI64
                | SelectedInstructionKind::ExactMultiplyI64 { .. }
        ) {
            seen_mul = true;
        } else if seen_mul
            && matches!(
                inst.kind,
                SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress
            )
        {
            return true;
        }
    }
    false
}

/// Fuse same-block single-use `WrappingMultiplyI64` / `ExactMultiplyI64`
/// followed by `WrappingAddI64` / `ExactAddI64` / `ByteViewAddress` into a
/// single `MultiplyAddI64` (`madd Xd, Xn, Xm, Xa` on AArch64) when the target
/// constraint catalog supplies `keys.multiply_add_i64`.
#[cfg(test)]
pub(crate) fn fuse_multiply_add(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    fuse_multiply_add_inner(function, constraints, catalog, None)
}

pub(crate) fn fuse_multiply_add_with_register_flags(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: &mut Vec<bool>,
) -> Result<(), SelectedInstructionError> {
    fuse_multiply_add_inner(function, constraints, catalog, Some(register_flags))
}

fn fuse_multiply_add_inner(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: Option<&mut Vec<bool>>,
) -> Result<(), SelectedInstructionError> {
    let Some(madd_key) = constraints.multiply_add_i64 else {
        return Ok(());
    };
    let constraint_row = row(catalog, madd_key)?;
    if constraint_row.operands.len() != 4
        || constraint_row.operands[0].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[1].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[2].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[3].access != register_model::RegisterOperandAccess::Def
        || constraint_row
            .operands
            .iter()
            .any(|op| op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber)
        || !constraint_row.implicit_uses.is_empty()
        || !constraint_row.implicit_defs.is_empty()
        || !constraint_row.clobbers.is_empty()
    {
        return Ok(());
    }
    let expected_class = constraint_row.operands[0].class;
    if constraint_row
        .operands
        .iter()
        .any(|op| op.class != expected_class)
    {
        return Ok(());
    }
    let implicit_uses = constraint_row.implicit_uses.clone();
    let implicit_defs = constraint_row.implicit_defs.clone();
    let clobbers = constraint_row.clobbers.clone();

    // Fast pre-check: require at least one block with both a multiply and a
    // fusible add/address consumer before scanning function-wide vreg uses.
    if !function
        .blocks
        .iter()
        .any(|block| block_has_mul_before_add(&block.instructions))
    {
        return Ok(());
    }

    let vreg_count = function.virtual_registers.len();
    let (defs, uses, pinned_or_tied, is_expected_class) =
        collect_vreg_def_use_facts(function, expected_class);

    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let has_settlements = !function.boundary_settlements.is_empty();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut rehomed_scratch_defs: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut block_settlement_indices: Vec<usize> = Vec::new();
    let mut any_fused = false;

    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    for block in function.blocks.iter_mut() {
        if !block_has_mul_before_add(&block.instructions) {
            continue;
        }
        let len = block.instructions.len();
        deleted.clear();
        deleted.resize(len, false);
        block_settlement_indices.clear();
        if has_settlements {
            for settlement in &contracts_ref.boundary_settlements {
                if settlement.block == block.id {
                    block_settlement_indices.push(settlement.instruction_index as usize);
                }
            }
        }
        let mut block_changed = false;

        for i in 0..len {
            if deleted[i] {
                continue;
            }
            if !block_settlement_indices.is_empty() && block_settlement_indices.contains(&i) {
                continue;
            }
            let (lhs_op, rhs_op, prod_reg, mul_has_work, mul_has_obl) = {
                let mul = &block.instructions[i];
                if !matches!(
                    mul.kind,
                    SelectedInstructionKind::WrappingMultiplyI64
                        | SelectedInstructionKind::ExactMultiplyI64 { .. }
                ) || mul.operands.len() != 3
                    || !mul.implicit_uses.is_empty()
                    || !mul.implicit_defs.is_empty()
                    || !mul.clobbers.is_empty()
                    || !mul.provenance.edges.is_empty()
                    || mem_inst_ids.binary_search(&mul.id).is_ok()
                {
                    continue;
                }
                let (o0, o1, o2) = (mul.operands[0], mul.operands[1], mul.operands[2]);
                if o0.access != register_model::RegisterOperandAccess::Use
                    || o1.access != register_model::RegisterOperandAccess::Use
                    || o2.access != register_model::RegisterOperandAccess::Def
                    || o0.fixed_view.is_some()
                    || o1.fixed_view.is_some()
                    || o2.fixed_view.is_some()
                    || o0.tied_to.is_some()
                    || o1.tied_to.is_some()
                    || o2.tied_to.is_some()
                    || o0.early_clobber
                    || o1.early_clobber
                    || o2.early_clobber
                    || o0.class != expected_class
                    || o1.class != expected_class
                    || o2.class != expected_class
                {
                    continue;
                }
                let prod = o2.virtual_register;
                let p_idx = prod.0 as usize;
                if p_idx >= vreg_count
                    || defs[p_idx] != 1
                    || uses[p_idx] != 1
                    || pinned_or_tied[p_idx]
                    || origin_index.has_other(mul.id, prod)
                    || !is_expected_class[p_idx]
                    || !is_expected_class
                        .get(o0.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    || !is_expected_class
                        .get(o1.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    continue;
                }
                (
                    o0,
                    o1,
                    prod,
                    !mul.provenance.work.is_empty(),
                    mul.provenance.has_any_obligations(),
                )
            };
            let mul_has_work_or_obl = mul_has_work || mul_has_obl;

            let lhs_reg = lhs_op.virtual_register;
            let rhs_reg = rhs_op.virtual_register;

            for j in (i + 1)..len {
                if deleted[j] {
                    continue;
                }
                if mul_has_work_or_obl
                    && !block_settlement_indices.is_empty()
                    && block_settlement_indices.contains(&j)
                {
                    break;
                }
                let cand = &block.instructions[j];
                let reads_prod = cand.operands.iter().any(|op| {
                    op.virtual_register == prod_reg
                        && matches!(
                            op.access,
                            register_model::RegisterOperandAccess::Use
                                | register_model::RegisterOperandAccess::UseDef
                        )
                });
                if reads_prod {
                    if matches!(
                        cand.kind,
                        SelectedInstructionKind::WrappingAddI64
                            | SelectedInstructionKind::ExactAddI64 { .. }
                            | SelectedInstructionKind::ByteViewAddress
                    ) && cand.operands.len() == 3
                        && cand.implicit_uses.is_empty()
                        && cand.implicit_defs.is_empty()
                        && cand.clobbers.is_empty()
                        && mem_inst_ids.binary_search(&cand.id).is_err()
                    {
                        let (a0, a1, a2) = (cand.operands[0], cand.operands[1], cand.operands[2]);
                        let addend_op = if a0.virtual_register == prod_reg
                            && a1.virtual_register != prod_reg
                        {
                            Some(a1)
                        } else if a1.virtual_register == prod_reg && a0.virtual_register != prod_reg
                        {
                            Some(a0)
                        } else {
                            None
                        };
                        if let Some(addend_op) = addend_op
                            && a0.access == register_model::RegisterOperandAccess::Use
                            && a1.access == register_model::RegisterOperandAccess::Use
                            && a2.access == register_model::RegisterOperandAccess::Def
                            && a0.fixed_view.is_none()
                            && a1.fixed_view.is_none()
                            && a2.fixed_view.is_none()
                            && a0.tied_to.is_none()
                            && a1.tied_to.is_none()
                            && a2.tied_to.is_none()
                            && !a0.early_clobber
                            && !a1.early_clobber
                            && !a2.early_clobber
                            && a0.class == expected_class
                            && a1.class == expected_class
                            && a2.class == expected_class
                            && !origin_index.has_other(cand.id, a2.virtual_register)
                            && is_expected_class
                                .get(addend_op.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            && is_expected_class
                                .get(a2.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                        {
                            let mut merged_prov = block.instructions[j].provenance.clone();
                            merge_provenance(&mut merged_prov, &block.instructions[i].provenance);
                            if !merged_prov.work_settles_only_claimed_sites() {
                                break;
                            }
                            let dst_inst = &mut block.instructions[j];
                            dst_inst.kind = SelectedInstructionKind::MultiplyAddI64;
                            dst_inst.constraint = madd_key;
                            dst_inst.operands = [
                                selected_instructions::SelectedOperand {
                                    operand: 0,
                                    ..lhs_op
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 1,
                                    ..rhs_op
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 2,
                                    ..addend_op
                                },
                                selected_instructions::SelectedOperand { operand: 3, ..a2 },
                            ]
                            .into();
                            dst_inst.implicit_uses = (implicit_uses.clone()).into();
                            dst_inst.implicit_defs = (implicit_defs.clone()).into();
                            dst_inst.clobbers = (clobbers.clone()).into();
                            dst_inst.provenance = merged_prov;
                            rehomed_scratch_defs.push((dst_inst.id, a2.virtual_register));
                            deleted[i] = true;
                            block_changed = true;
                            any_fused = true;
                        }
                    }
                    break;
                }
                // Stop if an intervening instruction redefines `lhs` or `rhs`, or
                // is a call/barrier/trap/obligation while `mul` carries work/obligation provenance,
                // or carries work while `mul` carries obligations.
                let clobbers_input = cand.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        register_model::RegisterOperandAccess::Def
                            | register_model::RegisterOperandAccess::UseDef
                    ) && (op.virtual_register == lhs_reg || op.virtual_register == rhs_reg)
                });
                let is_call_barrier = cand.kind.is_call_or_barrier()
                    || cand.kind.effect().may_trap
                    || cand.provenance.has_any_obligations();
                let blocks_obligation_work = mul_has_obl && !cand.provenance.work.is_empty();
                if clobbers_input
                    || (mul_has_work_or_obl && is_call_barrier)
                    || blocks_obligation_work
                {
                    break;
                }
            }
        }

        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(len + 1);
                let mut kept = 0u32;
                for &is_del in &deleted {
                    prefix.push(kept);
                    if !is_del {
                        kept += 1;
                    }
                }
                prefix.push(kept);
                settlement_remaps.push((block.id, prefix));
            }
            let mut idx = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[idx];
                idx += 1;
                keep
            });
        }
    }
    drop(contracts_ref);

    if any_fused {
        for (inst_id, dst_reg) in rehomed_scratch_defs {
            let vreg_idx = function
                .virtual_registers
                .get(dst_reg.0 as usize)
                .filter(|v| v.id == dst_reg)
                .map(|_| dst_reg.0 as usize)
                .or_else(|| {
                    function
                        .virtual_registers
                        .iter()
                        .position(|v| v.id == dst_reg)
                });
            if let Some(idx) = vreg_idx
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut function.virtual_registers[idx].origin
                && *instruction == inst_id
            {
                *operand = 3;
            }
        }
        if !settlement_remaps.is_empty() {
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            for settlement in &mut contracts.boundary_settlements {
                if let Some((_, prefix)) = settlement_remaps
                    .iter()
                    .find(|(block_id, _)| *block_id == settlement.block)
                    && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
                {
                    settlement.instruction_index = mapped;
                }
            }
        }
        if let Some(flags) = register_flags {
            selected_instructions::compaction::prune_dead_metadata_with_register_flags(
                function, flags,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata(function);
        }
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

fn collect_vreg_def_use_facts(
    function: &SelectedFunction,
    expected_class: RegisterClassId,
) -> (Vec<u32>, Vec<u32>, Vec<bool>, Vec<bool>) {
    let vreg_count = function.virtual_registers.len();
    let mut defs = vec![0u32; vreg_count];
    let mut uses = vec![0u32; vreg_count];
    let mut pinned_or_tied = vec![false; vreg_count];
    for reg in &function.virtual_registers {
        let idx = reg.id.0 as usize;
        if idx < vreg_count {
            if reg.entry_fixed_view.is_some() {
                pinned_or_tied[idx] = true;
            }
            if reg.origin.is_entry_defined() || reg.entry_fixed_view.is_some() {
                defs[idx] = defs[idx].saturating_add(1);
            }
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            if (register.0 as usize) < vreg_count {
                uses[register.0 as usize] = uses[register.0 as usize].saturating_add(1);
                pinned_or_tied[register.0 as usize] = true;
            }
            if idx < vreg_count {
                uses[idx] = uses[idx].saturating_add(1);
                pinned_or_tied[idx] = true;
            }
        }
    }
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();

    let record_ops = |ops: &[selected_instructions::SelectedOperand],
                      defs: &mut [u32],
                      uses: &mut [u32],
                      pinned_or_tied: &mut [bool]| {
        for op in ops {
            let idx = op.virtual_register.0 as usize;
            if idx >= defs.len() {
                continue;
            }
            if op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber {
                pinned_or_tied[idx] = true;
            }
            match op.access {
                register_model::RegisterOperandAccess::Use => {
                    uses[idx] = uses[idx].saturating_add(1);
                }
                register_model::RegisterOperandAccess::Def => {
                    defs[idx] = defs[idx].saturating_add(1);
                }
                register_model::RegisterOperandAccess::UseDef => {
                    defs[idx] = defs[idx].saturating_add(1);
                    uses[idx] = uses[idx].saturating_add(1);
                    pinned_or_tied[idx] = true;
                }
            }
        }
    };

    for block in &function.blocks {
        for inst in &block.instructions {
            record_ops(&inst.operands, &mut defs, &mut uses, &mut pinned_or_tied);
        }
        record_ops(
            &terminator_instruction(&block.terminator).operands,
            &mut defs,
            &mut uses,
            &mut pinned_or_tied,
        );
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if (argument.0 as usize) < vreg_count {
                        uses[argument.0 as usize] = uses[argument.0 as usize].saturating_add(1);
                    }
                    if (parameter.0 as usize) < vreg_count {
                        defs[parameter.0 as usize] = defs[parameter.0 as usize].saturating_add(1);
                    }
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        ..
                    } if (argument.0 as usize) < vreg_count => {
                        uses[argument.0 as usize] = uses[argument.0 as usize].saturating_add(1);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    } if (reg.0 as usize) < vreg_count => {
                        uses[reg.0 as usize] = uses[reg.0 as usize].saturating_add(1);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue { .. }
                    | selected_instructions::SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                    && (pointer.0 as usize) < vreg_count
                {
                    uses[pointer.0 as usize] = uses[pointer.0 as usize].saturating_add(1);
                }
                for payload in &case.payloads {
                    match payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if (argument.0 as usize) < vreg_count {
                                uses[argument.0 as usize] =
                                    uses[argument.0 as usize].saturating_add(1);
                            }
                            if (parameter.0 as usize) < vreg_count {
                                defs[parameter.0 as usize] =
                                    defs[parameter.0 as usize].saturating_add(1);
                            }
                        }
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } if (parameter.0 as usize) < vreg_count => {
                            defs[parameter.0 as usize] =
                                defs[parameter.0 as usize].saturating_add(1);
                        }
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            ..
                        }
                        | selected_instructions::SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    (defs, uses, pinned_or_tied, is_expected_class)
}

fn block_has_rotate_candidate(instructions: &[SelectedInstruction]) -> bool {
    if instructions.len() < 3 {
        return false;
    }
    let mut has_shl = false;
    let mut has_shr = false;
    for inst in instructions {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        match inst.kind {
            SelectedInstructionKind::ShiftLeftI64Immediate { .. } => has_shl = true,
            SelectedInstructionKind::ShiftRightU64Immediate { .. } => has_shr = true,
            SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::WrappingAddI64
                if has_shl && has_shr =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Fuse complementary 64-bit immediate shifts of the same value combined by
/// bitwise OR, bitwise XOR, or wrapping addition:
///   `ShiftLeftI64Immediate { shift: l }(x)` + `ShiftRightU64Immediate { shift: r }(x)`
///   with `l + r == 64` and `1 <= r <= 63`
/// into a single `RotateRightI64Immediate { shift: r }(x)` (`ror`/`extr` on
/// AArch64, `rorq` on x86-64).
///
/// Since the two shifted bit ranges are disjoint (`l + r == 64`), OR, XOR, and
/// wrapping addition all compute `x.rotate_right(r)` identically for every 64-bit
/// bit pattern. Fusion requires at least one of the two shifts to be single-use
/// (so instruction count strictly decreases) and checks that `x` is not
/// redefined between the earlier shift and the combining instruction.
#[cfg(test)]
pub(crate) fn fuse_rotate_right(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    fuse_rotate_right_inner(function, constraints, catalog, None)
}

pub(crate) fn fuse_rotate_right_with_register_flags(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: &mut Vec<bool>,
) -> Result<(), SelectedInstructionError> {
    fuse_rotate_right_inner(function, constraints, catalog, Some(register_flags))
}

fn fuse_rotate_right_inner(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: Option<&mut Vec<bool>>,
) -> Result<(), SelectedInstructionError> {
    let ror_key = constraints.extend_integer_word;
    let ror_row = row(catalog, ror_key)?;
    if ror_row.operands.len() != 2
        || ror_row.operands[0].access != register_model::RegisterOperandAccess::Use
        || ror_row.operands[1].access != register_model::RegisterOperandAccess::Def
        || ror_row.operands[0].class != ror_row.operands[1].class
        || ror_row
            .operands
            .iter()
            .any(|op| op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber)
        || !ror_row.implicit_uses.is_empty()
        || !ror_row.implicit_defs.is_empty()
    {
        return Ok(());
    }
    let expected_class = ror_row.operands[0].class;
    let implicit_uses = ror_row.implicit_uses.clone();
    let implicit_defs = ror_row.implicit_defs.clone();
    let clobbers = ror_row.clobbers.clone();

    // Fast pre-check: require at least one block with an immediate left shift,
    // an immediate unsigned right shift, and a subsequent OR/XOR/WrappingAdd
    // combiner before scanning function-wide vreg uses.
    if !function
        .blocks
        .iter()
        .any(|block| block_has_rotate_candidate(&block.instructions))
    {
        return Ok(());
    }

    let vreg_count = function.virtual_registers.len();
    let (defs, mut uses, pinned_or_tied, is_expected_class) =
        collect_vreg_def_use_facts(function, expected_class);

    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let has_settlements = !function.contracts.boundary_settlements.is_empty();
    let mut settlement_remaps: Vec<(selected_instructions::SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut rehomed_scratch_defs: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut block_settlement_indices: Vec<usize> = Vec::new();
    let mut single_def_pos = vec![usize::MAX; vreg_count];
    let mut touched_single_defs: Vec<usize> = Vec::new();
    let mut any_fused = false;

    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    for block in &mut function.blocks {
        if !block_has_rotate_candidate(&block.instructions) {
            continue;
        }
        let len = block.instructions.len();
        deleted.clear();
        deleted.resize(len, false);
        block_settlement_indices.clear();
        if has_settlements {
            for settlement in &contracts_ref.boundary_settlements {
                if settlement.block == block.id {
                    block_settlement_indices.push(settlement.instruction_index as usize);
                }
            }
        }
        for (inst_pos, inst) in block.instructions.iter().enumerate() {
            for op in &inst.operands {
                if op.access == register_model::RegisterOperandAccess::Def {
                    let vreg_idx = op.virtual_register.0 as usize;
                    if vreg_idx < vreg_count && defs[vreg_idx] == 1 {
                        single_def_pos[vreg_idx] = inst_pos;
                        touched_single_defs.push(vreg_idx);
                    }
                }
            }
        }
        let mut block_changed = false;

        for k in 2..len {
            if deleted[k] {
                continue;
            }
            let (a0, a1, dst_op) = {
                let cand = &block.instructions[k];
                if !matches!(
                    cand.kind,
                    SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::WrappingAddI64
                ) || cand.operands.len() != 3
                    || !cand.implicit_uses.is_empty()
                    || !cand.implicit_defs.is_empty()
                    || mem_inst_ids.binary_search(&cand.id).is_ok()
                {
                    continue;
                }
                let (o0, o1, o2) = (cand.operands[0], cand.operands[1], cand.operands[2]);
                if o0.access != register_model::RegisterOperandAccess::Use
                    || o1.access != register_model::RegisterOperandAccess::Use
                    || o2.access != register_model::RegisterOperandAccess::Def
                    || o0.fixed_view.is_some()
                    || o1.fixed_view.is_some()
                    || o2.fixed_view.is_some()
                    || o0.tied_to.is_some()
                    || o1.tied_to.is_some()
                    || o2.tied_to.is_some()
                    || o0.early_clobber
                    || o1.early_clobber
                    || o2.early_clobber
                    || o0.class != expected_class
                    || o1.class != expected_class
                    || o2.class != expected_class
                    || o0.virtual_register == o1.virtual_register
                    || !is_expected_class
                        .get(o2.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    continue;
                }
                (o0, o1, o2)
            };

            let r0 = a0.virtual_register;
            let r1 = a1.virtual_register;
            let r0_idx = r0.0 as usize;
            let r1_idx = r1.0 as usize;
            if r0_idx >= vreg_count
                || r1_idx >= vreg_count
                || defs[r0_idx] != 1
                || defs[r1_idx] != 1
                || pinned_or_tied[r0_idx]
                || pinned_or_tied[r1_idx]
                || (uses[r0_idx] != 1 && uses[r1_idx] != 1)
            {
                continue;
            }

            // Locate the two single-def shift instructions earlier in this block in O(1).
            let i0 = single_def_pos[r0_idx];
            let i1 = single_def_pos[r1_idx];
            if i0 >= k || i1 >= k || deleted[i0] || deleted[i1] {
                continue;
            }

            let inspect_shift = |idx: usize| -> Option<(
                bool,
                u8,
                selected_instructions::SelectedOperand,
                bool,
                bool,
            )> {
                let inst = &block.instructions[idx];
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let (is_left, shift) = match inst.kind {
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if (1..=63).contains(&shift) =>
                    {
                        (true, shift)
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if (1..=63).contains(&shift) =>
                    {
                        (false, shift)
                    }
                    _ => return None,
                };
                if inst.operands.len() != 2
                    || !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.provenance.edges.is_empty()
                    || mem_inst_ids.binary_search(&inst.id).is_ok()
                {
                    return None;
                }
                let (s0, s1) = (inst.operands[0], inst.operands[1]);
                if s0.access != register_model::RegisterOperandAccess::Use
                    || s1.access != register_model::RegisterOperandAccess::Def
                    || s0.fixed_view.is_some()
                    || s1.fixed_view.is_some()
                    || s0.tied_to.is_some()
                    || s1.tied_to.is_some()
                    || s0.early_clobber
                    || s1.early_clobber
                    || s0.class != expected_class
                    || s1.class != expected_class
                    || !is_expected_class
                        .get(s0.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    return None;
                }
                Some((
                    is_left,
                    shift,
                    s0,
                    !inst.provenance.work.is_empty(),
                    inst.provenance.has_any_obligations(),
                ))
            };

            let (Some((left0, sh0, src0, work0, obl0)), Some((left1, sh1, src1, work1, obl1))) =
                (inspect_shift(i0), inspect_shift(i1))
            else {
                continue;
            };
            if left0 == left1 || src0.virtual_register != src1.virtual_register {
                continue;
            }
            let sum_shift = sh0.saturating_add(sh1);
            if sum_shift != 64 && sum_shift != 32 {
                continue;
            }
            let ror_shift = if left0 { sh1 } else { sh0 };
            let src_reg = src0.virtual_register;
            let del0 = uses[r0_idx] == 1
                && !origin_index.has_other(block.instructions[i0].id, r0)
                && !block_settlement_indices.contains(&i0);
            let del1 = uses[r1_idx] == 1
                && !origin_index.has_other(block.instructions[i1].id, r1)
                && !block_settlement_indices.contains(&i1);
            if !del0 && !del1 {
                continue;
            }

            // For 32-bit rotate (`l + r == 32`), verify that `src_reg` is
            // already zero-extended to 32 bits (so `src >> r` brings in zeros)
            // and that `dst_op` feeds a single 32-bit masking instruction `z`
            // in this block. We then rewrite `z` into `RotateRightI32Immediate`
            // and delete `k` (plus single-use shifts `i0`/`i1`).
            let is_const_u32_mask = |vreg: selected_instructions::VirtualRegisterId,
                                     before: usize|
             -> bool {
                let vreg_idx = vreg.0 as usize;
                if vreg_idx < vreg_count && defs[vreg_idx] == 1 {
                    let p = single_def_pos[vreg_idx];
                    if p >= before || deleted[p] {
                        return false;
                    }
                    let inst = &block.instructions[p];
                    return inst.operands.len() == 1
                        && inst.operands[0].access == register_model::RegisterOperandAccess::Def
                        && inst.operands[0].virtual_register == vreg
                        && matches!(
                            inst.kind,
                            SelectedInstructionKind::MaterializeI64 {
                                value: semantic_vocabulary::IntegerValue::Unsigned(0xffff_ffff),
                            }
                        );
                }
                for p in (0..before).rev() {
                    if deleted[p] {
                        continue;
                    }
                    let inst = &block.instructions[p];
                    if inst
                        .operands
                        .iter()
                        .any(|op| op.access.writes() && op.virtual_register == vreg)
                    {
                        return inst.operands.len() == 1
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Def
                            && inst.operands[0].virtual_register == vreg
                            && matches!(
                                inst.kind,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: semantic_vocabulary::IntegerValue::Unsigned(0xffff_ffff),
                                }
                            );
                    }
                }
                false
            };

            let mut target_idx = k;
            let mut target_dst = dst_op;
            let mut ror_src_op = src0;
            let mut del_src_def: Option<usize> = None;
            let mut is_ror32 = false;
            if sum_shift == 32 {
                let src_idx = src_reg.0 as usize;
                let comb_reg = dst_op.virtual_register;
                let comb_idx = comb_reg.0 as usize;
                if src_idx >= vreg_count
                    || comb_idx >= vreg_count
                    || defs[src_idx] != 1
                    || defs[comb_idx] != 1
                    || uses[comb_idx] != 1
                    || pinned_or_tied[comb_idx]
                    || !block.instructions[k].provenance.edges.is_empty()
                    || origin_index.has_other(block.instructions[k].id, comb_reg)
                    || block_settlement_indices.contains(&k)
                {
                    continue;
                }
                // Check that `src_reg` is zero-extended to <= 32 bits earlier in this block (O(1)).
                let mut src_u32_clean = false;
                let mut src_unmasked: Option<(usize, selected_instructions::SelectedOperand)> =
                    None;
                let src_def_idx = single_def_pos[src_idx];
                if src_def_idx < i0.min(i1) && !deleted[src_def_idx] {
                    let p = src_def_idx;
                    let inst = &block.instructions[p];
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                    )]
                    let is_clean = match inst.kind {
                        SelectedInstructionKind::ZeroExtendU32
                        | SelectedInstructionKind::ZeroExtendU16
                        | SelectedInstructionKind::ZeroExtendU8
                        | SelectedInstructionKind::RotateRightI32Immediate { .. } => true,
                        SelectedInstructionKind::BitwiseAndI64Mask { width } => width <= 32,
                        SelectedInstructionKind::BitwiseAndI64Immediate { mask } => {
                            mask <= 0xffff_ffff
                        }
                        SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                            is_const_u32_mask(inst.operands[0].virtual_register, p)
                                || is_const_u32_mask(inst.operands[1].virtual_register, p)
                        }
                        _ => false,
                    };
                    src_u32_clean = is_clean;
                    // If `src_reg` is purely a 32-bit mask of an unmasked operand `raw`,
                    // `RotateRightI32Immediate` ignores bits 32..63 so we can feed `raw`
                    // directly and drop the leading mask when `src_reg` has no other uses.
                    if inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.provenance.edges.is_empty()
                        && mem_inst_ids.binary_search(&inst.id).is_err()
                        && !origin_index.has_other(inst.id, src_reg)
                        && !block_settlement_indices.contains(&p)
                        && del0
                        && del1
                        && uses[src_idx] == 2
                        && !pinned_or_tied[src_idx]
                    {
                        #[allow(
                            clippy::wildcard_enum_match_arm,
                            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                        )]
                        let raw_op = match inst.kind {
                            SelectedInstructionKind::ZeroExtendU32
                            | SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
                            | SelectedInstructionKind::BitwiseAndI64Immediate {
                                mask: 0xffff_ffff,
                            } if inst.operands.len() == 2
                                && inst.operands[0].access
                                    == register_model::RegisterOperandAccess::Use =>
                            {
                                Some(inst.operands[0])
                            }
                            SelectedInstructionKind::BitwiseAndI64
                                if inst.operands.len() == 3
                                    && inst.operands[0].access
                                        == register_model::RegisterOperandAccess::Use
                                    && inst.operands[1].access
                                        == register_model::RegisterOperandAccess::Use =>
                            {
                                if is_const_u32_mask(inst.operands[1].virtual_register, p) {
                                    Some(inst.operands[0])
                                } else if is_const_u32_mask(inst.operands[0].virtual_register, p) {
                                    Some(inst.operands[1])
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some(rop) = raw_op
                            && inst.operands.iter().all(|op| {
                                op.fixed_view.is_none() && op.tied_to.is_none() && !op.early_clobber
                            })
                            && rop.class == expected_class
                            && is_expected_class
                                .get(rop.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                        {
                            src_unmasked = Some((p, rop));
                        }
                    }
                }
                if !src_u32_clean {
                    continue;
                }
                // Locate the single 32-bit mask consumer `z > k` of `comb_reg`.
                let mut mask_match: Option<(usize, selected_instructions::SelectedOperand)> = None;
                for z in (k + 1)..len {
                    if deleted[z] {
                        continue;
                    }
                    let cand = &block.instructions[z];
                    if !cand.implicit_uses.is_empty()
                        || !cand.implicit_defs.is_empty()
                        || mem_inst_ids.binary_search(&cand.id).is_ok()
                    {
                        continue;
                    }
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                    )]
                    let matched_dst = match cand.kind {
                        SelectedInstructionKind::ZeroExtendU32
                        | SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
                        | SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xffff_ffff }
                            if cand.operands.len() == 2
                                && cand.operands[0].access
                                    == register_model::RegisterOperandAccess::Use
                                && cand.operands[0].virtual_register == comb_reg
                                && cand.operands[1].access
                                    == register_model::RegisterOperandAccess::Def =>
                        {
                            Some(cand.operands[1])
                        }
                        SelectedInstructionKind::BitwiseAndI64
                            if cand.operands.len() == 3
                                && cand.operands[0].access
                                    == register_model::RegisterOperandAccess::Use
                                && cand.operands[1].access
                                    == register_model::RegisterOperandAccess::Use
                                && cand.operands[2].access
                                    == register_model::RegisterOperandAccess::Def
                                && ((cand.operands[0].virtual_register == comb_reg
                                    && is_const_u32_mask(
                                        cand.operands[1].virtual_register,
                                        z,
                                    ))
                                    || (cand.operands[1].virtual_register == comb_reg
                                        && is_const_u32_mask(
                                            cand.operands[0].virtual_register,
                                            z,
                                        ))) =>
                        {
                            Some(cand.operands[2])
                        }
                        _ => None,
                    };
                    if let Some(mdst) = matched_dst {
                        if cand.operands.iter().all(|op| {
                            op.fixed_view.is_none() && op.tied_to.is_none() && !op.early_clobber
                        }) && mdst.class == expected_class
                            && is_expected_class
                                .get(mdst.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                        {
                            mask_match = Some((z, mdst));
                        }
                        break;
                    }
                    if cand
                        .operands
                        .iter()
                        .any(|op| op.virtual_register == comb_reg)
                    {
                        break;
                    }
                }
                let Some((z, mdst)) = mask_match else {
                    continue;
                };
                target_idx = z;
                target_dst = mdst;
                is_ror32 = true;
                if let Some((sp, rop)) = src_unmasked {
                    let work_sp = !block.instructions[sp].provenance.work.is_empty();
                    let obl_sp = block.instructions[sp].provenance.has_any_obligations();
                    let work_or_obl_sp = work_sp || obl_sp;
                    let mut raw_blocked = work_or_obl_sp
                        && !block_settlement_indices.is_empty()
                        && block_settlement_indices
                            .iter()
                            .any(|&idx| idx > sp && idx <= target_idx);
                    for m in (sp + 1)..target_idx {
                        if raw_blocked {
                            break;
                        }
                        if deleted[m] {
                            continue;
                        }
                        let mid = &block.instructions[m];
                        let writes_raw = mid.operands.iter().any(|op| {
                            matches!(
                                op.access,
                                register_model::RegisterOperandAccess::Def
                                    | register_model::RegisterOperandAccess::UseDef
                            ) && op.virtual_register == rop.virtual_register
                        });
                        if writes_raw {
                            raw_blocked = true;
                            break;
                        }
                        let is_call_barrier = mid.kind.is_call_or_barrier()
                            || mid.kind.effect().may_trap
                            || mid.provenance.has_any_obligations();
                        if (is_call_barrier && work_or_obl_sp)
                            || (obl_sp && !mid.provenance.work.is_empty())
                        {
                            raw_blocked = true;
                            break;
                        }
                    }
                    if !raw_blocked {
                        ror_src_op = rop;
                        del_src_def = Some(sp);
                    }
                }
            }

            let work_k = !block.instructions[k].provenance.work.is_empty();
            let obl_k = block.instructions[k].provenance.has_any_obligations();
            let work_or_obl_0 = work0 || obl0;
            let work_or_obl_1 = work1 || obl1;
            let work_or_obl_k = work_k || obl_k;
            let earliest = i0.min(i1);
            let mut blocked = !block_settlement_indices.is_empty()
                && block_settlement_indices.iter().any(|&idx| {
                    idx <= target_idx
                        && ((del0 && work_or_obl_0 && idx > i0)
                            || (del1 && work_or_obl_1 && idx > i1)
                            || (is_ror32 && work_or_obl_k && idx > k))
                });
            for m in earliest..target_idx {
                if blocked {
                    break;
                }
                if deleted[m] {
                    continue;
                }
                let mid = &block.instructions[m];
                let writes_src = mid.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        register_model::RegisterOperandAccess::Def
                            | register_model::RegisterOperandAccess::UseDef
                    ) && op.virtual_register == src_reg
                });
                if writes_src {
                    blocked = true;
                    break;
                }
                let is_call_barrier = mid.kind.is_call_or_barrier()
                    || mid.kind.effect().may_trap
                    || mid.provenance.has_any_obligations();
                if is_call_barrier
                    && ((del0 && work_or_obl_0 && m > i0)
                        || (del1 && work_or_obl_1 && m > i1)
                        || (is_ror32 && work_or_obl_k && m > k))
                {
                    blocked = true;
                    break;
                }
                if !mid.provenance.work.is_empty()
                    && ((del0 && obl0 && m > i0)
                        || (del1 && obl1 && m > i1)
                        || (is_ror32 && obl_k && m > k))
                {
                    blocked = true;
                    break;
                }
            }
            if blocked {
                continue;
            }
            // If replacing `block.instructions[target_idx]` introduces a new clobber
            // (e.g. `WrappingAddI64` (`lea`) -> `RotateRightI64Immediate` (`ror`)
            // on x86-64 clobbers `condition_flags`), ensure every newly clobbered
            // unit is dead after `target_idx` (overwritten before any use in this block, or
            // unused by a Return terminator).
            if clobbers
                .iter()
                .any(|u| !block.instructions[target_idx].clobbers.contains(u))
            {
                let mut dead_after = false;
                let mut live_after = false;
                for m in (target_idx + 1)..len {
                    if deleted[m] {
                        continue;
                    }
                    let after = &block.instructions[m];
                    if after.implicit_uses.iter().any(|u| clobbers.contains(u)) {
                        live_after = true;
                        break;
                    }
                    if clobbers
                        .iter()
                        .all(|u| after.implicit_defs.contains(u) || after.clobbers.contains(u))
                    {
                        dead_after = true;
                        break;
                    }
                }
                if live_after
                    || (!dead_after
                        && (!matches!(block.terminator, SelectedTerminator::Return { .. })
                            || selected_instructions::terminator_instruction(&block.terminator)
                                .implicit_uses
                                .iter()
                                .any(|u| clobbers.contains(u))))
                {
                    continue;
                }
            }

            if origin_index.has_other(
                block.instructions[target_idx].id,
                target_dst.virtual_register,
            ) {
                continue;
            }
            let mut merged_prov = block.instructions[target_idx].provenance.clone();
            if del0 {
                merge_provenance(&mut merged_prov, &block.instructions[i0].provenance);
            }
            if del1 {
                merge_provenance(&mut merged_prov, &block.instructions[i1].provenance);
            }
            if is_ror32 {
                merge_provenance(&mut merged_prov, &block.instructions[k].provenance);
            }
            if let Some(sp) = del_src_def {
                merge_provenance(&mut merged_prov, &block.instructions[sp].provenance);
            }
            if !merged_prov.work_settles_only_claimed_sites() {
                continue;
            }
            let dst_inst = &mut block.instructions[target_idx];
            dst_inst.kind = if is_ror32 {
                SelectedInstructionKind::RotateRightI32Immediate { shift: ror_shift }
            } else {
                SelectedInstructionKind::RotateRightI64Immediate { shift: ror_shift }
            };
            dst_inst.constraint = ror_key;
            dst_inst.operands = [
                selected_instructions::SelectedOperand {
                    operand: 0,
                    ..ror_src_op
                },
                selected_instructions::SelectedOperand {
                    operand: 1,
                    ..target_dst
                },
            ]
            .into();
            dst_inst.implicit_uses = (implicit_uses.clone()).into();
            dst_inst.implicit_defs = (implicit_defs.clone()).into();
            dst_inst.clobbers = (clobbers.clone()).into();
            dst_inst.provenance = merged_prov;
            rehomed_scratch_defs.push((dst_inst.id, target_dst.virtual_register));
            if del0 {
                deleted[i0] = true;
            }
            if del1 {
                deleted[i1] = true;
            }
            if is_ror32 {
                deleted[k] = true;
                uses[dst_op.virtual_register.0 as usize] =
                    uses[dst_op.virtual_register.0 as usize].saturating_sub(1);
            }
            if let Some(sp) = del_src_def {
                deleted[sp] = true;
                uses[src_reg.0 as usize] = 0;
            }
            uses[r0_idx] = uses[r0_idx].saturating_sub(1);
            uses[r1_idx] = uses[r1_idx].saturating_sub(1);
            block_changed = true;
            any_fused = true;
        }

        for vreg_idx in touched_single_defs.drain(..) {
            single_def_pos[vreg_idx] = usize::MAX;
        }
        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(len + 1);
                let mut kept = 0u32;
                for &is_del in &deleted {
                    prefix.push(kept);
                    if !is_del {
                        kept += 1;
                    }
                }
                prefix.push(kept);
                settlement_remaps.push((block.id, prefix));
            }
            let mut idx = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[idx];
                idx += 1;
                keep
            });
        }
    }
    drop(contracts_ref);

    if any_fused {
        for (inst_id, dst_reg) in rehomed_scratch_defs {
            let vreg_idx = function
                .virtual_registers
                .get(dst_reg.0 as usize)
                .filter(|v| v.id == dst_reg)
                .map(|_| dst_reg.0 as usize)
                .or_else(|| {
                    function
                        .virtual_registers
                        .iter()
                        .position(|v| v.id == dst_reg)
                });
            if let Some(idx) = vreg_idx
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut function.virtual_registers[idx].origin
                && *instruction == inst_id
            {
                *operand = 1;
            }
        }
        if !settlement_remaps.is_empty() {
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            for settlement in &mut contracts.boundary_settlements {
                if let Some((_, prefix)) = settlement_remaps
                    .iter()
                    .find(|(block_id, _)| *block_id == settlement.block)
                    && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
                {
                    settlement.instruction_index = mapped;
                }
            }
        }
        if let Some(flags) = register_flags {
            selected_instructions::compaction::prune_dead_metadata_with_register_flags(
                function, flags,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata(function);
        }
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
