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

const NONE_SLOT: u32 = u32::MAX;
const FLAG_REACHABLE: u8 = 1 << 0;
const FLAG_LIVE_BLOCK: u8 = 1 << 1;
const FLAG_FALLTHROUGH_CLAIMED: u8 = 1 << 2;
const FLAG_HAS_SETTLEMENT: u8 = 1 << 3;

#[derive(Clone, Copy)]
struct ContractionBlockSlot {
    // Indexed by `SelectedBlockId`: position in `function.blocks`, or `NONE_SLOT`.
    id_to_pos: u32,
    // Indexed by block position in `function.blocks`.
    pred_count: u32,
    // Indexed by block position: conditional fallthrough successor position, or `NONE_SLOT`.
    fallthrough_next: u32,
    // Indexed by `SelectedBlockId` (`0..=max_block_id + 1`): CSR offset into `block_param_vregs`.
    block_param_offset: u32,
    // Bit flags shared by phase: `FLAG_REACHABLE` & `FLAG_FALLTHROUGH_CLAIMED`
    // are indexed by block position; `FLAG_LIVE_BLOCK` & `FLAG_HAS_SETTLEMENT`
    // are indexed by `SelectedBlockId`.
    flags: u8,
}

impl ContractionBlockSlot {
    const EMPTY: Self = Self {
        id_to_pos: NONE_SLOT,
        pred_count: 0,
        fallthrough_next: NONE_SLOT,
        block_param_offset: 0,
        flags: 0,
    };
}

/// Reusable per-block scratch table for jump contraction and unreachable-block
/// pruning.
#[derive(Default)]
pub(super) struct FallthroughOrderScratch {
    pub(super) id_to_pos: crate::graph_scratch::Slab<u32>,
    pub(super) ft_next: crate::graph_scratch::Slab<u32>,
    pub(super) ft_prev: crate::graph_scratch::Slab<u32>,
    pub(super) visited: crate::graph_scratch::Slab<bool>,
    pub(super) chain_tail: crate::graph_scratch::Slab<u32>,
    pub(super) jump_next_root: crate::graph_scratch::Slab<u32>,
    pub(super) remaining_jump_preds: crate::graph_scratch::Slab<u32>,
    pub(super) order: crate::graph_scratch::Slab<usize>,
    pub(super) root_placed: crate::graph_scratch::Slab<bool>,
    pub(super) done: crate::graph_scratch::Slab<bool>,
}

#[derive(Default)]
pub(crate) struct JumpContractionScratch {
    slots: Vec<ContractionBlockSlot>,
    worklist: Vec<usize>,
    removed: Vec<bool>,
    has_mem_access: Vec<bool>,
    block_access_owner: Vec<Option<BlockId>>,
    block_param_vregs: Vec<VirtualRegisterId>,
    bound_param_scratch: Vec<VirtualRegisterId>,
    fallthrough_order: FallthroughOrderScratch,
    compaction: selected_instructions::compaction::CompactionScratch,
}

/// Removes blocks unreachable from `function.entry_block` (for example dead
/// arms after folding a statically-decided branch comparison to `Jump`),
/// dropping their calls, memory accesses, boundary settlements, and block
/// parameter virtual registers before compacting and renumbering.
fn prune_unreachable_blocks(
    function: &mut SelectedFunction,
    register_flags: Option<&mut Vec<bool>>,
    scratch: &mut JumpContractionScratch,
) -> (bool, usize) {
    if function.blocks.len() <= 1 || function.blocks.len() >= NONE_SLOT as usize {
        scratch.slots.clear();
        return (false, 0);
    }
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let slot_len = (max_block_id + 2).max(function.blocks.len());
    scratch.slots.clear();
    scratch.slots.resize(slot_len, ContractionBlockSlot::EMPTY);
    let slots = &mut scratch.slots;
    for (block_pos, block) in function.blocks.iter().enumerate() {
        slots[block.id.0 as usize].id_to_pos = block_pos as u32;
    }
    let Some(entry_slot) = slots.get(function.entry_block.0 as usize).copied() else {
        return (false, max_block_id);
    };
    if entry_slot.id_to_pos == NONE_SLOT {
        return (false, max_block_id);
    }
    let entry_pos = entry_slot.id_to_pos as usize;
    let worklist = &mut scratch.worklist;
    worklist.clear();
    slots[entry_pos].flags |= FLAG_REACHABLE;
    worklist.push(entry_pos);
    let mut reachable_count = 1usize;
    while let Some(block_pos) = worklist.pop() {
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&function.blocks[block_pos].terminator) {
            let destination_position = slots
                .get(succ.block.0 as usize)
                .map_or(NONE_SLOT, |slot| slot.id_to_pos);
            if destination_position != NONE_SLOT {
                let destination_block_index = destination_position as usize;
                if slots[destination_block_index].flags & FLAG_REACHABLE == 0 {
                    slots[destination_block_index].flags |= FLAG_REACHABLE;
                    reachable_count += 1;
                    worklist.push(destination_block_index);
                }
            }
        }
    }
    if reachable_count == function.blocks.len() {
        return (false, max_block_id);
    }
    let max_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut live_insts = vec![false; max_inst_id + 1];
    let mut removed = vec![false; function.blocks.len()];
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if slots[block_pos].flags & FLAG_REACHABLE != 0 {
            slots[block.id.0 as usize].flags |= FLAG_LIVE_BLOCK;
            for inst in selected_instructions::compaction::block_instructions(block) {
                live_insts[inst.id.0 as usize] = true;
            }
        } else {
            removed[block_pos] = true;
        }
    }
    remove_blocks(&mut function.blocks, &removed);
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
        slots
            .get(settlement.block.0 as usize)
            .is_some_and(|slot| slot.flags & FLAG_LIVE_BLOCK != 0)
    });
    function.virtual_registers.retain(|reg| match reg.origin {
        VirtualRegisterOrigin::BlockParameter { block, .. } => slots
            .get(block.0 as usize)
            .is_some_and(|slot| slot.flags & FLAG_LIVE_BLOCK != 0),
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
        selected_instructions::compaction::prune_dead_metadata_with_register_flags_and_scratch(
            function,
            flags,
            &mut scratch.compaction,
        );
    } else {
        selected_instructions::compaction::prune_dead_metadata_with_scratch(
            function,
            &mut scratch.compaction,
        );
    }
    selected_instructions::compaction::renumber_function_with_scratch(
        function,
        &mut scratch.compaction,
    );
    (true, 0)
}

pub(crate) fn contract(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    mut tracking: Option<
        &mut crate::instruction_selection::selection::scalar_graph::fact_transport::SelectionFactTracking,
    >,
    scratch: Option<&mut JumpContractionScratch>,
) -> Result<(), SelectedInstructionError> {
    if function.blocks.len() <= 1 {
        return Ok(());
    }
    let mut local_scratch;
    let scratch = match scratch {
        Some(entry) => entry,
        None => {
            local_scratch = JumpContractionScratch::default();
            &mut local_scratch
        }
    };
    let (pruned_unreachable, pruned_max_block_id) = prune_unreachable_blocks(
        function,
        tracking
            .as_deref_mut()
            .map(|state| &mut state.canonical_registers),
        scratch,
    );
    let copy_spec = CopySpec::from_constraints(constraints, catalog)?;
    if function.blocks.len() <= 1 || function.blocks.len() >= NONE_SLOT as usize {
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

    let max_block_id = if !pruned_unreachable && !scratch.slots.is_empty() {
        pruned_max_block_id
    } else {
        function
            .blocks
            .iter()
            .map(|block| block.id.0 as usize)
            .max()
            .unwrap_or(0)
    };
    let slot_len = (max_block_id + 2).max(function.blocks.len());
    scratch.slots.clear();
    scratch.slots.resize(slot_len, ContractionBlockSlot::EMPTY);
    let slots = &mut scratch.slots;
    scratch.removed.clear();
    scratch.removed.resize(function.blocks.len(), false);
    let removed = &mut scratch.removed;
    let mut tables_clean = true;

    let max_inst_id = next_inst_id as usize;
    scratch.has_mem_access.clear();
    scratch.block_access_owner.clear();
    if !function.memory_accesses.is_empty() {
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
            scratch.block_access_owner.resize(max_inst_id, None);
            for access in &function.memory_accesses {
                let inst_index = access.instruction.0 as usize;
                if inst_index < scratch.block_access_owner.len()
                    && let SelectedMemoryAccessOrigin::Block(owner) = access.origin
                {
                    scratch.block_access_owner[inst_index] = Some(owner);
                }
            }
        }
    }
    let has_mem_access = &mut scratch.has_mem_access;
    let block_access_owner = &mut scratch.block_access_owner;

    if !function.boundary_settlements.is_empty() {
        for settlement in &function.boundary_settlements {
            if let Some(slot) = slots.get_mut(settlement.block.0 as usize) {
                slot.flags |= FLAG_HAS_SETTLEMENT;
            }
        }
    }
    let block_slot_count = max_block_id + 1;
    scratch.block_param_vregs.clear();
    let block_param_vregs = &mut scratch.block_param_vregs;
    let mut block_params_dirty = true;
    scratch.bound_param_scratch.clear();
    let bound_param_scratch = &mut scratch.bound_param_scratch;
    let maybe_frameless_leaf = function.local_storage_slots.is_empty()
        && function.outgoing_arguments.is_empty()
        && function.calls.is_empty()
        && function.normalized_foreign_calls.is_empty()
        && function.boundary_settlements.is_empty();

    loop {
        let mut round_changed = false;

        if function.blocks.len() > 1
            && thread_boolean_joins(function, has_mem_access.as_slice(), removed)
        {
            any_changed = true;
            any_pruned_vregs = true;
            round_changed = true;
            block_params_dirty = true;
        }

        if function.blocks.len() > 1 {
            if block_params_dirty {
                rebuild_block_param_table(
                    &function.virtual_registers,
                    slots,
                    block_slot_count,
                    block_param_vregs,
                );
                block_params_dirty = false;
            }
            // Build lookup, predecessor-count, and fallthrough-chain tables once per
            // contraction phase and maintain them in O(1) as each action folds or
            // bypasses blocks (avoiding O(B^2) full-table rebuilds on long jump chains).
            if !tables_clean {
                for slot in slots.iter_mut() {
                    slot.id_to_pos = NONE_SLOT;
                    slot.pred_count = 0;
                    slot.fallthrough_next = NONE_SLOT;
                    slot.flags &= !FLAG_FALLTHROUGH_CLAIMED;
                }
            }
            tables_clean = false;
            for (block_pos, block) in function.blocks.iter().enumerate() {
                if !removed[block_pos] {
                    slots[block.id.0 as usize].id_to_pos = block_pos as u32;
                }
            }
            for (block_pos, block) in function.blocks.iter().enumerate() {
                if removed[block_pos] {
                    continue;
                }
                let succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator);
                for succ in &succs {
                    let dest_pos = slots
                        .get(succ.block.0 as usize)
                        .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                    if dest_pos != NONE_SLOT {
                        let dest_idx = dest_pos as usize;
                        slots[dest_idx].pred_count = slots[dest_idx].pred_count.saturating_add(1);
                    }
                }
                if is_conditional_branch(&block.terminator)
                    && let Some(ft) = succs.get(1)
                {
                    let dest_pos = slots
                        .get(ft.block.0 as usize)
                        .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                    if dest_pos != NONE_SLOT {
                        slots[block_pos].fallthrough_next = dest_pos;
                        slots[dest_pos as usize].flags |= FLAG_FALLTHROUGH_CLAIMED;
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
                            let e_pos_u32 = slots
                                .get(a_succ.block.0 as usize)
                                .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                            if e_pos_u32 == NONE_SLOT || e_pos_u32 as usize == a_pos {
                                continue;
                            }
                            let e_pos = e_pos_u32 as usize;
                            let e_block = &function.blocks[e_pos];
                            if e_block.id == function.entry_block
                                || slots[e_pos].pred_count != 1
                                || !matches!(
                                    e_block.origin,
                                    SelectedBlockOrigin::EdgeTransfer { .. }
                                )
                                || !e_block.instructions.is_empty()
                                || slots
                                    .get(e_block.id.0 as usize)
                                    .is_some_and(|slot| slot.flags & FLAG_HAS_SETTLEMENT != 0)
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
                            if !jump_instruction_is_plain(e_jump, has_mem_access.as_slice())
                                || has_live_value_bindings(e_succ)
                                || has_live_structural_bindings(e_succ)
                                || e_succ.structural_case.is_some()
                            {
                                continue;
                            }
                            let b_pos_u32 = slots
                                .get(e_succ.block.0 as usize)
                                .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                            if b_pos_u32 == NONE_SLOT || b_pos_u32 as usize == e_pos {
                                continue;
                            }
                            let b_pos = b_pos_u32 as usize;
                            // Redirecting the fallthrough edge (`succ_idx == 1`) must
                            // preserve `encoding-and-layout`'s unique acyclic
                            // fallthrough chain invariant.
                            if succ_idx == 1 {
                                if b_pos == a_pos
                                    || function.blocks[b_pos].id == function.entry_block
                                    || slots[b_pos].flags & FLAG_FALLTHROUGH_CLAIMED != 0
                                {
                                    continue;
                                }
                                let mut walk = slots[b_pos].fallthrough_next;
                                let mut closes_cycle = false;
                                while walk != NONE_SLOT {
                                    let next_ft = walk as usize;
                                    if next_ft == a_pos {
                                        closes_cycle = true;
                                        break;
                                    }
                                    walk = slots[next_ft].fallthrough_next;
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
                        && jump_instruction_is_plain(a_jump, has_mem_access.as_slice())
                        && !has_live_structural_bindings(a_succ)
                        && a_succ.structural_case.is_none()
                    {
                        let next_pos_u32 = slots
                            .get(a_succ.block.0 as usize)
                            .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                        if next_pos_u32 != NONE_SLOT && next_pos_u32 as usize != a_pos {
                            let next_pos = next_pos_u32 as usize;
                            let next = &function.blocks[next_pos];
                            if next.id != function.entry_block && slots[next_pos].pred_count == 1 {
                                // Case 1: Direct `A -> Jump -> B` where `B` is Source or Operation.
                                if matches!(
                                    next.origin,
                                    SelectedBlockOrigin::Source(_)
                                        | SelectedBlockOrigin::Operation { .. }
                                ) {
                                    if can_fold_target(
                                        function,
                                        FoldTarget {
                                            first_block,
                                            second_block: next,
                                            jump_to_b: a_jump,
                                            edge_to_b: a_succ,
                                            via_edge: None,
                                        },
                                        ContractionViews {
                                            copy_spec: &copy_spec,
                                            slots,
                                            block_slot_count,
                                            block_access_owner: block_access_owner.as_slice(),
                                            block_param_vregs,
                                        },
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
                                    && jump_instruction_is_plain(e_jump, has_mem_access.as_slice())
                                    && !has_live_structural_bindings(e_succ)
                                    && e_succ.structural_case.is_none()
                                {
                                    // Case 2: `A -> Jump -> E (EdgeTransfer) -> Jump -> B`.
                                    let b_pos_u32 = slots
                                        .get(e_succ.block.0 as usize)
                                        .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                                    if b_pos_u32 != NONE_SLOT && b_pos_u32 as usize != next_pos {
                                        let b_pos = b_pos_u32 as usize;
                                        let second_block = &function.blocks[b_pos];
                                        // If `E` is completely empty and carries no live bindings, bypass `E`
                                        // directly to `B` even when `B` has multiple predecessors.
                                        let e_has_live_bindings = has_live_value_bindings(e_succ);
                                        let e_has_settlement =
                                            slots.get(next.id.0 as usize).is_some_and(|slot| {
                                                slot.flags & FLAG_HAS_SETTLEMENT != 0
                                            });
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
                                            && slots[b_pos].pred_count == 1
                                            && matches!(
                                                second_block.origin,
                                                SelectedBlockOrigin::Source(_)
                                                    | SelectedBlockOrigin::Operation { .. }
                                            )
                                            && can_fold_target(
                                                function,
                                                FoldTarget {
                                                    first_block,
                                                    second_block,
                                                    jump_to_b: e_jump,
                                                    edge_to_b: e_succ,
                                                    via_edge: Some((next, a_jump, a_succ)),
                                                },
                                                ContractionViews {
                                                    copy_spec: &copy_spec,
                                                    slots,
                                                    block_slot_count,
                                                    block_access_owner: block_access_owner
                                                        .as_slice(),
                                                    block_param_vregs,
                                                },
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
                            let b_pos_u32 = slots
                                .get(new_succ.block.0 as usize)
                                .map_or(NONE_SLOT, |slot| slot.id_to_pos);
                            let e_jump_work = e_prov.take_work();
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
                            e_prov.extend_edges(a_edge);
                            e_prov.extend_edges(e_edge);
                            terminator_instruction_mut(a_term)
                                .provenance
                                .merge_from(&e_prov);
                            removed[e_pos] = true;
                            slots[e_id.0 as usize].id_to_pos = NONE_SLOT;
                            slots[e_pos].pred_count = 0;
                            if succ_idx == 1 {
                                slots[e_pos].flags &= !FLAG_FALLTHROUGH_CLAIMED;
                                if b_pos_u32 != NONE_SLOT {
                                    slots[a_pos].fallthrough_next = b_pos_u32;
                                    slots[b_pos_u32 as usize].flags |= FLAG_FALLTHROUGH_CLAIMED;
                                } else {
                                    slots[a_pos].fallthrough_next = NONE_SLOT;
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
                                extra.extend_edges(a_edge);
                                extra.extend_edges(e_edge);
                                for settlement in a_work {
                                    extra.merge_work(settlement);
                                }
                                for settlement in e_work {
                                    extra.merge_work(settlement);
                                }
                                instruction.provenance.merge_from(&extra);
                                *successor = new_succ;
                            }
                            removed[e_pos] = true;
                            slots[e_id.0 as usize].id_to_pos = NONE_SLOT;
                            slots[e_pos].pred_count = 0;
                        }
                        Action::FoldDirect { a_pos, b_pos } => {
                            let a_id = function.blocks[a_pos].id;
                            let b_id = function.blocks[b_pos].id;
                            let (mut a_prov, a_edge, a_work, bindings) = match &mut function.blocks
                                [a_pos]
                                .terminator
                            {
                                SelectedTerminator::Jump {
                                    instruction,
                                    successor,
                                } => (
                                    std::mem::take(&mut instruction.provenance),
                                    successor.psi_edge,
                                    std::mem::take(&mut successor.work),
                                    std::mem::take(&mut successor.bindings),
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
                            a_prov.extend_edges(a_edge);
                            for settlement in a_work {
                                a_prov.merge_work(settlement);
                            }
                            let (copy_instructions, copy_leftover) = emit_binding_copies(
                                function,
                                &bindings,
                                &copy_spec,
                                catalog,
                                &mut next_inst_id,
                                a_edge,
                                a_prov,
                            )?;
                            let a_prefix_len = (function.blocks[a_pos].instructions.len()
                                + copy_instructions.len())
                                as u32;
                            let mut b_instructions =
                                std::mem::take(&mut function.blocks[b_pos].instructions);
                            let a_source_origin = function.blocks[a_pos].origin;
                            let b_source_origin = function.blocks[b_pos].origin;
                            let mut blocks_slice: Vec<&mut selected_instructions::SelectedBlock> =
                                function.blocks.iter_mut().collect();
                            let (lo, hi) = if a_pos < b_pos {
                                (a_pos, b_pos)
                            } else {
                                (b_pos, a_pos)
                            };
                            let (left, right) = blocks_slice.split_at_mut(hi);
                            let (a_block, b_block) = if a_pos < b_pos {
                                (&mut *left[lo], &mut *right[0])
                            } else {
                                (&mut *right[0], &mut *left[lo])
                            };
                            a_block.instructions.extend(copy_instructions);
                            if let Some(leftover) = copy_leftover {
                                attach_contracted_leftover(
                                    &mut a_block.instructions,
                                    &mut b_instructions,
                                    &mut b_block.terminator,
                                    leftover,
                                );
                            }
                            a_block.instructions.extend(b_instructions);
                            std::mem::swap(&mut a_block.terminator, &mut b_block.terminator);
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
                            shift_settlements(function, b_id, a_id, a_prefix_len, slots);
                            removed[b_pos] = true;
                            slots[b_id.0 as usize].id_to_pos = NONE_SLOT;
                            slots[b_pos].pred_count = 0;
                            let next_ft =
                                std::mem::replace(&mut slots[b_pos].fallthrough_next, NONE_SLOT);
                            slots[a_pos].fallthrough_next = next_ft;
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
                            combined.merge_from(&e_prov);
                            combined.extend_edges(a_edge);
                            combined.extend_edges(e_edge);
                            for settlement in a_work {
                                combined.merge_work(settlement);
                            }
                            for settlement in e_work {
                                combined.merge_work(settlement);
                            }
                            let a_orig_len = function.blocks[a_pos].instructions.len() as u32;
                            let e_instructions =
                                std::mem::take(&mut function.blocks[e_pos].instructions);
                            let (copy_instructions, copy_leftover) = emit_binding_copies(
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
                                + copy_instructions.len())
                                as u32;
                            let mut b_instructions =
                                std::mem::take(&mut function.blocks[b_pos].instructions);
                            let mut b_terminator = function.blocks[b_pos].terminator.clone();
                            let a_source_origin = function.blocks[a_pos].origin;
                            let b_source_origin = function.blocks[b_pos].origin;
                            let a_block = &mut function.blocks[a_pos];
                            a_block.instructions.extend(e_instructions);
                            a_block.instructions.extend(copy_instructions);
                            if let Some(leftover) = copy_leftover {
                                attach_contracted_leftover(
                                    &mut a_block.instructions,
                                    &mut b_instructions,
                                    &mut b_terminator,
                                    leftover,
                                );
                            }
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
                            shift_settlements(function, e_id, a_id, a_orig_len, slots);
                            shift_settlements(function, b_id, a_id, a_prefix_len, slots);
                            removed[e_pos] = true;
                            slots[e_id.0 as usize].id_to_pos = NONE_SLOT;
                            slots[e_pos].pred_count = 0;
                            removed[b_pos] = true;
                            slots[b_id.0 as usize].id_to_pos = NONE_SLOT;
                            slots[b_pos].pred_count = 0;
                            let next_ft =
                                std::mem::replace(&mut slots[b_pos].fallthrough_next, NONE_SLOT);
                            slots[a_pos].fallthrough_next = next_ft;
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

        if maybe_frameless_leaf
            && function.blocks.len() > 1
            && tail_duplicate_empty_returns(
                function,
                has_mem_access.as_slice(),
                removed,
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
            selected_instructions::compaction::prune_dead_metadata_with_register_flags_and_scratch(
                function,
                &mut state.canonical_registers,
                &mut scratch.compaction,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata_with_scratch(
                function,
                &mut scratch.compaction,
            );
        }
    }
    if order_blocks_for_fallthrough(function, &mut scratch.fallthrough_order) {
        any_changed = true;
    }
    if !any_changed {
        return Ok(());
    }

    selected_instructions::compaction::renumber_function_with_scratch(
        function,
        &mut scratch.compaction,
    );
    Ok(())
}

mod peephole_fusion;
mod tail_dup_and_layout;
pub(crate) use peephole_fusion::{
    fuse_compare_zero_branches, fuse_multiply_add, fuse_rotate_right,
};
use tail_dup_and_layout::{order_blocks_for_fallthrough, tail_duplicate_empty_returns};

pub(crate) mod forward_fixed_views;
pub(crate) use forward_fixed_views::{ForwardFixedViewsScratch, forward_fixed_views};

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

fn jump_instruction_is_plain(instruction: &SelectedInstruction, has_mem_access: &[bool]) -> bool {
    instruction.kind == SelectedInstructionKind::Jump
        && instruction.operands.is_empty()
        && instruction.clobbers.is_empty()
        && !instruction.provenance.has_any_obligations()
        && !has_mem_access
            .get(instruction.id.0 as usize)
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
    slots: &mut [ContractionBlockSlot],
    block_slot_count: usize,
    vregs: &mut Vec<VirtualRegisterId>,
) {
    for slot in &mut slots[..=block_slot_count] {
        slot.block_param_offset = 0;
    }
    let mut total = 0usize;
    for register in virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            let block_index = block.0 as usize;
            if block_index < block_slot_count {
                slots[block_index + 1].block_param_offset =
                    slots[block_index + 1].block_param_offset.saturating_add(1);
                total += 1;
            }
        }
    }
    let mut running = 0u32;
    for slot in &mut slots[..=block_slot_count] {
        running = running.saturating_add(slot.block_param_offset);
        slot.block_param_offset = running;
    }
    vregs.resize(total, VirtualRegisterId(0));
    if total == 0 {
        return;
    }
    let mut cursors: Vec<u32> = slots[..block_slot_count]
        .iter()
        .map(|slot| slot.block_param_offset)
        .collect();
    for register in virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = register.origin {
            let block_index = block.0 as usize;
            if block_index < block_slot_count {
                let write_pos = cursors[block_index] as usize;
                vregs[write_pos] = register.id;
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
    if a_jump.provenance.work_slice().is_empty()
        && a_succ.work.is_empty()
        && e_jump.provenance.work_slice().is_empty()
        && e_succ.work.is_empty()
    {
        return true;
    }
    let mut merged = a_jump.provenance.clone();
    let mut extra = e_jump.provenance.clone();
    extra.extend_edges(a_succ.psi_edge);
    extra.extend_edges(e_succ.psi_edge);
    for settlement in a_succ.work.iter().copied() {
        extra.merge_work(settlement);
    }
    for settlement in e_succ.work.iter().copied() {
        extra.merge_work(settlement);
    }
    merged.merge_from(&extra);
    merged.work_settles_only_claimed_sites()
}

fn block_has_terminator_settlement(
    function: &SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    slots: &[ContractionBlockSlot],
) -> bool {
    if !slots
        .get(block.id.0 as usize)
        .is_some_and(|slot| slot.flags & FLAG_HAS_SETTLEMENT != 0)
    {
        return false;
    }
    let instruction_length = block.instructions.len();
    function.boundary_settlements.iter().any(|settlement| {
        settlement.block == block.id
            && (settlement.instruction_index as usize) >= instruction_length
    })
}

#[derive(Clone, Copy)]
struct FoldTarget<'a> {
    first_block: &'a selected_instructions::SelectedBlock,
    second_block: &'a selected_instructions::SelectedBlock,
    jump_to_b: &'a SelectedInstruction,
    edge_to_b: &'a selected_instructions::SelectedSuccessor,
    via_edge: Option<(
        &'a selected_instructions::SelectedBlock,
        &'a SelectedInstruction,
        &'a selected_instructions::SelectedSuccessor,
    )>,
}

#[derive(Clone, Copy)]
struct ContractionViews<'a> {
    copy_spec: &'a CopySpec,
    slots: &'a [ContractionBlockSlot],
    block_slot_count: usize,
    block_access_owner: &'a [Option<BlockId>],
    block_param_vregs: &'a [VirtualRegisterId],
}

fn can_fold_target(
    function: &SelectedFunction,
    target: FoldTarget<'_>,
    views: ContractionViews<'_>,
    bound_parameters: &mut Vec<VirtualRegisterId>,
) -> bool {
    let FoldTarget {
        first_block,
        second_block,
        jump_to_b,
        edge_to_b,
        via_edge,
    } = target;
    let ContractionViews {
        copy_spec,
        slots,
        block_slot_count,
        block_access_owner,
        block_param_vregs,
    } = views;
    if matches!(
        second_block.terminator,
        SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
    ) {
        return false;
    }
    if block_has_terminator_settlement(function, first_block, slots)
        || via_edge
            .is_some_and(|(edge, _, _)| block_has_terminator_settlement(function, edge, slots))
    {
        return false;
    }
    if matches!(second_block.terminator, SelectedTerminator::TailCall { .. })
        && (!jump_to_b.provenance.operations_slice().is_empty()
            || via_edge
                .is_some_and(|(_, e_jump, _)| !e_jump.provenance.operations_slice().is_empty()))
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
    bound_parameters.clear();
    let check_inline = edge_to_b.bindings.len() <= 8;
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
                if check_inline
                    && (bound_parameters.contains(&parameter)
                        || bound_parameters.contains(&argument))
                {
                    return false;
                }
                if first_binding_param_value.is_none() {
                    first_binding_param_value = Some(binding.semantic.parameter);
                }
                has_live_binding = true;
                bound_parameters.push(parameter);
            }
            SelectedValueTransport::Unused => {}
        }
    }
    if !check_inline {
        bound_parameters.sort_unstable();
        if bound_parameters.windows(2).any(|pair| pair[0] == pair[1]) {
            return false;
        }
        for binding in &edge_to_b.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = binding.transport
                && bound_parameters.binary_search(&argument).is_ok()
            {
                return false;
            }
        }
    }

    // Every `BlockParameter` of `B` must be bound by this single incoming edge.
    let b_idx = second_block.id.0 as usize;
    let b_params = if b_idx < block_slot_count {
        let start = slots[b_idx].block_param_offset as usize;
        let end = slots[b_idx + 1].block_param_offset as usize;
        &block_param_vregs[start..end]
    } else {
        &[]
    };
    if !b_params.is_empty() {
        if bound_parameters.len() > 8 {
            if !bound_parameters.is_sorted() {
                bound_parameters.sort_unstable();
            }
            for &param_id in b_params {
                if bound_parameters.binary_search(&param_id).is_err() {
                    return false;
                }
            }
        } else {
            for &param_id in b_params {
                if !bound_parameters.contains(&param_id) {
                    return false;
                }
            }
        }
    }

    let has_merged_provenance = edge_to_b.psi_edge.is_some()
        || !edge_to_b.work.is_empty()
        || !jump_to_b.provenance.work_slice().is_empty()
        || !jump_to_b.provenance.edges_slice().is_empty()
        || !jump_to_b.provenance.operations_slice().is_empty()
        || !jump_to_b.provenance.values_slice().is_empty()
        || jump_to_b.provenance.has_any_obligations()
        || via_edge.is_some_and(|(_, a_jump, a_succ)| {
            a_succ.psi_edge.is_some()
                || !a_succ.work.is_empty()
                || !a_jump.provenance.work_slice().is_empty()
                || !a_jump.provenance.edges_slice().is_empty()
                || !a_jump.provenance.operations_slice().is_empty()
                || !a_jump.provenance.values_slice().is_empty()
                || a_jump.provenance.has_any_obligations()
        });
    if has_merged_provenance
        && !has_live_binding
        && !terminator_accepts_merged_edges(&second_block.terminator)
    {
        return false;
    }
    let has_any_work = !edge_to_b.work.is_empty()
        || !jump_to_b.provenance.work_slice().is_empty()
        || via_edge.is_some_and(|(_, a_jump, a_succ)| {
            !a_succ.work.is_empty() || !a_jump.provenance.work_slice().is_empty()
        });
    if has_any_work {
        let mut combined = match via_edge {
            Some((_, a_jump, a_succ)) => {
                let mut prov = a_jump.provenance.clone();
                prov.merge_from(&jump_to_b.provenance);
                prov.extend_edges(a_succ.psi_edge);
                prov.extend_edges(edge_to_b.psi_edge);
                for settlement in a_succ.work.iter().copied() {
                    prov.merge_work(settlement);
                }
                for settlement in edge_to_b.work.iter().copied() {
                    prov.merge_work(settlement);
                }
                prov
            }
            None => {
                let mut prov = jump_to_b.provenance.clone();
                prov.extend_edges(edge_to_b.psi_edge);
                for settlement in edge_to_b.work.iter().copied() {
                    prov.merge_work(settlement);
                }
                prov
            }
        };
        if has_live_binding {
            if let Some(param_val) = first_binding_param_value {
                combined.extend_values([param_val]);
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
            merged.merge_from(&combined);
            if !merged.work_settles_only_claimed_sites() {
                return false;
            }
        }
    }
    true
}

fn emit_binding_copies(
    function: &mut SelectedFunction,
    bindings: &[selected_instructions::SelectedValueBinding],
    copy_spec: &CopySpec,
    catalog: &PreparedRegisterConstraintCatalog,
    next_inst_id: &mut u32,
    source_edge: Option<semantic_vocabulary::EdgeId>,
    pending: SelectedInstructionProvenance,
) -> Result<
    (
        Vec<SelectedInstruction>,
        Option<SelectedInstructionProvenance>,
    ),
    SelectedInstructionError,
> {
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
        provenance.extend_values([binding.semantic.parameter]);
        provenance.extend_edges(source_edge);
        provenance.canonicalize();

        let target_register = &function.virtual_registers[parameter.0 as usize];
        let (kind, key) = copy_spec
            .kind_and_key(target_register.class, target_register.scalar_type)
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
        !prov.operations_slice().is_empty()
            || !prov.values_slice().is_empty()
            || !prov.edges_slice().is_empty()
            || prov.has_any_obligations()
            || !prov.work_slice().is_empty()
    });
    Ok((copies, leftover))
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

fn shift_settlements(
    function: &mut SelectedFunction,
    from: SelectedBlockId,
    to: SelectedBlockId,
    offset: u32,
    slots: &mut [ContractionBlockSlot],
) {
    let from_index = from.0 as usize;
    if function.boundary_settlements.is_empty()
        || !slots
            .get(from_index)
            .is_some_and(|slot| slot.flags & FLAG_HAS_SETTLEMENT != 0)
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
    slots[from_index].flags &= !FLAG_HAS_SETTLEMENT;
    if let Some(slot) = slots.get_mut(to.0 as usize) {
        slot.flags |= FLAG_HAS_SETTLEMENT;
    }
}

fn attach_contracted_leftover(
    a_instructions: &mut [SelectedInstruction],
    b_instructions: &mut [SelectedInstruction],
    b_terminator: &mut SelectedTerminator,
    mut leftover: selected_instructions::SelectedInstructionProvenance,
) {
    if let Some(first) = b_instructions.first_mut().filter(|inst| {
        matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::CopyFloat64
                | SelectedInstructionKind::Float64ToVector128
                | SelectedInstructionKind::Vector128ToFloat64
        )
    }) {
        first.provenance.merge_from(&leftover);
        return;
    }
    let is_conditional_branch = matches!(
        b_terminator,
        SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    );
    // Keep contracted jump obligations off conditional-branch terminators whenever
    // a safe non-flag-setter host instruction survives in the merged predecessor,
    // so downstream `if_convert` can convert inlined scalar diamonds.
    if is_conditional_branch && leftover.has_any_obligations() {
        let has_foreign = a_instructions
            .iter()
            .chain(b_instructions.iter())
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
            && let Some(host) = a_instructions
                .iter_mut()
                .rev()
                .find(|inst| is_safe_host(inst))
                .or_else(|| {
                    b_instructions
                        .iter_mut()
                        .rev()
                        .find(|inst| is_safe_host(inst))
                })
        {
            for obl in leftover.obligations_slice().iter().copied() {
                if !host.provenance.obligations_slice().contains(&obl) {
                    host.provenance.push_obligation(obl);
                }
            }
            if !leftover.inlined_obligations().is_empty() {
                host.provenance
                    .extend_inlined_obligations(leftover.inlined_obligations().iter().copied());
            }
            leftover.clear_obligations();
            leftover.clear_inlined_obligations();
        }
    }
    if !leftover.is_empty() {
        let term_inst = terminator_instruction_mut(b_terminator);
        term_inst.provenance.merge_from(&leftover);
    }
}

#[cfg(test)]
mod tests;
