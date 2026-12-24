// Post-selection cleanup pass that hoists and reuses immutable view-descriptor
// loads, forwards local-slot stores/loads, eliminates dead local stores, reuses
// pure SSA expressions in call-free regions, and hoists loop float constants.

#[path = "float_constant_hoist.rs"]
mod float_constant_hoist;
#[path = "local_slot_forwarding.rs"]
mod local_slot_forwarding;

use float_constant_hoist::{delete_dead_pure_materializations, hoist_loop_float_constants};
use local_slot_forwarding::{
    eliminate_dead_local_slot_stores_with_indexes, forward_local_slot_loads_with_indexes,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBlockId,
    SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedStructuralTransport, SelectedValueTransport,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
    terminator_instruction_mut, terminator_successors_mut,
};
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};

type DescriptorWordKey = (PlaceId, Option<LocalStorageSlotId>, u32);

/// Collect every `OperationId` pinned by a `NormalizedForeignCall` in
/// `function`: the call's own invocation operation (return transport /
/// normalization) and each scalar argument's `defining_operation` whose exact
/// producer Stage 09 (`foreign_call_plans`) validates.
pub(crate) fn collect_foreign_call_operations(
    function: &SelectedFunction,
) -> Vec<semantic_vocabulary::OperationId> {
    use target_vocabulary::TargetUnitScalarArgumentSource as Src;
    let mut ops = Vec::new();
    for record in &function.normalized_foreign_calls {
        if let Some(op) = record.invocation_site.operation() {
            ops.push(op);
        }
        for arg in &record.call.scalar_arguments {
            let op = match arg.source {
                Src::Home(home) => Some(home.defining_operation),
                Src::IntegerImmediate {
                    defining_operation, ..
                }
                | Src::BooleanImmediate {
                    defining_operation, ..
                }
                | Src::IeeeFloatImmediate {
                    defining_operation, ..
                } => Some(defining_operation),
                Src::BlockParameter(_) | Src::Parameter { .. } => None,
            };
            if let Some(op) = op {
                ops.push(op);
            }
        }
    }
    ops
}

#[cfg(test)]
fn collect_sorted_foreign_call_operations(
    function: &SelectedFunction,
) -> Vec<semantic_vocabulary::OperationId> {
    let mut ops = Vec::new();
    fill_sorted_foreign_call_operations(function, &mut ops);
    ops
}

fn fill_sorted_foreign_call_operations(
    function: &SelectedFunction,
    ops: &mut Vec<semantic_vocabulary::OperationId>,
) {
    ops.clear();
    if function.normalized_foreign_calls.is_empty() {
        return;
    }
    use target_vocabulary::TargetUnitScalarArgumentSource as Src;
    for record in &function.normalized_foreign_calls {
        if let Some(op) = record.invocation_site.operation() {
            ops.push(op);
        }
        for arg in &record.call.scalar_arguments {
            let op = match arg.source {
                Src::Home(home) => Some(home.defining_operation),
                Src::IntegerImmediate {
                    defining_operation, ..
                }
                | Src::BooleanImmediate {
                    defining_operation, ..
                }
                | Src::IeeeFloatImmediate {
                    defining_operation, ..
                } => Some(defining_operation),
                Src::BlockParameter(_) | Src::Parameter { .. } => None,
            };
            if let Some(op) = op {
                ops.push(op);
            }
        }
    }
    if !ops.is_sorted() {
        ops.sort_unstable();
    }
    ops.dedup();
}

fn inst_in_sorted_foreign_call_ops(
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    inst: &SelectedInstruction,
) -> bool {
    !foreign_call_ops.is_empty()
        && !inst.provenance.operations.is_empty()
        && inst
            .provenance
            .operations
            .iter()
            .any(|op| foreign_call_ops.binary_search(op).is_ok())
}

fn callee_saved_fp_registers(target: target::NativeTarget) -> usize {
    match target.architecture {
        // Windows x64 (`ObjectFormat::Coff`) preserves `xmm6..xmm15` across calls.
        target::Architecture::X86_64 if target.object_format == target::ObjectFormat::Coff => 10,
        // AArch64 preserves `d8..d15` across calls.
        target::Architecture::Aarch64 => 8,
        // System V x86-64 has no callee-saved XMM registers; Wasm has no callee-saved FP regs.
        target::Architecture::X86_64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => 0,
    }
}

#[cfg(test)]
pub(crate) fn cleanup(function: &mut SelectedFunction) {
    cleanup_inner(function, 0, false, None, None, None);
}

fn effective_callee_saved_fp_registers(
    function: &SelectedFunction,
    target: target::NativeTarget,
) -> usize {
    let base = callee_saved_fp_registers(target);
    if target.architecture == target::Architecture::X86_64
        && target.object_format == target::ObjectFormat::Coff
        && function.calls.iter().any(|site| {
            site.call.call_plan.policy != calling_conventions::CallingPolicy::MicrosoftX64
        })
    {
        return 0;
    }
    base
}

#[cfg(test)]
pub(crate) fn cleanup_for_target(function: &mut SelectedFunction, target: target::NativeTarget) {
    let callee_saved_fp = effective_callee_saved_fp_registers(function, target);
    cleanup_inner(function, callee_saved_fp, true, None, None, None);
}

/// Worker-local reusable backing allocations for `cleanup_for_target_with_scratch`
/// so multi-thousand-function builds avoid reallocating index vectors per function.
#[derive(Default)]
pub(crate) struct CleanupScratch {
    shared_indexes: Option<SharedCleanupIndexes>,
    view_places: Vec<PlaceId>,
    borrowed_descriptor_types: Vec<semantic_vocabulary::StructuralTypeId>,
    foreign_call_ops: Vec<semantic_vocabulary::OperationId>,
    pub(crate) forward_fixed_views:
        crate::instruction_selection::selection::jump_contraction::ForwardFixedViewsScratch,
    pub(crate) jump_contraction:
        crate::instruction_selection::selection::jump_contraction::JumpContractionScratch,
    pub(crate) scoped_ranges:
        crate::instruction_selection::selection::scalar_graph::arithmetic::scoped_ranges::ScopedRangesScratch,
    desc_settlement_rows: Vec<(selected_instructions::SelectedBlockId, usize)>,
}

impl CleanupScratch {
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

#[allow(dead_code)]
pub(crate) fn cleanup_for_target_with_scratch(
    function: &mut SelectedFunction,
    target: target::NativeTarget,
    register_flags: &mut Vec<bool>,
    scratch: &mut CleanupScratch,
) {
    cleanup_for_target_with_scratch_and_structural(function, target, register_flags, scratch, None);
}

pub(crate) fn cleanup_for_target_with_scratch_and_structural(
    function: &mut SelectedFunction,
    target: target::NativeTarget,
    register_flags: &mut Vec<bool>,
    scratch: &mut CleanupScratch,
    structural_override: Option<&legalized_operations::LegalizedStructuralContract>,
) {
    let callee_saved_fp_regs = effective_callee_saved_fp_registers(function, target);
    let enable_loop_float_hoist = target.architecture == target::Architecture::X86_64;
    cleanup_inner(
        function,
        callee_saved_fp_regs,
        enable_loop_float_hoist,
        Some(register_flags),
        Some(scratch),
        structural_override,
    );
}

// Runs the six-stage cleanup pipeline right after `tail_call::promote`:
// 1) entry-block hoisting of immutable `StructuralParameter` view-descriptor
//    words, 2) dominator-tree and in-block descriptor word reuse, 3) dead
//    view-descriptor load and copy deletion (keeping `FrameAddress`/`AddressLocal`
//    intact for Stage 09 `established_views`), 4) local-slot forwarding and dead
//    store elimination, 5) call-free pure SSA CSE (plus bounded cross-call FP
//    constant reuse where the ABI has callee-saved FP regs), and 6) loop float
//    constant hoisting.
#[derive(Default)]
pub(super) struct CleanupIndexPool {
    valid: Option<SharedCleanupIndexes>,
    reusable: Option<SharedCleanupIndexes>,
}

impl CleanupIndexPool {
    pub(super) fn from_reusable(reusable: Option<SharedCleanupIndexes>) -> Self {
        Self {
            valid: None,
            reusable,
        }
    }

    pub(super) fn take_or_rebuild(&mut self, function: &SelectedFunction) -> SharedCleanupIndexes {
        if let Some(valid) = self.valid.take() {
            return valid;
        }
        if let Some(mut reused) = self.reusable.take() {
            reused.rebuild(function);
            return reused;
        }
        SharedCleanupIndexes::new(function)
    }

    pub(super) fn store_valid(&mut self, indexes: SharedCleanupIndexes) {
        self.valid = Some(indexes);
    }

    pub(super) fn store_reusable(&mut self, indexes: SharedCleanupIndexes) {
        self.reusable = Some(indexes);
    }

    pub(super) fn into_reusable(self) -> Option<SharedCleanupIndexes> {
        self.valid.or(self.reusable)
    }
}

pub(super) struct SharedCleanupIndexes {
    pub(super) inst_accesses: InstructionAccessIndex,
    pub(super) usage: RegisterUsage,
    edge_transported_buf: Vec<bool>,
    edge_transported_ready: bool,
    exact_arithmetic_buf: Vec<bool>,
    exact_arithmetic_ready: bool,
    origin_index: Option<selected_instructions::compaction::OriginInstructionIndex>,
}

impl SharedCleanupIndexes {
    pub(super) fn new(function: &SelectedFunction) -> Self {
        Self {
            inst_accesses: InstructionAccessIndex::new(function),
            usage: RegisterUsage::new(function),
            edge_transported_buf: Vec::new(),
            edge_transported_ready: false,
            exact_arithmetic_buf: Vec::new(),
            exact_arithmetic_ready: false,
            origin_index: None,
        }
    }

    fn rebuild(&mut self, function: &SelectedFunction) {
        self.inst_accesses.rebuild(function);
        self.usage.rebuild(function);
        self.edge_transported_ready = false;
        self.exact_arithmetic_ready = false;
        self.origin_index = None;
    }

    pub(super) fn edge_transported(&mut self, function: &SelectedFunction) -> &[bool] {
        if !self.edge_transported_ready {
            fill_edge_transported_registers(function, &mut self.edge_transported_buf);
            self.edge_transported_ready = true;
        }
        self.edge_transported_buf.as_slice()
    }

    pub(super) fn edge_transported_slice(&self) -> &[bool] {
        if self.edge_transported_ready {
            self.edge_transported_buf.as_slice()
        } else {
            &[]
        }
    }

    pub(super) fn split_usage_and_context(
        &mut self,
    ) -> (&mut RegisterUsage, &InstructionAccessIndex, &[bool]) {
        let edge = if self.edge_transported_ready {
            self.edge_transported_buf.as_slice()
        } else {
            &[]
        };
        (&mut self.usage, &self.inst_accesses, edge)
    }

    pub(super) fn exact_arithmetic_operands(&mut self, function: &SelectedFunction) -> &[bool] {
        if !self.exact_arithmetic_ready {
            fill_exact_arithmetic_operand_registers(function, &mut self.exact_arithmetic_buf);
            self.exact_arithmetic_ready = true;
        }
        self.exact_arithmetic_buf.as_slice()
    }

    pub(super) fn exact_arithmetic_operands_slice(&self) -> &[bool] {
        if self.exact_arithmetic_ready {
            self.exact_arithmetic_buf.as_slice()
        } else {
            &[]
        }
    }

    pub(super) fn origin_index(
        &mut self,
        function: &SelectedFunction,
    ) -> &selected_instructions::compaction::OriginInstructionIndex {
        self.origin_index.get_or_insert_with(|| {
            selected_instructions::compaction::OriginInstructionIndex::from_function(function)
        })
    }
}

fn cleanup_inner(
    function: &mut SelectedFunction,
    callee_saved_fp_regs: usize,
    enable_loop_float_hoist: bool,
    register_flags: Option<&mut Vec<bool>>,
    mut scratch: Option<&mut CleanupScratch>,
    structural_override: Option<&legalized_operations::LegalizedStructuralContract>,
) {
    if function.blocks.is_empty()
        || (function.blocks.len() == 1 && function.blocks[0].instructions.len() < 2)
    {
        return;
    }
    let mut shared_cfg: Option<CfgDominators> = None;
    let mut index_pool = CleanupIndexPool::from_reusable(
        scratch
            .as_deref_mut()
            .and_then(|entry| entry.shared_indexes.take()),
    );
    let mut local_view_places = Vec::new();
    let mut local_borrowed_types = Vec::new();
    let mut local_foreign_ops = Vec::new();
    let mut local_settlement_rows: Vec<(selected_instructions::SelectedBlockId, usize)> =
        Vec::new();
    let (view_places, borrowed_descriptor_types, foreign_call_ops, settlement_rows) =
        if let Some(entry) = scratch.as_deref_mut() {
            (
                &mut entry.view_places,
                &mut entry.borrowed_descriptor_types,
                &mut entry.foreign_call_ops,
                &mut entry.desc_settlement_rows,
            )
        } else {
            (
                &mut local_view_places,
                &mut local_borrowed_types,
                &mut local_foreign_ops,
                &mut local_settlement_rows,
            )
        };
    let structural = structural_override.or(function.structural.as_ref());
    let has_load_or_copy_inst = structural.is_some()
        && function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64 { byte_offset: 0 | 8 }
                        | SelectedInstructionKind::CopyI64
                )
            })
        });
    if has_load_or_copy_inst {
        fill_borrowed_view_places(function, structural, view_places, borrowed_descriptor_types);
    } else {
        view_places.clear();
    }
    let has_descriptor_load_or_copy = has_load_or_copy_inst && !view_places.is_empty();
    fill_sorted_foreign_call_operations(function, foreign_call_ops);
    let mut any_changed = false;

    if has_descriptor_load_or_copy {
        let mut indexes = index_pool.take_or_rebuild(function);
        let mut base_view = compute_base_views(
            function,
            &indexes.inst_accesses,
            &indexes.usage,
            view_places,
        );
        let cfg = shared_cfg.get_or_insert_with(|| CfgDominators::compute(function));
        let view_aliases =
            collect_view_aliases(function, &indexes.inst_accesses, &base_view, view_places);
        let mutability =
            DescriptorMutability::analyze(function, &indexes.inst_accesses, view_aliases);

        let hoisted_vregs = hoist_entry_parameter_descriptor_loads(
            function,
            &indexes.inst_accesses,
            &indexes.usage,
            &base_view,
            view_places,
            cfg,
            &mutability,
        );
        let any_hoisted = !hoisted_vregs.is_empty();
        if any_hoisted {
            any_changed = true;
            indexes.rebuild(function);
            base_view = compute_base_views(
                function,
                &indexes.inst_accesses,
                &indexes.usage,
                view_places,
            );
        }

        // 2. Reuse loaded descriptor words across the dominator tree (for
        //    function-wide immutable descriptors) and within each basic block.
        let vreg_count = function.virtual_registers.len();
        let is_hoisted_vreg = if hoisted_vregs.is_empty() {
            Vec::new()
        } else {
            let mut flags = vec![false; vreg_count];
            for &reg in &hoisted_vregs {
                if let Some(slot) = flags.get_mut(reg.0 as usize) {
                    *slot = true;
                }
            }
            flags
        };

        let _ = indexes.exact_arithmetic_operands(function);
        let exact_arithmetic_operands = indexes.exact_arithmetic_operands_slice();
        let mut substitutions: Vec<Option<VirtualRegisterId>> = Vec::new();
        let mut any_substituted = false;
        let mut visited = vec![false; function.blocks.len()];
        if let Some(entry_idx) = cfg.entry_idx {
            let mut available_words: Vec<(DescriptorWordKey, VirtualRegisterId)> = Vec::new();
            reuse_in_dom_tree(
                entry_idx,
                function,
                &indexes.inst_accesses,
                &indexes.usage,
                &base_view,
                view_places,
                cfg,
                &mutability,
                foreign_call_ops,
                &is_hoisted_vreg,
                exact_arithmetic_operands,
                &mut available_words,
                &mut visited,
                &mut substitutions,
                &mut any_substituted,
            );
        }
        for (block_idx, &was_visited) in visited.iter().enumerate() {
            if was_visited {
                continue;
            }
            let mut available_words: Vec<(DescriptorWordKey, VirtualRegisterId)> = Vec::new();
            reuse_in_block(
                block_idx,
                function,
                &indexes.inst_accesses,
                &indexes.usage,
                &base_view,
                view_places,
                &mutability,
                foreign_call_ops,
                &is_hoisted_vreg,
                exact_arithmetic_operands,
                &mut available_words,
                &mut substitutions,
                &mut any_substituted,
            );
        }

        if any_substituted {
            apply_substitutions(function, &substitutions);
            indexes.usage.rebuild(function);
            indexes.edge_transported_ready = false;
            indexes.exact_arithmetic_ready = false;
        }

        // 3. Delete dead pure view-descriptor `Load64`s (offset 0 or 8) and any
        //    dead pure `CopyI64` (such as unused subslice length copies or copies
        //    freed when a view-descriptor load is deleted).
        let has_settlements = !function.boundary_settlements.is_empty();
        let mut deleted: Vec<bool> = Vec::new();
        let mut merged_term_prov: Vec<Option<SelectedInstructionProvenance>> = Vec::new();
        let mut any_deleted = false;

        if has_settlements {
            settlement_rows.clear();
            settlement_rows.extend(
                function
                    .boundary_settlements
                    .iter()
                    .map(|settlement| (settlement.block, settlement.instruction_index as usize)),
            );
            if settlement_rows.len() > 1 && !settlement_rows.is_sorted() {
                settlement_rows.sort_unstable();
            }
        }
        let mut block_settlement_indices: Vec<usize> = Vec::new();
        for (block_idx, block) in function.blocks.iter().enumerate() {
            let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
            let mut saw_barrier_after = false;
            let mut saw_settlement_after = false;
            if has_settlements {
                block_settlement_indices.clear();
                let start = settlement_rows.partition_point(|&(bid, _)| bid < block.id);
                for &(bid, idx) in &settlement_rows[start..] {
                    if bid != block.id {
                        break;
                    }
                    block_settlement_indices.push(idx);
                }
                saw_settlement_after = block_settlement_indices
                    .binary_search(&block.instructions.len())
                    .is_ok();
            }
            for (pos, inst) in block.instructions.iter().enumerate().rev() {
                let blocked_by_barrier = saw_barrier_after;
                if inst.kind.is_call_or_barrier() || inst.kind.effect().may_trap {
                    saw_barrier_after = true;
                }
                let is_settlement =
                    has_settlements && block_settlement_indices.binary_search(&pos).is_ok();
                let blocked_by_settlement = saw_settlement_after;
                if is_settlement {
                    saw_settlement_after = true;
                }
                if is_settlement
                    || !inst.clobbers.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.implicit_uses.is_empty()
                    || inst.provenance.has_any_obligations()
                    || !inst.provenance.edges.is_empty()
                {
                    continue;
                }
                let inst_has_work = !inst.provenance.work.is_empty();
                let needs_prov_merge = has_provenance_to_merge(&inst.provenance);
                if needs_prov_merge && !term_accepts_prov {
                    continue;
                }
                if inst_has_work && (blocked_by_barrier || blocked_by_settlement) {
                    continue;
                }
                let Some(def_reg) = single_unpinned_def(inst) else {
                    continue;
                };
                if is_entry_fixed(function, def_reg) || indexes.usage.uses_of(def_reg) != 0 {
                    continue;
                }
                if indexes.origin_index(function).has_other(inst.id, def_reg) {
                    continue;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let can_delete = match inst.kind {
                    SelectedInstructionKind::Load64 {
                        byte_offset: offset @ (0 | 8),
                    } => {
                        is_any_view_descriptor_read(
                            &function.memory_accesses,
                            indexes.inst_accesses.of(inst.id),
                            view_places,
                            offset,
                        ) && !inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                    }
                    SelectedInstructionKind::CopyI64 => {
                        indexes.inst_accesses.of(inst.id).is_empty()
                            && !inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                    }
                    _ => false,
                };
                if can_delete {
                    if deleted.is_empty() {
                        let max_inst_id = function
                            .blocks
                            .iter()
                            .flat_map(|b| b.instructions.iter())
                            .map(|i| i.id.0 as usize + 1)
                            .max()
                            .unwrap_or(0);
                        deleted.resize(max_inst_id, false);
                        merged_term_prov.resize(function.blocks.len(), None);
                    }
                    if needs_prov_merge
                        && !try_stage_merged_provenance(
                            &mut merged_term_prov[block_idx],
                            &terminator_instruction(&block.terminator).provenance,
                            inst,
                        )
                    {
                        continue;
                    }
                    deleted[inst.id.0 as usize] = true;
                    any_deleted = true;
                    for op in &inst.operands {
                        if op.access == RegisterOperandAccess::Use {
                            indexes.usage.decrement_use(op.virtual_register);
                        }
                    }
                }
            }
        }

        if any_deleted {
            flush_merged_terminator_provenance(function, merged_term_prov);
            remove_deleted_instructions(function, &deleted);
            index_pool.store_reusable(indexes);
            any_changed = true;
        } else {
            index_pool.store_valid(indexes);
        }
    }

    if forward_local_slot_loads_with_indexes(
        function,
        &mut shared_cfg,
        &mut index_pool,
        foreign_call_ops,
    ) {
        any_changed = true;
    }
    if eliminate_dead_local_slot_stores_with_indexes(
        function,
        shared_cfg.as_ref(),
        &mut index_pool,
        foreign_call_ops,
    ) {
        any_changed = true;
    }
    if reuse_pure_expressions(
        function,
        callee_saved_fp_regs,
        &mut shared_cfg,
        &mut index_pool,
        foreign_call_ops,
    ) {
        any_changed = true;
    }
    if enable_loop_float_hoist
        && hoist_loop_float_constants(
            function,
            callee_saved_fp_regs,
            &mut shared_cfg,
            foreign_call_ops,
        )
    {
        any_changed = true;
    }

    let _ = (
        view_places,
        borrowed_descriptor_types,
        foreign_call_ops,
        settlement_rows,
    );
    if let Some(scratch) = scratch {
        scratch.shared_indexes = index_pool.into_reusable();
    }
    if !any_changed {
        return;
    }

    if let Some(flags) = register_flags {
        selected_instructions::compaction::prune_dead_metadata_with_register_flags(function, flags);
    } else {
        selected_instructions::compaction::prune_dead_metadata(function);
    }
    selected_instructions::compaction::renumber_function(function);
}

fn remove_deleted_instructions(function: &mut SelectedFunction, deleted: &[bool]) {
    let is_deleted =
        |id: SelectedInstructionId| deleted.get(id.0 as usize).copied().unwrap_or(false);

    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    contracts
        .memory_accesses
        .retain(|access| !is_deleted(access.instruction));
    let has_settlements = !contracts.boundary_settlements.is_empty();

    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    for block in function.blocks.iter_mut() {
        let block_has_deleted = block.instructions.iter().any(|i| is_deleted(i.id));
        if !block_has_deleted {
            continue;
        }
        if has_settlements {
            let mut prefix = Vec::with_capacity(block.instructions.len() + 1);
            let mut kept = 0u32;
            for inst in &block.instructions {
                prefix.push(kept);
                if !is_deleted(inst.id) {
                    kept += 1;
                }
            }
            prefix.push(kept);
            settlement_remaps.push((block.id, prefix));
        }
        block.instructions.retain(|inst| !is_deleted(inst.id));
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
}

pub(super) fn entry_block_without_predecessors(function: &SelectedFunction) -> Option<usize> {
    let entry_block_id = function.entry_block;
    let entry_block_index = function
        .blocks
        .iter()
        .position(|block| block.id == entry_block_id)?;
    let has_predecessor = function.blocks.iter().any(|block| {
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &block.terminator,
        )
        .iter()
        .any(|successor| successor.block == entry_block_id)
    });
    (!has_predecessor).then_some(entry_block_index)
}

const NONE_BLOCK_IDX: u32 = u32::MAX;

struct CfgDominators {
    entry_idx: Option<usize>,
    entry_has_preds: bool,
    has_any_loop: bool,
    idom: Vec<u32>,
    edge_pred_counts: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_targets: Vec<u32>,
    succ_offsets: Vec<u32>,
    succ_targets: Vec<u32>,
    dom_child_offsets: Vec<u32>,
    dom_child_targets: Vec<u32>,
    dom_tin: Vec<u32>,
    dom_tout: Vec<u32>,
    in_loop: Vec<bool>,
}

fn compute_dominator_euler_tour(
    block_count: usize,
    entry: usize,
    dom_child_offsets: &[u32],
    dom_child_targets: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    let mut dom_tin = vec![0u32; block_count];
    let mut dom_tout = vec![0u32; block_count];
    if entry >= block_count {
        return (dom_tin, dom_tout);
    }
    let mut timer = 0u32;
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
    stack.push((entry as u32, 0));
    while let Some((node_u32, next_child)) = stack.pop() {
        let node = node_u32 as usize;
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = dom_child_offsets.get(node).copied().unwrap_or(0) as usize;
        let child_end = dom_child_offsets.get(node + 1).copied().unwrap_or(0) as usize;
        let next_pos = child_start + next_child as usize;
        if next_pos < child_end {
            stack.push((node_u32, next_child + 1));
            let child = dom_child_targets[next_pos];
            stack.push((child, 0));
        } else {
            dom_tout[node] = timer;
        }
    }
    (dom_tin, dom_tout)
}

impl CfgDominators {
    fn block_count(&self) -> usize {
        self.idom.len()
    }

    fn preds(&self, block_index: usize) -> &[u32] {
        if block_index + 1 >= self.pred_offsets.len() {
            return &[];
        }
        let start = self.pred_offsets[block_index] as usize;
        let end = self.pred_offsets[block_index + 1] as usize;
        &self.pred_targets[start..end]
    }

    fn succs(&self, block_index: usize) -> &[u32] {
        if block_index + 1 >= self.succ_offsets.len() {
            return &[];
        }
        let start = self.succ_offsets[block_index] as usize;
        let end = self.succ_offsets[block_index + 1] as usize;
        &self.succ_targets[start..end]
    }

    fn dom_children(&self, block_index: usize) -> &[u32] {
        if block_index + 1 >= self.dom_child_offsets.len() {
            return &[];
        }
        let start = self.dom_child_offsets[block_index] as usize;
        let end = self.dom_child_offsets[block_index + 1] as usize;
        &self.dom_child_targets[start..end]
    }

    fn dominates(&self, ancestor: usize, node: usize) -> bool {
        if ancestor >= self.dom_tin.len() || node >= self.dom_tin.len() {
            return false;
        }
        let ancestor_in = self.dom_tin[ancestor];
        let node_in = self.dom_tin[node];
        ancestor_in != 0
            && node_in != 0
            && ancestor_in <= node_in
            && self.dom_tout[node] <= self.dom_tout[ancestor]
    }

    fn compute(function: &SelectedFunction) -> Self {
        let block_count = function.blocks.len();
        let max_block_id = function
            .blocks
            .iter()
            .map(|b| b.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut id_to_idx = vec![NONE_BLOCK_IDX; max_block_id];
        let mut entry_idx = None;
        for (block_index, block) in function.blocks.iter().enumerate() {
            id_to_idx[block.id.0 as usize] = block_index as u32;
            if block.id == function.entry_block {
                entry_idx = Some(block_index);
            }
        }

        // Build flat CSR successor and predecessor tables alongside raw incoming
        // edge counts (including multi-edges) without per-block heap Vecs.
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        succ_offsets.push(0u32);
        let mut succ_targets: Vec<u32> = Vec::with_capacity(block_count.saturating_mul(2));
        let mut pred_counts = vec![0u32; block_count];
        let mut edge_pred_counts = vec![0u32; block_count];
        for block in &function.blocks {
            let start = succ_targets.len();
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                let target_u32 = id_to_idx
                    .get(succ.block.0 as usize)
                    .copied()
                    .unwrap_or(NONE_BLOCK_IDX);
                if target_u32 != NONE_BLOCK_IDX {
                    let target_index = target_u32 as usize;
                    edge_pred_counts[target_index] =
                        edge_pred_counts[target_index].saturating_add(1);
                    if !succ_targets[start..].contains(&target_u32) {
                        succ_targets.push(target_u32);
                        pred_counts[target_index] = pred_counts[target_index].saturating_add(1);
                    }
                }
            }
            succ_offsets.push(succ_targets.len() as u32);
        }

        let mut pred_offsets = vec![0u32; block_count + 1];
        for block_index in 0..block_count {
            pred_offsets[block_index + 1] = pred_offsets[block_index] + pred_counts[block_index];
        }
        // Reuse `pred_counts` as write cursors for the CSR scatter.
        pred_counts.copy_from_slice(&pred_offsets[..block_count]);
        let mut pred_targets = vec![0u32; pred_offsets[block_count] as usize];
        for source_index in 0..block_count {
            let start = succ_offsets[source_index] as usize;
            let end = succ_offsets[source_index + 1] as usize;
            for &target_u32 in &succ_targets[start..end] {
                let target_index = target_u32 as usize;
                let write_pos = pred_counts[target_index] as usize;
                pred_targets[write_pos] = source_index as u32;
                pred_counts[target_index] += 1;
            }
        }

        let Some(entry) = entry_idx else {
            return Self {
                entry_idx: None,
                entry_has_preds: false,
                has_any_loop: false,
                idom: vec![NONE_BLOCK_IDX; block_count],
                edge_pred_counts,
                pred_offsets,
                pred_targets,
                succ_offsets,
                succ_targets,
                dom_child_offsets: Vec::new(),
                dom_child_targets: Vec::new(),
                dom_tin: Vec::new(),
                dom_tout: Vec::new(),
                in_loop: vec![false; block_count],
            };
        };
        let entry_u32 = entry as u32;
        let entry_has_preds = pred_offsets[entry] < pred_offsets[entry + 1];

        // Iterative postorder DFS from entry to build RPO without deep recursion.
        let mut visited = vec![false; block_count];
        let mut postorder: Vec<u32> = Vec::with_capacity(block_count);
        let mut stack: Vec<(u32, u32)> = vec![(entry_u32, 0)];
        visited[entry] = true;
        while let Some((node_u32, next_edge)) = stack.pop() {
            let node = node_u32 as usize;
            let succ_start = succ_offsets[node] as usize;
            let succ_end = succ_offsets[node + 1] as usize;
            let next_pos = succ_start + next_edge as usize;
            if next_pos < succ_end {
                stack.push((node_u32, next_edge + 1));
                let target_u32 = succ_targets[next_pos];
                let target = target_u32 as usize;
                if !visited[target] {
                    visited[target] = true;
                    stack.push((target_u32, 0));
                }
            } else {
                postorder.push(node_u32);
            }
        }
        postorder.reverse();
        let rpo = postorder;
        let mut rpo_num = vec![NONE_BLOCK_IDX; block_count];
        for (order, &node_u32) in rpo.iter().enumerate() {
            rpo_num[node_u32 as usize] = order as u32;
        }

        // Cooper-Harvey-Kennedy iterative immediate dominators.
        let mut idom = vec![NONE_BLOCK_IDX; block_count];
        idom[entry] = entry_u32;
        if rpo.len() <= 1 {
            let mut in_loop = vec![false; block_count];
            let entry_start = succ_offsets[entry] as usize;
            let entry_end = succ_offsets[entry + 1] as usize;
            let has_any_loop = succ_targets[entry_start..entry_end].contains(&entry_u32);
            if has_any_loop {
                in_loop[entry] = true;
            }
            let mut dom_tin = vec![0u32; block_count];
            let mut dom_tout = vec![0u32; block_count];
            dom_tin[entry] = 1;
            dom_tout[entry] = 1;
            return Self {
                entry_idx: Some(entry),
                entry_has_preds,
                has_any_loop,
                idom,
                edge_pred_counts,
                pred_offsets,
                pred_targets,
                succ_offsets,
                succ_targets,
                dom_child_offsets: Vec::new(),
                dom_child_targets: Vec::new(),
                dom_tin,
                dom_tout,
                in_loop,
            };
        }
        let intersect = |mut a: u32, mut b: u32, idom: &[u32]| -> u32 {
            while a != b {
                while rpo_num[a as usize] > rpo_num[b as usize] {
                    a = idom[a as usize];
                }
                while rpo_num[b as usize] > rpo_num[a as usize] {
                    b = idom[b as usize];
                }
            }
            a
        };

        let mut changed = true;
        while changed {
            changed = false;
            for &b_u32 in rpo.iter().skip(1) {
                let b = b_u32 as usize;
                let mut new_idom = NONE_BLOCK_IDX;
                let pred_start = pred_offsets[b] as usize;
                let pred_end = pred_offsets[b + 1] as usize;
                for &p in &pred_targets[pred_start..pred_end] {
                    if idom[p as usize] != NONE_BLOCK_IDX {
                        new_idom = if new_idom == NONE_BLOCK_IDX {
                            p
                        } else {
                            intersect(p, new_idom, &idom)
                        };
                    }
                }
                if new_idom != NONE_BLOCK_IDX && idom[b] != new_idom {
                    idom[b] = new_idom;
                    changed = true;
                }
            }
        }

        let mut dom_child_counts = vec![0u32; block_count];
        for (block_index, &dom) in idom.iter().enumerate() {
            if block_index != entry && dom != NONE_BLOCK_IDX {
                dom_child_counts[dom as usize] += 1;
            }
        }
        let mut dom_child_offsets = vec![0u32; block_count + 1];
        for block_index in 0..block_count {
            dom_child_offsets[block_index + 1] =
                dom_child_offsets[block_index] + dom_child_counts[block_index];
        }
        dom_child_counts.copy_from_slice(&dom_child_offsets[..block_count]);
        let mut dom_child_targets = vec![0u32; dom_child_offsets[block_count] as usize];
        for (block_index, &dom) in idom.iter().enumerate() {
            if block_index != entry && dom != NONE_BLOCK_IDX {
                let dom_idx = dom as usize;
                let write_pos = dom_child_counts[dom_idx] as usize;
                dom_child_targets[write_pos] = block_index as u32;
                dom_child_counts[dom_idx] += 1;
            }
        }

        let (dom_tin, dom_tout) = compute_dominator_euler_tour(
            block_count,
            entry,
            &dom_child_offsets,
            &dom_child_targets,
        );

        // Mark blocks belonging to any natural loop (edge `u -> h` where `h` dominates `u`).
        let dominates = |ancestor: usize, node: usize| -> bool {
            let ancestor_in = dom_tin[ancestor];
            let node_in = dom_tin[node];
            ancestor_in != 0
                && node_in != 0
                && ancestor_in <= node_in
                && dom_tout[node] <= dom_tout[ancestor]
        };

        let mut in_loop = vec![false; block_count];
        let mut has_any_loop = false;
        let mut worklist: Vec<u32> = Vec::new();
        for u in 0..block_count {
            if idom[u] == NONE_BLOCK_IDX {
                continue;
            }
            let succ_start = succ_offsets[u] as usize;
            let succ_end = succ_offsets[u + 1] as usize;
            for &h_u32 in &succ_targets[succ_start..succ_end] {
                let h = h_u32 as usize;
                if rpo_num[h] <= rpo_num[u] && dominates(h, u) {
                    has_any_loop = true;
                    in_loop[h] = true;
                    if !in_loop[u] {
                        in_loop[u] = true;
                        worklist.push(u as u32);
                    }
                    while let Some(curr_u32) = worklist.pop() {
                        let curr = curr_u32 as usize;
                        let pred_start = pred_offsets[curr] as usize;
                        let pred_end = pred_offsets[curr + 1] as usize;
                        for &p_u32 in &pred_targets[pred_start..pred_end] {
                            let p = p_u32 as usize;
                            if idom[p] != NONE_BLOCK_IDX && !in_loop[p] {
                                in_loop[p] = true;
                                worklist.push(p_u32);
                            }
                        }
                    }
                }
            }
        }

        Self {
            entry_idx: Some(entry),
            entry_has_preds,
            has_any_loop,
            idom,
            edge_pred_counts,
            pred_offsets,
            pred_targets,
            succ_offsets,
            succ_targets,
            dom_child_offsets,
            dom_child_targets,
            dom_tin,
            dom_tout,
            in_loop,
        }
    }
}

struct DescriptorMutability {
    has_opaque_write: bool, // True if any instruction has unmodeled writes or foreign calls.
    has_any_call: bool, // True if any internal or foreign call exists; blocks cross-block reuse of local descriptor slots.
    written_places: Vec<PlaceId>, // Sorted places written by `WritePlace`, expanded to fixpoint over `aliases`.
    written_slots: Vec<LocalStorageSlotId>, // Sorted local slots written by `WriteLocal`.
    aliases: Vec<(PlaceId, PlaceId)>, // Sorted `(access_place, root_place)` pairs where a read through `root_place` carries `ReadPlace { place: access_place }`.
}

impl DescriptorMutability {
    fn analyze(
        function: &SelectedFunction,
        inst_accesses: &InstructionAccessIndex,
        aliases: Vec<(PlaceId, PlaceId)>,
    ) -> Self {
        let mut result = Self {
            has_opaque_write: false,
            has_any_call: false,
            written_places: Vec::new(),
            written_slots: Vec::new(),
            aliases,
        };

        for block in &function.blocks {
            for inst in &block.instructions {
                result.record_instruction(
                    inst,
                    &function.memory_accesses,
                    inst_accesses.of(inst.id),
                );
            }
            let term = terminator_instruction(&block.terminator);
            if term.kind.call_target().is_some() {
                result.has_any_call = true;
                if !is_internal_omega_call(term.kind) {
                    result.has_opaque_write = true;
                }
            }
        }
        if !result.written_places.is_sorted() {
            result.written_places.sort_unstable();
        }
        result.written_places.dedup();
        if !result.has_opaque_write {
            expand_aliased_written_places(&result.aliases, &mut result.written_places);
        }
        if !result.written_slots.is_sorted() {
            result.written_slots.sort_unstable();
        }
        result.written_slots.dedup();
        result
    }

    fn aliases_place(&self, written: PlaceId, root: PlaceId) -> bool {
        self.aliases.binary_search(&(written, root)).is_ok()
    }
}

fn expand_aliased_written_places(
    aliases: &[(PlaceId, PlaceId)],
    written_places: &mut Vec<PlaceId>,
) {
    if aliases.is_empty() || written_places.is_empty() {
        return;
    }
    let mut extra = Vec::new();
    loop {
        extra.clear();
        for &(access_place, root_place) in aliases {
            let access_written = written_places.binary_search(&access_place).is_ok();
            let root_written = written_places.binary_search(&root_place).is_ok();
            if access_written && !root_written {
                extra.push(root_place);
            } else if root_written && !access_written {
                extra.push(access_place);
            }
        }
        if extra.is_empty() {
            break;
        }
        written_places.extend(extra.iter().copied());
        written_places.sort_unstable();
        written_places.dedup();
    }
}

impl DescriptorMutability {
    fn record_instruction(
        &mut self,
        inst: &SelectedInstruction,
        all_accesses: &[SelectedMemoryAccess],
        indices: &[u32],
    ) {
        if is_non_writing_instruction(inst.kind) {
            return;
        }
        if is_internal_omega_call(inst.kind) {
            self.has_any_call = true;
            return;
        }
        if !is_plain_store_with_explicit_writes(inst.kind, all_accesses, indices) {
            self.has_opaque_write = true;
            if inst.kind.call_target().is_some()
                || matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            {
                self.has_any_call = true;
            }
            return;
        }
        for &idx in indices {
            let access = &all_accesses[idx as usize];
            match access.role {
                SelectedMemoryAccessRole::WriteByteSpan { .. }
                    if matches!(inst.kind, SelectedInstructionKind::Store { .. }) => {}
                SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                SelectedMemoryAccessRole::WritePlace => {
                    self.written_places.push(access.place);
                }
                SelectedMemoryAccessRole::WriteLocal { slot } => {
                    // Writing to a function-local stack slot can only mutate
                    // that slot, never a caller-owned `StructuralParameter`
                    // descriptor (`slot_opt == None`).
                    self.written_slots.push(slot);
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::WriteBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. } => {
                    self.has_opaque_write = true;
                }
            }
        }
    }

    fn is_function_immutable(&self, place: PlaceId, slot_opt: Option<LocalStorageSlotId>) -> bool {
        if self.has_opaque_write || self.written_places.binary_search(&place).is_ok() {
            return false;
        }
        match slot_opt {
            None => true,
            Some(slot) => !self.has_any_call && self.written_slots.binary_search(&slot).is_err(),
        }
    }
}

fn is_internal_omega_call(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | SelectedInstructionKind::TailCall { .. }
            | SelectedInstructionKind::InvokeNoNormal { .. }
    )
}

fn is_plain_store_instruction(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::Store { .. }
            | SelectedInstructionKind::Store64 { .. }
            | SelectedInstructionKind::Store8Frame { .. }
            | SelectedInstructionKind::Store16Frame { .. }
            | SelectedInstructionKind::Store32Frame { .. }
            | SelectedInstructionKind::PackedStore128Frame { .. }
            | SelectedInstructionKind::StoreIndexed { .. }
            | SelectedInstructionKind::PackedStore32Indexed
            | SelectedInstructionKind::PackedStore128Indexed { .. }
            | SelectedInstructionKind::PackedStore256Indexed { .. }
            | SelectedInstructionKind::PackedStore64Indexed { .. }
            | SelectedInstructionKind::StoreEncodedScalar
            | SelectedInstructionKind::StorePacked { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::ZeroBytes
    )
}

fn is_packed_memory_write_instruction(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::PackedAddI16x8
            | SelectedInstructionKind::PackedSubI16x8
            | SelectedInstructionKind::PackedShuffleI16x8 { .. }
            | SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
            | SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | SelectedInstructionKind::PackedWidenU8x4ToI16x8
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating
            | SelectedInstructionKind::PackedAddU8x16
            | SelectedInstructionKind::PackedMinI16x8
            | SelectedInstructionKind::PackedCmpGtI16x8
            | SelectedInstructionKind::PackedBitAndI16x8
            | SelectedInstructionKind::PackedBitAndNotI16x8
            | SelectedInstructionKind::PackedAddU32x4
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | SelectedInstructionKind::PackedBitXorU64x2
            | SelectedInstructionKind::PackedClmulStepU64x2
            | SelectedInstructionKind::PackedAddF32x4
            | SelectedInstructionKind::PackedSubF32x4
            | SelectedInstructionKind::PackedMulF32x4
            | SelectedInstructionKind::PackedFmaF32x4
            | SelectedInstructionKind::PackedFmaF64x2
            | SelectedInstructionKind::PackedTableLookup2U8x16
            | SelectedInstructionKind::PackedAbsDiffI16x8
            | SelectedInstructionKind::PackedMulI16x8
            | SelectedInstructionKind::PackedTblU8x16
            | SelectedInstructionKind::PackedBitOrU8x16
            | SelectedInstructionKind::PackedCmpEqU8x16
            | SelectedInstructionKind::PackedCmpGtI8x16
            | SelectedInstructionKind::PackedBitAndU8x16
            | SelectedInstructionKind::PackedMovemaskU8x16
            | SelectedInstructionKind::PackedMovemaskU32x4
            | SelectedInstructionKind::PackedMovemaskU64x2
            | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
            | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
            | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
            | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShuffleU32x4 { .. }
            | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedBitAndU32x4
            | SelectedInstructionKind::PackedBitAndNotU32x4
            | SelectedInstructionKind::PackedBitXorU32x4
            | SelectedInstructionKind::PackedBitOrU32x4
            | SelectedInstructionKind::PackedSubU8x16
            | SelectedInstructionKind::PackedMinU8x16
            | SelectedInstructionKind::PackedMaxU8x16
            | SelectedInstructionKind::PackedCmpEqU32x4
            | SelectedInstructionKind::PackedCmpGtI32x4
            | SelectedInstructionKind::PackedDivF32x4
            | SelectedInstructionKind::PackedAddF64x2
            | SelectedInstructionKind::PackedSubF64x2
            | SelectedInstructionKind::PackedMulF64x2
            | SelectedInstructionKind::PackedDivF64x2
            | SelectedInstructionKind::PackedMinF32x4
            | SelectedInstructionKind::PackedMaxF32x4
            | SelectedInstructionKind::PackedMinF64x2
            | SelectedInstructionKind::PackedMaxF64x2
            | SelectedInstructionKind::PackedNegF32x4
            | SelectedInstructionKind::PackedBitSelectF32x4
            | SelectedInstructionKind::PackedCmpEqF32x4
            | SelectedInstructionKind::PackedCmpLtF32x4
            | SelectedInstructionKind::PackedCmpLeF32x4
            | SelectedInstructionKind::PackedCmpEqF64x2
            | SelectedInstructionKind::PackedCmpLtF64x2
            | SelectedInstructionKind::PackedCmpLeF64x2
            | SelectedInstructionKind::PackedMulHighI16x8
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
            | SelectedInstructionKind::PackedAddU64x2
            | SelectedInstructionKind::PackedSubU64x2
            | SelectedInstructionKind::PackedMaxI16x8
            | SelectedInstructionKind::PackedCmpEqI16x8
            | SelectedInstructionKind::PackedSaturatingAddU8x16
            | SelectedInstructionKind::PackedSaturatingSubU8x16
            | SelectedInstructionKind::PackedSaturatingAddI8x16
            | SelectedInstructionKind::PackedSaturatingSubI8x16
            | SelectedInstructionKind::PackedSaturatingAddI16x8
            | SelectedInstructionKind::PackedSaturatingSubI16x8
            | SelectedInstructionKind::PackedSaturatingAddU16x8
            | SelectedInstructionKind::PackedSaturatingSubU16x8
            | SelectedInstructionKind::PackedMinI8x16
            | SelectedInstructionKind::PackedMaxI8x16
            | SelectedInstructionKind::PackedMinU16x8
            | SelectedInstructionKind::PackedMaxU16x8
            | SelectedInstructionKind::PackedMinI32x4
            | SelectedInstructionKind::PackedMaxI32x4
            | SelectedInstructionKind::PackedMinU32x4
            | SelectedInstructionKind::PackedMaxU32x4
            | SelectedInstructionKind::PackedAvgU8x16
            | SelectedInstructionKind::PackedAvgU16x8
            | SelectedInstructionKind::PackedMulHighU16x8
            | SelectedInstructionKind::PackedMulAddWordsToI32x4
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
            | SelectedInstructionKind::PackedCmpEqU64x2
            | SelectedInstructionKind::PackedCmpGtI64x2
            | SelectedInstructionKind::PackedMulI32x4
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedWidenI16x4ToI32x4
            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating
            | SelectedInstructionKind::PackedSubI32x4
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
            | SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8
            | SelectedInstructionKind::PackedConcatU8x8
            | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating
            | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
            | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
            | SelectedInstructionKind::PackedAbsI16x8
            | SelectedInstructionKind::PackedAbsI8x16
            | SelectedInstructionKind::PackedAbsI32x4
            | SelectedInstructionKind::PackedSqrtF32x4
            | SelectedInstructionKind::PackedSqrtF64x2
            | SelectedInstructionKind::PackedConvertI32x4ToF32x4
            | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
            | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
    )
}

fn is_explicit_write_memory_role(role: &SelectedMemoryAccessRole) -> bool {
    matches!(
        role,
        SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::WriteLocal { .. }
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::WriteBackingSpan
    )
}

fn is_plain_store_with_explicit_writes(
    kind: SelectedInstructionKind,
    all_accesses: &[SelectedMemoryAccess],
    indices: &[u32],
) -> bool {
    if indices.is_empty() {
        return false;
    }
    if is_plain_store_instruction(kind)
        || matches!(
            kind,
            SelectedInstructionKind::CopyBytes | SelectedInstructionKind::StreamingCopy
        )
        || is_packed_memory_write_instruction(kind)
    {
        return indices
            .iter()
            .any(|&idx| is_explicit_write_memory_role(&all_accesses[idx as usize].role));
    }
    false
}

#[derive(Clone)]
struct HoistCandidate {
    already_in_entry: bool,
    distinct_blocks: usize,
    last_block_idx: Option<usize>,
    in_loop: bool,
    constraint: register_model::RegisterConstraintKey,
    dst_vreg: VirtualRegister,
}

fn hoist_entry_parameter_descriptor_loads(
    function: &mut SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    cfg: &CfgDominators,
    mutability: &DescriptorMutability,
) -> Vec<VirtualRegisterId> {
    let Some(entry_idx) = cfg.entry_idx else {
        return Vec::new();
    };
    if cfg.entry_has_preds {
        return Vec::new();
    }

    // Collect immutable entry `StructuralParameter` borrowed view descriptors.
    let mut entry_params: Vec<(PlaceId, VirtualRegisterId)> = Vec::new();
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = vreg.origin
            && view_places.binary_search(&place).is_ok()
            && usage.is_ssa_value(vreg.id)
            && mutability.is_function_immutable(place, None)
            && !entry_params.iter().any(|&(p, _)| p == place)
        {
            entry_params.push((place, vreg.id));
        }
    }
    if entry_params.is_empty() {
        return Vec::new();
    }
    if entry_params.len() > 1 && !entry_params.is_sorted_by_key(|&(place, _)| place) {
        entry_params.sort_unstable_by_key(|&(place, _)| place);
    }

    // Parallel table indexed by `(param_idx * 2 + word_slot)` where `word_slot` is 0 for offset 0 and 1 for offset 8.
    let mut candidates: Vec<Option<HoistCandidate>> = vec![None; entry_params.len() * 2];
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let is_entry = block_idx == entry_idx;
        let is_loop = cfg.in_loop[block_idx];
        for inst in &block.instructions {
            if let SelectedInstructionKind::Load64 {
                byte_offset: offset @ (0 | 8),
            } = inst.kind
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
            {
                let base = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                if !is_entry_fixed(function, dst)
                    && usage.is_ssa_value(dst)
                    && !usage.has_tied_use(dst)
                    && !usage.has_fixed_operand(dst)
                    && usage.uses_of(dst) > 0
                    && let Some((place, None)) = base_view.get(base.0 as usize).copied().flatten()
                    && let Ok(param_idx) = entry_params.binary_search_by_key(&place, |&(p, _)| p)
                    && is_any_view_descriptor_read(
                        &function.memory_accesses,
                        inst_accesses.of(inst.id),
                        view_places,
                        offset,
                    )
                    && let Some(dst_vreg) = function.virtual_registers.get(dst.0 as usize)
                {
                    let word_slot = usize::from(offset == 8);
                    let slot_idx = param_idx * 2 + word_slot;
                    let entry = candidates[slot_idx].get_or_insert_with(|| HoistCandidate {
                        already_in_entry: false,
                        distinct_blocks: 0,
                        last_block_idx: None,
                        in_loop: false,
                        constraint: inst.constraint,
                        dst_vreg: dst_vreg.clone(),
                    });
                    if is_entry {
                        entry.already_in_entry = true;
                    }
                    if entry.last_block_idx != Some(block_idx) {
                        entry.distinct_blocks += 1;
                        entry.last_block_idx = Some(block_idx);
                    }
                    entry.in_loop |= is_loop;
                }
            }
        }
    }

    let mut to_hoist: Vec<(PlaceId, u32, VirtualRegisterId, HoistCandidate)> = Vec::new();
    for (param_idx, &(place, param_reg)) in entry_params.iter().enumerate() {
        for (word_slot, offset) in [(0usize, 0u32), (1usize, 8u32)] {
            if let Some(candidate) = candidates[param_idx * 2 + word_slot].take()
                && !candidate.already_in_entry
                && (candidate.in_loop || candidate.distinct_blocks >= 2)
            {
                to_hoist.push((place, offset, param_reg, candidate));
            }
        }
    }
    if to_hoist.is_empty() {
        return Vec::new();
    }

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let entry_block_id = function.blocks[entry_idx].id;
    let entry_source_block = function.blocks[entry_idx].source_block();
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let mut hoisted_insts = Vec::with_capacity(to_hoist.len());
    let mut hoisted_vregs = Vec::with_capacity(to_hoist.len());

    for (place, offset, param_reg, candidate) in to_hoist {
        let Some(param_vreg) = contracts.virtual_registers.get(param_reg.0 as usize) else {
            continue;
        };
        let param_class = param_vreg.class;
        let Ok(vreg_idx) = u32::try_from(contracts.virtual_registers.len()) else {
            break;
        };
        let inst_id = SelectedInstructionId(next_inst_id);
        let Some(next_id) = next_inst_id.checked_add(1) else {
            break;
        };
        next_inst_id = next_id;

        let hoisted_reg = VirtualRegisterId(vreg_idx);
        contracts.virtual_registers.push(VirtualRegister {
            id: hoisted_reg,
            scalar_type: candidate.dst_vreg.scalar_type,
            class: candidate.dst_vreg.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        hoisted_insts.push(SelectedInstruction {
            id: inst_id,
            kind: SelectedInstructionKind::Load64 {
                byte_offset: offset,
            },
            constraint: candidate.constraint,
            operands: (vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: param_reg,
                    class: param_class,
                    access: RegisterOperandAccess::Use,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: hoisted_reg,
                    class: candidate.dst_vreg.class,
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        });
        contracts.memory_accesses.push(SelectedMemoryAccess {
            instruction: inst_id,
            origin: SelectedMemoryAccessOrigin::Block(entry_source_block),
            place,
            byte_offset: offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
        hoisted_vregs.push(hoisted_reg);
    }

    if hoisted_insts.is_empty() {
        return Vec::new();
    }

    let shift = hoisted_insts.len() as u32;
    for settlement in &mut contracts.boundary_settlements {
        if settlement.block == entry_block_id {
            settlement.instruction_index = settlement.instruction_index.saturating_add(shift);
        }
    }
    let entry_block = &mut function.blocks[entry_idx];
    hoisted_insts.append(&mut entry_block.instructions);
    entry_block.instructions = hoisted_insts;
    hoisted_vregs
}

fn reuse_in_dom_tree(
    block_idx: usize,
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    cfg: &CfgDominators,
    mutability: &DescriptorMutability,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    is_hoisted_vreg: &[bool],
    exact_arithmetic_operands: &[bool],
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    visited: &mut [bool],
    substitutions: &mut Vec<Option<VirtualRegisterId>>,
    any_substituted: &mut bool,
) {
    visited[block_idx] = true;
    reuse_in_block(
        block_idx,
        function,
        inst_accesses,
        usage,
        base_view,
        view_places,
        mutability,
        foreign_call_ops,
        is_hoisted_vreg,
        exact_arithmetic_operands,
        available_words,
        substitutions,
        any_substituted,
    );

    let children = cfg.dom_children(block_idx);
    if children.is_empty() {
        return;
    }

    // Only function-wide immutable descriptor words survive across arbitrary
    // CFG paths between a dominator and its dominated children.
    available_words
        .retain(|&((place, slot_opt, _), _)| mutability.is_function_immutable(place, slot_opt));

    if children.len() == 1 {
        reuse_in_dom_tree(
            children[0] as usize,
            function,
            inst_accesses,
            usage,
            base_view,
            view_places,
            cfg,
            mutability,
            foreign_call_ops,
            is_hoisted_vreg,
            exact_arithmetic_operands,
            available_words,
            visited,
            substitutions,
            any_substituted,
        );
        return;
    }

    let propagated = std::mem::take(available_words);
    let mut child_available = Vec::with_capacity(propagated.len());
    for &child_idx in children {
        child_available.clear();
        child_available.extend_from_slice(&propagated);
        reuse_in_dom_tree(
            child_idx as usize,
            function,
            inst_accesses,
            usage,
            base_view,
            view_places,
            cfg,
            mutability,
            foreign_call_ops,
            is_hoisted_vreg,
            exact_arithmetic_operands,
            &mut child_available,
            visited,
            substitutions,
            any_substituted,
        );
    }
    *available_words = propagated;
}

fn reuse_in_block(
    block_idx: usize,
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    mutability: &DescriptorMutability,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    is_hoisted_vreg: &[bool],
    exact_arithmetic_operands: &[bool],
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    substitutions: &mut Vec<Option<VirtualRegisterId>>,
    any_substituted: &mut bool,
) {
    let block = &function.blocks[block_idx];
    for inst in &block.instructions {
        if let SelectedInstructionKind::Load64 {
            byte_offset: offset @ (0 | 8),
        } = inst.kind
            && inst.clobbers.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && inst.operands[0].fixed_view.is_none()
            && inst.operands[1].fixed_view.is_none()
            && inst.operands[0].tied_to.is_none()
            && inst.operands[1].tied_to.is_none()
            && !inst.operands[0].early_clobber
            && !inst.operands[1].early_clobber
        {
            let base = inst.operands[0].virtual_register;
            let dst = inst.operands[1].virtual_register;
            let hoisted = is_hoisted_vreg
                .get(dst.0 as usize)
                .copied()
                .unwrap_or(false);
            if !is_entry_fixed(function, dst)
                && usage.is_ssa_value(dst)
                && !usage.has_tied_use(dst)
                && !usage.has_fixed_operand(dst)
                && (usage.uses_of(dst) > 0 || hoisted)
                && let Some((place, slot_opt)) = base_view.get(base.0 as usize).copied().flatten()
                && is_any_view_descriptor_read(
                    &function.memory_accesses,
                    inst_accesses.of(inst.id),
                    view_places,
                    offset,
                )
            {
                let key = (place, slot_opt, offset);
                if let Some(word_pos) = available_words.iter().position(|&(k, _)| k == key) {
                    let existing = available_words[word_pos].1;
                    if same_register_class(function, existing, dst)
                        && !inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                        && preserves_exact_arithmetic_provenance(
                            function,
                            exact_arithmetic_operands,
                            dst,
                            existing,
                        )
                    {
                        if substitutions.is_empty() {
                            substitutions.resize(function.virtual_registers.len(), None);
                        }
                        substitutions[dst.0 as usize] = Some(existing);
                        *any_substituted = true;
                    } else {
                        available_words[word_pos].1 = dst;
                    }
                } else {
                    available_words.push((key, dst));
                }
            }
            continue;
        }

        if !available_words.is_empty() {
            invalidate_available_for_instruction(
                inst,
                &function.memory_accesses,
                inst_accesses.of(inst.id),
                mutability,
                available_words,
            );
        }
    }
}

#[derive(Clone, Copy)]
enum StructuralTypeDeclarationIndex<'a> {
    SortedUnique(&'a [terminal_psi::StructuralTypeDeclaration]),
    Indexed {
        sorted: &'a [&'a terminal_psi::StructuralTypeDeclaration],
        raw: &'a [terminal_psi::StructuralTypeDeclaration],
    },
}

struct StructuralTypeDeclarationTable<'a> {
    raw: &'a [terminal_psi::StructuralTypeDeclaration],
    sorted: Vec<&'a terminal_psi::StructuralTypeDeclaration>,
}

impl<'a> StructuralTypeDeclarationTable<'a> {
    fn new(raw: &'a [terminal_psi::StructuralTypeDeclaration]) -> Self {
        let strictly_sorted = raw.windows(2).all(|pair| pair[0].id < pair[1].id);
        let sorted = if strictly_sorted {
            Vec::new()
        } else {
            let mut entries: Vec<&'a terminal_psi::StructuralTypeDeclaration> =
                raw.iter().collect();
            entries.sort_by_key(|row| row.id);
            entries
        };
        Self { raw, sorted }
    }

    fn as_lookup(&self) -> StructuralTypeDeclarationIndex<'_> {
        if self.sorted.is_empty() {
            StructuralTypeDeclarationIndex::SortedUnique(self.raw)
        } else {
            StructuralTypeDeclarationIndex::Indexed {
                sorted: &self.sorted,
                raw: self.raw,
            }
        }
    }
}

impl<'a> terminal_semantics::StructuralDeclarations<'a> for StructuralTypeDeclarationIndex<'a> {
    fn find_declaration(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        match *self {
            Self::SortedUnique(rows) => rows
                .binary_search_by_key(&id, |row| row.id)
                .ok()
                .map(|row_index| &rows[row_index]),
            Self::Indexed { sorted, .. } => {
                let start = sorted.partition_point(|row| row.id < id);
                sorted.get(start).copied().filter(|row| row.id == id)
            }
        }
    }

    fn any_with_id(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
        predicate: impl Fn(&terminal_psi::StructuralTypeDeclaration) -> bool,
    ) -> bool {
        match *self {
            Self::SortedUnique(rows) => rows
                .binary_search_by_key(&id, |row| row.id)
                .ok()
                .is_some_and(|row_index| predicate(&rows[row_index])),
            Self::Indexed { sorted, .. } => {
                let start = sorted.partition_point(|row| row.id < id);
                sorted[start..]
                    .iter()
                    .take_while(|row| row.id == id)
                    .any(|row| predicate(row))
            }
        }
    }

    fn unique(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        match *self {
            Self::SortedUnique(rows) => rows
                .binary_search_by_key(&id, |row| row.id)
                .ok()
                .map(|row_index| &rows[row_index]),
            Self::Indexed { sorted, .. } => {
                let start = sorted.partition_point(|row| row.id < id);
                let first = sorted.get(start).copied().filter(|row| row.id == id)?;
                if sorted.get(start + 1).is_some_and(|row| row.id == id) {
                    return None;
                }
                Some(first)
            }
        }
    }

    fn representation_view(
        &self,
        view: semantic_vocabulary::StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        let declaration = self.unique(view)?;
        terminal_psi::types::representation_views::declaration(
            std::iter::once(declaration),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        let carrier = self.unique(field.inline_carrier?)?;
        terminal_semantics::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        if let terminal_psi::StructuralFieldType::Structural(id) = field_type {
            return self.unique(*id);
        }
        match *self {
            Self::SortedUnique(rows) => field_type.leaf_declaration(rows.iter()),
            Self::Indexed { raw, .. } => field_type.leaf_declaration(raw.iter()),
        }
    }
}

fn fill_borrowed_view_places(
    function: &SelectedFunction,
    structural: Option<&legalized_operations::LegalizedStructuralContract>,
    places: &mut Vec<PlaceId>,
    borrowed_descriptor_types: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) {
    places.clear();
    borrowed_descriptor_types.clear();
    let Some(structural) = structural else {
        return;
    };
    let types = &structural.structural_types;
    let type_table = StructuralTypeDeclarationTable::new(types);
    let type_lookup = type_table.as_lookup();
    for decl in types {
        if matches!(
            decl.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                | StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                }
        ) {
            borrowed_descriptor_types.push(decl.id);
        }
    }
    if !borrowed_descriptor_types.is_sorted() {
        borrowed_descriptor_types.sort_unstable();
    }

    for param in &structural.parameters {
        if terminal_semantics::descriptor_parameter_access(&param.semantic, type_lookup).is_some() {
            places.push(param.semantic.place);
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for param in params.iter() {
            if terminal_semantics::descriptor_parameter_access(param, type_lookup).is_some() {
                places.push(param.place);
            }
        }
    }
    if !borrowed_descriptor_types.is_empty() {
        for decl in &structural.structural_places {
            match decl.kind {
                StructuralPlaceKind::OperationResult {
                    structural_type, ..
                }
                | StructuralPlaceKind::ByteSequenceLiteral {
                    structural_type, ..
                } if borrowed_descriptor_types
                    .binary_search(&structural_type)
                    .is_ok() =>
                {
                    places.push(decl.id);
                }
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::BlockParameter { .. }
                | StructuralPlaceKind::Result
                | StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
            }
        }
    }
    if !places.is_sorted() {
        places.sort_unstable();
    }
    places.dedup();
}

pub(super) struct InstructionAccessIndex {
    offsets: Vec<u32>,
    access_indices: Vec<u32>,
}

impl InstructionAccessIndex {
    fn new(function: &SelectedFunction) -> Self {
        let mut index = Self {
            offsets: Vec::new(),
            access_indices: Vec::new(),
        };
        index.rebuild(function);
        index
    }

    fn rebuild(&mut self, function: &SelectedFunction) {
        if function.memory_accesses.is_empty() {
            self.offsets.clear();
            self.access_indices.clear();
            return;
        }
        assert!(
            function.memory_accesses.len() <= u32::MAX as usize,
            "instruction memory accesses exceeded u32 index range"
        );
        let max_id = function
            .memory_accesses
            .iter()
            .map(|a| a.instruction.0 as usize + 1)
            .max()
            .unwrap_or(0);
        // Count into offsets[1..=max_id], prefix-sum in place, scatter with
        // offsets[0..max_id] as write cursors, then shift right by one.
        self.offsets.clear();
        self.offsets.resize(max_id + 1, 0);
        for access in &function.memory_accesses {
            self.offsets[access.instruction.0 as usize + 1] += 1;
        }
        for i in 0..max_id {
            self.offsets[i + 1] += self.offsets[i];
        }
        let total = self.offsets[max_id] as usize;
        self.access_indices.clear();
        self.access_indices.resize(total, 0);
        for (access_idx, access) in function.memory_accesses.iter().enumerate() {
            let idx = access.instruction.0 as usize;
            let pos = self.offsets[idx] as usize;
            self.access_indices[pos] = access_idx as u32;
            self.offsets[idx] = (pos + 1) as u32;
        }
        self.offsets.copy_within(0..max_id, 1);
        self.offsets[0] = 0;
    }

    fn of(&self, id: SelectedInstructionId) -> &[u32] {
        let idx = id.0 as usize;
        if idx + 1 >= self.offsets.len() {
            return &[];
        }
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        &self.access_indices[start..end]
    }
}

fn compute_base_views(
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    view_places: &[PlaceId],
) -> Vec<Option<(PlaceId, Option<LocalStorageSlotId>)>> {
    let vreg_count = function.virtual_registers.len();
    let mut base_view: Vec<Option<(PlaceId, Option<LocalStorageSlotId>)>> = vec![None; vreg_count];

    // Seed entry structural parameters pointing to borrowed view descriptors.
    let mut any_seeded = false;
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = vreg.origin
            && view_places.binary_search(&place).is_ok()
            && usage.is_ssa_value(vreg.id)
            && let Some(slot) = base_view.get_mut(vreg.id.0 as usize)
        {
            *slot = Some((place, None));
            any_seeded = true;
        }
    }

    // Seed SSA FrameAddress definitions and collect SSA CopyI64 edges.
    let mut copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut edge_bindings: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                } if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && !inst.operands[0].early_clobber =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst)
                        && let Some(place) = address_local_view_place(
                            &function.memory_accesses,
                            inst_accesses.of(inst.id),
                            slot,
                            view_places,
                        )
                        && let Some(entry) = base_view.get_mut(dst.0 as usize)
                    {
                        *entry = Some((place, Some(slot)));
                        any_seeded = true;
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty()
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) && !usage.has_use_def(src) {
                        copy_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && usage.is_edge_only_parameter(parameter)
                {
                    edge_bindings.push((parameter, argument));
                }
            }
        }
    }
    if !any_seeded || (copy_edges.is_empty() && edge_bindings.is_empty()) {
        return base_view;
    }
    let vreg_count = base_view.len();
    if vreg_count > u32::MAX as usize
        || copy_edges.len() > u32::MAX as usize
        || edge_bindings.len() > u32::MAX as usize
    {
        return base_view;
    }

    // Outgoing CSR over SSA `CopyI64` edges keyed by `src` (built in place without a cursor Vec).
    let (copy_offsets, copy_targets) = if copy_edges.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let mut copy_offsets = vec![0u32; vreg_count + 1];
        for &(src, dst) in &copy_edges {
            let src_idx = src.0 as usize;
            let dst_idx = dst.0 as usize;
            if src_idx < vreg_count && dst_idx < vreg_count {
                copy_offsets[src_idx + 1] += 1;
            }
        }
        for vreg_index in 0..vreg_count {
            copy_offsets[vreg_index + 1] += copy_offsets[vreg_index];
        }
        let mut copy_targets = vec![0u32; copy_offsets[vreg_count] as usize];
        for &(src, dst) in &copy_edges {
            let src_idx = src.0 as usize;
            let dst_idx = dst.0 as usize;
            if src_idx < vreg_count && dst_idx < vreg_count {
                let slot = copy_offsets[src_idx] as usize;
                copy_targets[slot] = dst.0;
                copy_offsets[src_idx] += 1;
            }
        }
        copy_offsets.copy_within(0..vreg_count, 1);
        copy_offsets[0] = 0;
        (copy_offsets, copy_targets)
    };

    // Argument-to-parameter readiness CSR over distinct non-self `(param, arg)` bindings
    // (built in place without an auxiliary cursor Vec).
    let mut param_vregs: Vec<u32> = Vec::new();
    let mut param_remaining: Vec<u32> = Vec::new();
    let (arg_offsets, arg_watchers) = if edge_bindings.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        edge_bindings.retain(|&(param, arg)| param != arg);
        if edge_bindings.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            if !edge_bindings.is_sorted() {
                edge_bindings.sort_unstable();
            }
            edge_bindings.dedup();
            let mut arg_offsets = vec![0u32; vreg_count + 1];
            let mut arg_watch_pairs: Vec<(u32, u32)> = Vec::with_capacity(edge_bindings.len());
            for chunk in edge_bindings.chunk_by(|a, b| a.0 == b.0) {
                let param_u32 = chunk[0].0.0;
                let param_idx = param_u32 as usize;
                if param_idx >= vreg_count || base_view[param_idx].is_some() {
                    continue;
                }
                let param_slot = param_vregs.len() as u32;
                param_vregs.push(param_u32);
                param_remaining.push(chunk.len() as u32);
                for &(_, arg) in chunk {
                    let arg_idx = arg.0 as usize;
                    if arg_idx < vreg_count {
                        arg_offsets[arg_idx + 1] += 1;
                        arg_watch_pairs.push((arg.0, param_slot));
                    }
                }
            }
            if arg_watch_pairs.is_empty() {
                (Vec::new(), Vec::new())
            } else {
                for vreg_index in 0..vreg_count {
                    arg_offsets[vreg_index + 1] += arg_offsets[vreg_index];
                }
                let mut arg_watchers = vec![0u32; arg_offsets[vreg_count] as usize];
                for (arg_u32, param_slot) in arg_watch_pairs {
                    let arg_idx = arg_u32 as usize;
                    let slot = arg_offsets[arg_idx] as usize;
                    arg_watchers[slot] = param_slot;
                    arg_offsets[arg_idx] += 1;
                }
                arg_offsets.copy_within(0..vreg_count, 1);
                arg_offsets[0] = 0;
                (arg_offsets, arg_watchers)
            }
        }
    };
    if copy_targets.is_empty() && arg_watchers.is_empty() {
        return base_view;
    }

    // Propagate immutable view bases through SSA copies and uniform block parameters in O(V + C + B).
    let param_count = param_vregs.len();
    let mut param_agreed: Vec<Option<(PlaceId, Option<LocalStorageSlotId>)>> =
        vec![None; param_count];
    let mut param_conflicted = vec![false; param_count];
    let has_outgoing = |idx: usize| -> bool {
        (!copy_offsets.is_empty() && copy_offsets[idx] < copy_offsets[idx + 1])
            || (!arg_offsets.is_empty() && arg_offsets[idx] < arg_offsets[idx + 1])
    };
    let mut worklist: Vec<u32> = Vec::new();
    for (vreg_index, entry) in base_view.iter().enumerate() {
        if entry.is_some() && has_outgoing(vreg_index) {
            worklist.push(vreg_index as u32);
        }
    }
    let mut head = 0usize;
    while head < worklist.len() {
        let src_u32 = worklist[head];
        head += 1;
        let src_index = src_u32 as usize;
        let Some(view) = base_view[src_index] else {
            continue;
        };
        if !copy_offsets.is_empty() {
            let copy_start = copy_offsets[src_index] as usize;
            let copy_end = copy_offsets[src_index + 1] as usize;
            for &dst_u32 in &copy_targets[copy_start..copy_end] {
                let dst_index = dst_u32 as usize;
                if base_view[dst_index].is_none() {
                    base_view[dst_index] = Some(view);
                    if has_outgoing(dst_index) {
                        worklist.push(dst_u32);
                    }
                }
            }
        }
        if !arg_offsets.is_empty() {
            let arg_start = arg_offsets[src_index] as usize;
            let arg_end = arg_offsets[src_index + 1] as usize;
            for &param_slot_u32 in &arg_watchers[arg_start..arg_end] {
                let param_slot = param_slot_u32 as usize;
                let param_u32 = param_vregs[param_slot];
                let param_idx = param_u32 as usize;
                if param_conflicted[param_slot] || base_view[param_idx].is_some() {
                    continue;
                }
                match param_agreed[param_slot] {
                    None => param_agreed[param_slot] = Some(view),
                    Some(prev) if prev == view => {}
                    Some(_) => {
                        param_conflicted[param_slot] = true;
                        continue;
                    }
                }
                param_remaining[param_slot] -= 1;
                if param_remaining[param_slot] == 0 {
                    base_view[param_idx] = Some(view);
                    if has_outgoing(param_idx) {
                        worklist.push(param_u32);
                    }
                }
            }
        }
    }
    base_view
}

const REG_USAGE_USE_DEF: u8 = 1 << 0;
const REG_USAGE_TIED_USE: u8 = 1 << 1;
const REG_USAGE_FIXED_OPERAND: u8 = 1 << 2;

pub(super) struct RegisterUsage {
    defs: Vec<u32>,
    inst_defs: Vec<u32>,
    edge_defs: Vec<u32>,
    uses: Vec<u32>,
    flags: Vec<u8>,
}

impl RegisterUsage {
    fn record_inst(&mut self, operands: &[selected_instructions::SelectedOperand]) {
        for op in operands {
            self.record_op(op);
            if let Some(tied_idx) = op.tied_to
                && let Some(target) = operands
                    .get(tied_idx as usize)
                    .filter(|other| other.operand == tied_idx)
                    .or_else(|| operands.iter().find(|other| other.operand == tied_idx))
            {
                let idx = target.virtual_register.0 as usize;
                if idx < self.flags.len() {
                    self.flags[idx] |= REG_USAGE_TIED_USE;
                }
            }
        }
    }

    fn record_op(&mut self, op: &selected_instructions::SelectedOperand) {
        let idx = op.virtual_register.0 as usize;
        if idx >= self.defs.len() {
            return;
        }
        if op.fixed_view.is_some() {
            self.flags[idx] |= REG_USAGE_FIXED_OPERAND;
        }
        match op.access {
            RegisterOperandAccess::Use => {
                self.uses[idx] = self.uses[idx].saturating_add(1);
            }
            RegisterOperandAccess::Def => {
                self.defs[idx] = self.defs[idx].saturating_add(1);
                self.inst_defs[idx] = self.inst_defs[idx].saturating_add(1);
            }
            RegisterOperandAccess::UseDef => {
                self.defs[idx] = self.defs[idx].saturating_add(1);
                self.inst_defs[idx] = self.inst_defs[idx].saturating_add(1);
                self.uses[idx] = self.uses[idx].saturating_add(1);
                self.flags[idx] |= REG_USAGE_USE_DEF;
            }
        }
    }

    fn new(function: &SelectedFunction) -> Self {
        let mut usage = Self {
            defs: Vec::new(),
            inst_defs: Vec::new(),
            edge_defs: Vec::new(),
            uses: Vec::new(),
            flags: Vec::new(),
        };
        usage.rebuild(function);
        usage
    }

    fn rebuild(&mut self, function: &SelectedFunction) {
        let n = function.virtual_registers.len();
        self.defs.clear();
        self.defs.resize(n, 0);
        self.inst_defs.clear();
        self.inst_defs.resize(n, 0);
        self.edge_defs.clear();
        self.edge_defs.resize(n, 0);
        self.uses.clear();
        self.uses.resize(n, 0);
        self.flags.clear();
        self.flags.resize(n, 0);
        for vreg in &function.virtual_registers {
            let idx = vreg.id.0 as usize;
            if idx < n && (vreg.origin.is_entry_defined() || vreg.entry_fixed_view.is_some()) {
                self.defs[idx] = self.defs[idx].saturating_add(1);
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
                if (register.0 as usize) < n {
                    self.uses[register.0 as usize] =
                        self.uses[register.0 as usize].saturating_add(1);
                }
                if idx < n {
                    self.uses[idx] = self.uses[idx].saturating_add(1);
                }
            }
        }
        for block in &function.blocks {
            for inst in &block.instructions {
                self.record_inst(&inst.operands);
            }
            self.record_inst(&terminator_instruction(&block.terminator).operands);
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if (argument.0 as usize) < n {
                            self.uses[argument.0 as usize] =
                                self.uses[argument.0 as usize].saturating_add(1);
                        }
                        if (parameter.0 as usize) < n {
                            self.defs[parameter.0 as usize] =
                                self.defs[parameter.0 as usize].saturating_add(1);
                            self.edge_defs[parameter.0 as usize] =
                                self.edge_defs[parameter.0 as usize].saturating_add(1);
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        SelectedStructuralTransport::WholeValue { argument, .. }
                            if (argument.0 as usize) < n =>
                        {
                            self.uses[argument.0 as usize] =
                                self.uses[argument.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        }
                        | SelectedStructuralTransport::ScalarReference {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        } if (reg.0 as usize) < n => {
                            self.uses[reg.0 as usize] =
                                self.uses[reg.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Unused
                        | SelectedStructuralTransport::ScalarReference { .. }
                        | SelectedStructuralTransport::WholeValue { .. }
                        | SelectedStructuralTransport::Address { .. } => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                        && (pointer.0 as usize) < n
                    {
                        self.uses[pointer.0 as usize] =
                            self.uses[pointer.0 as usize].saturating_add(1);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if (argument.0 as usize) < n {
                                    self.uses[argument.0 as usize] =
                                        self.uses[argument.0 as usize].saturating_add(1);
                                }
                                if (parameter.0 as usize) < n {
                                    self.defs[parameter.0 as usize] =
                                        self.defs[parameter.0 as usize].saturating_add(1);
                                    self.edge_defs[parameter.0 as usize] =
                                        self.edge_defs[parameter.0 as usize].saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unmaterialized { parameter }
                                if (parameter.0 as usize) < n =>
                            {
                                self.defs[parameter.0 as usize] =
                                    self.defs[parameter.0 as usize].saturating_add(1);
                                self.edge_defs[parameter.0 as usize] =
                                    self.edge_defs[parameter.0 as usize].saturating_add(1);
                            }
                            SelectedCasePayloadTransport::Unmaterialized { .. }
                            | SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }
    }

    fn is_ssa_value(&self, reg: VirtualRegisterId) -> bool {
        let idx = reg.0 as usize;
        idx < self.defs.len() && self.defs[idx] <= 1 && self.flags[idx] & REG_USAGE_USE_DEF == 0
    }

    fn is_edge_only_parameter(&self, reg: VirtualRegisterId) -> bool {
        let idx = reg.0 as usize;
        idx < self.defs.len()
            && self.inst_defs[idx] == 0
            && self.edge_defs[idx] > 0
            && self.edge_defs[idx] == self.defs[idx]
            && self.flags[idx] & REG_USAGE_USE_DEF == 0
    }

    fn has_use_def(&self, reg: VirtualRegisterId) -> bool {
        self.flags
            .get(reg.0 as usize)
            .is_none_or(|&f| f & REG_USAGE_USE_DEF != 0)
    }

    fn has_tied_use(&self, reg: VirtualRegisterId) -> bool {
        self.flags
            .get(reg.0 as usize)
            .is_some_and(|&f| f & REG_USAGE_TIED_USE != 0)
    }

    fn has_fixed_operand(&self, reg: VirtualRegisterId) -> bool {
        self.flags
            .get(reg.0 as usize)
            .is_none_or(|&f| f & REG_USAGE_FIXED_OPERAND != 0)
    }

    fn uses_of(&self, reg: VirtualRegisterId) -> u32 {
        self.uses.get(reg.0 as usize).copied().unwrap_or(0)
    }

    fn decrement_use(&mut self, reg: VirtualRegisterId) {
        if let Some(slot) = self.uses.get_mut(reg.0 as usize) {
            *slot = slot.saturating_sub(1);
        }
    }
}

fn address_local_view_place(
    all_accesses: &[SelectedMemoryAccess],
    indices: &[u32],
    slot: LocalStorageSlotId,
    view_places: &[PlaceId],
) -> Option<PlaceId> {
    let mut found = None;
    for &idx in indices {
        let access = &all_accesses[idx as usize];
        if let SelectedMemoryAccessRole::AddressLocal { slot: s } = access.role
            && s == slot
            && access.byte_offset == 0
            && view_places.binary_search(&access.place).is_ok()
        {
            match found {
                None => found = Some(access.place),
                Some(prev) if prev == access.place => {}
                Some(_) => return None,
            }
        }
    }
    found
}

fn collect_view_aliases(
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
) -> Vec<(PlaceId, PlaceId)> {
    let mut aliases = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::Load64 {
                byte_offset: offset @ (0 | 8),
            } = inst.kind
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && let Some((root_place, _)) = base_view
                    .get(inst.operands[0].virtual_register.0 as usize)
                    .copied()
                    .flatten()
            {
                let indices = inst_accesses.of(inst.id);
                if is_any_view_descriptor_read(
                    &function.memory_accesses,
                    indices,
                    view_places,
                    offset,
                ) {
                    for &idx in indices {
                        let access_place = function.memory_accesses[idx as usize].place;
                        if access_place != root_place {
                            aliases.push((access_place, root_place));
                        }
                    }
                }
            }
        }
    }
    if aliases.len() > 1 {
        if !aliases.is_sorted() {
            aliases.sort_unstable();
        }
        aliases.dedup();
    }
    aliases
}

fn is_any_view_descriptor_read(
    all_accesses: &[SelectedMemoryAccess],
    indices: &[u32],
    view_places: &[PlaceId],
    byte_offset: u32,
) -> bool {
    !indices.is_empty()
        && indices.iter().all(|&idx| {
            let access = &all_accesses[idx as usize];
            matches!(access.role, SelectedMemoryAccessRole::ReadPlace)
                && view_places.binary_search(&access.place).is_ok()
                && access.byte_offset == byte_offset
                && access.byte_count == 8
        })
}

fn is_entry_fixed(function: &SelectedFunction, reg: VirtualRegisterId) -> bool {
    function
        .virtual_registers
        .get(reg.0 as usize)
        .is_some_and(|vreg| vreg.entry_fixed_view.is_some())
}

fn same_register_class(
    function: &SelectedFunction,
    a: VirtualRegisterId,
    b: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(a.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(b.0 as usize) else {
        return false;
    };
    va.class == vb.class
}

fn single_unpinned_def(inst: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let mut found = None;
    for op in &inst.operands {
        if op.early_clobber {
            return None;
        }
        match op.access {
            RegisterOperandAccess::Def => {
                if found.is_some() || op.fixed_view.is_some() || op.tied_to.is_some() {
                    return None;
                }
                found = Some(op.virtual_register);
            }
            RegisterOperandAccess::UseDef => return None,
            RegisterOperandAccess::Use => {}
        }
    }
    found
}

fn is_non_writing_instruction(kind: SelectedInstructionKind) -> bool {
    !kind.may_write_memory()
}

fn invalidate_available_for_instruction(
    inst: &SelectedInstruction,
    all_accesses: &[SelectedMemoryAccess],
    indices: &[u32],
    mutability: &DescriptorMutability,
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
) {
    // Evict any available value whose register is redefined.
    for op in &inst.operands {
        if matches!(
            op.access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        ) {
            available_words.retain(|&(_, reg)| reg != op.virtual_register);
        }
    }
    if available_words.is_empty() || is_non_writing_instruction(inst.kind) {
        return;
    }
    if is_internal_omega_call(inst.kind) {
        // Internal Omega calls cannot mutate a caller-owned borrowed view
        // descriptor parameter (`slot_opt == None`), though we still evict
        // local descriptor slots (`slot_opt == Some(_)`).
        available_words.retain(|&((place, slot_opt, _), _)| {
            slot_opt.is_none() && mutability.is_function_immutable(place, None)
        });
        return;
    }
    if !is_plain_store_with_explicit_writes(inst.kind, all_accesses, indices) {
        available_words.clear();
        return;
    }
    // Plain stores with explicit memory accesses can only overwrite an
    // available descriptor if an access writes to that descriptor's own place
    // or slot. Backing-element writes (`WriteByteSequence`, `WriteElementView`,
    // `WriteIndexed*`) and outgoing argument stores never mutate a descriptor.
    for &idx in indices {
        let access = &all_accesses[idx as usize];
        match access.role {
            SelectedMemoryAccessRole::WriteByteSpan { .. }
                if matches!(inst.kind, SelectedInstructionKind::Store { .. }) => {}
            SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
            SelectedMemoryAccessRole::WritePlace => {
                available_words.retain(|&((place, _, _), _)| {
                    place != access.place && !mutability.aliases_place(access.place, place)
                });
            }
            SelectedMemoryAccessRole::WriteLocal { slot } => {
                available_words.retain(|&((_, slot_opt, _), _)| slot_opt != Some(slot));
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::ReadLocal { .. } => {
                available_words.clear();
                return;
            }
        }
    }
}

fn apply_substitutions(
    function: &mut SelectedFunction,
    substitutions: &[Option<VirtualRegisterId>],
) {
    let subst = |reg: &mut VirtualRegisterId| {
        if let Some(replacement) = substitutions.get(reg.0 as usize).copied().flatten() {
            *reg = replacement;
        }
    };
    for block in function.blocks.iter_mut() {
        for inst in block.instructions.iter_mut() {
            for op in &mut inst.operands {
                if op.access == RegisterOperandAccess::Use {
                    subst(&mut op.virtual_register);
                }
            }
        }
        for op in &mut terminator_instruction_mut(&mut block.terminator).operands {
            if op.access == RegisterOperandAccess::Use {
                subst(&mut op.virtual_register);
            }
        }
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                    subst(argument);
                }
            }
            for binding in &mut successor.structural_bindings {
                match &mut binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => subst(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(register),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(register),
                        ..
                    } => subst(register),
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &mut successor.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = &mut case.source {
                    subst(pointer);
                }
                for payload in &mut case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        &mut payload.transport
                    {
                        subst(argument);
                    }
                }
            }
        }
    }
}

fn terminator_is_pure_transfer(terminator: &selected_instructions::SelectedTerminator) -> bool {
    matches!(
        terminator,
        selected_instructions::SelectedTerminator::Jump { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranch { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchZero { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    )
}

fn terminator_accepts_merged_provenance(
    terminator: &selected_instructions::SelectedTerminator,
) -> bool {
    // An `OperationContinuation` terminator must keep `provenance.edges` and
    // `provenance.work` empty so `validate_transports` accepts the edge.
    matches!(
        terminator,
        selected_instructions::SelectedTerminator::Jump { .. }
            | selected_instructions::SelectedTerminator::Return { .. }
            | selected_instructions::SelectedTerminator::TailCall { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranch { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchZero { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    ) && !crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
        terminator,
    )
    .iter()
    .any(|edge| {
        matches!(
            edge.role,
            selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
        )
    })
}

fn is_obligation_memory_role(role: &SelectedMemoryAccessRole) -> bool {
    match role {
        SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. } => true,
        SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
    }
}

fn has_provenance_to_merge(provenance: &SelectedInstructionProvenance) -> bool {
    !provenance.operations.is_empty()
        || !provenance.values.is_empty()
        || !provenance.work.is_empty()
        || provenance.has_any_obligations()
}

fn merge_provenance_into(
    target: &mut SelectedInstructionProvenance,
    extra: &SelectedInstructionProvenance,
) {
    if !has_provenance_to_merge(extra) {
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
        for &item in &extra.work {
            if let Some(existing) = target.work.iter_mut().find(|w| w.site == item.site) {
                existing.units = existing.units.saturating_add(item.units);
            } else {
                target.work.push(item);
            }
        }
    }
    if !extra.inlined_obligations().is_empty() {
        target.extend_inlined_obligations(extra.inlined_obligations().iter().copied());
    }
}

fn try_stage_merged_provenance(
    slot: &mut Option<SelectedInstructionProvenance>,
    base: &SelectedInstructionProvenance,
    inst: &SelectedInstruction,
) -> bool {
    if !has_provenance_to_merge(&inst.provenance) {
        return true;
    }
    let mut candidate = slot.as_ref().unwrap_or(base).clone();
    merge_provenance_into(&mut candidate, &inst.provenance);
    if !candidate.work_settles_only_claimed_sites() {
        return false;
    }
    *slot = Some(candidate);
    true
}

fn can_move_provenance_between(
    block: &selected_instructions::SelectedBlock,
    settlements: &[selected_instructions::SelectedBoundarySettlement],
    src_pos: usize,
    dst_pos: usize,
    has_work: bool,
    has_obl: bool,
) -> bool {
    let has_work_or_obl = has_work || has_obl;
    if !settlements.is_empty() {
        let (lo_s, hi_s) = if src_pos <= dst_pos {
            (src_pos + 1, dst_pos)
        } else {
            (dst_pos, src_pos)
        };
        if settlements.iter().any(|s| {
            if s.block != block.id {
                return false;
            }
            let idx = s.instruction_index as usize;
            idx == src_pos || (has_work_or_obl && idx >= lo_s && idx <= hi_s)
        }) {
            return false;
        }
    }
    if !has_work_or_obl || src_pos == dst_pos {
        return true;
    }
    let range = if src_pos < dst_pos {
        (src_pos + 1)..dst_pos
    } else {
        dst_pos..src_pos
    };
    // Within a straight-line basic block with no intervening calls, barriers,
    // traps, or boundary settlements, moving static obligation/work provenance
    // across total non-call instructions is observationally equivalent.
    for mid in &block.instructions[range] {
        if mid.kind.is_call_or_barrier() || mid.kind.effect().may_trap {
            return false;
        }
    }
    true
}

fn flush_merged_terminator_provenance(
    function: &mut SelectedFunction,
    merged_term_prov: Vec<Option<SelectedInstructionProvenance>>,
) {
    for (block_idx, prov_opt) in merged_term_prov.into_iter().enumerate() {
        if let Some(prov) = prov_opt {
            terminator_instruction_mut(&mut function.blocks[block_idx].terminator).provenance =
                prov;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PureExpr {
    // Dominator-tree pure integer/address expressions (cleared at calls/clobbers):
    AddI64(VirtualRegisterId, VirtualRegisterId),
    AddShiftedLeftI64(VirtualRegisterId, VirtualRegisterId, u8),
    ShiftedAluI64(
        selected_instructions::ShiftedAluOp,
        selected_instructions::ShiftDirection,
        VirtualRegisterId,
        VirtualRegisterId,
        u8,
    ),
    MultiplyAddI64(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId),
    AddI64Imm(VirtualRegisterId, u64),
    SubI64(VirtualRegisterId, VirtualRegisterId),
    SubI64Imm(VirtualRegisterId, u64),
    MulI64(VirtualRegisterId, VirtualRegisterId),
    ShlImm(VirtualRegisterId, u8),
    ShrUImm(VirtualRegisterId, u8),
    ShrIImm(VirtualRegisterId, u8),
    RorImm(VirtualRegisterId, u8),
    BitAnd(VirtualRegisterId, VirtualRegisterId),
    BitOr(VirtualRegisterId, VirtualRegisterId),
    BitXor(VirtualRegisterId, VirtualRegisterId),
    BitAndMask(VirtualRegisterId, u8),
    BitAndImm(VirtualRegisterId, u64),
    BitOrImm(VirtualRegisterId, u64),
    BitXorImm(VirtualRegisterId, u64),
    ZeroExtendU8(VirtualRegisterId),
    ZeroExtendU16(VirtualRegisterId),
    ZeroExtendU32(VirtualRegisterId),
    SignExtendI8(VirtualRegisterId),
    SignExtendI16(VirtualRegisterId),
    SignExtendI32(VirtualRegisterId),
    // Same-block-only pure expressions (never extend constant live ranges across blocks):
    MaterializeI64(u64),
    PackedFromGpr64ZeroExtend(VirtualRegisterId),
    BitsToFloat64(VirtualRegisterId),
    BitsToFloat32(VirtualRegisterId),
    MaterializeScalarFloatImm(u8, u64),
}

impl PureExpr {
    fn is_same_block_only(self) -> bool {
        matches!(
            self,
            Self::MaterializeI64(_)
                | Self::PackedFromGpr64ZeroExtend(_)
                | Self::BitsToFloat64(_)
                | Self::BitsToFloat32(_)
                | Self::MaterializeScalarFloatImm(_, _)
        )
    }
}

#[derive(Default)]
struct FnvExprHasher(u64);

impl std::hash::Hasher for FnvExprHasher {
    fn finish(&self) -> u64 {
        let mut mixed = self.0;
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed ^= mixed >> 27;
        mixed = mixed.wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        let mut hash = if self.0 == 0 {
            0xcbf2_9ce4_8422_2325
        } else {
            self.0
        };
        for &byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        self.0 = hash;
    }
}

fn hash_pure_expr(expr: PureExpr) -> usize {
    use std::hash::{Hash, Hasher};
    let mut hasher = FnvExprHasher::default();
    expr.hash(&mut hasher);
    hasher.finish() as usize
}

// Scoped map from `PureExpr` to its earliest dominating `VirtualRegisterId`.
// Stays inline/linear up to 16 active entries (zero hash-table allocation),
// promotes to an open-addressed table past 16, and supports O(1) call-barrier
// clearing and scope restoration without cloning `entries`.
#[derive(Default)]
struct ScopedPureExprMap {
    entries: Vec<(PureExpr, VirtualRegisterId)>, // Append-only scope stack; entries before `active_start` are hidden by a call barrier.
    active_start: usize, // First index in `entries` visible in the current call-free segment.
    slots: Vec<u32>, // Open-addressed hash table into `entries` (empty while inline; `u32::MAX` = empty slot).
    active_unique_count: usize, // Distinct keys currently indexed in `slots`; drives the 70% load-factor rehash.
}

impl ScopedPureExprMap {
    const INLINE_LIMIT: usize = 16;

    fn is_empty(&self) -> bool {
        self.entries.len() == self.active_start
    }

    fn checkpoint(&self) -> (usize, usize) {
        (self.entries.len(), self.active_start)
    }

    fn clear_scope(&mut self) {
        self.active_start = self.entries.len();
        self.slots.clear();
        self.active_unique_count = 0;
    }

    fn clear_all(&mut self) {
        self.entries.clear();
        self.active_start = 0;
        self.slots.clear();
        self.active_unique_count = 0;
    }

    fn rebuild_slots(&mut self) {
        let active_len = self.entries.len() - self.active_start;
        let capacity = (active_len * 2).next_power_of_two().max(32);
        self.slots.clear();
        self.slots.resize(capacity, u32::MAX);
        self.active_unique_count = 0;
        let mask = capacity - 1;
        for entry_index in self.active_start..self.entries.len() {
            let expr = self.entries[entry_index].0;
            let mut pos = hash_pure_expr(expr) & mask;
            loop {
                let existing = self.slots[pos];
                if existing == u32::MAX {
                    self.slots[pos] = entry_index as u32;
                    self.active_unique_count += 1;
                    break;
                }
                if self.entries[existing as usize].0 == expr {
                    break;
                }
                pos = (pos + 1) & mask;
            }
        }
    }

    fn find(&mut self, expr: PureExpr) -> Option<VirtualRegisterId> {
        let active_len = self.entries.len() - self.active_start;
        if active_len == 0 {
            return None;
        }
        if self.slots.is_empty() {
            if active_len <= Self::INLINE_LIMIT {
                return self.entries[self.active_start..]
                    .iter()
                    .find(|&&(key, _)| key == expr)
                    .map(|&(_, reg)| reg);
            }
            self.rebuild_slots();
        }
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expr) & mask;
        while self.slots[pos] != u32::MAX {
            let entry_index = self.slots[pos] as usize;
            if self.entries[entry_index].0 == expr {
                return Some(self.entries[entry_index].1);
            }
            pos = (pos + 1) & mask;
        }
        None
    }

    fn push(&mut self, expr: PureExpr, reg: VirtualRegisterId) {
        let entry_index = self.entries.len();
        self.entries.push((expr, reg));
        if self.slots.is_empty() {
            if self.entries.len() - self.active_start > Self::INLINE_LIMIT {
                self.rebuild_slots();
            }
            return;
        }
        if (self.active_unique_count + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots();
            return;
        }
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expr) & mask;
        loop {
            let existing = self.slots[pos];
            if existing == u32::MAX {
                self.slots[pos] = entry_index as u32;
                self.active_unique_count += 1;
                return;
            }
            if self.entries[existing as usize].0 == expr {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn remove_slot_if_matching(&mut self, expr: PureExpr, target_index: u32) {
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expr) & mask;
        while self.slots[pos] != u32::MAX {
            if self.slots[pos] == target_index {
                self.active_unique_count -= 1;
                let mut hole = pos;
                let mut next = (hole + 1) & mask;
                while self.slots[next] != u32::MAX {
                    let moved_index = self.slots[next];
                    let ideal = hash_pure_expr(self.entries[moved_index as usize].0) & mask;
                    let should_move = if hole < next {
                        ideal <= hole || ideal > next
                    } else {
                        ideal <= hole && ideal > next
                    };
                    if should_move {
                        self.slots[hole] = moved_index;
                        hole = next;
                    }
                    next = (next + 1) & mask;
                }
                self.slots[hole] = u32::MAX;
                return;
            }
            if self.entries[self.slots[pos] as usize].0 == expr {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn restore_scope(&mut self, saved: (usize, usize)) {
        let (saved_len, saved_active_start) = saved;
        if self.active_start == saved_active_start {
            if self.slots.is_empty() {
                self.entries.truncate(saved_len);
            } else {
                while self.entries.len() > saved_len {
                    let popped_index = (self.entries.len() - 1) as u32;
                    let (expr, _) = self.entries.pop().expect("active entry");
                    self.remove_slot_if_matching(expr, popped_index);
                }
            }
        } else {
            self.entries.truncate(saved_len);
            self.active_start = saved_active_start;
            self.slots.clear();
            self.active_unique_count = 0;
        }
    }
}

fn integer_value_u64_bits(value: semantic_vocabulary::IntegerValue) -> Option<u64> {
    match value {
        semantic_vocabulary::IntegerValue::Unsigned(v) => u64::try_from(v).ok(),
        semantic_vocabulary::IntegerValue::Signed(v) => i64::try_from(v).ok().map(|s| s as u64),
    }
}

fn pure_expr_of(
    inst: &SelectedInstruction,
    usage: &RegisterUsage,
    substitutions: &[Option<VirtualRegisterId>],
) -> Option<(PureExpr, VirtualRegisterId)> {
    if !inst.implicit_defs.is_empty() || !inst.implicit_uses.is_empty() {
        return None;
    }
    let ordered =
        |a: VirtualRegisterId, b: VirtualRegisterId| -> (VirtualRegisterId, VirtualRegisterId) {
            if a <= b { (a, b) } else { (b, a) }
        };
    let resolve = |op: &SelectedOperand| -> Option<VirtualRegisterId> {
        if op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_none()
            && op.tied_to.is_none()
            && !op.early_clobber
        {
            let reg = resolve_substitution(op.virtual_register, substitutions);
            if usage.is_ssa_value(reg) || usage.is_edge_only_parameter(reg) {
                Some(reg)
            } else {
                None
            }
        } else {
            None
        }
    };
    let def = |op: &SelectedOperand| -> Option<VirtualRegisterId> {
        if op.access == RegisterOperandAccess::Def
            && op.fixed_view.is_none()
            && op.tied_to.is_none()
            && !op.early_clobber
        {
            Some(op.virtual_register)
        } else {
            None
        }
    };

    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match inst.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            if inst.operands.len() != 1 {
                return None;
            }
            let dst = def(&inst.operands[0])?;
            let bits = integer_value_u64_bits(value)?;
            Some((PureExpr::MaterializeI64(bits), dst))
        }
        SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits } => {
            if inst.operands.len() != 1 {
                return None;
            }
            let dst = def(&inst.operands[0])?;
            let fmt_tag = match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
            };
            Some((PureExpr::MaterializeScalarFloatImm(fmt_tag, bits), dst))
        }
        SelectedInstructionKind::PackedFromGpr64ZeroExtend => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::PackedFromGpr64ZeroExtend(src), dst))
        }
        SelectedInstructionKind::BitsToFloat64 => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitsToFloat64(src), dst))
        }
        SelectedInstructionKind::BitsToFloat32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitsToFloat32(src), dst))
        }
        SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ByteViewAddress => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::AddI64(lo, hi), dst))
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::AddI64Imm(src, bits), dst))
        }
        SelectedInstructionKind::AddressOffset { byte_offset } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::AddI64Imm(src, u64::from(byte_offset)), dst))
        }
        SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((PureExpr::SubI64(a, b), dst))
        }
        SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::SubI64Imm(src, bits), dst))
        }
        SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::MulI64(lo, hi), dst))
        }
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShlImm(src, shift), dst))
        }
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            if inst.operands.len() != 3 {
                return None;
            }
            let base = resolve(&inst.operands[0])?;
            let index = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((PureExpr::AddShiftedLeftI64(base, index, shift), dst))
        }
        SelectedInstructionKind::ShiftedAluI64 {
            op,
            shift_kind,
            shift,
        } => {
            if inst.operands.len() != 3 {
                return None;
            }
            let lhs = resolve(&inst.operands[0])?;
            let rhs = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((
                PureExpr::ShiftedAluI64(op, shift_kind, lhs, rhs, shift),
                dst,
            ))
        }
        SelectedInstructionKind::MultiplyAddI64 => {
            if inst.operands.len() != 4 {
                return None;
            }
            let lhs = resolve(&inst.operands[0])?;
            let rhs = resolve(&inst.operands[1])?;
            let addend = resolve(&inst.operands[2])?;
            let dst = def(&inst.operands[3])?;
            let (lo, hi) = ordered(lhs, rhs);
            Some((PureExpr::MultiplyAddI64(lo, hi, addend), dst))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShrUImm(src, shift), dst))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShrIImm(src, shift), dst))
        }
        SelectedInstructionKind::RotateRightI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::RorImm(src, shift), dst))
        }
        SelectedInstructionKind::BitwiseAndI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitAnd(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseOrI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitOr(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseXorI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitXor(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitAndMask(src, width), dst))
        }
        SelectedInstructionKind::BitwiseAndI64Immediate { mask } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitAndImm(src, mask), dst))
        }
        SelectedInstructionKind::BitwiseOrI64Immediate { mask } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitOrImm(src, mask), dst))
        }
        SelectedInstructionKind::BitwiseXorI64Immediate { mask } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitXorImm(src, mask), dst))
        }
        SelectedInstructionKind::ZeroExtendU8 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU8(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU16 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU16(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU32(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI8 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI8(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI16 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI16(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI32(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        _ => None,
    }
}

fn is_cse_call_barrier(inst: &SelectedInstruction) -> bool {
    inst.kind.call_target().is_some()
        || matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
                | SelectedInstructionKind::HostedWriteByteI32 { .. }
                | SelectedInstructionKind::HostedExitProcessI32
        )
        || inst.clobbers.len() > 2
}

fn is_pure_expr_candidate_kind(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | SelectedInstructionKind::BitsToFloat64
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ByteViewAddress
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::AddShiftedLeftI64 { .. }
            | SelectedInstructionKind::ShiftedAluI64 { .. }
            | SelectedInstructionKind::MultiplyAddI64
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::RotateRightI64Immediate { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
            | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
            | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
    )
}

/// Reuse identical pure SSA expressions across call-free regions in the
/// dominator tree (for arithmetic/addressing), within each call-free block
/// segment (for constants and scalar-float conversions), and—when the target
/// provides callee-saved FP registers—for repeated scalar-float constants
/// across ordinary calls within the same block.
fn reuse_pure_expressions(
    function: &mut SelectedFunction,
    callee_saved_fp_regs: usize,
    shared_cfg: &mut Option<CfgDominators>,
    index_pool: &mut CleanupIndexPool,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 || function.blocks.is_empty() {
        return false;
    }

    let mut pure_expr_candidates = 0u8;
    'count_pure: for block in &function.blocks {
        for inst in &block.instructions {
            if is_pure_expr_candidate_kind(inst.kind) {
                pure_expr_candidates += 1;
                if pure_expr_candidates >= 2 {
                    break 'count_pure;
                }
            }
        }
    }
    if pure_expr_candidates < 2 {
        return false;
    }

    let mut indexes = index_pool.take_or_rebuild(function);
    let _ = indexes.edge_transported(function);
    let _ = indexes.exact_arithmetic_operands(function);
    let _ = indexes.origin_index(function);
    let cfg = shared_cfg.get_or_insert_with(|| CfgDominators::compute(function));

    let block_count = function.blocks.len();
    let block_has_call: Vec<bool> = function
        .blocks
        .iter()
        .map(|block| block.instructions.iter().any(is_cse_call_barrier))
        .collect();
    let any_block_has_call = block_has_call.iter().any(|&has_call| has_call);

    let mut substitutions: Vec<Option<VirtualRegisterId>> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut merged_term_prov: Vec<Option<SelectedInstructionProvenance>> = Vec::new();
    let mut any_reused = false;
    let mut visited = vec![false; block_count];
    let max_cross_call_fp_consts = if callee_saved_fp_regs >= 10 {
        3
    } else if callee_saved_fp_regs > 0 {
        2
    } else {
        0
    };

    struct CseContext<'a> {
        function: &'a SelectedFunction,
        foreign_call_ops: &'a [semantic_vocabulary::OperationId],
        inst_accesses: &'a InstructionAccessIndex,
        usage: &'a RegisterUsage,
        edge_transported: &'a [bool],
        exact_arithmetic_operands: &'a [bool],
        origin_index: &'a selected_instructions::compaction::OriginInstructionIndex,
        cfg: &'a CfgDominators,
        block_has_call: &'a [bool],
        any_block_has_call: bool,
        max_cross_call_fp_consts: usize,
        substitutions: &'a mut Vec<Option<VirtualRegisterId>>,
        deleted: &'a mut Vec<bool>,
        merged_term_prov: &'a mut Vec<Option<SelectedInstructionProvenance>>,
        any_reused: &'a mut bool,
        reach_marks: Vec<u32>,
        reach_epoch: u32,
        reach_stack: Vec<u32>,
        local_exprs: ScopedPureExprMap,
        imm64_stamp: Vec<u32>,
        imm64_val: Vec<u64>,
        imm64_epoch: u32,
        cross_call_fp_consts: Vec<((u8, u64), VirtualRegisterId, usize)>,
        extended_fp_consts: Vec<VirtualRegisterId>,
    }

    fn is_call_free_from_idom(parent: usize, child: usize, ctx: &mut CseContext<'_>) -> bool {
        if !ctx.any_block_has_call {
            return true;
        }
        let child_preds = ctx.cfg.preds(child);
        if child_preds.len() == 1 && child_preds[0] as usize == parent {
            return true;
        }
        // Walk backwards from `child`'s predecessors to `parent`; if any
        // intermediate block on any path from `parent` to `child` (including
        // loop backedges into `child`) contains a call, do not keep expressions
        // from `parent` live across that call into `child`.
        if ctx.reach_marks.is_empty() {
            ctx.reach_marks.resize(ctx.cfg.block_count(), 0);
        }
        ctx.reach_epoch = ctx.reach_epoch.wrapping_add(1);
        if ctx.reach_epoch == 0 {
            ctx.reach_marks.fill(0);
            ctx.reach_epoch = 1;
        }
        let epoch = ctx.reach_epoch;
        ctx.reach_marks[parent] = epoch;
        ctx.reach_stack.clear();
        for &p_u32 in child_preds {
            let p = p_u32 as usize;
            if ctx.reach_marks[p] != epoch {
                ctx.reach_marks[p] = epoch;
                ctx.reach_stack.push(p_u32);
            }
        }
        while let Some(b_u32) = ctx.reach_stack.pop() {
            let b = b_u32 as usize;
            if ctx.block_has_call[b] {
                return false;
            }
            for &p_u32 in ctx.cfg.preds(b) {
                let p = p_u32 as usize;
                if ctx.reach_marks[p] != epoch {
                    ctx.reach_marks[p] = epoch;
                    ctx.reach_stack.push(p_u32);
                }
            }
        }
        true
    }

    fn scan_block(block_idx: usize, ctx: &mut CseContext<'_>, dom_exprs: &mut ScopedPureExprMap) {
        ctx.local_exprs.clear_all();
        if ctx.max_cross_call_fp_consts > 0 {
            ctx.imm64_epoch = ctx.imm64_epoch.wrapping_add(1);
            if ctx.imm64_epoch == 0 {
                ctx.imm64_stamp.fill(0);
                ctx.imm64_epoch = 1;
            }
        }
        ctx.cross_call_fp_consts.clear();
        ctx.extended_fp_consts.clear();
        let mut call_epoch = 0usize;
        let block = &ctx.function.blocks[block_idx];
        let block_may_call = ctx.block_has_call[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);

        for (pos, inst) in block.instructions.iter().enumerate() {
            if block_may_call && is_cse_call_barrier(inst) {
                dom_exprs.clear_scope();
                ctx.local_exprs.clear_all();
                if ctx.max_cross_call_fp_consts > 0 && inst.kind.call_target().is_some() {
                    call_epoch += 1;
                } else {
                    ctx.cross_call_fp_consts.clear();
                }
                continue;
            }

            if ctx.inst_accesses.of(inst.id).is_empty()
                && let Some((expr, dst)) = pure_expr_of(inst, ctx.usage, ctx.substitutions)
                && !inst_in_sorted_foreign_call_ops(ctx.foreign_call_ops, inst)
                && ctx.usage.is_ssa_value(dst)
                && !is_entry_fixed(ctx.function, dst)
                && !ctx.usage.has_tied_use(dst)
                && !ctx.usage.has_fixed_operand(dst)
            {
                if ctx.max_cross_call_fp_consts > 0
                    && let PureExpr::MaterializeI64(bits) = expr
                {
                    let dst_idx = dst.0 as usize;
                    if dst_idx >= ctx.imm64_stamp.len() {
                        let new_len = ctx.function.virtual_registers.len().max(dst_idx + 1);
                        ctx.imm64_stamp.resize(new_len, 0);
                        ctx.imm64_val.resize(new_len, 0);
                    }
                    ctx.imm64_stamp[dst_idx] = ctx.imm64_epoch;
                    ctx.imm64_val[dst_idx] = bits;
                }
                let fp_const_key = if ctx.max_cross_call_fp_consts > 0 {
                    match expr {
                        PureExpr::MaterializeScalarFloatImm(fmt, bits) => Some((fmt, bits)),
                        PureExpr::BitsToFloat64(src) => {
                            let src_idx = src.0 as usize;
                            (ctx.imm64_stamp.get(src_idx).copied() == Some(ctx.imm64_epoch))
                                .then(|| (1u8, ctx.imm64_val[src_idx]))
                        }
                        PureExpr::BitsToFloat32(src) => {
                            let src_idx = src.0 as usize;
                            (ctx.imm64_stamp.get(src_idx).copied() == Some(ctx.imm64_epoch))
                                .then(|| (0u8, ctx.imm64_val[src_idx]))
                        }
                        PureExpr::AddI64(..)
                        | PureExpr::AddShiftedLeftI64(..)
                        | PureExpr::ShiftedAluI64(..)
                        | PureExpr::MultiplyAddI64(..)
                        | PureExpr::AddI64Imm(..)
                        | PureExpr::SubI64(..)
                        | PureExpr::SubI64Imm(..)
                        | PureExpr::MulI64(..)
                        | PureExpr::ShlImm(..)
                        | PureExpr::ShrUImm(..)
                        | PureExpr::ShrIImm(..)
                        | PureExpr::RorImm(..)
                        | PureExpr::BitAnd(..)
                        | PureExpr::BitOr(..)
                        | PureExpr::BitXor(..)
                        | PureExpr::BitAndMask(..)
                        | PureExpr::BitAndImm(..)
                        | PureExpr::BitOrImm(..)
                        | PureExpr::BitXorImm(..)
                        | PureExpr::ZeroExtendU8(_)
                        | PureExpr::ZeroExtendU16(_)
                        | PureExpr::ZeroExtendU32(_)
                        | PureExpr::SignExtendI8(_)
                        | PureExpr::SignExtendI16(_)
                        | PureExpr::SignExtendI32(_)
                        | PureExpr::MaterializeI64(_)
                        | PureExpr::PackedFromGpr64ZeroExtend(_) => None,
                    }
                } else {
                    None
                };

                let existing = if expr.is_same_block_only() {
                    ctx.local_exprs.find(expr)
                } else {
                    dom_exprs.find(expr)
                };

                let (existing, crossed_call_reg) = if let Some(prev) = existing {
                    (Some(prev), None)
                } else if let Some(fp_key) = fp_const_key {
                    let found = ctx.cross_call_fp_consts.iter().find_map(|&(k, r, epoch)| {
                        (k == fp_key && same_register_class_and_type(ctx.function, r, dst))
                            .then_some((r, epoch))
                    });
                    if let Some((prev, epoch)) = found {
                        let crosses = epoch < call_epoch;
                        let allowed = !crosses
                            || ctx.extended_fp_consts.contains(&prev)
                            || ctx.extended_fp_consts.len() < ctx.max_cross_call_fp_consts;
                        if allowed {
                            (Some(prev), crosses.then_some(prev))
                        } else {
                            (None, None)
                        }
                    } else {
                        (None, None)
                    }
                } else {
                    (None, None)
                };

                let inst_has_work = !inst.provenance.work.is_empty();
                let inst_has_obl = inst.provenance.has_any_obligations();
                if let Some(prev_reg) = existing
                    && !ctx
                        .edge_transported
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(true)
                    && !ctx.origin_index.has_other(inst.id, dst)
                    && same_register_class_and_type(ctx.function, prev_reg, dst)
                    && preserves_exact_arithmetic_provenance(
                        ctx.function,
                        ctx.exact_arithmetic_operands,
                        dst,
                        prev_reg,
                    )
                    && inst.provenance.edges.is_empty()
                    && (term_accepts_prov
                        || (inst.provenance.operations.is_empty()
                            && inst.provenance.values.is_empty()
                            && !inst_has_work
                            && !inst_has_obl))
                    && can_move_provenance_between(
                        block,
                        &ctx.function.boundary_settlements,
                        pos,
                        block.instructions.len(),
                        inst_has_work,
                        inst_has_obl,
                    )
                {
                    if ctx.substitutions.is_empty() {
                        ctx.substitutions
                            .resize(ctx.function.virtual_registers.len(), None);
                        let max_inst_id = ctx
                            .function
                            .blocks
                            .iter()
                            .flat_map(|b| b.instructions.iter())
                            .map(|i| i.id.0 as usize + 1)
                            .max()
                            .unwrap_or(0);
                        ctx.deleted.resize(max_inst_id, false);
                        ctx.merged_term_prov.resize(ctx.function.blocks.len(), None);
                    }
                    if term_accepts_prov
                        && !try_stage_merged_provenance(
                            &mut ctx.merged_term_prov[block_idx],
                            &terminator_instruction(&block.terminator).provenance,
                            inst,
                        )
                    {
                        continue;
                    }
                    if let Some(ext_reg) = crossed_call_reg
                        && !ctx.extended_fp_consts.contains(&ext_reg)
                    {
                        ctx.extended_fp_consts.push(ext_reg);
                    }
                    ctx.substitutions[dst.0 as usize] = Some(prev_reg);
                    ctx.deleted[inst.id.0 as usize] = true;
                    *ctx.any_reused = true;
                    continue;
                }

                if let Some(fp_key) = fp_const_key
                    && !ctx.cross_call_fp_consts.iter().any(|&(k, r, _)| {
                        k == fp_key && same_register_class_and_type(ctx.function, r, dst)
                    })
                {
                    ctx.cross_call_fp_consts.push((fp_key, dst, call_epoch));
                }

                if expr.is_same_block_only() {
                    ctx.local_exprs.push(expr, dst);
                } else {
                    dom_exprs.push(expr, dst);
                }
            }
        }
    }

    fn walk_dom_tree(
        block_idx: usize,
        ctx: &mut CseContext<'_>,
        dom_exprs: &mut ScopedPureExprMap,
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        let saved = dom_exprs.checkpoint();
        scan_block(block_idx, ctx, dom_exprs);
        for &child_u32 in ctx.cfg.dom_children(block_idx) {
            let child = child_u32 as usize;
            if dom_exprs.is_empty() || is_call_free_from_idom(block_idx, child, ctx) {
                walk_dom_tree(child, ctx, dom_exprs, visited);
            } else {
                let child_saved = dom_exprs.checkpoint();
                dom_exprs.clear_scope();
                walk_dom_tree(child, ctx, dom_exprs, visited);
                dom_exprs.restore_scope(child_saved);
            }
        }
        dom_exprs.restore_scope(saved);
    }

    let mut ctx = CseContext {
        function,
        foreign_call_ops,
        inst_accesses: &indexes.inst_accesses,
        usage: &indexes.usage,
        edge_transported: indexes.edge_transported_slice(),
        exact_arithmetic_operands: indexes.exact_arithmetic_operands_slice(),
        origin_index: indexes
            .origin_index
            .as_ref()
            .expect("origin index initialized above"),
        cfg,
        block_has_call: &block_has_call,
        any_block_has_call,
        max_cross_call_fp_consts,
        substitutions: &mut substitutions,
        deleted: &mut deleted,
        merged_term_prov: &mut merged_term_prov,
        any_reused: &mut any_reused,
        reach_marks: Vec::new(),
        reach_epoch: 0,
        reach_stack: Vec::new(),
        local_exprs: ScopedPureExprMap::default(),
        imm64_stamp: Vec::new(),
        imm64_val: Vec::new(),
        imm64_epoch: 0,
        cross_call_fp_consts: Vec::new(),
        extended_fp_consts: Vec::new(),
    };

    if let Some(entry_idx) = cfg.entry_idx {
        let mut dom_exprs = ScopedPureExprMap::default();
        walk_dom_tree(entry_idx, &mut ctx, &mut dom_exprs, &mut visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            let mut dom_exprs = ScopedPureExprMap::default();
            scan_block(block_idx, &mut ctx, &mut dom_exprs);
        }
    }

    if !any_reused {
        index_pool.store_valid(indexes);
        return false;
    }

    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, &substitutions));
        }
    }
    apply_substitutions(function, &substitutions);
    flush_merged_terminator_provenance(function, merged_term_prov);
    remove_deleted_instructions(function, &deleted);

    // Clean up any pure `MaterializeI64` instructions that became dead after
    // reusing downstream `BitsToFloat32`/`BitsToFloat64` constants.
    delete_dead_pure_materializations(function, foreign_call_ops);
    index_pool.store_reusable(indexes);
    true
}

fn resolve_substitution(
    mut reg: VirtualRegisterId,
    substitutions: &[Option<VirtualRegisterId>],
) -> VirtualRegisterId {
    let mut hops = 0usize;
    while let Some(next) = substitutions.get(reg.0 as usize).copied().flatten() {
        if next == reg || hops >= substitutions.len() {
            break;
        }
        reg = next;
        hops += 1;
    }
    reg
}

fn is_exact_arithmetic_instruction(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
            | SelectedInstructionKind::ExactDivideU64 { .. }
            | SelectedInstructionKind::ExactDivideI64 { .. }
            | SelectedInstructionKind::ExactRemainderU64 { .. }
            | SelectedInstructionKind::ExactRemainderI64 { .. }
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
    )
}

fn fill_exact_arithmetic_operand_registers(function: &SelectedFunction, used: &mut Vec<bool>) {
    used.clear();
    used.resize(function.virtual_registers.len(), false);
    for block in &function.blocks {
        for inst in &block.instructions {
            if !is_exact_arithmetic_instruction(&inst.kind) {
                continue;
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(slot) = used.get_mut(op.virtual_register.0 as usize)
                {
                    *slot = true;
                }
            }
        }
    }
}

fn virtual_register_source_value(
    function: &SelectedFunction,
    register: VirtualRegisterId,
) -> Option<semantic_vocabulary::ValueId> {
    match function.virtual_registers.get(register.0 as usize)?.origin {
        VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => Some(source_value),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => None,
    }
}

fn preserves_exact_arithmetic_provenance(
    function: &SelectedFunction,
    exact_arithmetic_operands: &[bool],
    replaced: VirtualRegisterId,
    replacement: VirtualRegisterId,
) -> bool {
    if !exact_arithmetic_operands
        .get(replaced.0 as usize)
        .copied()
        .unwrap_or(false)
    {
        return true;
    }
    let Some(replaced_source) = virtual_register_source_value(function, replaced) else {
        return true;
    };
    virtual_register_source_value(function, replacement) == Some(replaced_source)
}

fn same_register_class_and_type(
    function: &SelectedFunction,
    a: VirtualRegisterId,
    b: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(a.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(b.0 as usize) else {
        return false;
    };
    va.class == vb.class && va.scalar_type == vb.scalar_type
}

fn collect_edge_transported_registers(function: &SelectedFunction) -> Vec<bool> {
    let mut transported = Vec::new();
    fill_edge_transported_registers(function, &mut transported);
    transported
}

fn fill_edge_transported_registers(function: &SelectedFunction, transported: &mut Vec<bool>) {
    let n = function.virtual_registers.len();
    transported.clear();
    transported.resize(n, false);
    let mut mark = |reg: VirtualRegisterId| {
        if let Some(slot) = transported.get_mut(reg.0 as usize) {
            *slot = true;
        }
    };
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            mark(register);
            mark(vreg.id);
        }
    }
    for block in &function.blocks {
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    mark(argument);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => mark(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    } => mark(reg),
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    mark(pointer);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        mark(argument);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod euler_dominator_tests {
    use super::compute_dominator_euler_tour;

    #[test]
    fn euler_tour_matches_idom_climb_including_unreachable_blocks() {
        // Entry = 0; dom tree: 0 -> {1, 2, 3}, 3 -> {4, 5}; block 6 unreachable.
        let idom = [0u32, 0, 0, 0, 3, 3, super::NONE_BLOCK_IDX];
        let block_count = idom.len();
        let entry = 0usize;
        let mut dom_child_counts = vec![0u32; block_count];
        for (block_index, &dom) in idom.iter().enumerate() {
            if block_index != entry && dom != super::NONE_BLOCK_IDX {
                dom_child_counts[dom as usize] += 1;
            }
        }
        let mut dom_child_offsets = vec![0u32; block_count + 1];
        for block_index in 0..block_count {
            dom_child_offsets[block_index + 1] =
                dom_child_offsets[block_index] + dom_child_counts[block_index];
        }
        dom_child_counts.copy_from_slice(&dom_child_offsets[..block_count]);
        let mut dom_child_targets = vec![0u32; dom_child_offsets[block_count] as usize];
        for (block_index, &dom) in idom.iter().enumerate() {
            if block_index != entry && dom != super::NONE_BLOCK_IDX {
                let dom_idx = dom as usize;
                let write_pos = dom_child_counts[dom_idx] as usize;
                dom_child_targets[write_pos] = block_index as u32;
                dom_child_counts[dom_idx] += 1;
            }
        }

        let (dom_tin, dom_tout) = compute_dominator_euler_tour(
            block_count,
            entry,
            &dom_child_offsets,
            &dom_child_targets,
        );
        for ancestor in 0..block_count {
            for node in 0..block_count {
                let expected = if idom[node] == super::NONE_BLOCK_IDX {
                    false
                } else {
                    let mut cursor = node;
                    loop {
                        if cursor == ancestor {
                            break true;
                        }
                        if cursor == entry {
                            break false;
                        }
                        cursor = idom[cursor] as usize;
                    }
                };
                let actual = dom_tin[ancestor] != 0
                    && dom_tin[node] != 0
                    && dom_tin[ancestor] <= dom_tin[node]
                    && dom_tout[node] <= dom_tout[ancestor];
                assert_eq!(actual, expected, "mismatch for ({ancestor}, {node})");
            }
        }
    }

    #[test]
    fn scoped_pure_expr_map_inline_spill_restore_and_call_clear() {
        let mut map = super::ScopedPureExprMap::default();
        let r = |id: u32| super::VirtualRegisterId(id);

        // Push 24 entries to trigger inline -> open-addressed promotion.
        for i in 0u32..24 {
            map.push(super::PureExpr::MaterializeI64(u64::from(i)), r(i + 100));
        }
        for i in 0u32..24 {
            assert_eq!(
                map.find(super::PureExpr::MaterializeI64(u64::from(i))),
                Some(r(i + 100))
            );
        }

        // Duplicate key in a child scope keeps first-match semantics and leaves
        // outer binding intact after restore.
        let child_cp = map.checkpoint();
        map.push(super::PureExpr::MaterializeI64(5), r(999));
        map.push(super::PureExpr::MaterializeI64(50), r(500));
        assert_eq!(map.find(super::PureExpr::MaterializeI64(5)), Some(r(105)));
        assert_eq!(map.find(super::PureExpr::MaterializeI64(50)), Some(r(500)));
        map.restore_scope(child_cp);
        assert_eq!(map.find(super::PureExpr::MaterializeI64(5)), Some(r(105)));
        assert_eq!(map.find(super::PureExpr::MaterializeI64(50)), None);

        // Call-barrier clear hides outer entries without cloning, then restore
        // brings all 24 outer entries back cleanly.
        let call_cp = map.checkpoint();
        map.clear_scope();
        assert!(map.is_empty());
        assert_eq!(map.find(super::PureExpr::MaterializeI64(0)), None);
        map.push(super::PureExpr::MaterializeI64(0), r(777));
        assert_eq!(map.find(super::PureExpr::MaterializeI64(0)), Some(r(777)));
        map.restore_scope(call_cp);
        for i in 0u32..24 {
            assert_eq!(
                map.find(super::PureExpr::MaterializeI64(u64::from(i))),
                Some(r(i + 100))
            );
        }
    }

    #[test]
    fn structural_type_declaration_index_handles_sorted_unsorted_and_duplicate_ids() {
        use terminal_semantics::StructuralDeclarations;

        let make_decl = |raw: u64| terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            id: semantic_vocabulary::StructuralTypeId::new(raw).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(raw as u32),
            shape: terminal_psi::StructuralTypeShape::Sum { cases: Vec::new() },
        };
        let sorted_rows = vec![make_decl(1), make_decl(3), make_decl(7)];
        let sorted_table = super::StructuralTypeDeclarationTable::new(&sorted_rows);
        assert!(sorted_table.sorted.is_empty());
        let sorted_lookup = sorted_table.as_lookup();
        assert_eq!(
            sorted_lookup
                .unique(semantic_vocabulary::StructuralTypeId::new(3).unwrap())
                .map(|row| row.id),
            Some(semantic_vocabulary::StructuralTypeId::new(3).unwrap())
        );
        assert!(
            sorted_lookup
                .unique(semantic_vocabulary::StructuralTypeId::new(2).unwrap())
                .is_none()
        );

        let unsorted_dup_rows = vec![make_decl(7), make_decl(2), make_decl(7), make_decl(5)];
        let dup_table = super::StructuralTypeDeclarationTable::new(&unsorted_dup_rows);
        assert!(!dup_table.sorted.is_empty());
        let dup_lookup = dup_table.as_lookup();
        let id7 = semantic_vocabulary::StructuralTypeId::new(7).unwrap();
        let id5 = semantic_vocabulary::StructuralTypeId::new(5).unwrap();
        assert!(dup_lookup.unique(id7).is_none());
        assert_eq!(dup_lookup.find_declaration(id7).map(|r| r.id), Some(id7));
        assert_eq!(dup_lookup.unique(id5).map(|r| r.id), Some(id5));
    }

    #[test]
    fn expand_aliased_written_places_propagates_sibling_chains_to_fixpoint() {
        let p = |raw: u64| semantic_vocabulary::PlaceId::new(raw).unwrap();
        // Reverse-ordered sibling alias chain: (203, 202), (202, 200), (201, 200).
        // Writing 201 must transitively mark 200, 202, and 203.
        let aliases = [(p(203), p(202)), (p(202), p(200)), (p(201), p(200))];
        let mut written = vec![p(201)];
        super::expand_aliased_written_places(&aliases, &mut written);
        assert_eq!(written, vec![p(200), p(201), p(202), p(203)]);
    }
}

#[cfg(test)]
mod tests;
