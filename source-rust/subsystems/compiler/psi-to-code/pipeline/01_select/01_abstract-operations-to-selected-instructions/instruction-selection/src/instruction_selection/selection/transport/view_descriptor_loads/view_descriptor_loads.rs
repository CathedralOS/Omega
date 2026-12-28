// Post-selection cleanup pass that hoists and reuses immutable view-descriptor
// loads, forwards local-slot stores/loads, eliminates dead local stores, reuses
// pure SSA expressions in call-free regions, and hoists loop float constants.

#[path = "float_constant_hoist.rs"]
mod float_constant_hoist;
#[path = "../local_slot_forwarding/local_slot_forwarding.rs"]
mod local_slot_forwarding;

use float_constant_hoist::{delete_dead_pure_materializations, hoist_loop_float_constants};
use local_slot_forwarding::{
    LocalSlotScratch, eliminate_dead_local_slot_stores_with_indexes,
    forward_local_slot_loads_with_cfg_scratch,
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
        for arg in record.call.scalar_arguments.iter() {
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
        for arg in record.call.scalar_arguments.iter() {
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

/// Worker-local reusable backing allocations for `cleanup`
/// so multi-thousand-function builds avoid reallocating index vectors per function.
#[derive(Default)]
pub(crate) struct CleanupScratch {
    pub(crate) values: crate::instruction_selection::selection::scalar_graph::DefinitionScratch,
    pub(crate) blocks: super::super::block_order::BlockScratch,
    shared_indexes: Option<SharedCleanupIndexes>,
    reusable_cfg: Option<CfgDominators>,
    cfg_scratch: CfgDomScratch,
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
    available_words: Vec<(DescriptorWordKey, VirtualRegisterId)>,
    local_slot: LocalSlotScratch,
    pure_cse: PureCseScratch,
    pub(crate) compaction: selected_instructions::compaction::CompactionScratch,
}

impl CleanupScratch {
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

pub(crate) struct ViewDescriptorCleanupContext<'a> {
    pub(crate) register_flags: &'a mut Vec<bool>,
    pub(crate) scratch: &'a mut CleanupScratch,
    pub(crate) structural_override: Option<&'a legalized_operations::LegalizedStructuralContract>,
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
    origin_index: Option<selected_instructions::compaction::OriginInstructionIndex>,
}

impl SharedCleanupIndexes {
    pub(super) fn new(function: &SelectedFunction) -> Self {
        Self {
            inst_accesses: InstructionAccessIndex::new(function),
            usage: RegisterUsage::new(function),
            origin_index: None,
        }
    }

    fn rebuild(&mut self, function: &SelectedFunction) {
        self.inst_accesses.rebuild(function);
        self.usage.rebuild(function);
        self.origin_index = None;
    }

    pub(super) fn split_usage_and_context(
        &mut self,
    ) -> (&mut RegisterUsage, &InstructionAccessIndex) {
        (&mut self.usage, &self.inst_accesses)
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

pub(crate) fn cleanup(
    function: &mut SelectedFunction,
    target: Option<target::NativeTarget>,
    context: Option<ViewDescriptorCleanupContext<'_>>,
) {
    if function.blocks.is_empty()
        || (function.blocks.len() == 1 && function.blocks[0].instructions.len() < 2)
    {
        return;
    }
    let (callee_saved_fp_regs, enable_loop_float_hoist) = match target {
        Some(target) => (
            effective_callee_saved_fp_registers(function, target),
            target.architecture == target::Architecture::X86_64,
        ),
        None => (0, false),
    };
    let (register_flags, scratch, structural_override) = match context {
        Some(context) => (
            Some(context.register_flags),
            Some(context.scratch),
            context.structural_override,
        ),
        None => (None, None, None),
    };
    let mut local_scratch;
    let scratch = match scratch {
        Some(entry) => entry,
        None => {
            local_scratch = CleanupScratch::default();
            &mut local_scratch
        }
    };
    let mut shared_cfg: Option<CfgDominators> = None;
    let mut index_pool = CleanupIndexPool::from_reusable(scratch.shared_indexes.take());
    let view_places = &mut scratch.view_places;
    let borrowed_descriptor_types = &mut scratch.borrowed_descriptor_types;
    let foreign_call_ops = &mut scratch.foreign_call_ops;
    let settlement_rows = &mut scratch.desc_settlement_rows;
    let reusable_cfg = &mut scratch.reusable_cfg;
    let cfg_scratch = &mut scratch.cfg_scratch;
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
        let cfg = shared_cfg.get_or_insert_with(|| {
            CfgDominators::compute_with_scratch(function, reusable_cfg.take(), cfg_scratch)
        });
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
        let is_hoisted_vreg = &mut scratch.pure_cse.work.deleted;
        is_hoisted_vreg.clear();
        if !hoisted_vregs.is_empty() {
            is_hoisted_vreg.resize(vreg_count, false);
            for &reg in &hoisted_vregs {
                if let Some(slot) = is_hoisted_vreg.get_mut(reg.0 as usize) {
                    *slot = true;
                }
            }
        }

        let vregs = &mut scratch.pure_cse.work.vregs;
        vregs.clear();
        let mut any_substituted = false;
        let blocks = &mut scratch.pure_cse.work.blocks;
        blocks.clear();
        blocks.resize(function.blocks.len(), PureCseBlockSlot::default());
        let available_words = &mut scratch.available_words;
        let reuse_context = DescriptorReuseContext {
            function,
            inst_accesses: &indexes.inst_accesses,
            usage: &indexes.usage,
            base_view: &base_view,
            view_places,
            mutability: &mutability,
            foreign_call_ops,
            is_hoisted_vreg,
        };
        if let Some(entry_idx) = cfg.entry_idx {
            available_words.clear();
            reuse_in_dom_tree(
                entry_idx,
                reuse_context,
                cfg,
                available_words,
                0,
                blocks,
                (vregs, &mut any_substituted),
            );
        }
        for (block_idx, slot) in blocks.iter().enumerate() {
            if slot.flags != 0 {
                continue;
            }
            available_words.clear();
            reuse_in_block(
                block_idx,
                reuse_context,
                available_words,
                0,
                vregs,
                &mut any_substituted,
            );
        }

        if any_substituted {
            apply_vreg_slot_substitutions(function, vregs);
            indexes.usage.rebuild(function);
        }

        // 3. Delete dead pure view-descriptor `Load64`s (offset 0 or 8) and any
        //    dead pure `CopyI64` (such as unused subslice length copies or copies
        //    freed when a view-descriptor load is deleted).
        let has_settlements = !function.boundary_settlements.is_empty();
        let deleted = &mut scratch.pure_cse.work.deleted;
        deleted.clear();
        let blocks = &mut scratch.pure_cse.work.blocks;
        for slot in blocks.iter_mut() {
            slot.merged_term_prov = None;
        }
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
        for (block_idx, block) in function.blocks.iter().enumerate() {
            let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
            let mut saw_barrier_after = false;
            let block_settlements: &[(selected_instructions::SelectedBlockId, usize)] =
                if has_settlements {
                    let start = settlement_rows.partition_point(|&(bid, _)| bid < block.id);
                    let len = settlement_rows[start..].partition_point(|&(bid, _)| bid == block.id);
                    &settlement_rows[start..start + len]
                } else {
                    &[]
                };
            let mut saw_settlement_after = !block_settlements.is_empty()
                && block_settlements
                    .binary_search_by_key(&block.instructions.len(), |&(_, idx)| idx)
                    .is_ok();
            for (pos, inst) in block.instructions.iter().enumerate().rev() {
                let blocked_by_barrier = saw_barrier_after;
                if inst.kind.is_call_or_barrier() || inst.kind.effect().may_trap {
                    saw_barrier_after = true;
                }
                let is_settlement = !block_settlements.is_empty()
                    && block_settlements
                        .binary_search_by_key(&pos, |&(_, idx)| idx)
                        .is_ok();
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
                    }
                    if needs_prov_merge
                        && !try_stage_merged_provenance(
                            &mut blocks[block_idx].merged_term_prov,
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
            flush_merged_terminator_provenance_slots(function, blocks);
            remove_deleted_instructions(function, deleted);
            index_pool.store_reusable(indexes);
            any_changed = true;
        } else {
            index_pool.store_valid(indexes);
        }
    }

    if forward_local_slot_loads_with_cfg_scratch(
        function,
        &mut shared_cfg,
        reusable_cfg,
        cfg_scratch,
        &mut index_pool,
        foreign_call_ops,
        &mut scratch.local_slot,
    ) {
        any_changed = true;
    }
    if eliminate_dead_local_slot_stores_with_indexes(
        function,
        shared_cfg.as_ref(),
        &mut index_pool,
        foreign_call_ops,
        &mut scratch.local_slot,
    ) {
        any_changed = true;
    }
    if scratch.pure_cse.reuse_pure_expressions(
        function,
        callee_saved_fp_regs,
        PureCseCfg {
            shared_cfg: &mut shared_cfg,
            reusable_cfg,
            cfg_scratch,
        },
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
            reusable_cfg,
            cfg_scratch,
            foreign_call_ops,
        )
    {
        any_changed = true;
    }

    if shared_cfg.is_some() {
        scratch.reusable_cfg = shared_cfg;
    }
    scratch.shared_indexes = index_pool.into_reusable();
    if !any_changed {
        return;
    }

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

#[derive(Clone, Copy)]
struct CfgBlockInfo {
    idom: u32,
    edge_pred_count: u32,
    pred_start: u32,
    pred_end: u32,
    succ_start: u32,
    succ_end: u32,
    dom_child_start: u32,
    dom_child_end: u32,
    dom_tin: u32,
    dom_tout: u32,
    in_loop: bool,
}

impl Default for CfgBlockInfo {
    fn default() -> Self {
        Self {
            idom: NONE_BLOCK_IDX,
            edge_pred_count: 0,
            pred_start: 0,
            pred_end: 0,
            succ_start: 0,
            succ_end: 0,
            dom_child_start: 0,
            dom_child_end: 0,
            dom_tin: 0,
            dom_tout: 0,
            in_loop: false,
        }
    }
}

#[derive(Default)]
struct CfgDominators {
    entry_idx: Option<usize>,
    entry_has_preds: bool,
    has_any_loop: bool,
    blocks: Vec<CfgBlockInfo>,
    targets: Vec<u32>,
}

#[derive(Default)]
pub(super) struct CfgDomScratch {
    pub(super) words: Vec<u32>,
    pub(super) seen_succ_epoch: u32,
}

struct DescriptorMutability {
    has_opaque_write: bool, // True if any instruction has unmodeled writes or foreign calls.
    has_any_call: bool, // True if any internal or foreign call exists; blocks cross-block reuse of local descriptor slots.
    written_places: Vec<PlaceId>, // Sorted places written by `WritePlace`, expanded to fixpoint over `aliases`.
    written_slots: Vec<LocalStorageSlotId>, // Sorted local slots written by `WriteLocal`.
    aliases: Vec<(PlaceId, PlaceId)>, // Sorted `(access_place, root_place)` pairs where a read through `root_place` carries `ReadPlace { place: access_place }`.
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

    for param in structural.parameters.iter() {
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
        for decl in structural.structural_places.iter() {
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
    data: Vec<u32>,
    offsets_len: u32,
}

impl InstructionAccessIndex {
    fn new(function: &SelectedFunction) -> Self {
        let mut index = Self {
            data: Vec::new(),
            offsets_len: 0,
        };
        index.rebuild(function);
        index
    }

    fn rebuild(&mut self, function: &SelectedFunction) {
        if function.memory_accesses.is_empty() {
            self.data.clear();
            self.offsets_len = 0;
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
        let offsets_len = max_id + 1;
        // Count into data[1..=max_id], prefix-sum in place, scatter into
        // data[offsets_len..] using data[0..max_id] as write cursors, then shift offsets right.
        self.data.clear();
        self.data.resize(offsets_len, 0);
        for access in &function.memory_accesses {
            self.data[access.instruction.0 as usize + 1] += 1;
        }
        for i in 0..max_id {
            self.data[i + 1] += self.data[i];
        }
        let total = self.data[max_id] as usize;
        self.data.resize(offsets_len + total, 0);
        for (access_idx, access) in function.memory_accesses.iter().enumerate() {
            let idx = access.instruction.0 as usize;
            let pos = self.data[idx] as usize;
            self.data[offsets_len + pos] = access_idx as u32;
            self.data[idx] = (pos + 1) as u32;
        }
        self.data.copy_within(0..max_id, 1);
        self.data[0] = 0;
        self.offsets_len = offsets_len as u32;
    }

    fn of(&self, id: SelectedInstructionId) -> &[u32] {
        let offsets_len = self.offsets_len as usize;
        let idx = id.0 as usize;
        if idx + 1 >= offsets_len {
            return &[];
        }
        let start = offsets_len + self.data[idx] as usize;
        let end = offsets_len + self.data[idx + 1] as usize;
        &self.data[start..end]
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
const REG_USAGE_EDGE_TRANSPORTED: u8 = 1 << 3;
const REG_USAGE_EXACT_ARITHMETIC: u8 = 1 << 4;

#[derive(Clone, Copy, Default)]
struct RegisterUsageSlot {
    defs: u32,
    inst_defs: u32,
    edge_defs: u32,
    uses: u32,
    flags: u8,
}

pub(super) struct RegisterUsage {
    regs: Vec<RegisterUsageSlot>,
}

impl RegisterUsage {
    fn record_inst(
        &mut self,
        operands: &[selected_instructions::SelectedOperand],
        is_exact_arithmetic: bool,
    ) {
        for op in operands {
            self.record_op(op, is_exact_arithmetic);
            if let Some(tied_idx) = op.tied_to
                && let Some(target) = operands
                    .get(tied_idx as usize)
                    .filter(|other| other.operand == tied_idx)
                    .or_else(|| operands.iter().find(|other| other.operand == tied_idx))
                && let Some(slot) = self.regs.get_mut(target.virtual_register.0 as usize)
            {
                slot.flags |= REG_USAGE_TIED_USE;
            }
        }
    }

    fn record_op(
        &mut self,
        op: &selected_instructions::SelectedOperand,
        is_exact_arithmetic: bool,
    ) {
        let Some(slot) = self.regs.get_mut(op.virtual_register.0 as usize) else {
            return;
        };
        if op.fixed_view.is_some() {
            slot.flags |= REG_USAGE_FIXED_OPERAND;
        }
        if is_exact_arithmetic && !matches!(op.access, RegisterOperandAccess::Def) {
            slot.flags |= REG_USAGE_EXACT_ARITHMETIC;
        }
        match op.access {
            RegisterOperandAccess::Use => {
                slot.uses = slot.uses.saturating_add(1);
            }
            RegisterOperandAccess::Def => {
                slot.defs = slot.defs.saturating_add(1);
                slot.inst_defs = slot.inst_defs.saturating_add(1);
            }
            RegisterOperandAccess::UseDef => {
                slot.defs = slot.defs.saturating_add(1);
                slot.inst_defs = slot.inst_defs.saturating_add(1);
                slot.uses = slot.uses.saturating_add(1);
                slot.flags |= REG_USAGE_USE_DEF;
            }
        }
    }

    fn new(function: &SelectedFunction) -> Self {
        let mut usage = Self { regs: Vec::new() };
        usage.rebuild(function);
        usage
    }

    fn rebuild(&mut self, function: &SelectedFunction) {
        let n = function.virtual_registers.len();
        self.regs.clear();
        self.regs.resize(n, RegisterUsageSlot::default());
        for vreg in &function.virtual_registers {
            let idx = vreg.id.0 as usize;
            if idx < n && (vreg.origin.is_entry_defined() || vreg.entry_fixed_view.is_some()) {
                self.regs[idx].defs = self.regs[idx].defs.saturating_add(1);
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
                if let Some(slot) = self.regs.get_mut(register.0 as usize) {
                    slot.uses = slot.uses.saturating_add(1);
                    slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                }
                if let Some(slot) = self.regs.get_mut(idx) {
                    slot.uses = slot.uses.saturating_add(1);
                    slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                }
            }
        }
        for block in &function.blocks {
            for inst in &block.instructions {
                self.record_inst(&inst.operands, is_exact_arithmetic_instruction(&inst.kind));
            }
            self.record_inst(&terminator_instruction(&block.terminator).operands, false);
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if let Some(slot) = self.regs.get_mut(argument.0 as usize) {
                            slot.uses = slot.uses.saturating_add(1);
                            slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                        }
                        if let Some(slot) = self.regs.get_mut(parameter.0 as usize) {
                            slot.defs = slot.defs.saturating_add(1);
                            slot.edge_defs = slot.edge_defs.saturating_add(1);
                            slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        SelectedStructuralTransport::WholeValue { argument, .. } => {
                            if let Some(slot) = self.regs.get_mut(argument.0 as usize) {
                                slot.uses = slot.uses.saturating_add(1);
                                slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                            }
                        }
                        SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        }
                        | SelectedStructuralTransport::ScalarReference {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        } => {
                            if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
                                slot.uses = slot.uses.saturating_add(1);
                                slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                            }
                        }
                        SelectedStructuralTransport::Unused
                        | SelectedStructuralTransport::ScalarReference { .. }
                        | SelectedStructuralTransport::Address { .. } => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                        && let Some(slot) = self.regs.get_mut(pointer.0 as usize)
                    {
                        slot.uses = slot.uses.saturating_add(1);
                        slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if let Some(slot) = self.regs.get_mut(argument.0 as usize) {
                                    slot.uses = slot.uses.saturating_add(1);
                                    slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                                }
                                if let Some(slot) = self.regs.get_mut(parameter.0 as usize) {
                                    slot.defs = slot.defs.saturating_add(1);
                                    slot.edge_defs = slot.edge_defs.saturating_add(1);
                                    slot.flags |= REG_USAGE_EDGE_TRANSPORTED;
                                }
                            }
                            SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                if let Some(slot) = self.regs.get_mut(parameter.0 as usize) {
                                    slot.defs = slot.defs.saturating_add(1);
                                    slot.edge_defs = slot.edge_defs.saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }
    }

    fn is_ssa_value(&self, reg: VirtualRegisterId) -> bool {
        self.regs
            .get(reg.0 as usize)
            .is_some_and(|slot| slot.defs <= 1 && slot.flags & REG_USAGE_USE_DEF == 0)
    }

    fn is_edge_only_parameter(&self, reg: VirtualRegisterId) -> bool {
        self.regs.get(reg.0 as usize).is_some_and(|slot| {
            slot.inst_defs == 0
                && slot.edge_defs > 0
                && slot.edge_defs == slot.defs
                && slot.flags & REG_USAGE_USE_DEF == 0
        })
    }

    fn has_use_def(&self, reg: VirtualRegisterId) -> bool {
        self.regs
            .get(reg.0 as usize)
            .is_none_or(|slot| slot.flags & REG_USAGE_USE_DEF != 0)
    }

    fn has_tied_use(&self, reg: VirtualRegisterId) -> bool {
        self.regs
            .get(reg.0 as usize)
            .is_some_and(|slot| slot.flags & REG_USAGE_TIED_USE != 0)
    }

    fn has_fixed_operand(&self, reg: VirtualRegisterId) -> bool {
        self.regs
            .get(reg.0 as usize)
            .is_none_or(|slot| slot.flags & REG_USAGE_FIXED_OPERAND != 0)
    }

    pub(super) fn is_not_edge_transported(&self, reg: VirtualRegisterId) -> bool {
        self.regs
            .get(reg.0 as usize)
            .is_some_and(|slot| slot.flags & REG_USAGE_EDGE_TRANSPORTED == 0)
    }

    pub(super) fn is_exact_arithmetic_operand(&self, reg: VirtualRegisterId) -> bool {
        self.regs
            .get(reg.0 as usize)
            .is_some_and(|slot| slot.flags & REG_USAGE_EXACT_ARITHMETIC != 0)
    }

    fn uses_of(&self, reg: VirtualRegisterId) -> u32 {
        self.regs.get(reg.0 as usize).map_or(0, |slot| slot.uses)
    }

    fn decrement_use(&mut self, reg: VirtualRegisterId) {
        if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
            slot.uses = slot.uses.saturating_sub(1);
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

fn retain_available_words_from(
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    active_start: usize,
    mut keep: impl FnMut(&(DescriptorWordKey, VirtualRegisterId)) -> bool,
) {
    let mut write = active_start;
    for read in active_start..available_words.len() {
        if keep(&available_words[read]) {
            if write != read {
                available_words[write] = available_words[read];
            }
            write += 1;
        }
    }
    available_words.truncate(write);
}

fn invalidate_available_for_instruction(
    inst: &SelectedInstruction,
    all_accesses: &[SelectedMemoryAccess],
    indices: &[u32],
    mutability: &DescriptorMutability,
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    active_start: usize,
) {
    // Evict any available value whose register is redefined.
    for op in &inst.operands {
        if matches!(
            op.access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        ) {
            retain_available_words_from(available_words, active_start, |&(_, reg)| {
                reg != op.virtual_register
            });
        }
    }
    if available_words.len() == active_start || is_non_writing_instruction(inst.kind) {
        return;
    }
    if is_internal_omega_call(inst.kind) {
        // Internal Omega calls cannot mutate a caller-owned borrowed view
        // descriptor parameter (`slot_opt == None`), though we still evict
        // local descriptor slots (`slot_opt == Some(_)`).
        retain_available_words_from(
            available_words,
            active_start,
            |&((place, slot_opt, _), _)| {
                slot_opt.is_none() && mutability.is_function_immutable(place, None)
            },
        );
        return;
    }
    if !is_plain_store_with_explicit_writes(inst.kind, all_accesses, indices) {
        available_words.truncate(active_start);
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
                retain_available_words_from(
                    available_words,
                    active_start,
                    |&((place, _, _), _)| {
                        place != access.place && !mutability.aliases_place(access.place, place)
                    },
                );
            }
            SelectedMemoryAccessRole::WriteLocal { slot } => {
                retain_available_words_from(
                    available_words,
                    active_start,
                    |&((_, slot_opt, _), _)| slot_opt != Some(slot),
                );
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::ReadLocal { .. } => {
                available_words.truncate(active_start);
                return;
            }
        }
    }
}

fn apply_substitutions(
    function: &mut SelectedFunction,
    substitutions: &[Option<VirtualRegisterId>],
) {
    apply_substitutions_by(function, |reg| {
        substitutions.get(reg.0 as usize).copied().flatten()
    });
}

fn apply_vreg_slot_substitutions(function: &mut SelectedFunction, vregs: &[PureCseVregSlot]) {
    apply_substitutions_by(function, |reg| {
        vregs.get(reg.0 as usize).and_then(|slot| slot.substitution)
    });
}

fn apply_substitutions_by(
    function: &mut SelectedFunction,
    lookup: impl Fn(VirtualRegisterId) -> Option<VirtualRegisterId>,
) {
    let subst = |reg: &mut VirtualRegisterId| {
        if let Some(replacement) = lookup(*reg) {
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

#[derive(Default)]
struct ProvenanceBarrierPrefix {
    ready: bool,
    has_block_settlements: bool,
    barrier_prefix: Vec<u32>,
    settlement_prefix: Vec<u32>,
}

impl ProvenanceBarrierPrefix {
    #[inline]
    fn reset_block(&mut self) {
        self.ready = false;
        self.has_block_settlements = false;
    }

    fn ensure_built(
        &mut self,
        block: &selected_instructions::SelectedBlock,
        settlements: &[selected_instructions::SelectedBoundarySettlement],
    ) {
        if self.ready {
            return;
        }
        let len = block.instructions.len();
        self.barrier_prefix.clear();
        self.barrier_prefix.reserve(len + 1);
        self.barrier_prefix.push(0);
        let mut barrier_count = 0u32;
        for inst in &block.instructions {
            if inst.kind.is_call_or_barrier() || inst.kind.effect().may_trap {
                barrier_count += 1;
            }
            self.barrier_prefix.push(barrier_count);
        }
        self.has_block_settlements = false;
        if !settlements.is_empty() {
            let need = len + 2;
            self.settlement_prefix.clear();
            self.settlement_prefix.resize(need, 0u32);
            for settlement in settlements {
                if settlement.block == block.id {
                    let idx = settlement.instruction_index as usize;
                    if idx <= len {
                        self.settlement_prefix[idx + 1] += 1;
                        self.has_block_settlements = true;
                    }
                }
            }
            if self.has_block_settlements {
                for pos in 1..need {
                    self.settlement_prefix[pos] += self.settlement_prefix[pos - 1];
                }
            }
        }
        self.ready = true;
    }

    #[inline]
    fn can_move_between(
        &mut self,
        block: &selected_instructions::SelectedBlock,
        settlements: &[selected_instructions::SelectedBoundarySettlement],
        src_pos: usize,
        dst_pos: usize,
        has_work: bool,
        has_obl: bool,
    ) -> bool {
        let has_work_or_obl = has_work || has_obl;
        if settlements.is_empty() && (!has_work_or_obl || src_pos == dst_pos) {
            return true;
        }
        self.ensure_built(block, settlements);
        if self.has_block_settlements {
            if self.settlement_prefix[src_pos + 1] != self.settlement_prefix[src_pos] {
                return false;
            }
            if has_work_or_obl {
                let (lo_s, hi_s) = if src_pos <= dst_pos {
                    (src_pos + 1, dst_pos)
                } else {
                    (dst_pos, src_pos)
                };
                if lo_s <= hi_s && self.settlement_prefix[hi_s + 1] != self.settlement_prefix[lo_s]
                {
                    return false;
                }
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
        self.barrier_prefix[range.end] == self.barrier_prefix[range.start]
    }
}

fn flush_merged_terminator_provenance(
    function: &mut SelectedFunction,
    merged_term_prov: &mut [Option<SelectedInstructionProvenance>],
) {
    for (block_idx, prov_opt) in merged_term_prov.iter_mut().enumerate() {
        if let Some(prov) = prov_opt.take() {
            terminator_instruction_mut(&mut function.blocks[block_idx].terminator).provenance =
                prov;
        }
    }
}

fn flush_merged_terminator_provenance_slots(
    function: &mut SelectedFunction,
    blocks: &mut [PureCseBlockSlot],
) {
    for (block_idx, slot) in blocks.iter_mut().enumerate() {
        if let Some(prov) = slot.merged_term_prov.take() {
            terminator_instruction_mut(&mut function.blocks[block_idx].terminator).provenance =
                prov;
        }
    }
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

#[derive(Clone, Default)]
struct PureCseBlockSlot {
    flags: u8,
    reach_mark: u32,
    reach_stack_entry: u32,
    merged_term_prov: Option<SelectedInstructionProvenance>,
}

#[derive(Clone, Copy, Default)]
struct PureCseVregSlot {
    substitution: Option<VirtualRegisterId>,
    imm64_stamp: u32,
    imm64_bits: u64,
}

struct PureCseWorkScratch {
    blocks: Vec<PureCseBlockSlot>,
    vregs: Vec<PureCseVregSlot>,
    deleted: Vec<bool>,
    reach_epoch: u32,
    local_exprs: ScopedPureExprMap,
    imm64_epoch: u32,
    extended_fp_consts: [VirtualRegisterId; 3],
    extended_fp_consts_len: u8,
}

impl Default for PureCseWorkScratch {
    fn default() -> Self {
        Self {
            blocks: Vec::new(),
            vregs: Vec::new(),
            deleted: Vec::new(),
            reach_epoch: 0,
            local_exprs: ScopedPureExprMap::default(),
            imm64_epoch: 0,
            extended_fp_consts: [VirtualRegisterId(0); 3],
            extended_fp_consts_len: 0,
        }
    }
}

#[derive(Default)]
struct PureCseScratch {
    dom_exprs: ScopedPureExprMap,
    work: PureCseWorkScratch,
}

struct CseContext<'a> {
    function: &'a SelectedFunction,

    foreign_call_ops: &'a [semantic_vocabulary::OperationId],

    inst_accesses: &'a InstructionAccessIndex,

    usage: &'a RegisterUsage,

    origin_index: &'a selected_instructions::compaction::OriginInstructionIndex,

    cfg: &'a CfgDominators,

    any_block_has_call: bool,

    max_cross_call_fp_consts: usize,

    any_reused: &'a mut bool,

    work: &'a mut PureCseWorkScratch,
}

mod dominators_and_mutability;
#[cfg(test)]
mod euler_dominator_tests;
mod pure_cse;

use dominators_and_mutability::{
    DescriptorReuseContext, hoist_entry_parameter_descriptor_loads, is_internal_omega_call,
    is_plain_store_with_explicit_writes, reuse_in_block, reuse_in_dom_tree,
};
#[cfg(test)]
use dominators_and_mutability::{compute_dominator_euler_tour, expand_aliased_written_places};
use pure_cse::{
    PureCseCfg, PureExpr, integer_value_u64_bits, is_cse_call_barrier,
    is_exact_arithmetic_instruction, preserves_exact_arithmetic_provenance, resolve_substitution,
    same_register_class_and_type,
};

#[cfg(test)]
mod tests;
