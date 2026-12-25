// Forward local-slot stores and exact-width loads into later loads, and
// eliminate dead stores to non-escaping or pre-escape entry local slots.

use super::{
    CfgDominators, CleanupIndexPool, InstructionAccessIndex, RegisterUsage, apply_substitutions,
    can_move_provenance_between, entry_block_without_predecessors,
    flush_merged_terminator_provenance, is_entry_fixed, is_non_writing_instruction,
    is_obligation_memory_role, is_plain_store_with_explicit_writes,
    preserves_exact_arithmetic_provenance, remove_deleted_instructions, resolve_substitution,
    same_register_class_and_type, terminator_accepts_merged_provenance,
    terminator_is_pure_transfer, try_stage_merged_provenance,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionKind,
    SelectedMemoryAccessRole, SelectedStructuralTransport, SelectedTerminator,
    SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerValue, ScalarType};

#[derive(Clone, Copy)]
struct TrackedLocalValue {
    slot: LocalStorageSlotId,
    offset: u32,                 // Byte offset from the start of `slot`.
    size: u32,                   // Exact access width in bytes (1, 2, 4, or 8).
    register: VirtualRegisterId, // SSA or edge-only register holding the stored or loaded value.
    from_exact_load: bool, // True when produced by an exact-width Load{8,16,32,64}, so upper carrier bits already match a same-width reload even for signed narrow integers.
}

#[derive(Clone, Copy)]
enum OriginAttachment {
    None,
    Single(VirtualRegisterId),
    Multiple,
}

fn inst_belongs_to_foreign_call(
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
    inst: &selected_instructions::SelectedInstruction,
) -> bool {
    !sorted_foreign_ops.is_empty()
        && !inst.provenance.operations.is_empty()
        && inst
            .provenance
            .operations
            .iter()
            .any(|op| sorted_foreign_ops.binary_search(op).is_ok())
}

fn load_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((1, byte_offset)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((2, byte_offset)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::Load64 { byte_offset } => Some((8, byte_offset)),
        _ => None,
    }
}

fn zero_extended_width_for_constant(value: IntegerValue) -> u8 {
    let unsigned = match value {
        IntegerValue::Unsigned(v) => v,
        IntegerValue::Signed(v) if v >= 0 => v as u128,
        IntegerValue::Signed(_) => return 8,
    };
    if unsigned <= u128::from(u8::MAX) {
        1
    } else if unsigned <= u128::from(u16::MAX) {
        2
    } else if unsigned <= u128::from(u32::MAX) {
        4
    } else {
        8
    }
}

fn compute_known_zero_extended_bytes(
    function: &SelectedFunction,
    usage: &RegisterUsage,
) -> Vec<u8> {
    let vreg_count = function.virtual_registers.len();
    let mut width: Vec<u8> = function
        .virtual_registers
        .iter()
        .map(|vreg| match vreg.scalar_type {
            ScalarType::BooleanBits(width) => u8::try_from(width.bytes()).unwrap_or(8),
            ScalarType::Integer(int) if int.sign() == IntegerSign::Unsigned => match int.bits() {
                Some(8) => 1,
                Some(16) => 2,
                Some(32) => 4,
                _ => 8,
            },
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => 4,
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => 8,
        })
        .collect();
    let mut copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value }
                    if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        let w = zero_extended_width_for_constant(value);
                        width[dst.0 as usize] = width[dst.0 as usize].min(w);
                    }
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                    if inst.operands.len() == 2
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        #[allow(
                            clippy::wildcard_enum_match_arm,
                            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                        )]
                        let w = match inst.kind {
                            SelectedInstructionKind::Load8 { .. } => 1,
                            SelectedInstructionKind::Load16 { .. } => 2,
                            _ => 4,
                        };
                        width[dst.0 as usize] = width[dst.0 as usize].min(w);
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if src != dst && usage.is_ssa_value(dst) {
                        copy_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    if !copy_edges.is_empty()
        && let Some((offsets, edge_indices)) =
            build_vreg_edge_csr(vreg_count, &copy_edges, |(src, _)| src.0 as usize)
    {
        let mut in_worklist = vec![false; vreg_count];
        let mut worklist: std::collections::VecDeque<u32> = std::collections::VecDeque::new();
        for (vreg_index, &w) in width.iter().enumerate() {
            if w < 8 && offsets[vreg_index] < offsets[vreg_index + 1] {
                in_worklist[vreg_index] = true;
                worklist.push_back(vreg_index as u32);
            }
        }
        while let Some(src_u32) = worklist.pop_front() {
            let src_index = src_u32 as usize;
            in_worklist[src_index] = false;
            let src_width = width[src_index];
            let start = offsets[src_index] as usize;
            let end = offsets[src_index + 1] as usize;
            for &edge_index in &edge_indices[start..end] {
                let dst_index = copy_edges[edge_index as usize].1.0 as usize;
                if dst_index < vreg_count && src_width < width[dst_index] {
                    width[dst_index] = src_width;
                    if offsets[dst_index] < offsets[dst_index + 1] && !in_worklist[dst_index] {
                        in_worklist[dst_index] = true;
                        worklist.push_back(dst_index as u32);
                    }
                }
            }
        }
    }
    width
}

fn build_vreg_edge_csr<T>(
    vreg_count: usize,
    edges: &[T],
    edge_src: impl Fn(&T) -> usize,
) -> Option<(Vec<u32>, Vec<u32>)> {
    if vreg_count > u32::MAX as usize || edges.len() > u32::MAX as usize {
        return None;
    }
    let mut offsets = vec![0u32; vreg_count + 1];
    for edge in edges {
        let src_index = edge_src(edge);
        if src_index < vreg_count {
            offsets[src_index + 1] += 1;
        }
    }
    for vreg_index in 0..vreg_count {
        offsets[vreg_index + 1] += offsets[vreg_index];
    }
    let total_edges = offsets[vreg_count] as usize;
    let mut cursor = offsets[..vreg_count].to_vec();
    let mut edge_indices = vec![0u32; total_edges];
    for (edge_index, edge) in edges.iter().enumerate() {
        let src_index = edge_src(edge);
        if src_index < vreg_count {
            let write_slot = cursor[src_index] as usize;
            edge_indices[write_slot] = edge_index as u32;
            cursor[src_index] += 1;
        }
    }
    Some((offsets, edge_indices))
}

fn can_take_return_fixed_use(function: &SelectedFunction, reg: VirtualRegisterId) -> bool {
    let Some(vreg) = function.virtual_registers.get(reg.0 as usize) else {
        return false;
    };
    !matches!(
        vreg.origin,
        VirtualRegisterOrigin::InstructionScratch { .. } | VirtualRegisterOrigin::ActivationOwner
    )
}

/// Counts fixed-view uses of each register inside `SelectedTerminator::Return`
/// and marks registers that have any fixed-view operand outside `Return`.
fn analyze_fixed_uses(function: &SelectedFunction) -> (Vec<bool>, Vec<u32>) {
    let n = function.virtual_registers.len();
    let mut non_return_fixed = vec![false; n];
    let mut return_fixed_uses = vec![0u32; n];
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if op.fixed_view.is_some()
                    && let Some(slot) = non_return_fixed.get_mut(op.virtual_register.0 as usize)
                {
                    *slot = true;
                }
            }
        }
        let is_return = matches!(block.terminator, SelectedTerminator::Return { .. });
        for op in &terminator_instruction(&block.terminator).operands {
            if op.fixed_view.is_some() {
                let idx = op.virtual_register.0 as usize;
                if idx < n {
                    if is_return && op.access == RegisterOperandAccess::Use {
                        return_fixed_uses[idx] = return_fixed_uses[idx].saturating_add(1);
                    } else {
                        non_return_fixed[idx] = true;
                    }
                }
            }
        }
    }
    (non_return_fixed, return_fixed_uses)
}

fn invalidate_range(
    stored: &mut Vec<TrackedLocalValue>,
    slot: LocalStorageSlotId,
    offset: u32,
    size: u32,
) {
    let end = offset.saturating_add(size);
    stored.retain(|entry| {
        !(entry.slot == slot
            && entry.offset < end
            && offset < entry.offset.saturating_add(entry.size))
    });
}

fn resolve_if_active(
    reg: VirtualRegisterId,
    substitutions: &[Option<VirtualRegisterId>],
) -> VirtualRegisterId {
    if substitutions.is_empty() {
        reg
    } else {
        resolve_substitution(reg, substitutions)
    }
}

/// Forward local-slot stores (`Store64` and 1/2/4/8-byte `Store` writes through
/// a local-slot `FrameAddress` / `AddressOffset`) and repeated exact-width local
/// loads into later `Load8`/`Load16`/`Load32`/`Load64` reads of the same
/// `(slot, offset, width)` within the same block or across single-predecessor
/// pure control-flow edges when no intervening call, opaque write, or
/// overlapping store can alter that slot.
#[cfg(test)]
pub(super) fn forward_local_slot_loads(
    function: &mut SelectedFunction,
    shared_cfg: &mut Option<CfgDominators>,
) -> bool {
    let foreign_ops = super::collect_sorted_foreign_call_operations(function);
    let mut index_pool = CleanupIndexPool::default();
    let mut reusable_cfg = None;
    let mut cfg_scratch = super::dominators_and_mutability::CfgDomScratch::default();
    forward_local_slot_loads_with_cfg_scratch(
        function,
        shared_cfg,
        &mut reusable_cfg,
        &mut cfg_scratch,
        &mut index_pool,
        &foreign_ops,
    )
}

pub(super) fn forward_local_slot_loads_with_cfg_scratch(
    function: &mut SelectedFunction,
    shared_cfg: &mut Option<CfgDominators>,
    reusable_cfg: &mut Option<CfgDominators>,
    cfg_scratch: &mut super::dominators_and_mutability::CfgDomScratch,
    index_pool: &mut CleanupIndexPool,
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let mut has_local_addr = false;
    let mut has_store = false;
    let mut local_load_count = 0u8;
    let mut has_narrow_load = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_local_addr = true,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_store = true,
                SelectedInstructionKind::Store {
                    byte_size: 1 | 2 | 4 | 8,
                    ..
                } => {
                    has_store = true;
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. } => {
                    local_load_count = local_load_count.saturating_add(1);
                    has_narrow_load = true;
                }
                SelectedInstructionKind::Load64 { .. } => {
                    local_load_count = local_load_count.saturating_add(1);
                }
                _ => {}
            }
            if has_local_addr && has_narrow_load && (has_store || local_load_count >= 2) {
                break;
            }
        }
        if has_local_addr && has_narrow_load && (has_store || local_load_count >= 2) {
            break;
        }
    }
    if !has_local_addr || local_load_count == 0 || (!has_store && local_load_count < 2) {
        return false;
    }

    let mut indexes = index_pool.take_or_rebuild(function);
    let _ = indexes.edge_transported(function);
    let _ = indexes.exact_arithmetic_operands(function);
    let _ = indexes.origin_index(function);
    let inst_accesses = &indexes.inst_accesses;
    let usage = &indexes.usage;
    let edge_transported = indexes.edge_transported_slice();
    let exact_arithmetic_operands = indexes.exact_arithmetic_operands_slice();
    let origin_index = indexes
        .origin_index
        .as_ref()
        .expect("origin index initialized above");
    let known_zero_ext_bytes = if has_narrow_load {
        compute_known_zero_extended_bytes(function, usage)
    } else {
        Vec::new()
    };
    let (non_return_fixed, return_fixed_uses) = analyze_fixed_uses(function);
    let mut fixed_use_assigned: Vec<bool> = (0..vreg_count)
        .map(|i| usage.has_fixed_operand(VirtualRegisterId(i as u32)))
        .collect();

    // Map every SSA `FrameAddress { slot: Local(slot), byte_offset }` (and SSA
    // `CopyI64` / `AddressOffset` derivations of it) to `(slot, byte_offset)`,
    // and track SSA pointers derived from entry `StructuralParameter`s (which
    // point to caller-owned storage and cannot alias any function-local slot).
    let mut local_addr: Vec<Option<(LocalStorageSlotId, u32)>> = vec![None; vreg_count];
    let mut param_ptr: Vec<bool> = vec![false; vreg_count];
    let mut has_param_ptr = false;
    for vreg in &function.virtual_registers {
        if matches!(
            vreg.origin,
            VirtualRegisterOrigin::StructuralParameter { .. }
        ) && usage.is_ssa_value(vreg.id)
            && (vreg.id.0 as usize) < vreg_count
        {
            param_ptr[vreg.id.0 as usize] = true;
            has_param_ptr = true;
        }
    }
    let mut addr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    let mut param_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut has_local_addr_root = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        local_addr[dst.0 as usize] = Some((slot, byte_offset));
                        has_local_addr_root = true;
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, 0));
                        if has_param_ptr {
                            param_edges.push((src, dst));
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, byte_offset));
                        if has_param_ptr {
                            param_edges.push((src, dst));
                        }
                    }
                }
                SelectedInstructionKind::ByteViewAddress
                | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                | SelectedInstructionKind::ShiftedAluI64 {
                    op: selected_instructions::ShiftedAluOp::Add,
                    ..
                } if has_param_ptr
                    && inst.operands.len() == 3
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[2].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[2].early_clobber
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
                    }
                }
                SelectedInstructionKind::MultiplyAddI64
                    if has_param_ptr
                        && inst.operands.len() == 4
                        && inst.operands[2].access == RegisterOperandAccess::Use
                        && inst.operands[3].access == RegisterOperandAccess::Def
                        && inst.operands[2].fixed_view.is_none()
                        && inst.operands[3].fixed_view.is_none()
                        && inst.operands[2].tied_to.is_none()
                        && inst.operands[3].tied_to.is_none()
                        && !inst.operands[2].early_clobber
                        && !inst.operands[3].early_clobber
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[2].virtual_register;
                    let dst = inst.operands[3].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    if !has_local_addr_root {
        index_pool.store_valid(indexes);
        return false;
    }
    if !addr_edges.is_empty()
        && let Some((offsets, edge_indices)) =
            build_vreg_edge_csr(vreg_count, &addr_edges, |(src, _, _)| src.0 as usize)
    {
        let mut worklist: std::collections::VecDeque<u32> = std::collections::VecDeque::new();
        for (vreg_index, slot_entry) in local_addr.iter().enumerate() {
            if slot_entry.is_some() && offsets[vreg_index] < offsets[vreg_index + 1] {
                worklist.push_back(vreg_index as u32);
            }
        }
        while let Some(src_u32) = worklist.pop_front() {
            let src_index = src_u32 as usize;
            let Some((slot, off)) = local_addr[src_index] else {
                continue;
            };
            let start = offsets[src_index] as usize;
            let end = offsets[src_index + 1] as usize;
            for &edge_index in &edge_indices[start..end] {
                let (_, dst, delta) = addr_edges[edge_index as usize];
                let dst_idx = dst.0 as usize;
                if dst_idx < vreg_count
                    && local_addr[dst_idx].is_none()
                    && let Some(new_off) = off.checked_add(delta)
                {
                    local_addr[dst_idx] = Some((slot, new_off));
                    if offsets[dst_idx] < offsets[dst_idx + 1] {
                        worklist.push_back(dst_idx as u32);
                    }
                }
            }
        }
    }
    if has_param_ptr
        && !param_edges.is_empty()
        && let Some((offsets, edge_indices)) =
            build_vreg_edge_csr(vreg_count, &param_edges, |(src, _)| src.0 as usize)
    {
        let mut worklist: std::collections::VecDeque<u32> = std::collections::VecDeque::new();
        for (vreg_index, &is_param) in param_ptr.iter().enumerate() {
            if is_param && offsets[vreg_index] < offsets[vreg_index + 1] {
                worklist.push_back(vreg_index as u32);
            }
        }
        while let Some(src_u32) = worklist.pop_front() {
            let src_index = src_u32 as usize;
            let start = offsets[src_index] as usize;
            let end = offsets[src_index + 1] as usize;
            for &edge_index in &edge_indices[start..end] {
                let dst_idx = param_edges[edge_index as usize].1.0 as usize;
                if dst_idx < vreg_count && !param_ptr[dst_idx] {
                    param_ptr[dst_idx] = true;
                    if offsets[dst_idx] < offsets[dst_idx + 1] {
                        worklist.push_back(dst_idx as u32);
                    }
                }
            }
        }
    }

    let cfg = shared_cfg.get_or_insert_with(|| {
        CfgDominators::compute_with_scratch(function, reusable_cfg.take(), cfg_scratch)
    });
    let edge_pred_counts = &cfg.edge_pred_counts;

    let mut substitutions: Vec<Option<VirtualRegisterId>> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut merged_term_prov: Vec<Option<selected_instructions::SelectedInstructionProvenance>> =
        Vec::new();
    let mut any_forwarded = false;

    struct ForwardCtx<'a> {
        function: &'a SelectedFunction,
        inst_accesses: &'a InstructionAccessIndex,
        usage: &'a RegisterUsage,
        edge_transported: &'a [bool],
        exact_arithmetic_operands: &'a [bool],
        origin_index: &'a selected_instructions::compaction::OriginInstructionIndex,
        known_zero_ext_bytes: &'a [u8],
        non_return_fixed: &'a [bool],
        return_fixed_uses: &'a [u32],
        fixed_use_assigned: &'a mut [bool],
        local_addr: &'a [Option<(LocalStorageSlotId, u32)>],
        param_ptr: &'a [bool],
        sorted_foreign_ops: &'a [semantic_vocabulary::OperationId],
        cfg: &'a CfgDominators,
        edge_pred_counts: &'a [u32],
        substitutions: &'a mut Vec<Option<VirtualRegisterId>>,
        deleted: &'a mut Vec<bool>,
        merged_term_prov: &'a mut Vec<Option<selected_instructions::SelectedInstructionProvenance>>,
        any_forwarded: &'a mut bool,
    }

    fn scan_block(block_idx: usize, stored: &mut Vec<TrackedLocalValue>, ctx: &mut ForwardCtx<'_>) {
        let block = &ctx.function.blocks[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        for (pos, inst) in block.instructions.iter().enumerate() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            match inst.kind {
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    if byte_offset.checked_add(8).is_some() {
                        invalidate_range(stored, slot, byte_offset, 8);
                        if !inst.operands.is_empty()
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.operands[1..]
                                .iter()
                                .all(|op| op.access == RegisterOperandAccess::Def)
                            && inst.implicit_defs.is_empty()
                        {
                            let val = resolve_if_active(
                                inst.operands[0].virtual_register,
                                ctx.substitutions,
                            );
                            if ctx.usage.is_ssa_value(val)
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.usage.has_tied_use(val)
                                && !ctx.usage.has_fixed_operand(val)
                                && ctx.edge_transported.get(val.0 as usize) == Some(&false)
                            {
                                stored.push(TrackedLocalValue {
                                    slot,
                                    offset: byte_offset,
                                    size: 8,
                                    register: val,
                                    from_exact_load: false,
                                });
                            }
                        }
                    } else {
                        stored.retain(|entry| entry.slot != slot);
                    }
                    continue;
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty() =>
                {
                    let ptr =
                        resolve_if_active(inst.operands[0].virtual_register, ctx.substitutions);
                    if let Some((slot, addr_off)) =
                        ctx.local_addr.get(ptr.0 as usize).copied().flatten()
                        && let Some(total_off) = addr_off.checked_add(byte_offset)
                        && total_off.checked_add(u32::from(byte_size)).is_some()
                    {
                        let size = u32::from(byte_size);
                        invalidate_range(stored, slot, total_off, size);
                        if matches!(byte_size, 1 | 2 | 4 | 8)
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && !inst.operands[1].early_clobber
                        {
                            let val = resolve_if_active(
                                inst.operands[1].virtual_register,
                                ctx.substitutions,
                            );
                            if ctx.usage.is_ssa_value(val)
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.usage.has_tied_use(val)
                                && !ctx.usage.has_fixed_operand(val)
                                && ctx.edge_transported.get(val.0 as usize) == Some(&false)
                            {
                                stored.push(TrackedLocalValue {
                                    slot,
                                    offset: total_off,
                                    size,
                                    register: val,
                                    from_exact_load: false,
                                });
                            }
                        }
                        continue;
                    }
                }
                _ => {}
            }

            if let Some((load_size, load_off)) = load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
            {
                let base = resolve_if_active(inst.operands[0].virtual_register, ctx.substitutions);
                let dst = inst.operands[1].virtual_register;
                if let Some((slot, addr_off)) =
                    ctx.local_addr.get(base.0 as usize).copied().flatten()
                    && let Some(total_off) = addr_off.checked_add(load_off)
                {
                    let dst_return_fixed_uses = ctx
                        .return_fixed_uses
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(0);
                    let dst_only_unfixed_or_single_return_fixed =
                        ctx.non_return_fixed.get(dst.0 as usize) == Some(&false)
                            && dst_return_fixed_uses <= 1;
                    let inst_has_work = !inst.provenance.work.is_empty();
                    let inst_has_obl = inst.provenance.has_any_obligations();
                    let has_obligation_access = ctx.inst_accesses.of(inst.id).iter().any(|&idx| {
                        is_obligation_memory_role(&ctx.function.memory_accesses[idx as usize].role)
                    });
                    let can_forward = inst.provenance.edges.is_empty()
                        && !has_obligation_access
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
                        && ctx.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.origin_index.has_other(inst.id, dst)
                        && !ctx.usage.has_tied_use(dst)
                        && dst_only_unfixed_or_single_return_fixed
                        && ctx.edge_transported.get(dst.0 as usize) == Some(&false);
                    let needs_return_fixed = dst_return_fixed_uses > 0;
                    let foreign_call_load_allowed =
                        !inst_belongs_to_foreign_call(ctx.sorted_foreign_ops, inst)
                            || (matches!(slot, LocalStorageSlotId::Structural { .. })
                                && inst.provenance.values.is_empty()
                                && matches!(
                                    ctx.function
                                        .virtual_registers
                                        .get(dst.0 as usize)
                                        .map(|vreg| vreg.origin),
                                    Some(VirtualRegisterOrigin::AbiTransport { .. })
                                ));
                    if can_forward
                        && foreign_call_load_allowed
                        && let Some(entry) = stored.iter().copied().find(|entry| {
                            entry.slot == slot
                                && entry.offset == total_off
                                && entry.size == load_size
                                && same_register_class_and_type(ctx.function, entry.register, dst)
                                && preserves_exact_arithmetic_provenance(
                                    ctx.function,
                                    ctx.exact_arithmetic_operands,
                                    dst,
                                    entry.register,
                                )
                                && (entry.from_exact_load
                                    || load_size == 8
                                    || u32::from(
                                        ctx.known_zero_ext_bytes
                                            .get(entry.register.0 as usize)
                                            .copied()
                                            .unwrap_or(8),
                                    ) <= load_size)
                                && (!needs_return_fixed
                                    || (can_take_return_fixed_use(ctx.function, entry.register)
                                        && ctx.fixed_use_assigned.get(entry.register.0 as usize)
                                            == Some(&false)))
                        })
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
                        if !term_accepts_prov
                            || try_stage_merged_provenance(
                                &mut ctx.merged_term_prov[block_idx],
                                &terminator_instruction(&block.terminator).provenance,
                                inst,
                            )
                        {
                            if needs_return_fixed
                                && let Some(flag) =
                                    ctx.fixed_use_assigned.get_mut(entry.register.0 as usize)
                            {
                                *flag = true;
                            }
                            ctx.substitutions[dst.0 as usize] = Some(entry.register);
                            ctx.deleted[inst.id.0 as usize] = true;
                            *ctx.any_forwarded = true;
                            continue;
                        }
                    }
                    // Record unforwarded local loads so later identical reads in
                    // the same block or single-predecessor children reuse `dst`.
                    if !stored.is_empty() {
                        stored.retain(|entry| entry.register != dst);
                    }
                    if ctx.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.usage.has_tied_use(dst)
                        && !ctx.usage.has_fixed_operand(dst)
                        && ctx.edge_transported.get(dst.0 as usize) == Some(&false)
                    {
                        if !stored.is_empty() {
                            stored.retain(|entry| {
                                !(entry.slot == slot
                                    && entry.offset == total_off
                                    && entry.size == load_size)
                            });
                        }
                        stored.push(TrackedLocalValue {
                            slot,
                            offset: total_off,
                            size: load_size,
                            register: dst,
                            from_exact_load: true,
                        });
                    }
                    continue;
                }
            }

            if stored.is_empty() {
                continue;
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|entry| entry.register != op.virtual_register);
                }
            }
            if is_non_writing_instruction(inst.kind) {
                continue;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore256 { .. }
                    | SelectedInstructionKind::PackedStore512 { .. }
            ) && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && let Some(ptr_op) = inst.operands.first()
                && ptr_op.access == RegisterOperandAccess::Use
            {
                let ptr = resolve_if_active(ptr_op.virtual_register, ctx.substitutions);
                if ctx.param_ptr.get(ptr.0 as usize).copied().unwrap_or(false) {
                    continue;
                }
            }
            let indices = ctx.inst_accesses.of(inst.id);
            if !is_plain_store_with_explicit_writes(
                inst.kind,
                &ctx.function.memory_accesses,
                indices,
            ) {
                stored.clear();
                continue;
            }
            for &idx in indices {
                match ctx.function.memory_accesses[idx as usize].role {
                    SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                    SelectedMemoryAccessRole::WriteLocal { slot } => {
                        stored.retain(|entry| entry.slot != slot);
                    }
                    // An indexed write may hit local backing storage even when
                    // it leaves the view descriptor unchanged. Only the proven
                    // local offsets and caller-owned pointers above can narrow
                    // which cached bytes survive the write.
                    SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::ReadReturnedView { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                    | SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::ReadBacking
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::ReadBackingSpan
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::ReadLocal { .. } => {
                        stored.clear();
                        break;
                    }
                }
            }
        }
    }

    fn walk_dom_tree(
        block_idx: usize,
        mut stored: Vec<TrackedLocalValue>,
        ctx: &mut ForwardCtx<'_>,
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        scan_block(block_idx, &mut stored, ctx);
        if ctx.cfg.dom_children(block_idx).is_empty() {
            return;
        }
        let block = &ctx.function.blocks[block_idx];
        let term = terminator_instruction(&block.terminator);
        // Pure control-flow terminators (`Jump` / `ConditionalBranch*`) record
        // the program counter (`rip` / `pc`) in `implicit_defs` on real
        // targets; they never write local storage slots or clobber tracked
        // virtual registers (`term.clobbers` and explicit defs are checked
        // separately).
        let can_propagate = !stored.is_empty()
            && terminator_is_pure_transfer(&block.terminator)
            && term.clobbers.is_empty()
            && ctx.inst_accesses.of(term.id).is_empty();
        if can_propagate {
            for op in &term.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|entry| entry.register != op.virtual_register);
                }
            }
        }
        let succs = if can_propagate && !stored.is_empty() {
            crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator)
        } else {
            crate::instruction_selection::selection::transport::TerminatorSuccessors::empty()
        };
        let entry_idx = ctx.cfg.entry_idx;
        let child_count = ctx.cfg.dom_children(block_idx).len();
        for child_pos in 0..child_count {
            let child_idx = ctx.cfg.dom_children(block_idx)[child_pos] as usize;
            let child_block_id = ctx.function.blocks[child_idx].id;
            let child_stored = if can_propagate
                && !stored.is_empty()
                && Some(child_idx) != entry_idx
                && ctx.edge_pred_counts[child_idx] == 1
                && let Some(succ) = succs.iter().find(|s| s.block == child_block_id)
            {
                let mut next = if child_pos + 1 == child_count {
                    std::mem::take(&mut stored)
                } else {
                    stored.clone()
                };
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        next.retain(|entry| entry.register != parameter);
                    }
                }
                if let Some(case) = &succ.structural_case {
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers { parameter, .. }
                            | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                next.retain(|entry| entry.register != parameter);
                            }
                            _ => {}
                        }
                    }
                }
                next
            } else {
                Vec::new()
            };
            walk_dom_tree(child_idx, child_stored, ctx, visited);
        }
    }

    let mut ctx = ForwardCtx {
        function,
        inst_accesses,
        usage,
        edge_transported,
        exact_arithmetic_operands,
        origin_index,
        known_zero_ext_bytes: &known_zero_ext_bytes,
        non_return_fixed: &non_return_fixed,
        return_fixed_uses: &return_fixed_uses,
        fixed_use_assigned: &mut fixed_use_assigned,
        local_addr: &local_addr,
        param_ptr: &param_ptr,
        sorted_foreign_ops,
        cfg,
        edge_pred_counts,
        substitutions: &mut substitutions,
        deleted: &mut deleted,
        merged_term_prov: &mut merged_term_prov,
        any_forwarded: &mut any_forwarded,
    };

    let mut visited = vec![false; function.blocks.len()];
    if let Some(entry_idx) = cfg.entry_idx {
        walk_dom_tree(entry_idx, Vec::new(), &mut ctx, &mut visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            let mut stored = Vec::new();
            scan_block(block_idx, &mut stored, &mut ctx);
        }
    }

    if !any_forwarded {
        index_pool.store_valid(indexes);
        return false;
    }

    // Resolve transitive substitution chains before rewriting uses.
    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, &substitutions));
        }
    }
    apply_substitutions(function, &substitutions);
    flush_merged_terminator_provenance(function, &mut merged_term_prov);
    remove_deleted_instructions(function, &deleted);
    index_pool.store_reusable(indexes);
    true
}

#[path = "dead_store_elimination.rs"]
mod dead_store_elimination;
#[cfg(test)]
#[path = "tests.rs"]
mod tests;

#[cfg(test)]
pub(super) use dead_store_elimination::eliminate_dead_local_slot_stores;
pub(super) use dead_store_elimination::eliminate_dead_local_slot_stores_with_indexes;
