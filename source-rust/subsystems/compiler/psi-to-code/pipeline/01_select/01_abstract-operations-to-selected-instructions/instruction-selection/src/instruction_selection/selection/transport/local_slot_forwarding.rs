// Forward local-slot stores and exact-width loads into later loads, and
// eliminate dead stores to non-escaping or pre-escape entry local slots.

use super::{
    CfgDominators, InstructionAccessIndex, RegisterUsage, SharedCleanupIndexes,
    apply_substitutions, can_move_provenance_between, entry_block_without_predecessors,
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
    let mut shared_indexes = None;
    forward_local_slot_loads_with_indexes(function, shared_cfg, &mut shared_indexes, &foreign_ops)
}

pub(super) fn forward_local_slot_loads_with_indexes(
    function: &mut SelectedFunction,
    shared_cfg: &mut Option<CfgDominators>,
    shared_indexes: &mut Option<SharedCleanupIndexes>,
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

    let mut indexes = shared_indexes
        .take()
        .unwrap_or_else(|| SharedCleanupIndexes::new(function));
    let _ = indexes.edge_transported(function);
    let _ = indexes.exact_arithmetic_operands(function);
    let inst_accesses = &indexes.inst_accesses;
    let usage = &indexes.usage;
    let edge_transported = indexes.edge_transported.as_deref().unwrap_or(&[]);
    let exact_arithmetic_operands = indexes.exact_arithmetic_operands.as_deref().unwrap_or(&[]);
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
        *shared_indexes = Some(indexes);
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

    let cfg = shared_cfg.get_or_insert_with(|| CfgDominators::compute(function));
    let edge_pred_counts = &cfg.edge_pred_counts;

    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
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
                            if (ctx.usage.is_ssa_value(val)
                                || ctx.usage.is_edge_only_parameter(val))
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.usage.has_tied_use(val)
                                && !ctx.usage.has_fixed_operand(val)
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
                            if (ctx.usage.is_ssa_value(val)
                                || ctx.usage.is_edge_only_parameter(val))
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.usage.has_tied_use(val)
                                && !ctx.usage.has_fixed_operand(val)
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
                    let dst_only_unfixed_or_single_return_fixed = !ctx
                        .non_return_fixed
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(true)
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
                        && !ctx
                            .edge_transported
                            .get(dst.0 as usize)
                            .copied()
                            .unwrap_or(true);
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
                                        && !ctx
                                            .fixed_use_assigned
                                            .get(entry.register.0 as usize)
                                            .copied()
                                            .unwrap_or(true)))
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
        let can_propagate = !stored.is_empty()
            && terminator_is_pure_transfer(&block.terminator)
            && term.clobbers.is_empty()
            && term.implicit_defs.is_empty()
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
        origin_index: &origin_index,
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
        *shared_indexes = Some(indexes);
        return false;
    }

    // Resolve transitive substitution chains before rewriting uses.
    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, &substitutions));
        }
    }
    apply_substitutions(function, &substitutions);
    flush_merged_terminator_provenance(function, merged_term_prov);
    remove_deleted_instructions(function, &deleted);
    true
}

fn is_range_covered(
    written: &[(LocalStorageSlotId, u32, u32)],
    slot: LocalStorageSlotId,
    start: u32,
    end: u32,
) -> bool {
    if start >= end {
        return false;
    }
    let mut stack_intervals = [(0u32, 0u32); 16];
    let mut stack_count = 0usize;
    let mut overflow_intervals: Vec<(u32, u32)> = Vec::new();
    for &(s, w_start, w_end) in written {
        if s != slot || w_end <= start || w_start >= end {
            continue;
        }
        let clipped_start = w_start.max(start);
        let clipped_end = w_end.min(end);
        if clipped_start == start && clipped_end == end {
            return true;
        }
        if overflow_intervals.is_empty() && stack_count < stack_intervals.len() {
            stack_intervals[stack_count] = (clipped_start, clipped_end);
            stack_count += 1;
        } else {
            if overflow_intervals.is_empty() {
                overflow_intervals.reserve(stack_count + 4);
                overflow_intervals.extend_from_slice(&stack_intervals[..stack_count]);
            }
            overflow_intervals.push((clipped_start, clipped_end));
        }
    }
    let intervals: &mut [(u32, u32)] = if !overflow_intervals.is_empty() {
        &mut overflow_intervals
    } else {
        &mut stack_intervals[..stack_count]
    };
    if intervals.is_empty() {
        return false;
    }
    if intervals.len() > 1 && !intervals.is_sorted() {
        intervals.sort_unstable();
    }
    let mut covered = start;
    for &(lo, hi) in intervals.iter() {
        if lo > covered {
            return false;
        }
        covered = covered.max(hi);
        if covered >= end {
            return true;
        }
    }
    covered >= end
}

fn pointer_load_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((1, byte_offset)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((2, byte_offset)),
        SelectedInstructionKind::Load32 { byte_offset }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::Load64 { byte_offset }
        | SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => Some((8, byte_offset)),
        SelectedInstructionKind::PackedLoad128 { byte_offset } => Some((16, byte_offset)),
        SelectedInstructionKind::PackedLoad256 { byte_offset } => Some((32, byte_offset)),
        SelectedInstructionKind::PackedLoad512 { byte_offset } => Some((64, byte_offset)),
        _ => None,
    }
}

fn pointer_store_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8) => Some((u32::from(byte_size), byte_offset)),
        SelectedInstructionKind::PackedStore32 { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::PackedStore64 { byte_offset } => Some((8, byte_offset)),
        SelectedInstructionKind::PackedStore128 { byte_offset } => Some((16, byte_offset)),
        SelectedInstructionKind::PackedStore256 { byte_offset } => Some((32, byte_offset)),
        SelectedInstructionKind::PackedStore512 { byte_offset } => Some((64, byte_offset)),
        _ => None,
    }
}

fn frame_load_byte_size_and_offset(
    kind: SelectedInstructionKind,
) -> Option<(LocalStorageSlotId, u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Load8Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 1, byte_offset)),
        SelectedInstructionKind::Load16Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 2, byte_offset)),
        SelectedInstructionKind::Load32Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 4, byte_offset)),
        SelectedInstructionKind::Load64Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 8, byte_offset)),
        SelectedInstructionKind::PackedLoad128Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 16, byte_offset)),
        _ => None,
    }
}

fn frame_store_byte_size_and_offset(
    kind: SelectedInstructionKind,
) -> Option<(LocalStorageSlotId, u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::Store8Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 1, byte_offset)),
        SelectedInstructionKind::Store16Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 2, byte_offset)),
        SelectedInstructionKind::Store32Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 4, byte_offset)),
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 8, byte_offset)),
        SelectedInstructionKind::PackedStore128Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, 16, byte_offset)),
        _ => None,
    }
}

fn is_dse_call_or_barrier(kind: SelectedInstructionKind) -> bool {
    kind.effect().call_or_barrier
}

fn compute_ssa_const_u64(function: &SelectedFunction, usage: &RegisterUsage) -> Vec<Option<u64>> {
    let vreg_count = function.virtual_registers.len();
    let mut const_u64 = vec![None; vreg_count];
    let mut copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut any_const = false;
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
                    if usage.is_ssa_value(dst)
                        && (dst.0 as usize) < vreg_count
                        && let Some(c) = match value {
                            IntegerValue::Unsigned(v) => u64::try_from(v).ok(),
                            IntegerValue::Signed(v) => i64::try_from(v).ok().map(|n| n as u64),
                        }
                    {
                        const_u64[dst.0 as usize] = Some(c);
                        any_const = true;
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
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        copy_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    if any_const
        && !copy_edges.is_empty()
        && let Some((offsets, edge_indices)) =
            build_vreg_edge_csr(vreg_count, &copy_edges, |(src, _)| src.0 as usize)
    {
        let mut worklist: std::collections::VecDeque<u32> = std::collections::VecDeque::new();
        for (vreg_index, entry) in const_u64.iter().enumerate() {
            if entry.is_some() && offsets[vreg_index] < offsets[vreg_index + 1] {
                worklist.push_back(vreg_index as u32);
            }
        }
        while let Some(src_u32) = worklist.pop_front() {
            let src_index = src_u32 as usize;
            let Some(val) = const_u64[src_index] else {
                continue;
            };
            let start = offsets[src_index] as usize;
            let end = offsets[src_index + 1] as usize;
            for &edge_index in &edge_indices[start..end] {
                let dst_idx = copy_edges[edge_index as usize].1.0 as usize;
                if dst_idx < vreg_count && const_u64[dst_idx].is_none() {
                    const_u64[dst_idx] = Some(val);
                    if offsets[dst_idx] < offsets[dst_idx + 1] {
                        worklist.push_back(dst_idx as u32);
                    }
                }
            }
        }
    }
    const_u64
}

fn is_provenance_host_instruction(kind: SelectedInstructionKind) -> bool {
    !is_dse_call_or_barrier(kind)
}

/// Eliminate dead stores (`Store64`, `Store{8,16,32}Frame`, `PackedStore128Frame`,
/// 1/2/4/8-byte `Store`, `PackedStore{32,64,128,256}`, and constant-size `ZeroBytes`)
/// to `LocalStorageSlotId::Structural` slots when either:
/// 1. The slot never escapes anywhere in the function and either no load overlaps the
///    stored byte range or later stores in the same block overwrite every byte before
///    any overlapping load executes, or
/// 2. In a predecessor-free entry block, before the slot's address first escapes and
///    before any intervening read, call, or barrier, later unconditional stores in the
///    same entry block overwrite every byte of the stored range (eliding dead zero-init
///    even when the slot is later passed to a call or copied out).
///
/// Also cleans up pure SSA `MaterializeI64` / `PackedMaterializeZero` / `CopyI64` /
/// `AddressOffset` instructions that lose their last use as a result (leaving
/// `FrameAddress` and `AddressLocal` evidence rows intact for Stage 07/09).
#[cfg(test)]
pub(super) fn eliminate_dead_local_slot_stores(
    function: &mut SelectedFunction,
    shared_cfg: Option<&CfgDominators>,
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let mut shared_indexes = None;
    eliminate_dead_local_slot_stores_with_indexes(
        function,
        shared_cfg,
        &mut shared_indexes,
        sorted_foreign_ops,
    )
}

pub(super) fn eliminate_dead_local_slot_stores_with_indexes(
    function: &mut SelectedFunction,
    shared_cfg: Option<&CfgDominators>,
    shared_indexes: &mut Option<SharedCleanupIndexes>,
    sorted_foreign_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let mut candidate_slots: Vec<LocalStorageSlotId> = Vec::new();
    let mut has_bulk_byte_op = false;
    let mut has_candidate_store = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::CopyBytes
            ) {
                has_bulk_byte_op = true;
            }
            if !has_candidate_store
                && (frame_store_byte_size_and_offset(inst.kind).is_some()
                    || pointer_store_byte_size_and_offset(inst.kind).is_some()
                    || inst.kind == SelectedInstructionKind::ZeroBytes)
            {
                has_candidate_store = true;
            }
            if let Some(slot @ LocalStorageSlotId::Structural { .. }) = inst.kind.local_slot() {
                candidate_slots.push(slot);
            }
        }
    }
    if candidate_slots.is_empty() || !has_candidate_store {
        return false;
    }
    if candidate_slots.len() > 1 {
        if !candidate_slots.is_sorted() {
            candidate_slots.sort_unstable();
        }
        candidate_slots.dedup();
    }
    const NO_SLOT_INDEX: u32 = u32::MAX;
    if candidate_slots.len() >= NO_SLOT_INDEX as usize {
        return false;
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct SlotOffset {
        slot_idx: u32,
        byte_offset: u32,
    }
    impl SlotOffset {
        const NONE: Self = Self {
            slot_idx: NO_SLOT_INDEX,
            byte_offset: 0,
        };
        fn is_some(self) -> bool {
            self.slot_idx != NO_SLOT_INDEX
        }
        fn get(self) -> Option<(usize, u32)> {
            (self.slot_idx != NO_SLOT_INDEX).then_some((self.slot_idx as usize, self.byte_offset))
        }
    }
    let lookup_local_addr =
        |table: &[SlotOffset], reg: VirtualRegisterId| -> Option<(usize, u32)> {
            table.get(reg.0 as usize).copied().and_then(SlotOffset::get)
        };

    let mut indexes = shared_indexes
        .take()
        .unwrap_or_else(|| SharedCleanupIndexes::new(function));
    let _ = indexes.edge_transported(function);
    let inst_accesses = &indexes.inst_accesses;
    let usage = &indexes.usage;
    let edge_transported = indexes.edge_transported.as_deref().unwrap_or(&[]);
    let const_u64 = if has_bulk_byte_op {
        compute_ssa_const_u64(function, usage)
    } else {
        Vec::new()
    };

    let slot_index = |slots: &[LocalStorageSlotId], slot: LocalStorageSlotId| -> Option<usize> {
        slots.binary_search(&slot).ok()
    };
    let mut slot_sizes: Vec<u32> = vec![0; candidate_slots.len()];
    for slot_info in &function.local_storage_slots {
        if let Some(idx) = slot_index(&candidate_slots, slot_info.id) {
            slot_sizes[idx] = slot_info.byte_size;
        }
    }

    let mut escaped = vec![false; candidate_slots.len()];
    let mut never_elide = vec![false; candidate_slots.len()];
    let mut addr_clean = vec![true; candidate_slots.len()];
    let mark_escaped =
        |escaped: &mut [bool], slots: &[LocalStorageSlotId], slot: LocalStorageSlotId| {
            if let Some(idx) = slot_index(slots, slot) {
                escaped[idx] = true;
            }
        };

    // Slots named in foreign-call result homes are observable and must never
    // have stores elided.
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            let slot = LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            };
            if let Some(idx) = slot_index(&candidate_slots, slot) {
                escaped[idx] = true;
                never_elide[idx] = true;
            }
        }
    }

    // Propagate SSA `FrameAddress(Local(slot), off)` through `CopyI64` and
    // `AddressOffset` chains; any malformed/non-SSA/overflowing derivation
    // marks its slot escaped and unclean.
    let mut local_addr: Vec<SlotOffset> = vec![SlotOffset::NONE; vreg_count];
    let mut any_local_addr_root = false;
    let mut addr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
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
                } => {
                    if let Some(s_idx) = slot_index(&candidate_slots, slot) {
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && !inst.operands[0].early_clobber
                            && inst.implicit_defs.is_empty()
                        {
                            let dst = inst.operands[0].virtual_register;
                            if usage.is_ssa_value(dst)
                                && !is_entry_fixed(function, dst)
                                && (dst.0 as usize) < vreg_count
                            {
                                local_addr[dst.0 as usize] = SlotOffset {
                                    slot_idx: s_idx as u32,
                                    byte_offset,
                                };
                                any_local_addr_root = true;
                            } else {
                                escaped[s_idx] = true;
                                addr_clean[s_idx] = false;
                            }
                        } else {
                            escaped[s_idx] = true;
                            addr_clean[s_idx] = false;
                        }
                    }
                }
                _ if frame_store_byte_size_and_offset(inst.kind).is_some()
                    || frame_load_byte_size_and_offset(inst.kind).is_some() => {}
                _ if inst.kind.local_slot().is_some() => {
                    if let Some(slot) = inst.kind.local_slot() {
                        mark_escaped(&mut escaped, &candidate_slots, slot);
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
                    addr_edges.push((
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        0,
                    ));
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
                    addr_edges.push((
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        byte_offset,
                    ));
                }
                _ => {}
            }
        }
    }
    if any_local_addr_root && !addr_edges.is_empty() {
        let Some((offsets, edge_indices)) =
            build_vreg_edge_csr(vreg_count, &addr_edges, |(src, _, _)| src.0 as usize)
        else {
            *shared_indexes = Some(indexes);
            return false;
        };
        let mut worklist: std::collections::VecDeque<u32> = std::collections::VecDeque::new();
        for (vreg_index, entry) in local_addr.iter().enumerate() {
            if entry.is_some() && offsets[vreg_index] < offsets[vreg_index + 1] {
                worklist.push_back(vreg_index as u32);
            }
        }
        while let Some(src_u32) = worklist.pop_front() {
            let src_index = src_u32 as usize;
            let Some((s_idx, base_off)) = local_addr[src_index].get() else {
                continue;
            };
            let start = offsets[src_index] as usize;
            let end = offsets[src_index + 1] as usize;
            for &edge_index in &edge_indices[start..end] {
                let (_, dst, delta) = addr_edges[edge_index as usize];
                let dst_idx = dst.0 as usize;
                if !usage.is_ssa_value(dst)
                    || is_entry_fixed(function, dst)
                    || dst_idx >= vreg_count
                {
                    escaped[s_idx] = true;
                    addr_clean[s_idx] = false;
                    continue;
                }
                let Some(total_off) = base_off.checked_add(delta) else {
                    escaped[s_idx] = true;
                    addr_clean[s_idx] = false;
                    continue;
                };
                let target = SlotOffset {
                    slot_idx: s_idx as u32,
                    byte_offset: total_off,
                };
                if !local_addr[dst_idx].is_some() {
                    local_addr[dst_idx] = target;
                    if offsets[dst_idx] < offsets[dst_idx + 1] {
                        worklist.push_back(dst_idx as u32);
                    }
                } else if local_addr[dst_idx] != target {
                    escaped[s_idx] = true;
                    addr_clean[s_idx] = false;
                    if let Some((other_idx, _)) = local_addr[dst_idx].get() {
                        escaped[other_idx] = true;
                        addr_clean[other_idx] = false;
                    }
                }
            }
        }
    }

    // Any spill-address metadata pointing to a derived local address escapes it.
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            if let Some((s_idx, _)) = lookup_local_addr(&local_addr, register) {
                escaped[s_idx] = true;
                never_elide[s_idx] = true;
            }
            if let Some((s_idx, _)) = lookup_local_addr(&local_addr, vreg.id) {
                escaped[s_idx] = true;
                never_elide[s_idx] = true;
            }
        }
    }

    // Inspect every use of every `local_addr` register and every terminator
    // structural binding/case to determine which slots stay strictly non-escaping,
    // and collect all read ranges `(start, end)` per slot.
    let max_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .map(|i| i.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut recognized_slot_inst = vec![false; max_inst_id];
    let mut raw_slot_reads: Vec<(u32, u32, u32)> = Vec::new();

    // Protect any instruction referenced by the origin of a virtual register
    // that still has a use, edge transport, or non-SSA definition.
    let mut has_protected_origin = vec![false; max_inst_id];
    for vreg in &function.virtual_registers {
        if let Some(orig) = vreg.origin.origin_instruction()
            && (orig.0 as usize) < max_inst_id
            && (usage.uses_of(vreg.id) > 0
                || !usage.is_ssa_value(vreg.id)
                || edge_transported
                    .get(vreg.id.0 as usize)
                    .copied()
                    .unwrap_or(true))
        {
            has_protected_origin[orig.0 as usize] = true;
        }
    }

    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                ..
            } = inst.kind
                && slot_index(&candidate_slots, slot).is_some()
            {
                recognized_slot_inst[inst.id.0 as usize] = true;
                continue;
            }
            if let Some((slot, width, byte_offset)) = frame_store_byte_size_and_offset(inst.kind)
                && let Some(s_idx) = slot_index(&candidate_slots, slot)
            {
                if byte_offset.checked_add(width).is_some() {
                    recognized_slot_inst[inst.id.0 as usize] = true;
                } else {
                    escaped[s_idx] = true;
                }
                for op in &inst.operands {
                    if op.access != RegisterOperandAccess::Def
                        && let Some((val_slot, _)) =
                            lookup_local_addr(&local_addr, op.virtual_register)
                    {
                        escaped[val_slot] = true;
                    }
                }
                continue;
            }
            if let Some((slot, width, byte_offset)) = frame_load_byte_size_and_offset(inst.kind)
                && let Some(s_idx) = slot_index(&candidate_slots, slot)
            {
                if let Some(end) = byte_offset.checked_add(width) {
                    recognized_slot_inst[inst.id.0 as usize] = true;
                    raw_slot_reads.push((s_idx as u32, byte_offset, end));
                } else {
                    escaped[s_idx] = true;
                }
                continue;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
            ) && inst.operands.len() == 2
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
                continue;
            }
            if let Some((store_size, store_off)) = pointer_store_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
            {
                // Operand 1 (value stored) must never leak a local address!
                if let Some((val_slot, _)) =
                    lookup_local_addr(&local_addr, inst.operands[1].virtual_register)
                {
                    escaped[val_slot] = true;
                }
                if let Some((s_idx, addr_off)) =
                    lookup_local_addr(&local_addr, inst.operands[0].virtual_register)
                {
                    if addr_off
                        .checked_add(store_off)
                        .and_then(|o| o.checked_add(store_size))
                        .is_some()
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }
            if let Some((load_size, load_off)) = pointer_load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
            {
                if let Some((s_idx, addr_off)) =
                    lookup_local_addr(&local_addr, inst.operands[0].virtual_register)
                {
                    if let Some(total_off) = addr_off.checked_add(load_off)
                        && let Some(end) = total_off.checked_add(load_size)
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                        raw_slot_reads.push((s_idx as u32, total_off, end));
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }
            if inst.kind == SelectedInstructionKind::ZeroBytes
                && inst.operands.len() == 3
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Def
                && !inst.operands.iter().any(|op| op.early_clobber)
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
            {
                if let Some((cnt_slot, _)) =
                    lookup_local_addr(&local_addr, inst.operands[1].virtual_register)
                {
                    escaped[cnt_slot] = true;
                }
                if let Some((s_idx, addr_off)) =
                    lookup_local_addr(&local_addr, inst.operands[0].virtual_register)
                {
                    let const_len = const_u64
                        .get(inst.operands[1].virtual_register.0 as usize)
                        .copied()
                        .flatten()
                        .and_then(|v| u32::try_from(v).ok());
                    if let Some(len) = const_len
                        && len > 0
                        && addr_off
                            .checked_add(len)
                            .is_some_and(|end| end <= slot_sizes[s_idx])
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }

            // Any other instruction touching a `local_addr` register escapes its slot.
            for op in &inst.operands {
                if let Some((s_idx, _)) = lookup_local_addr(&local_addr, op.virtual_register) {
                    escaped[s_idx] = true;
                }
            }
        }

        // Terminator operands and successor edges escape any local slot or address they touch.
        for op in &terminator_instruction(&block.terminator).operands {
            if let Some((s_idx, _)) = lookup_local_addr(&local_addr, op.virtual_register) {
                escaped[s_idx] = true;
            }
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    for reg in [argument, parameter] {
                        if let Some((s_idx, _)) = lookup_local_addr(&local_addr, reg) {
                            escaped[s_idx] = true;
                        }
                    }
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Unused => {}
                    SelectedStructuralTransport::WholeValue {
                        argument,
                        destination,
                        ..
                    } => {
                        if let Some((s_idx, _)) = lookup_local_addr(&local_addr, argument) {
                            escaped[s_idx] = true;
                        }
                        mark_escaped(&mut escaped, &candidate_slots, destination);
                    }
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => {
                        match base {
                            SelectedAddressBase::Register(reg) => {
                                if let Some((s_idx, _)) = lookup_local_addr(&local_addr, reg) {
                                    escaped[s_idx] = true;
                                }
                            }
                            SelectedAddressBase::Local(slot) => {
                                mark_escaped(&mut escaped, &candidate_slots, slot);
                            }
                        }
                        mark_escaped(&mut escaped, &candidate_slots, destination);
                    }
                }
            }
            if let Some(case) = &succ.structural_case {
                match case.source {
                    SelectedCaseDispatchSource::Local { slot } => {
                        mark_escaped(&mut escaped, &candidate_slots, slot);
                    }
                    SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                        if let Some((s_idx, _)) = lookup_local_addr(&local_addr, pointer) {
                            escaped[s_idx] = true;
                        }
                    }
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        for reg in [argument, parameter] {
                            if let Some((s_idx, _)) = lookup_local_addr(&local_addr, reg) {
                                escaped[s_idx] = true;
                            }
                        }
                    }
                }
            }
        }
    }

    // Any unrecognized memory access referencing a candidate slot escapes it.
    for access in &function.memory_accesses {
        let slot = match access.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot } => Some(slot),
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => None,
        };
        if let Some(slot) = slot
            && let Some(s_idx) = slot_index(&candidate_slots, slot)
            && !recognized_slot_inst
                .get(access.instruction.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            escaped[s_idx] = true;
        }
    }

    // For a predecessor-free entry block, find the earliest instruction index in
    // that block at which each slot's address can escape. Before that index, no
    // external pointer can alias the slot, so in-block overwrites kill earlier
    // stores (such as zero-initialization) to that slot even if it escapes later.
    let entry_without_preds = shared_cfg.map_or_else(
        || entry_block_without_predecessors(function),
        |cfg| cfg.entry_idx.filter(|_| !cfg.entry_has_preds),
    );
    let entry_pre_escape_idx: Option<(usize, Vec<u32>)> = entry_without_preds.and_then(|e_idx| {
        let block = &function.blocks[e_idx];
        let block_len_u32 = u32::try_from(block.instructions.len()).ok()?;
        let mut first_escape = vec![block_len_u32; candidate_slots.len()];
        for (i_pos, inst) in block.instructions.iter().enumerate() {
            let i_pos_u32 = i_pos as u32;
            let is_recognized = recognized_slot_inst
                .get(inst.id.0 as usize)
                .copied()
                .unwrap_or(false);
            if let Some(slot) = inst.kind.local_slot()
                && !is_recognized
                && let Some(s_idx) = slot_index(&candidate_slots, slot)
            {
                first_escape[s_idx] = first_escape[s_idx].min(i_pos_u32);
            }
            let is_tracked_addr_copy = matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
            ) && inst.operands.len() == 2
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
                && lookup_local_addr(&local_addr, inst.operands[1].virtual_register).is_some();
            let is_safe_copy_bytes = inst.kind == SelectedInstructionKind::CopyBytes
                && inst.operands.len() == 5
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Use;
            if !is_recognized && !is_safe_copy_bytes {
                for &access_idx in inst_accesses.of(inst.id) {
                    if let SelectedMemoryAccessRole::ReadLocal { slot }
                    | SelectedMemoryAccessRole::WriteLocal { slot } =
                        function.memory_accesses[access_idx as usize].role
                        && let Some(s_idx) = slot_index(&candidate_slots, slot)
                    {
                        first_escape[s_idx] = first_escape[s_idx].min(i_pos_u32);
                    }
                }
            }
            for (op_pos, op) in inst.operands.iter().enumerate() {
                if op.access == RegisterOperandAccess::Def {
                    continue;
                }
                let Some((s_idx, _)) = lookup_local_addr(&local_addr, op.virtual_register) else {
                    continue;
                };
                let safe_pos = if is_tracked_addr_copy {
                    op_pos == 0
                } else if is_safe_copy_bytes {
                    op_pos == 0 || op_pos == 1
                } else {
                    is_recognized && op_pos == 0
                };
                if !safe_pos {
                    first_escape[s_idx] = first_escape[s_idx].min(i_pos_u32);
                }
            }
        }
        Some((e_idx, first_escape))
    });

    if escaped.iter().all(|&e| e) && entry_pre_escape_idx.is_none() {
        return false;
    }

    // Build flat CSR read-range table lazily only for non-escaping slots.
    let mut slot_read_offsets: Vec<u32> = Vec::new();
    let mut slot_read_ranges: Vec<(u32, u32)> = Vec::new();
    if !raw_slot_reads.is_empty() && escaped.iter().any(|&e| !e) {
        if raw_slot_reads.len() > u32::MAX as usize {
            return false;
        }
        let slot_count = candidate_slots.len();
        let mut counts = vec![0u32; slot_count + 1];
        let mut total_kept = 0usize;
        for &(s_idx_u32, _, _) in &raw_slot_reads {
            let s_idx = s_idx_u32 as usize;
            if !escaped[s_idx] {
                counts[s_idx + 1] += 1;
                total_kept += 1;
            }
        }
        if total_kept > 0 {
            for s_idx in 0..slot_count {
                counts[s_idx + 1] += counts[s_idx];
            }
            let mut ranges = vec![(0u32, 0u32); total_kept];
            let mut write_cursor = counts[..slot_count].to_vec();
            for &(s_idx_u32, start_off, end_off) in &raw_slot_reads {
                let s_idx = s_idx_u32 as usize;
                if !escaped[s_idx] {
                    let pos = write_cursor[s_idx] as usize;
                    ranges[pos] = (start_off, end_off);
                    write_cursor[s_idx] += 1;
                }
            }
            slot_read_offsets = counts;
            slot_read_ranges = ranges;
        }
    }

    let mut deleted: Vec<bool> = Vec::new();
    let mut merged_term_prov: Vec<Option<selected_instructions::SelectedInstructionProvenance>> =
        Vec::new();
    let mut merged_host_prov: Vec<
        Option<(usize, selected_instructions::SelectedInstructionProvenance)>,
    > = Vec::new();
    let mut any_deleted = false;

    let mut written_after: Vec<(LocalStorageSlotId, u32, u32)> = Vec::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let entry_escape = entry_pre_escape_idx
            .as_ref()
            .filter(|(e_idx, _)| *e_idx == block_idx)
            .map(|(_, first_escape)| first_escape.as_slice());
        // A surviving non-call instruction in the block (such as `FrameAddress`)
        // can host provenance if the terminator rejects merged provenance.
        let host_pos = if term_accepts_prov {
            None
        } else {
            block.instructions.iter().position(|inst| {
                matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                    && !inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
            })
        };
        let can_merge_prov = term_accepts_prov || host_pos.is_some();
        written_after.clear();
        for (i_pos, inst) in block.instructions.iter().enumerate().rev() {
            if is_dse_call_or_barrier(inst.kind) {
                written_after.clear();
                continue;
            }
            if inst.kind == SelectedInstructionKind::CopyBytes
                && inst.operands.len() == 5
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use
                && inst.operands[2].access == RegisterOperandAccess::Use
            {
                let src_slot = lookup_local_addr(&local_addr, inst.operands[0].virtual_register);
                let dst_slot = lookup_local_addr(&local_addr, inst.operands[1].virtual_register);
                if let Some((s_src, _)) = src_slot
                    && !written_after.is_empty()
                {
                    let slot = candidate_slots[s_src];
                    written_after.retain(|&(s, _, _)| s != slot);
                }
                if let Some((s_dst, dst_off)) = dst_slot
                    && src_slot.map(|(s, _)| s) != Some(s_dst)
                    && !never_elide[s_dst]
                    && addr_clean[s_dst]
                    && (!escaped[s_dst]
                        || entry_escape.is_some_and(|fe| (i_pos as u32) < fe[s_dst]))
                    && let Some(len) = const_u64
                        .get(inst.operands[2].virtual_register.0 as usize)
                        .copied()
                        .flatten()
                        .and_then(|v| u32::try_from(v).ok())
                    && len > 0
                    && let Some(end) = dst_off.checked_add(len)
                    && end <= slot_sizes[s_dst]
                {
                    written_after.push((candidate_slots[s_dst], dst_off, end));
                }
                continue;
            }

            // Recognized local load invalidates any overlapping `written_after` entries.
            let load_target = if let Some((slot, load_size, load_off)) =
                frame_load_byte_size_and_offset(inst.kind)
            {
                slot_index(&candidate_slots, slot).and_then(|s_idx| {
                    load_off
                        .checked_add(load_size)
                        .map(|end| (s_idx, load_off, end))
                })
            } else if let Some((load_size, load_off)) = pointer_load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
            {
                lookup_local_addr(&local_addr, inst.operands[0].virtual_register).and_then(
                    |(s_idx, addr_off)| {
                        let start = addr_off.checked_add(load_off)?;
                        let end = start.checked_add(load_size)?;
                        Some((s_idx, start, end))
                    },
                )
            } else {
                None
            };
            if let Some((s_idx, r_start, r_end)) = load_target {
                if !written_after.is_empty() {
                    let slot = candidate_slots[s_idx];
                    written_after.retain(|&(s, w_start, w_end)| {
                        !(s == slot && w_start < r_end && r_start < w_end)
                    });
                }
                continue;
            }

            // Recognized local write (`Store`, `Store64`, `Store*Frame`, `PackedStore*`,
            // `PackedStore128Frame`, or constant-size `ZeroBytes`).
            let store_target: Option<(usize, u32, u32, bool)> =
                if let Some((slot, store_size, byte_offset)) =
                    frame_store_byte_size_and_offset(inst.kind)
                {
                    slot_index(&candidate_slots, slot).and_then(|s_idx| {
                        byte_offset
                            .checked_add(store_size)
                            .map(|end| (s_idx, byte_offset, end, false))
                    })
                } else if let Some((store_size, byte_offset)) =
                    pointer_store_byte_size_and_offset(inst.kind)
                    && inst.operands.len() == 2
                {
                    lookup_local_addr(&local_addr, inst.operands[0].virtual_register).and_then(
                        |(s_idx, addr_off)| {
                            let start = addr_off.checked_add(byte_offset)?;
                            let end = start.checked_add(store_size)?;
                            Some((s_idx, start, end, false))
                        },
                    )
                } else if inst.kind == SelectedInstructionKind::ZeroBytes
                    && inst.operands.len() == 3
                {
                    lookup_local_addr(&local_addr, inst.operands[0].virtual_register).and_then(
                        |(s_idx, addr_off)| {
                            let len = const_u64
                                .get(inst.operands[1].virtual_register.0 as usize)
                                .copied()
                                .flatten()
                                .and_then(|v| u32::try_from(v).ok())?;
                            if len == 0 {
                                return None;
                            }
                            let end = addr_off.checked_add(len)?;
                            (end <= slot_sizes[s_idx]).then_some((s_idx, addr_off, end, true))
                        },
                    )
                } else {
                    None
                };

            let Some((s_idx, start, end, is_zero_bytes)) = store_target else {
                // Any other instruction touching a local_addr conservatively clears
                // `written_after` for that slot unless it is a tracked address copy.
                let is_tracked_addr_copy = matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                ) && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Def
                    && lookup_local_addr(&local_addr, inst.operands[1].virtual_register).is_some();
                if !written_after.is_empty() && !is_tracked_addr_copy {
                    for op in &inst.operands {
                        if op.access != RegisterOperandAccess::Def
                            && let Some((touched_idx, _)) =
                                lookup_local_addr(&local_addr, op.virtual_register)
                        {
                            let slot = candidate_slots[touched_idx];
                            written_after.retain(|&(s, _, _)| s != slot);
                        }
                    }
                }
                continue;
            };

            let non_escaping = !escaped[s_idx];
            let entry_pre_escape = !never_elide[s_idx]
                && addr_clean[s_idx]
                && entry_escape.is_some_and(|fe| (i_pos as u32) < fe[s_idx]);
            if !non_escaping && !entry_pre_escape {
                continue;
            }
            let slot = candidate_slots[s_idx];
            let dead_unread = non_escaping
                && (slot_read_offsets.is_empty()
                    || !slot_read_ranges
                        [slot_read_offsets[s_idx] as usize..slot_read_offsets[s_idx + 1] as usize]
                        .iter()
                        .any(|&(r_start, r_end)| r_start < end && start < r_end));
            let dead_overwritten = is_range_covered(&written_after, slot, start, end);
            let clobbers_ok = inst.clobbers.is_empty() || is_zero_bytes;
            let inst_has_work = !inst.provenance.work.is_empty();
            let inst_has_obl = inst.provenance.has_any_obligations();
            let has_obligation_access = inst_accesses.of(inst.id).iter().any(|&idx| {
                is_obligation_memory_role(&function.memory_accesses[idx as usize].role)
            });
            let dest_pos = if term_accepts_prov {
                block.instructions.len()
            } else if let Some(h_pos) = host_pos {
                h_pos
            } else {
                i_pos
            };
            let can_delete = (dead_unread || dead_overwritten)
                && clobbers_ok
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && !has_protected_origin[inst.id.0 as usize]
                && !has_obligation_access
                && !inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
                && inst.provenance.edges.is_empty()
                && (can_merge_prov
                    || (inst.provenance.operations.is_empty()
                        && inst.provenance.values.is_empty()
                        && !inst_has_work
                        && !inst_has_obl))
                && can_move_provenance_between(
                    block,
                    &function.boundary_settlements,
                    i_pos,
                    dest_pos,
                    inst_has_work,
                    inst_has_obl,
                );
            let staged = if can_delete {
                if deleted.is_empty() {
                    deleted.resize(max_inst_id, false);
                    merged_term_prov.resize(function.blocks.len(), None);
                    merged_host_prov.resize(function.blocks.len(), None);
                }
                if term_accepts_prov {
                    try_stage_merged_provenance(
                        &mut merged_term_prov[block_idx],
                        &terminator_instruction(&block.terminator).provenance,
                        inst,
                    )
                } else if let Some(h_pos) = host_pos {
                    let mut slot = merged_host_prov[block_idx].as_ref().map(|(_, p)| p.clone());
                    if try_stage_merged_provenance(
                        &mut slot,
                        &block.instructions[h_pos].provenance,
                        inst,
                    ) {
                        if let Some(prov) = slot {
                            merged_host_prov[block_idx] = Some((h_pos, prov));
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    true
                }
            } else {
                false
            };
            if staged {
                deleted[inst.id.0 as usize] = true;
                any_deleted = true;
            } else {
                written_after.push((slot, start, end));
            }
        }
    }

    if !any_deleted {
        *shared_indexes = Some(indexes);
        return false;
    }

    // Clean up pure SSA producers (`MaterializeI64`, `PackedMaterializeZero`,
    // `CopyI64`, `AddressOffset`) whose last uses were only the deleted dead
    // stores. Leave `FrameAddress` and its `AddressLocal` rows untouched for
    // Stage 07/09.
    let live_usage = &mut indexes.usage;
    for block in &function.blocks {
        for inst in &block.instructions {
            if deleted[inst.id.0 as usize] {
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        live_usage.decrement_use(op.virtual_register);
                    }
                }
            }
        }
    }
    // Pre-index virtual register origins by instruction id so checking for
    // another live attached origin during pure-producer cleanup is O(1) in the
    // common single-vreg case instead of O(V) per instruction.
    let mut origin_attachments = vec![OriginAttachment::None; max_inst_id];
    for vreg in &function.virtual_registers {
        if let Some(orig) = vreg.origin.origin_instruction()
            && (orig.0 as usize) < max_inst_id
        {
            let entry = &mut origin_attachments[orig.0 as usize];
            *entry = match *entry {
                OriginAttachment::None => OriginAttachment::Single(vreg.id),
                OriginAttachment::Single(existing) if existing == vreg.id => {
                    OriginAttachment::Single(existing)
                }
                OriginAttachment::Single(_) | OriginAttachment::Multiple => {
                    OriginAttachment::Multiple
                }
            };
        }
    }

    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let host_pos = if term_accepts_prov {
            None
        } else {
            block.instructions.iter().position(|inst| {
                !deleted[inst.id.0 as usize]
                    && is_provenance_host_instruction(inst.kind)
                    && matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                    && !inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
            })
        };
        let can_merge_prov = term_accepts_prov || host_pos.is_some();
        for (i_pos, inst) in block.instructions.iter().enumerate().rev() {
            if deleted[inst.id.0 as usize] || inst_belongs_to_foreign_call(sorted_foreign_ops, inst)
            {
                continue;
            }
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
            )]
            let def_reg = match inst.kind {
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::PackedMaterializeZero
                    if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber =>
                {
                    inst.operands[0].virtual_register
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber =>
                {
                    inst.operands[1].virtual_register
                }
                _ => continue,
            };
            let inst_has_work = !inst.provenance.work.is_empty();
            let inst_has_obl = inst.provenance.has_any_obligations();
            let dest_pos = if term_accepts_prov {
                block.instructions.len()
            } else if let Some(h_pos) = host_pos {
                h_pos
            } else {
                i_pos
            };
            if live_usage.uses_of(def_reg) != 0
                || !live_usage.is_ssa_value(def_reg)
                || is_entry_fixed(function, def_reg)
                || edge_transported
                    .get(def_reg.0 as usize)
                    .copied()
                    .unwrap_or(true)
                || !inst.clobbers.is_empty()
                || !inst.implicit_defs.is_empty()
                || !inst.implicit_uses.is_empty()
                || !inst_accesses.of(inst.id).is_empty()
                || !inst.provenance.edges.is_empty()
                || !(can_merge_prov
                    || (inst.provenance.operations.is_empty()
                        && inst.provenance.values.is_empty()
                        && !inst_has_work
                        && !inst_has_obl))
                || !can_move_provenance_between(
                    block,
                    &function.boundary_settlements,
                    i_pos,
                    dest_pos,
                    inst_has_work,
                    inst_has_obl,
                )
            {
                continue;
            }
            // Verify no other live, non-SSA, or edge-transported vreg has its
            // origin attached to this instruction.
            let is_protected_origin_vreg = |reg: VirtualRegisterId| -> bool {
                live_usage.uses_of(reg) > 0
                    || !live_usage.is_ssa_value(reg)
                    || edge_transported
                        .get(reg.0 as usize)
                        .copied()
                        .unwrap_or(true)
            };
            let other_origin_live = match origin_attachments[inst.id.0 as usize] {
                OriginAttachment::None => false,
                OriginAttachment::Single(only_vreg) => {
                    only_vreg != def_reg && is_protected_origin_vreg(only_vreg)
                }
                OriginAttachment::Multiple => function.virtual_registers.iter().any(|r| {
                    r.id != def_reg
                        && r.origin.origin_instruction() == Some(inst.id)
                        && is_protected_origin_vreg(r.id)
                }),
            };
            if !other_origin_live {
                let staged = if term_accepts_prov {
                    try_stage_merged_provenance(
                        &mut merged_term_prov[block_idx],
                        &terminator_instruction(&block.terminator).provenance,
                        inst,
                    )
                } else if let Some(h_pos) = host_pos {
                    let mut slot = merged_host_prov[block_idx].as_ref().map(|(_, p)| p.clone());
                    if try_stage_merged_provenance(
                        &mut slot,
                        &block.instructions[h_pos].provenance,
                        inst,
                    ) {
                        if let Some(prov) = slot {
                            merged_host_prov[block_idx] = Some((h_pos, prov));
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    true
                };
                if !staged {
                    continue;
                }
                deleted[inst.id.0 as usize] = true;
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        live_usage.decrement_use(op.virtual_register);
                    }
                }
            }
        }
    }

    flush_merged_terminator_provenance(function, merged_term_prov);
    for (block_idx, host_opt) in merged_host_prov.into_iter().enumerate() {
        if let Some((h_pos, prov)) = host_opt {
            function.blocks[block_idx].instructions[h_pos].provenance = prov;
        }
    }
    remove_deleted_instructions(function, &deleted);
    true
}

#[cfg(test)]
mod tests {
    use super::super::cleanup;
    use super::super::tests::make_view_function;
    use register_model::{
        RegisterClassId, RegisterConstraintKey, RegisterOperandAccess, RegisterViewId,
    };
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedOperand, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, ValueId,
    };

    fn gpr_class() -> RegisterClassId {
        RegisterClassId(0)
    }

    fn u32_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
    }

    fn i32_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
    }

    fn u64_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn op(pos: u16, reg: u32, access: RegisterOperandAccess) -> SelectedOperand {
        SelectedOperand {
            operand: pos,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr_class(),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(1),
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn vreg(id: u32, def_inst: u32, scalar_type: ScalarType) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type,
            class: gpr_class(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(def_inst),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    #[test]
    fn indexed_writes_can_overwrite_a_previously_loaded_local() {
        let place = PlaceId::new(1).unwrap();
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place,
        };
        let index = ValueId::new(2).unwrap();
        let value = ValueId::new(3).unwrap();
        let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
        let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([3; 32]);
        let length = ValueId::new(4).unwrap();
        let load = |id, dst| {
            inst(
                id,
                SelectedInstructionKind::Load8 { byte_offset: 2 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, dst, RegisterOperandAccess::Def),
                ],
            )
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(37),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            load(3, 3),
            inst(
                4,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 1,
                },
                vec![
                    op(0, 4, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            load(6, 5),
            inst(
                7,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Use),
                    op(2, 6, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let registers = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 3, u64_ty()),
            vreg(4, 4, u64_ty()),
            vreg(5, 6, u64_ty()),
            vreg(6, 7, u64_ty()),
        ];
        for role in [
            SelectedMemoryAccessRole::WriteIndexedPrimitive {
                index,
                value,
                stride: 1,
                extent: Some(4),
                obligation,
                accepted_fact,
            },
            SelectedMemoryAccessRole::WriteIndexedStructural {
                index,
                stride: 1,
                extent: Some(4),
                obligation,
                accepted_fact,
            },
            SelectedMemoryAccessRole::WriteElementView {
                index,
                length,
                obligation,
                accepted_fact,
            },
            SelectedMemoryAccessRole::WriteByteSequence {
                index,
                value,
                length,
                obligation,
                accepted_fact,
            },
        ] {
            let access = SelectedMemoryAccess {
                instruction: SelectedInstructionId(5),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(5).unwrap()),
                place,
                byte_offset: 0,
                byte_count: 1,
                role,
            };
            let mut function =
                make_view_function(instructions.clone(), registers.clone(), vec![access], 6);
            assert!(
                !super::forward_local_slot_loads(&mut function, &mut None),
                "{role:?} can write byte 2"
            );
        }
    }

    #[test]
    fn forwards_sub64_unsigned_store_and_address_offset_while_preserving_sibling_fields() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x1122_3344),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x5566_7788),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::AddressOffset { byte_offset: 4 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                7,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 4, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Use),
                    op(2, 6, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u32_ty()),
            vreg(1, 1, u32_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 3, u64_ty()),
            vreg(4, 6, u32_ty()),
            vreg(5, 7, u32_ty()),
            vreg(6, 8, u32_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
        cleanup(&mut func);

        let load32_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
            .count();
        assert_eq!(
            load32_count, 0,
            "both non-overlapping u32 loads must forward"
        );
        let add = func.blocks[0]
            .instructions
            .iter()
            .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .unwrap();
        assert_eq!(add.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(add.operands[1].virtual_register, VirtualRegisterId(1));
    }

    #[test]
    fn rejects_signed_narrow_store_to_load_and_overlapping_stores_but_reuses_exact_loads() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(2).unwrap(),
            place: PlaceId::new(2).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(-1),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 2,
                    byte_size: 1,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                7,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Use),
                    op(2, 5, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, i32_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 3, i32_ty()),
            vreg(3, 4, i32_ty()),
            vreg(4, 6, i32_ty()),
            vreg(5, 7, i32_ty()),
        ];
        let accesses = vec![SelectedMemoryAccess {
            instruction: SelectedInstructionId(5),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
            place: PlaceId::new(2).unwrap(),
            byte_offset: 2,
            byte_count: 1,
            role: SelectedMemoryAccessRole::WriteLocal { slot },
        }];
        let mut func = make_view_function(instructions, vregs, accesses, 5);
        cleanup(&mut func);

        let load32_defs: Vec<_> = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
            .map(|i| i.operands[1].virtual_register)
            .collect();
        assert_eq!(
            load32_defs.len(),
            2,
            "first Load32 stays (signed i32), second Load32 forwards from first, third stays after overlapping byte store"
        );
        let add = func.blocks[0]
            .instructions
            .iter()
            .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .unwrap();
        assert_eq!(add.operands[0].virtual_register, load32_defs[0]);
        assert_eq!(add.operands[1].virtual_register, load32_defs[1]);
    }

    #[test]
    fn forwards_narrow_u64_constant_into_return_fixed_view_across_write_place_sibling() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(4).unwrap(),
            place: PlaceId::new(4).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(99),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 5, u64_ty()),
        ];
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
                place: PlaceId::new(4).unwrap(),
                byte_offset: 0,
                byte_count: 4,
                role: SelectedMemoryAccessRole::WritePlace,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(4),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
                place: PlaceId::new(4).unwrap(),
                byte_offset: 8,
                byte_count: 8,
                role: SelectedMemoryAccessRole::WritePlace,
            },
        ];
        let mut func = make_view_function(instructions, vregs, accesses, 3);
        func.blocks[0].instructions.pop();
        if let SelectedTerminator::Return { instruction, .. } = &mut func.blocks[0].terminator {
            instruction.kind = SelectedInstructionKind::ReturnScalar;
            let mut ret_op = op(0, 3, RegisterOperandAccess::Use);
            ret_op.fixed_view = Some(RegisterViewId(0));
            instruction.operands.push(ret_op);
        }
        cleanup(&mut func);

        let load32_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
            .count();
        assert_eq!(
            load32_count, 0,
            "narrow u64 constant stored at offset 0 must forward into Return fixed-view Load32 across WritePlace sibling"
        );
        let SelectedTerminator::Return { instruction, .. } = &func.blocks[0].terminator else {
            panic!("expected Return terminator");
        };
        assert_eq!(
            instruction.operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        assert_eq!(instruction.operands[0].fixed_view, Some(RegisterViewId(0)));
        // Dead Store to the non-escaping slot after forwarding must also be eliminated:
        let store_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
            .count();
        assert_eq!(
            store_count, 0,
            "unread stores to non-escaping slot must be eliminated after forwarding"
        );
    }

    #[test]
    fn eliminates_overwritten_and_unread_stores_while_preserving_partial_overwrite_and_escaping_slots()
     {
        let slot_local = LocalStorageSlotId::Structural {
            operation: OperationId::new(10).unwrap(),
            place: PlaceId::new(10).unwrap(),
        };
        let slot_escaped = LocalStorageSlotId::Structural {
            operation: OperationId::new(11).unwrap(),
            place: PlaceId::new(11).unwrap(),
        };
        let instructions = vec![
            // v0 = 0 (only used by dead zero-init at offset 0..8 -> must become dead)
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            // v1 = 1, v2 = 2, v3 = 3, v4 = 0 (used by partial-overwrite zero-init at offset 16..24)
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(3),
                },
                vec![op(0, 3, RegisterOperandAccess::Def)],
            ),
            inst(
                4,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                vec![op(0, 4, RegisterOperandAccess::Def)],
            ),
            // v5 = FrameAddress(slot_local), v6 = FrameAddress(slot_escaped)
            inst(
                5,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_local),
                    byte_offset: 0,
                },
                vec![op(0, 5, RegisterOperandAccess::Def)],
            ),
            inst(
                6,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_escaped),
                    byte_offset: 0,
                },
                vec![op(0, 6, RegisterOperandAccess::Def)],
            ),
            // Dead overwritten 8-byte zero-init at [0..8), overwritten by [0..4) + [4..8):
            inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            // Dead unread store at [8..16) (no Load overlaps [8..16)):
            inst(
                10,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                ],
            ),
            // Live partial overwrite at [16..24): 8-byte zero + 1-byte tag, read as 8 bytes:
            inst(
                11,
                SelectedInstructionKind::Store {
                    byte_offset: 16,
                    byte_size: 8,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                12,
                SelectedInstructionKind::Store {
                    byte_offset: 16,
                    byte_size: 1,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            // Read [0..8) and [16..24) from slot_local:
            inst(
                13,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 7, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                14,
                SelectedInstructionKind::Load64 { byte_offset: 16 },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 8, RegisterOperandAccess::Def),
                ],
            ),
            // Store to slot_escaped whose address escapes via WrappingAddI64:
            inst(
                15,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 6, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                16,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 7, RegisterOperandAccess::Use),
                    op(1, 8, RegisterOperandAccess::Use),
                    op(2, 9, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                17,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 9, RegisterOperandAccess::Use),
                    op(1, 6, RegisterOperandAccess::Use),
                    op(2, 10, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 3, u64_ty()),
            vreg(4, 4, u64_ty()),
            vreg(5, 5, u64_ty()),
            vreg(6, 6, u64_ty()),
            vreg(7, 13, u64_ty()),
            vreg(8, 14, u64_ty()),
            vreg(9, 16, u64_ty()),
            vreg(10, 17, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 10);
        cleanup(&mut func);

        let surviving_stores: Vec<(u32, u8)> = func.blocks[0]
            .instructions
            .iter()
            .filter_map(|i| {
                if let SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } = i.kind
                {
                    Some((byte_offset, byte_size))
                } else {
                    None
                }
            })
            .collect();
        // Expect: (0,4), (4,4) [for Load64(0)], (16,8), (16,1) [partial overwrite for Load64(16)],
        // and (0,8) on slot_escaped [escaping slot preserved].
        // Deleted: (0,8) overwritten on slot_local and (8,8) unread on slot_local!
        assert_eq!(
            surviving_stores,
            vec![(0, 4), (4, 4), (16, 8), (16, 1), (0, 8)]
        );
    }

    fn u128_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap())
    }

    #[test]
    fn elides_dead_packed128_zero_init_when_entry_block_fully_overwrites_before_escape() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(10).unwrap(),
            place: PlaceId::new(10).unwrap(),
        };
        // Zero-init 16-byte `[i32; 4]` with PackedMaterializeZero + PackedStore128,
        // overwrite all 4 elements with 4-byte Stores, then escape pointer via WrappingAddI64.
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::PackedMaterializeZero,
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(42),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 12,
                    byte_size: 4,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            // Escape pointer AFTER full overwrite:
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                    op(2, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u128_ty()),
            vreg(2, 3, u32_ty()),
            vreg(3, 8, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 3);
        std::sync::Arc::make_mut(&mut func.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 4,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
        cleanup(&mut func);

        let kinds: Vec<SelectedInstructionKind> =
            func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedMaterializeZero
            )),
            "dead PackedStore128 zero-init and PackedMaterializeZero must be elided: {kinds:?}"
        );
        let store_count = kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::Store { byte_size: 4, .. }))
            .count();
        assert_eq!(store_count, 4);
    }

    #[test]
    fn preserves_packed128_zero_init_on_partial_overwrite_or_intervening_read_or_call() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(11).unwrap(),
            place: PlaceId::new(11).unwrap(),
        };
        // Negative twin 1: partial overwrite (only 12 of 16 bytes written) must keep zero-init.
        let add_slot =
            |f: &mut selected_instructions::SelectedFunction, id, byte_size, alignment| {
                std::sync::Arc::make_mut(&mut f.contracts)
                    .local_storage_slots
                    .push(selected_instructions::SelectedLocalStorageSlot {
                        id,
                        byte_size,
                        alignment,
                        reason: selected_instructions::StackSlotReason::for_test_slot(id),
                    });
            };
        let zero_init_prefix = || {
            vec![
                inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    vec![op(0, 0, RegisterOperandAccess::Def)],
                ),
                inst(
                    1,
                    SelectedInstructionKind::PackedMaterializeZero,
                    vec![op(0, 1, RegisterOperandAccess::Def)],
                ),
                inst(
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    vec![
                        op(0, 0, RegisterOperandAccess::Use),
                        op(1, 1, RegisterOperandAccess::Use),
                    ],
                ),
            ]
        };

        // Negative twin 1: only bytes [0..12) overwritten before read of [12..16).
        let mut partial_insts = zero_init_prefix();
        partial_insts.push(inst(
            3,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(7),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ));
        for (id, off) in [(4, 0), (5, 4), (6, 8)] {
            partial_insts.push(inst(
                id,
                SelectedInstructionKind::Store {
                    byte_offset: off,
                    byte_size: 4,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ));
        }
        partial_insts.push(inst(
            7,
            SelectedInstructionKind::Load32 { byte_offset: 12 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ));
        let mut func = make_view_function(
            partial_insts,
            vec![
                vreg(0, 0, u64_ty()),
                vreg(1, 1, u128_ty()),
                vreg(2, 3, u32_ty()),
                vreg(3, 7, u32_ty()),
            ],
            Vec::new(),
            3,
        );
        add_slot(&mut func, slot, 16, 4);
        cleanup(&mut func);
        assert!(
            func.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::PackedStore128 { .. })),
            "partial overwrite must preserve PackedStore128 zero-init"
        );

        // Negative twin 2: intervening Load32 before full overwrite must preserve zero-init.
        let mut read_before_overwrite = zero_init_prefix();
        read_before_overwrite.push(inst(
            3,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ));
        for (id, off) in [(4, 0), (5, 8)] {
            read_before_overwrite.push(inst(
                id,
                SelectedInstructionKind::Store {
                    byte_offset: off,
                    byte_size: 8,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ));
        }
        let mut func2 = make_view_function(
            read_before_overwrite,
            vec![
                vreg(0, 0, u64_ty()),
                vreg(1, 1, u128_ty()),
                vreg(2, 3, u32_ty()),
            ],
            Vec::new(),
            2,
        );
        add_slot(&mut func2, slot, 16, 4);
        cleanup(&mut func2);
        assert!(
            func2.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::PackedStore128 { .. })),
            "intervening read before overwrite must preserve PackedStore128 zero-init"
        );
    }

    #[test]
    fn elides_constant_size_zero_bytes_when_copy_bytes_fully_overwrites_slot() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(12).unwrap(),
            place: PlaceId::new(12).unwrap(),
        };
        let src_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(13).unwrap(),
            place: PlaceId::new(13).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(src_slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(320),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::ZeroBytes,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                    op(2, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::CopyBytes,
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                    op(2, 2, RegisterOperandAccess::Use),
                    op(3, 4, RegisterOperandAccess::Def),
                    op(4, 5, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 6, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 3, u64_ty()),
            vreg(4, 4, u64_ty()),
            vreg(5, 4, u64_ty()),
            vreg(6, 5, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
        let slots = &mut std::sync::Arc::make_mut(&mut func.contracts).local_storage_slots;
        slots.push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 320,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
        slots.push(selected_instructions::SelectedLocalStorageSlot {
            id: src_slot,
            byte_size: 320,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(src_slot),
        });
        cleanup(&mut func);
        assert!(
            !func.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::ZeroBytes),
            "dead ZeroBytes before full-extent CopyBytes overwrite must be elided"
        );
    }

    fn make_foreign_call_record(
        call_instruction: SelectedInstructionId,
        foreign_operation: OperationId,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> selected_instructions::SelectedNormalizedForeignCall {
        let target_profile = target::TargetProfile::LinuxX64;
        let entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
            calling_conventions::CallingPolicy::native_for_target(target_profile.native_target()),
            &calling_conventions::CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap()
        .plan()
        .clone();
        let locator = target::normalize_foreign_locator(
            target::ForeignLocatorCandidate::ElfVersioned {
                object: b"libc.so.6".to_vec(),
                symbol: b"memcpy".to_vec(),
                version: b"GLIBC_2.14".to_vec(),
            },
            target_profile,
        )
        .unwrap();
        selected_instructions::SelectedNormalizedForeignCall {
            transport: Default::default(),
            instruction: call_instruction,
            invocation_site: foreign_operation.into(),
            call: target_vocabulary::LegalizedNormalizedForeignCall {
                suspension_crossing: None,
                boundary,
                provider_execution: target_vocabulary::ExternalExecutionBinding::NativeBinding(
                    target_vocabulary::NativeBindingExecution::from_commitments(
                        [1; 32], [2; 32], [3; 32],
                    )
                    .unwrap(),
                ),
                binding: target_vocabulary::NormalizedForeignCallBinding {
                    boundary_entry_plan: entry_plan,
                    mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                        stack: target_vocabulary::NativeBindingStack::Hosted,
                        locator,
                        receipt: [1; 32],
                        requirement_identity: "DarwinCopy::transfer".to_owned(),
                    },
                },
                scalar_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                structural_indices: Vec::new(),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Unit,
                callbacks: Vec::new(),
            },
            effect: operation_evidence::provenance::EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        }
    }

    #[test]
    fn forwards_structural_abi_transport_load_for_normalized_foreign_call_and_elides_dead_store() {
        let foreign_operation = OperationId::new(17).unwrap();
        let boundary = semantic_vocabulary::BoundaryMachineId::new(3).unwrap();
        let view_place = PlaceId::new(9).unwrap();
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(10).unwrap(),
            place: view_place,
        };
        let foreign_provenance = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![foreign_operation],
                ..Default::default()
            },
        );
        let mut load_inst = inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        );
        load_inst.provenance = foreign_provenance.clone();
        let mut copy_inst = inst(
            4,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        );
        copy_inst.provenance = foreign_provenance.clone();
        let mut call_inst = inst(
            5,
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(3),
                access: RegisterOperandAccess::Use,
                class: gpr_class(),
                fixed_view: Some(RegisterViewId(0)),
                tied_to: None,
                early_clobber: false,
            }],
        );
        call_inst.provenance = foreign_provenance;

        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x1000),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            load_inst,
            copy_inst,
            call_inst,
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u64_ty(),
                class: gpr_class(),
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(3),
                    place: view_place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u64_ty(),
                class: gpr_class(),
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(4),
                    place: view_place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 0);
        let contracts = std::sync::Arc::make_mut(&mut func.contracts);
        contracts
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
        contracts
            .normalized_foreign_calls
            .push(make_foreign_call_record(
                SelectedInstructionId(5),
                foreign_operation,
                boundary,
            ));

        cleanup(&mut func);

        assert!(
            !func.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    SelectedInstructionKind::Load64 { .. }
                )),
            "structural AbiTransport Load64 for NormalizedForeignCall must be forwarded"
        );
        assert!(
            !func.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    SelectedInstructionKind::Store { .. }
                )),
            "now-dead Store to non-escaping structural slot must be elided"
        );
        let copy_after = func.blocks[0]
            .instructions
            .iter()
            .find(|instruction| instruction.id == SelectedInstructionId(4))
            .expect("CopyI64 feeding call argument must remain");
        assert_eq!(
            copy_after.operands[0].virtual_register,
            VirtualRegisterId(0),
            "CopyI64 must consume the forwarded address register directly"
        );
    }

    #[test]
    fn preserves_scalar_instruction_result_and_boundary_loads_for_normalized_foreign_call() {
        let foreign_operation = OperationId::new(18).unwrap();
        let boundary = semantic_vocabulary::BoundaryMachineId::new(4).unwrap();
        let scalar_value = ValueId::new(42).unwrap();
        let structural_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(11).unwrap(),
            place: PlaceId::new(11).unwrap(),
        };
        let boundary_slot = LocalStorageSlotId::Boundary {
            operation: foreign_operation,
        };
        let mut scalar_load = inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        );
        scalar_load.provenance = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![foreign_operation],
                values: vec![scalar_value],
                ..Default::default()
            },
        );
        let mut boundary_load = inst(
            6,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        );
        boundary_load.provenance = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![foreign_operation],
                ..Default::default()
            },
        );
        let mut call_inst = inst(
            7,
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            vec![],
        );
        call_inst.provenance = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![foreign_operation],
                ..Default::default()
            },
        );

        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x2000),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(structural_slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            scalar_load,
            inst(
                4,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(boundary_slot),
                    byte_offset: 0,
                },
                vec![op(0, 3, RegisterOperandAccess::Def)],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            boundary_load,
            call_inst,
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u64_ty(),
                class: gpr_class(),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: scalar_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            vreg(3, 4, u64_ty()),
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: u64_ty(),
                class: gpr_class(),
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(6),
                    place: PlaceId::new(12).unwrap(),
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 2);
        let contracts = std::sync::Arc::make_mut(&mut func.contracts);
        contracts
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: structural_slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(structural_slot),
            });
        contracts
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: boundary_slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(boundary_slot),
            });
        contracts
            .normalized_foreign_calls
            .push(make_foreign_call_record(
                SelectedInstructionId(7),
                foreign_operation,
                boundary,
            ));

        cleanup(&mut func);

        assert!(
            func.blocks[0]
                .instructions
                .iter()
                .any(|instruction| instruction.id == SelectedInstructionId(3)),
            "scalar InstructionResult Load64 pinned by NormalizedForeignCall must stay intact"
        );
        assert!(
            func.blocks[0]
                .instructions
                .iter()
                .any(|instruction| instruction.id == SelectedInstructionId(6)),
            "Boundary-slot Load64 belonging to NormalizedForeignCall must stay intact"
        );
    }

    #[test]
    fn entry_pre_escape_dse_preserves_store_read_through_untracked_fixed_view_copy() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(41).unwrap(),
            place: PlaceId::new(41).unwrap(),
        };
        let mut pinned_copy_dst = op(1, 3, RegisterOperandAccess::Def);
        pinned_copy_dst.fixed_view = Some(RegisterViewId(0));

        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(22),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::CopyI64,
                vec![op(0, 0, RegisterOperandAccess::Use), pinned_copy_dst],
            ),
            inst(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            // Keep the second store live by reading through `p0` afterwards.
            inst(
                7,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 4, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Use),
                    op(2, 6, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 4, u64_ty()),
            vreg(4, 5, u64_ty()),
            vreg(5, 7, u64_ty()),
            vreg(6, 8, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
        std::sync::Arc::make_mut(&mut func.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });

        assert!(
            !super::eliminate_dead_local_slot_stores(&mut func, None, &[]),
            "untracked fixed-view CopyI64 must mark pre-escape point so live first store is kept"
        );
        let store_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
            .count();
        assert_eq!(store_count, 2);
    }

    #[test]
    fn forward_local_slot_loads_preserves_exact_arithmetic_source_value_provenance() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(42).unwrap(),
            place: PlaceId::new(42).unwrap(),
        };
        let build = |use_exact_add: bool, same_source_value: bool| {
            let stored_val_id = ValueId::new(100).unwrap();
            let loaded_val_id = if same_source_value {
                stored_val_id
            } else {
                ValueId::new(101).unwrap()
            };
            let add_kind = if use_exact_add {
                SelectedInstructionKind::ExactAddI64 {
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [7; 32],
                    ),
                }
            } else {
                SelectedInstructionKind::WrappingAddI64
            };
            let instructions = vec![
                inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    vec![op(0, 0, RegisterOperandAccess::Def)],
                ),
                inst(
                    1,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(5),
                    },
                    vec![op(0, 1, RegisterOperandAccess::Def)],
                ),
                inst(
                    2,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    vec![
                        op(0, 0, RegisterOperandAccess::Use),
                        op(1, 1, RegisterOperandAccess::Use),
                    ],
                ),
                inst(
                    3,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![
                        op(0, 0, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    4,
                    add_kind,
                    vec![
                        op(0, 2, RegisterOperandAccess::Use),
                        op(1, 1, RegisterOperandAccess::Use),
                        op(2, 3, RegisterOperandAccess::Def),
                    ],
                ),
            ];
            let vregs = vec![
                vreg(0, 0, u64_ty()),
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_ty(),
                    class: gpr_class(),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: stored_val_id,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    scalar_type: u64_ty(),
                    class: gpr_class(),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: loaded_val_id,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                vreg(3, 4, u64_ty()),
            ];
            let mut func = make_view_function(instructions, vregs, Vec::new(), 3);
            std::sync::Arc::make_mut(&mut func.contracts)
                .local_storage_slots
                .push(selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                });
            func
        };

        // Distinct source values feeding ExactAddI64 must NOT forward.
        let mut exact_distinct = build(true, false);
        let mut cfg = None;
        assert!(
            !super::forward_local_slot_loads(&mut exact_distinct, &mut cfg),
            "Load64 feeding ExactAddI64 must not be replaced by a register with a different source_value"
        );
        assert!(
            exact_distinct.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        );

        // Same source value feeding ExactAddI64 MAY forward.
        let mut exact_same = build(true, true);
        let mut cfg = None;
        assert!(super::forward_local_slot_loads(&mut exact_same, &mut cfg));

        // Distinct source values feeding WrappingAddI64 MAY forward.
        let mut wrapping_distinct = build(false, false);
        let mut cfg = None;
        assert!(super::forward_local_slot_loads(
            &mut wrapping_distinct,
            &mut cfg
        ));
    }

    #[test]
    fn forward_local_slot_loads_preserves_provenance_on_operation_continuation() {
        use selected_instructions::{
            SelectedBlockId, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        };
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(43).unwrap(),
            place: PlaceId::new(43).unwrap(),
        };
        let mut load = inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        );
        load.provenance =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![OperationId::new(77).unwrap()],
                values: vec![ValueId::new(88).unwrap()],
                ..Default::default()
            });
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(9),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            load,
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 3, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 2);
        func.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(99, SelectedInstructionKind::Jump, Vec::new()),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::OperationContinuation {
                    operation: OperationId::new(50).unwrap(),
                },
                psi_edge: None,
                block: SelectedBlockId(0),
                source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        std::sync::Arc::make_mut(&mut func.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
        let mut cfg = None;
        assert!(
            !super::forward_local_slot_loads(&mut func, &mut cfg),
            "Load64 with non-empty operations/values provenance must not be deleted on OperationContinuation block"
        );
    }
}
