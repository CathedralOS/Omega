// Whole-module constant-codec specialization for `LoadEncodedScalar` and
// `StoreEncodedScalar`: we prove immutable local descriptor slots and uniform
// interprocedural parameter codecs via a bounded fail-closed fixpoint so
// constant-width/endian codecs lower directly to native scalar loads/stores
// and byte-swaps.

use super::*;
use register_model::RegisterViewId;
use selected_instructions::scratch::StampMap;
use semantic_vocabulary::MachineId;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ConstLattice {
    Bottom,
    Const(u64),
    Top,
}

impl ConstLattice {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Const(a), Self::Const(b)) if a == b => Self::Const(a),
            _ => Self::Top,
        }
    }

    #[inline]
    fn as_const(self) -> Option<u64> {
        match self {
            Self::Const(v) => Some(v),
            Self::Bottom | Self::Top => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PtrOriginKind {
    Local {
        slot: LocalStorageSlotId,
        offset: u32,
    },
    EntryView {
        view: RegisterViewId,
        offset: u32,
    },
    Incoming {
        parameter_index: u32,
        offset: u32,
    },
    /// Pointer loaded from `Incoming { parameter_index }` at offset 0 (stack-passed descriptor pointer).
    IncomingDeref {
        parameter_index: u32,
        offset: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QwordSource {
    Const(u64),
    EntryDirect(RegisterViewId),
    EntryDeref8(RegisterViewId),
    IncomingDirect8(u32),
    IncomingDeref8(u32),
    LocalSlot(LocalStorageSlotId, u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QwordLattice {
    Bottom,
    Known(QwordSource),
    Top,
}

impl QwordLattice {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Known(a), Self::Known(b)) if a == b => Self::Known(a),
            _ => Self::Top,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum ParamPtrNode {
    EntryView(RegisterViewId),
    IncomingDirect(u32),
    IncomingDeref(u32),
}

struct DirectCallInfo {
    callee_idx: usize,
    reg_args: Vec<(RegisterViewId, VirtualRegisterId)>,
    invocation_sites: Vec<semantic_vocabulary::InvocationSite>,
}

struct FuncAnalysis {
    const_gpr: VregMap<u64>,
    ptr_origin: VregMap<PtrOriginKind>,
    /// For SSA vregs loaded via `Load64`, records the symbolic source of the qword.
    vreg_qword: VregMap<QwordSource>,
    /// Uniform qword value written to `(LocalStorageSlotId, offset)` across the function,
    /// before checking whether callees could overwrite it.
    local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice>,
    /// Local slots passed by pointer (at offset 0) to direct callees `(callee_idx, callee_node)`.
    local_passed_to_call: FlatMap<LocalStorageSlotId, Vec<(usize, ParamPtrNode)>>,
    /// Local slots whose address escaped to an unknown/non-direct consumer or was stored to memory.
    local_escaped_mutably: FlatSet<LocalStorageSlotId>,
    /// Outgoing argument slot qwords written before calls: `(invocation_site, argument_index, byte_offset)`.
    outgoing_qwords: FlatMap<(semantic_vocabulary::InvocationSite, u32, u32), QwordLattice>,
    /// Outgoing argument slot pointers written at offset 0: `(invocation_site, argument_index)`.
    outgoing_ptrs: FlatMap<(semantic_vocabulary::InvocationSite, u32), Option<PtrOriginKind>>,
    /// Parameter pointer origins written at an offset overlapping `[8, 16)` or escaped to an unknown consumer.
    param_mutated_at_8: FlatSet<ParamPtrNode>,
    /// Direct calls where a parameter pointer (at offset 0) is forwarded to `(callee_idx, callee_node)`.
    param_forwarded: FlatMap<ParamPtrNode, Vec<(usize, ParamPtrNode)>>,
    /// All direct internal calls in this function.
    direct_calls: Vec<DirectCallInfo>,
    /// Internal callees reached by call forms not modeled in `direct_calls`
    /// (e.g. `CallAggregate` or `TailCall` / `InvokeNoNormal` terminators),
    /// which must be treated as externally callable so their parameter lattices
    /// never specialize to a partial subset of callers.
    untracked_direct_callees: Vec<usize>,
    has_encoded_scalar: bool,
}

#[allow(clippy::wildcard_enum_match_arm)]
fn direct_call_machine(kind: &SelectedInstructionKind) -> Option<MachineId> {
    match kind {
        SelectedInstructionKind::CallUnit {
            target: selected_instructions::SelectedCallTarget::Machine(m),
        }
        | SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Machine(m),
        }
        | SelectedInstructionKind::TailCall {
            target: selected_instructions::SelectedCallTarget::Machine(m),
            ..
        } => Some(*m),
        _ => None,
    }
}

const MAX_ALIGNED_QWORD_INVALIDATIONS: usize = 32;

/// Zero-allocation in-place local qword store recording and overlap invalidation
/// (backported from `encoded_scalar_specialization.omg::record_local_qword_store`).
fn record_local_store_into(
    slot: LocalStorageSlotId,
    offset: u32,
    byte_size: u32,
    known_source: Option<QwordSource>,
    local_qwords: &mut FlatMap<(LocalStorageSlotId, u32), QwordLattice>,
    local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>,
) {
    let write_start = u64::from(offset);
    let write_end = write_start + u64::from(byte_size);
    let is_aligned = offset.is_multiple_of(8);
    if byte_size == 0 || write_end > u64::from(u32::MAX) + 1 {
        local_qwords.retain(|&(s, _), lattice| {
            if s == slot {
                *lattice = QwordLattice::Top;
            }
            true
        });
        local_escaped_mutably.insert(slot);
        return;
    }
    if byte_size == 8
        && is_aligned
        && let Some(src) = known_source
    {
        let entry = local_qwords
            .entry((slot, offset))
            .or_insert(QwordLattice::Bottom);
        *entry = entry.join(QwordLattice::Known(src));
        return;
    }

    // Any non-8-byte, unaligned, or unknown store invalidates overlapping qword entries
    // in place without allocating a temporary key Vec.
    let mut touched = false;
    local_qwords.retain(|&(s, off), lattice| {
        let entry_start = u64::from(off);
        if s == slot && entry_start < write_end && write_start < entry_start + 8 {
            *lattice = QwordLattice::Top;
            touched = true;
        }
        true
    });
    if !touched && byte_size == 8 && is_aligned {
        local_qwords.insert((slot, offset), QwordLattice::Top);
    } else if byte_size != 8 || !is_aligned {
        // Mark aligned qword offsets covering `[offset, end)` as Top (capped at 32 qwords).
        let mut cur = u64::from(offset & !7);
        let mut marked = 0usize;
        let mut batch = [(slot, 0u32); MAX_ALIGNED_QWORD_INVALIDATIONS];
        while cur < write_end && marked < MAX_ALIGNED_QWORD_INVALIDATIONS {
            let Ok(cur_u32) = u32::try_from(cur) else {
                break;
            };
            batch[marked] = (slot, cur_u32);
            cur += 8;
            marked += 1;
        }
        local_qwords.insert_sorted_same_value(&batch[..marked], QwordLattice::Top);
        if !is_aligned || cur < write_end {
            local_escaped_mutably.insert(slot);
        }
    }
}

#[inline]
fn store_overlaps_offset_range(
    origin_offset: u32,
    byte_offset: u32,
    byte_size: u64,
    range_start: u64,
    range_end: u64,
) -> bool {
    if byte_size == 0 {
        return true;
    }
    let total_off = u64::from(origin_offset) + u64::from(byte_offset);
    let Some(end) = total_off.checked_add(byte_size) else {
        return true;
    };
    total_off < range_end && end > range_start
}

#[inline]
fn store_overlaps_entry_view_offset_8(
    origin_offset: u32,
    byte_offset: u32,
    byte_size: u64,
) -> bool {
    store_overlaps_offset_range(origin_offset, byte_offset, byte_size, 8, 16)
}

#[inline]
fn store_overlaps_offset_0(origin_offset: u32, byte_offset: u32, byte_size: u64) -> bool {
    store_overlaps_offset_range(origin_offset, byte_offset, byte_size, 0, 8)
}

#[inline]
fn mark_ptr_escaped(
    orig: PtrOriginKind,
    local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>,
    param_mutated_at_8: &mut FlatSet<ParamPtrNode>,
) {
    match orig {
        PtrOriginKind::Local { slot, .. } => {
            local_escaped_mutably.insert(slot);
        }
        PtrOriginKind::EntryView { view, .. } => {
            param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
        }
        PtrOriginKind::Incoming {
            parameter_index, ..
        } => {
            param_mutated_at_8.insert(ParamPtrNode::IncomingDirect(parameter_index));
            param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
        }
        PtrOriginKind::IncomingDeref {
            parameter_index, ..
        } => {
            param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
        }
    }
}

#[derive(Default)]
struct AnalyzeScratch {
    def_count: StampMap<u32>,
    prop_edges: Vec<(VirtualRegisterId, VirtualRegisterId, Option<u32>)>,
    load64_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    outgoing_addr_taken: FlatSet<(semantic_vocabulary::InvocationSite, u32)>,
}

#[cfg(test)]
fn analyze_function(
    function: &SelectedFunction,
    machine_to_idx: &FlatMap<MachineId, usize>,
) -> FuncAnalysis {
    let mut scratch = AnalyzeScratch::default();
    analyze_function_with_scratch(function, machine_to_idx, &mut scratch)
}

fn analyze_function_with_scratch(
    function: &SelectedFunction,
    machine_to_idx: &FlatMap<MachineId, usize>,
    scratch: &mut AnalyzeScratch,
) -> FuncAnalysis {
    scratch.def_count.clear();
    let def_count = &mut scratch.def_count;
    let mut has_encoded_scalar = false;
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            let next = def_count.get(reg.id.0).copied().unwrap_or(0) + 1;
            def_count.insert(reg.id.0, next);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::LoadEncodedScalar
                    | SelectedInstructionKind::StoreEncodedScalar
            ) {
                has_encoded_scalar = true;
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let next = def_count.get(op.virtual_register.0).copied().unwrap_or(0) + 1;
                    def_count.insert(op.virtual_register.0, next);
                }
            }
        }
        for op in &selected_instructions::terminator_instruction(&block.terminator).operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                let next = def_count.get(op.virtual_register.0).copied().unwrap_or(0) + 1;
                def_count.insert(op.virtual_register.0, next);
            }
        }
        for succ in selected_instructions::terminator_successors(&block.terminator) {
            selected_instructions::compaction::successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    selected_instructions::compaction::EdgeRegister::Parameter
                        | selected_instructions::compaction::EdgeRegister::CaseParameter
                ) {
                    let next = def_count.get(reg.0).copied().unwrap_or(0) + 1;
                    def_count.insert(reg.0, next);
                }
            });
        }
    }
    let is_ssa = |v: VirtualRegisterId| def_count.get(v.0).copied().unwrap_or(0) <= 1;

    let mut const_gpr: VregMap<u64> = VregMap::new();
    let mut ptr_origin: VregMap<PtrOriginKind> = VregMap::new();
    for reg in &function.virtual_registers {
        if let Some(view) = reg.entry_fixed_view
            && is_ssa(reg.id)
        {
            ptr_origin.insert(reg.id, PtrOriginKind::EntryView { view, offset: 0 });
        }
    }

    let apply_ptr_offset = |orig: PtrOriginKind, byte_offset: u32| -> Option<PtrOriginKind> {
        match orig {
            PtrOriginKind::Local { slot, offset } => offset
                .checked_add(byte_offset)
                .map(|o| PtrOriginKind::Local { slot, offset: o }),
            PtrOriginKind::EntryView { view, offset } => offset
                .checked_add(byte_offset)
                .map(|o| PtrOriginKind::EntryView { view, offset: o }),
            PtrOriginKind::Incoming {
                parameter_index,
                offset,
            } => offset
                .checked_add(byte_offset)
                .map(|o| PtrOriginKind::Incoming {
                    parameter_index,
                    offset: o,
                }),
            PtrOriginKind::IncomingDeref {
                parameter_index,
                offset,
            } => offset
                .checked_add(byte_offset)
                .map(|o| PtrOriginKind::IncomingDeref {
                    parameter_index,
                    offset: o,
                }),
        }
    };

    // Pass 1 collects roots and propagates in-order while recording CopyI64/AddressOffset
    // edges; then a worklist replays edges until convergence for arbitrary multi-hop
    // backward-ordered chains.
    scratch.prop_edges.clear();
    scratch.outgoing_addr_taken.clear();
    let prop_edges = &mut scratch.prop_edges;
    let outgoing_addr_taken = &mut scratch.outgoing_addr_taken;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if is_ssa(dst)
                        && let Some(bits) = integer_value_to_u64(value)
                    {
                        const_gpr.insert(dst, bits);
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, byte_offset }
                    if inst.operands.len() == 1 =>
                {
                    let dst = inst.operands[0].virtual_register;
                    match slot {
                        FrameStorageSlotId::Local(local) if is_ssa(dst) => {
                            ptr_origin.insert(
                                dst,
                                PtrOriginKind::Local {
                                    slot: local,
                                    offset: byte_offset,
                                },
                            );
                        }
                        FrameStorageSlotId::Incoming {
                            parameter_index, ..
                        } if is_ssa(dst) => {
                            ptr_origin.insert(
                                dst,
                                PtrOriginKind::Incoming {
                                    parameter_index,
                                    offset: byte_offset,
                                },
                            );
                        }
                        FrameStorageSlotId::Outgoing(out_slot)
                            if out_slot.role
                                == selected_instructions::OutgoingArgumentSlotRole::Argument =>
                        {
                            outgoing_addr_taken
                                .insert((out_slot.invocation_site, out_slot.argument_index));
                        }
                        FrameStorageSlotId::Local(_)
                        | FrameStorageSlotId::Incoming { .. }
                        | FrameStorageSlotId::ActivationBase
                        | FrameStorageSlotId::Outgoing(_) => {}
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if is_ssa(dst) {
                        if let Some(&c) = const_gpr.get(&src) {
                            const_gpr.insert(dst, c);
                        }
                        if let Some(&orig) = ptr_origin.get(&src) {
                            ptr_origin.insert(dst, orig);
                        }
                        prop_edges.push((src, dst, None));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if is_ssa(dst) {
                        if let Some(&orig) = ptr_origin.get(&src)
                            && let Some(shifted) = apply_ptr_offset(orig, byte_offset)
                        {
                            ptr_origin.insert(dst, shifted);
                        }
                        prop_edges.push((src, dst, Some(byte_offset)));
                    }
                }
                _ => {}
            }
        }
    }
    if !prop_edges.is_empty() && !prop_edges.is_sorted_by_key(|edge| edge.0.0) {
        prop_edges.sort_by_key(|edge| edge.0.0);
    }
    let propagate_ptr_worklist =
        |seeds: Vec<VirtualRegisterId>,
         prop_edges: &[(VirtualRegisterId, VirtualRegisterId, Option<u32>)],
         ptr_origin: &mut VregMap<PtrOriginKind>| {
            if seeds.is_empty() || prop_edges.is_empty() {
                return;
            }
            let mut worklist = seeds;
            let mut head = 0usize;
            while head < worklist.len() {
                let src = worklist[head];
                head += 1;
                let Some(&orig) = ptr_origin.get(&src) else {
                    continue;
                };
                let start = prop_edges.partition_point(|edge| edge.0.0 < src.0);
                for &(edge_src, dst, maybe_offset) in &prop_edges[start..] {
                    if edge_src != src {
                        break;
                    }
                    if ptr_origin.contains_key(&dst) {
                        continue;
                    }
                    let next_orig = match maybe_offset {
                        None => Some(orig),
                        Some(byte_offset) => apply_ptr_offset(orig, byte_offset),
                    };
                    if let Some(shifted) = next_orig {
                        ptr_origin.insert(dst, shifted);
                        worklist.push(dst);
                    }
                }
            }
        };
    if !prop_edges.is_empty() && const_gpr.len() > 0 {
        let mut worklist: Vec<VirtualRegisterId> = const_gpr.iter().map(|(v, _)| v).collect();
        let mut head = 0usize;
        while head < worklist.len() {
            let src = worklist[head];
            head += 1;
            let Some(&c) = const_gpr.get(&src) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < src.0);
            for &(edge_src, dst, maybe_offset) in &prop_edges[start..] {
                if edge_src != src {
                    break;
                }
                if maybe_offset.is_none() && !const_gpr.contains_key(&dst) {
                    const_gpr.insert(dst, c);
                    worklist.push(dst);
                }
            }
        }
    }
    if !prop_edges.is_empty() && ptr_origin.len() > 0 {
        let seeds: Vec<VirtualRegisterId> = ptr_origin.iter().map(|(v, _)| v).collect();
        propagate_ptr_worklist(seeds, prop_edges, &mut ptr_origin);
    }

    // Track SSA qword loads and register-passed entry params.
    let mut vreg_qword: VregMap<QwordSource> = VregMap::new();
    for reg in &function.virtual_registers {
        if let Some(view) = reg.entry_fixed_view
            && is_ssa(reg.id)
        {
            vreg_qword.insert(reg.id, QwordSource::EntryDirect(view));
        }
    }
    for (v, &c) in const_gpr.iter() {
        vreg_qword.insert(v, QwordSource::Const(c));
    }
    scratch.load64_edges.clear();
    let load64_edges = &mut scratch.load64_edges;
    let mut any_incoming_deref = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            match inst.kind {
                SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                    let ptr = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if is_ssa(dst) {
                        load64_edges.push((ptr, dst, byte_offset));
                        if let Some(&orig) = ptr_origin.get(&ptr)
                            && let Some(total_off) = match orig {
                                PtrOriginKind::Local { offset, .. }
                                | PtrOriginKind::EntryView { offset, .. }
                                | PtrOriginKind::Incoming { offset, .. }
                                | PtrOriginKind::IncomingDeref { offset, .. } => {
                                    offset.checked_add(byte_offset)
                                }
                            }
                        {
                            match orig {
                                PtrOriginKind::Local { slot, .. } => {
                                    vreg_qword.insert(dst, QwordSource::LocalSlot(slot, total_off));
                                }
                                PtrOriginKind::EntryView { view, .. } if total_off == 8 => {
                                    vreg_qword.insert(dst, QwordSource::EntryDeref8(view));
                                }
                                PtrOriginKind::Incoming {
                                    parameter_index, ..
                                } if total_off == 8 => {
                                    vreg_qword
                                        .insert(dst, QwordSource::IncomingDirect8(parameter_index));
                                }
                                PtrOriginKind::Incoming {
                                    parameter_index, ..
                                } if total_off == 0 => {
                                    ptr_origin.insert(
                                        dst,
                                        PtrOriginKind::IncomingDeref {
                                            parameter_index,
                                            offset: 0,
                                        },
                                    );
                                    any_incoming_deref = true;
                                }
                                PtrOriginKind::IncomingDeref {
                                    parameter_index, ..
                                } if total_off == 8 => {
                                    vreg_qword
                                        .insert(dst, QwordSource::IncomingDeref8(parameter_index));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if is_ssa(dst) {
                        vreg_qword.insert(dst, QwordSource::LocalSlot(slot, byte_offset));
                    }
                }
                SelectedInstructionKind::Load64Frame {
                    slot:
                        FrameStorageSlotId::Incoming {
                            parameter_index, ..
                        },
                    byte_offset,
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if is_ssa(dst) {
                        if byte_offset == 8 {
                            vreg_qword.insert(dst, QwordSource::IncomingDirect8(parameter_index));
                        } else if byte_offset == 0 {
                            ptr_origin.insert(
                                dst,
                                PtrOriginKind::IncomingDeref {
                                    parameter_index,
                                    offset: 0,
                                },
                            );
                            any_incoming_deref = true;
                        }
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if is_ssa(dst)
                        && let Some(&qw) = vreg_qword.get(&src)
                    {
                        vreg_qword.insert(dst, qw);
                    }
                }
                _ => {}
            }
        }
    }
    // Second pass: propagate any discovered `IncomingDeref` pointers through
    // `prop_edges` before replaying `Load64` and `vreg_qword` copy chains.
    if any_incoming_deref {
        if !prop_edges.is_empty() {
            let deref_seeds: Vec<VirtualRegisterId> = ptr_origin
                .iter()
                .filter_map(|(v, orig)| {
                    matches!(orig, PtrOriginKind::IncomingDeref { .. }).then_some(v)
                })
                .collect();
            propagate_ptr_worklist(deref_seeds, prop_edges, &mut ptr_origin);
        }
        for &(ptr, dst, byte_offset) in load64_edges.iter() {
            if let Some(&orig) = ptr_origin.get(&ptr)
                && let Some(total_off) = match orig {
                    PtrOriginKind::Local { offset, .. }
                    | PtrOriginKind::EntryView { offset, .. }
                    | PtrOriginKind::Incoming { offset, .. }
                    | PtrOriginKind::IncomingDeref { offset, .. } => {
                        offset.checked_add(byte_offset)
                    }
                }
            {
                match orig {
                    PtrOriginKind::Local { slot, .. } => {
                        vreg_qword.insert(dst, QwordSource::LocalSlot(slot, total_off));
                    }
                    PtrOriginKind::EntryView { view, .. } if total_off == 8 => {
                        vreg_qword.insert(dst, QwordSource::EntryDeref8(view));
                    }
                    PtrOriginKind::Incoming {
                        parameter_index, ..
                    } if total_off == 8 => {
                        vreg_qword.insert(dst, QwordSource::IncomingDirect8(parameter_index));
                    }
                    PtrOriginKind::Incoming {
                        parameter_index, ..
                    } if total_off == 0 => {
                        ptr_origin.insert(
                            dst,
                            PtrOriginKind::IncomingDeref {
                                parameter_index,
                                offset: 0,
                            },
                        );
                    }
                    PtrOriginKind::IncomingDeref {
                        parameter_index, ..
                    } if total_off == 8 => {
                        vreg_qword.insert(dst, QwordSource::IncomingDeref8(parameter_index));
                    }
                    PtrOriginKind::EntryView { .. }
                    | PtrOriginKind::Incoming { .. }
                    | PtrOriginKind::IncomingDeref { .. } => {}
                }
            }
        }
    }
    if vreg_qword.len() > 0 && !prop_edges.is_empty() {
        let mut worklist: Vec<VirtualRegisterId> = vreg_qword.iter().map(|(v, _)| v).collect();
        let mut head = 0usize;
        while head < worklist.len() {
            let src = worklist[head];
            head += 1;
            let Some(&qw) = vreg_qword.get(&src) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < src.0);
            for &(edge_src, dst, maybe_offset) in &prop_edges[start..] {
                if edge_src != src {
                    break;
                }
                if maybe_offset.is_none() && !vreg_qword.contains_key(&dst) {
                    vreg_qword.insert(dst, qw);
                    worklist.push(dst);
                }
            }
        }
    }

    // Now scan all stores, structural edge writes, and calls.
    let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
    let mut local_passed_to_call: FlatMap<LocalStorageSlotId, Vec<(usize, ParamPtrNode)>> =
        FlatMap::new();
    let mut local_escaped_mutably: FlatSet<LocalStorageSlotId> = FlatSet::new();
    let mut outgoing_qwords: FlatMap<
        (semantic_vocabulary::InvocationSite, u32, u32),
        QwordLattice,
    > = FlatMap::new();
    let mut outgoing_ptrs: FlatMap<
        (semantic_vocabulary::InvocationSite, u32),
        Option<PtrOriginKind>,
    > = FlatMap::new();
    let mut outgoing_ptr_passes: Vec<(semantic_vocabulary::InvocationSite, u32, PtrOriginKind)> =
        Vec::new();
    let mut unknown_call_sites_buf: Vec<semantic_vocabulary::InvocationSite> = Vec::new();
    let mut param_mutated_at_8: FlatSet<ParamPtrNode> = FlatSet::new();
    // Any entry-fixed-view register that is non-SSA (redefined later) is omitted from
    // `ptr_origin`, so stores or escapes through it before redefinition would otherwise
    // miss mutation tracking. Conservatively mark its view mutated at offset 8.
    for reg in &function.virtual_registers {
        if let Some(view) = reg.entry_fixed_view
            && !is_ssa(reg.id)
        {
            param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
        }
    }
    let mut param_forwarded: FlatMap<ParamPtrNode, Vec<(usize, ParamPtrNode)>> = FlatMap::new();
    let mut direct_calls: Vec<DirectCallInfo> = Vec::new();
    let mut untracked_direct_callees: Vec<usize> = Vec::new();

    // Normalized foreign calls write their structural result homes directly without
    // explicit store instructions, so those local slots must be treated as mutably escaped.
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            local_escaped_mutably.insert(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            });
        }
    }

    // Mark any local slot written or address-published by structural edge bindings as mutably escaped.
    for block in &function.blocks {
        for succ in selected_instructions::terminator_successors(&block.terminator) {
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                    selected_instructions::SelectedStructuralTransport::Address {
                        base,
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base,
                        destination,
                        ..
                    } => {
                        local_escaped_mutably.insert(destination);
                        if let selected_instructions::SelectedAddressBase::Local(slot) = base {
                            local_escaped_mutably.insert(slot);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => {
                        local_escaped_mutably.insert(destination);
                    }
                }
            }
        }
    }

    let record_local_store =
        |slot: LocalStorageSlotId,
         offset: u32,
         byte_size: u32,
         val: Option<VirtualRegisterId>,
         local_qwords: &mut FlatMap<(LocalStorageSlotId, u32), QwordLattice>,
         local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>| {
            let known_source = val.and_then(|v| vreg_qword.get(&v).copied());
            record_local_store_into(
                slot,
                offset,
                byte_size,
                known_source,
                local_qwords,
                local_escaped_mutably,
            );
        };

    let record_direct_pass =
        |orig: PtrOriginKind,
         callee_idx: usize,
         callee_node: ParamPtrNode,
         local_passed_to_call: &mut FlatMap<LocalStorageSlotId, Vec<(usize, ParamPtrNode)>>,
         local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>,
         param_mutated_at_8: &mut FlatSet<ParamPtrNode>,
         param_forwarded: &mut FlatMap<ParamPtrNode, Vec<(usize, ParamPtrNode)>>| {
            match orig {
                PtrOriginKind::Local { slot, offset } => {
                    if offset == 0 {
                        local_passed_to_call
                            .entry(slot)
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        local_escaped_mutably.insert(slot);
                    }
                }
                PtrOriginKind::EntryView {
                    view: caller_view,
                    offset,
                } => {
                    if offset == 0 {
                        param_forwarded
                            .entry(ParamPtrNode::EntryView(caller_view))
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        param_mutated_at_8.insert(ParamPtrNode::EntryView(caller_view));
                    }
                }
                PtrOriginKind::Incoming {
                    parameter_index,
                    offset,
                } => {
                    // Passing `&incoming[p]` permits the callee to overwrite offset 0 (the pointer
                    // loaded by `IncomingDeref`) even when it leaves offset 8 intact.
                    param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    if offset == 0 {
                        param_forwarded
                            .entry(ParamPtrNode::IncomingDirect(parameter_index))
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDirect(parameter_index));
                    }
                }
                PtrOriginKind::IncomingDeref {
                    parameter_index,
                    offset,
                } => {
                    if offset == 0 {
                        param_forwarded
                            .entry(ParamPtrNode::IncomingDeref(parameter_index))
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    }
                }
            }
        };

    for block in &function.blocks {
        for inst in &block.instructions {
            if let Some(callee_machine) = direct_call_machine(&inst.kind) {
                let invocation_sites: Vec<semantic_vocabulary::InvocationSite> = inst
                    .provenance
                    .operations
                    .iter()
                    .copied()
                    .map(semantic_vocabulary::InvocationSite::Operation)
                    .chain(
                        inst.provenance
                            .edges
                            .iter()
                            .copied()
                            .map(semantic_vocabulary::InvocationSite::InvokeNoNormal),
                    )
                    .collect();
                let Some(&callee_idx) = machine_to_idx.get(&callee_machine) else {
                    // Unknown callee: conservatively mark all operand pointer origins escaped.
                    for &site in &invocation_sites {
                        unknown_call_sites_buf.push(site);
                    }
                    for op in &inst.operands {
                        if let Some(&orig) = ptr_origin.get(&op.virtual_register) {
                            mark_ptr_escaped(
                                orig,
                                &mut local_escaped_mutably,
                                &mut param_mutated_at_8,
                            );
                        }
                    }
                    continue;
                };
                let mut reg_args = Vec::new();
                let mut has_unfixed_arg = false;
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        if let Some(view) = op.fixed_view {
                            reg_args.push((view, op.virtual_register));
                            if let Some(&orig) = ptr_origin.get(&op.virtual_register) {
                                record_direct_pass(
                                    orig,
                                    callee_idx,
                                    ParamPtrNode::EntryView(view),
                                    &mut local_passed_to_call,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                    &mut param_forwarded,
                                );
                            }
                        } else {
                            has_unfixed_arg = true;
                            if let Some(&orig) = ptr_origin.get(&op.virtual_register) {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    }
                }
                if has_unfixed_arg && !untracked_direct_callees.contains(&callee_idx) {
                    untracked_direct_callees.push(callee_idx);
                }
                direct_calls.push(DirectCallInfo {
                    callee_idx,
                    reg_args,
                    invocation_sites,
                });
                continue;
            }

            #[allow(clippy::wildcard_enum_match_arm)]
            match inst.kind {
                SelectedInstructionKind::Store64 { slot, byte_offset }
                    if !inst.operands.is_empty() =>
                {
                    let val = inst.operands[0].virtual_register;
                    match slot {
                        FrameStorageSlotId::Local(local) => {
                            record_local_store(
                                local,
                                byte_offset,
                                8,
                                Some(val),
                                &mut local_qwords,
                                &mut local_escaped_mutably,
                            );
                        }
                        FrameStorageSlotId::Incoming {
                            parameter_index, ..
                        } => {
                            if store_overlaps_entry_view_offset_8(0, byte_offset, 8) {
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDirect(parameter_index));
                            }
                            if store_overlaps_offset_0(0, byte_offset, 8) {
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDeref(parameter_index));
                            }
                        }
                        FrameStorageSlotId::Outgoing(out_slot)
                            if out_slot.role
                                == selected_instructions::OutgoingArgumentSlotRole::Argument =>
                        {
                            let lat = outgoing_qwords
                                .entry((
                                    out_slot.invocation_site,
                                    out_slot.argument_index,
                                    byte_offset,
                                ))
                                .or_insert(QwordLattice::Bottom);
                            if let Some(&src) = vreg_qword.get(&val) {
                                *lat = lat.join(QwordLattice::Known(src));
                            } else {
                                *lat = QwordLattice::Top;
                            }
                            if byte_offset != 8
                                && store_overlaps_entry_view_offset_8(0, byte_offset, 8)
                            {
                                outgoing_qwords.insert(
                                    (out_slot.invocation_site, out_slot.argument_index, 8),
                                    QwordLattice::Top,
                                );
                            }
                            if byte_offset == 0 {
                                let cur_ptr = ptr_origin.get(&val).copied();
                                let ptr_entry = outgoing_ptrs
                                    .entry((out_slot.invocation_site, out_slot.argument_index))
                                    .or_insert(cur_ptr);
                                if *ptr_entry != cur_ptr {
                                    *ptr_entry = None;
                                }
                                if let Some(orig) = cur_ptr {
                                    outgoing_ptr_passes.push((
                                        out_slot.invocation_site,
                                        out_slot.argument_index,
                                        orig,
                                    ));
                                }
                            } else {
                                if store_overlaps_offset_0(0, byte_offset, 8) {
                                    outgoing_ptrs.insert(
                                        (out_slot.invocation_site, out_slot.argument_index),
                                        None,
                                    );
                                }
                                if let Some(&orig) = ptr_origin.get(&val) {
                                    mark_ptr_escaped(
                                        orig,
                                        &mut local_escaped_mutably,
                                        &mut param_mutated_at_8,
                                    );
                                }
                            }
                        }
                        FrameStorageSlotId::Outgoing(_) | FrameStorageSlotId::ActivationBase => {
                            if let Some(&orig) = ptr_origin.get(&val) {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    }
                    // If the stored value is a pointer stored into non-Outgoing frame storage, mark it escaped.
                    if !matches!(slot, FrameStorageSlotId::Outgoing(_))
                        && let Some(&orig) = ptr_origin.get(&val)
                    {
                        mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                    }
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2 => {
                    let ptr = inst.operands[0].virtual_register;
                    let val = inst.operands[1].virtual_register;
                    if let Some(&orig) = ptr_origin.get(&ptr) {
                        match orig {
                            PtrOriginKind::Local { slot, offset } => {
                                if let Some(total_off) = offset.checked_add(byte_offset) {
                                    record_local_store(
                                        slot,
                                        total_off,
                                        u32::from(byte_size),
                                        Some(val),
                                        &mut local_qwords,
                                        &mut local_escaped_mutably,
                                    );
                                } else {
                                    local_escaped_mutably.insert(slot);
                                }
                            }
                            PtrOriginKind::EntryView { view, offset } => {
                                if store_overlaps_entry_view_offset_8(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
                                }
                            }
                            PtrOriginKind::Incoming {
                                parameter_index,
                                offset,
                            } => {
                                if store_overlaps_entry_view_offset_8(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                }
                                if store_overlaps_offset_0(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                }
                            }
                            PtrOriginKind::IncomingDeref {
                                parameter_index,
                                offset,
                            } => {
                                if store_overlaps_entry_view_offset_8(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                }
                            }
                        }
                    }
                    if let Some(&orig) = ptr_origin.get(&val) {
                        mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                    }
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. } => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&orig) = ptr_origin.get(&src)
                            && !ptr_origin.contains_key(&dst)
                        {
                            // Pointer flowed into a non-SSA or offset-overflowing register:
                            // conservatively mark it escaped so later writes cannot bypass tracking.
                            mark_ptr_escaped(
                                orig,
                                &mut local_escaped_mutably,
                                &mut param_mutated_at_8,
                            );
                        }
                    }
                }
                SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                    let ptr = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if let Some(&PtrOriginKind::Incoming {
                        parameter_index,
                        offset,
                    }) = ptr_origin.get(&ptr)
                        && offset.checked_add(byte_offset) == Some(0)
                        && !ptr_origin.contains_key(&dst)
                    {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    }
                }
                SelectedInstructionKind::Load64Frame {
                    slot:
                        FrameStorageSlotId::Incoming {
                            parameter_index, ..
                        },
                    byte_offset: 0,
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if !ptr_origin.contains_key(&dst) {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, .. } => {
                    if let Some(op0) = inst.operands.first()
                        && !ptr_origin.contains_key(&op0.virtual_register)
                    {
                        match slot {
                            FrameStorageSlotId::Local(local) => {
                                local_escaped_mutably.insert(local);
                            }
                            FrameStorageSlotId::Incoming {
                                parameter_index, ..
                            } => {
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDeref(parameter_index));
                            }
                            FrameStorageSlotId::ActivationBase
                            | FrameStorageSlotId::Outgoing(_) => {}
                        }
                    }
                }
                SelectedInstructionKind::StoreEncodedScalar => {
                    for op in &inst.operands {
                        if !matches!(op.access, RegisterOperandAccess::Def)
                            && let Some(&orig) = ptr_origin.get(&op.virtual_register)
                        {
                            mark_ptr_escaped(
                                orig,
                                &mut local_escaped_mutably,
                                &mut param_mutated_at_8,
                            );
                        }
                    }
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::MaterializeI64 { .. } => {}
                _ => {
                    // Direct frame writes on local, incoming, or outgoing slots invalidate/escape them.
                    if let Some((slot, true, byte_offset, width)) = direct_frame_access(&inst.kind)
                    {
                        match slot {
                            FrameStorageSlotId::Local(local) => {
                                record_local_store(
                                    local,
                                    byte_offset,
                                    width as u32,
                                    None,
                                    &mut local_qwords,
                                    &mut local_escaped_mutably,
                                );
                            }
                            FrameStorageSlotId::Incoming {
                                parameter_index, ..
                            } => {
                                if store_overlaps_entry_view_offset_8(0, byte_offset, width as u64)
                                {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                }
                                if store_overlaps_offset_0(0, byte_offset, width as u64) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                }
                            }
                            FrameStorageSlotId::Outgoing(out_slot)
                                if out_slot.role
                                    == selected_instructions::OutgoingArgumentSlotRole::Argument =>
                            {
                                if store_overlaps_entry_view_offset_8(0, byte_offset, width as u64)
                                {
                                    outgoing_qwords.insert(
                                        (out_slot.invocation_site, out_slot.argument_index, 8),
                                        QwordLattice::Top,
                                    );
                                }
                                if store_overlaps_offset_0(0, byte_offset, width as u64) {
                                    outgoing_ptrs.insert(
                                        (out_slot.invocation_site, out_slot.argument_index),
                                        None,
                                    );
                                }
                            }
                            FrameStorageSlotId::Outgoing(_) | FrameStorageSlotId::ActivationBase => {
                            }
                        }
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&op.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    } else if let Some((true, byte_offset, width)) = pointer_access(&inst.kind) {
                        if let Some(op0) = inst.operands.first()
                            && let Some(&orig) = ptr_origin.get(&op0.virtual_register)
                        {
                            match orig {
                                PtrOriginKind::Local { slot, offset } => {
                                    if let Some(total_off) = offset.checked_add(byte_offset) {
                                        record_local_store(
                                            slot,
                                            total_off,
                                            width as u32,
                                            None,
                                            &mut local_qwords,
                                            &mut local_escaped_mutably,
                                        );
                                    } else {
                                        local_escaped_mutably.insert(slot);
                                    }
                                }
                                PtrOriginKind::EntryView { view, offset } => {
                                    if store_overlaps_entry_view_offset_8(
                                        offset,
                                        byte_offset,
                                        width as u64,
                                    ) {
                                        param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
                                    }
                                }
                                PtrOriginKind::Incoming {
                                    parameter_index,
                                    offset,
                                } => {
                                    if store_overlaps_entry_view_offset_8(
                                        offset,
                                        byte_offset,
                                        width as u64,
                                    ) {
                                        param_mutated_at_8
                                            .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                    }
                                    if store_overlaps_offset_0(offset, byte_offset, width as u64) {
                                        param_mutated_at_8
                                            .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                    }
                                }
                                PtrOriginKind::IncomingDeref {
                                    parameter_index,
                                    offset,
                                } => {
                                    if store_overlaps_entry_view_offset_8(
                                        offset,
                                        byte_offset,
                                        width as u64,
                                    ) {
                                        param_mutated_at_8
                                            .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                    }
                                }
                            }
                        }
                        for op in inst.operands.iter().skip(1) {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&op.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    } else if register_op_purity(&inst.kind).is_none()
                        && !matches!(inst.kind, SelectedInstructionKind::LoadEncodedScalar)
                    {
                        if let Some(selected_instructions::SelectedCallTarget::Machine(
                            callee_machine,
                        )) = inst.kind.call_target()
                            && let Some(&callee_idx) = machine_to_idx.get(&callee_machine)
                            && !untracked_direct_callees.contains(&callee_idx)
                        {
                            untracked_direct_callees.push(callee_idx);
                        }
                        // Unknown side-effecting instruction: conservatively mark any pointer operand escaped
                        // and record any call provenance as an unknown call site.
                        for &op_id in &inst.provenance.operations {
                            unknown_call_sites_buf
                                .push(semantic_vocabulary::InvocationSite::Operation(op_id));
                        }
                        for &edge_id in &inst.provenance.edges {
                            unknown_call_sites_buf
                                .push(semantic_vocabulary::InvocationSite::InvokeNoNormal(edge_id));
                        }
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&op.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    } else if !matches!(inst.kind, SelectedInstructionKind::LoadEncodedScalar)
                        && inst.operands.iter().any(|op| {
                            matches!(
                                op.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            )
                        })
                    {
                        // Pure register-producing operations other than CopyI64 / AddressOffset
                        // (e.g. WrappingAddI64, ExactAddI64, SelectI64, bitwise ops) can derive an
                        // untracked aliasing pointer from a tracked pointer operand.
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&op.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    }
                }
            }
        }
        let term = selected_instructions::terminator_instruction(&block.terminator);
        if let Some(selected_instructions::SelectedCallTarget::Machine(callee_machine)) =
            term.kind.call_target()
            && let Some(&callee_idx) = machine_to_idx.get(&callee_machine)
            && !untracked_direct_callees.contains(&callee_idx)
        {
            untracked_direct_callees.push(callee_idx);
        }
        if matches!(
            block.terminator,
            selected_instructions::SelectedTerminator::TailCall { .. }
                | selected_instructions::SelectedTerminator::InvokeNoNormal { .. }
                | selected_instructions::SelectedTerminator::OperationInvokeNoNormal { .. }
        ) {
            for &op_id in &term.provenance.operations {
                unknown_call_sites_buf.push(semantic_vocabulary::InvocationSite::Operation(op_id));
            }
            for &edge_id in &term.provenance.edges {
                unknown_call_sites_buf
                    .push(semantic_vocabulary::InvocationSite::InvokeNoNormal(edge_id));
            }
        }
        for op in &term.operands {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && let Some(&orig) = ptr_origin.get(&op.virtual_register)
            {
                mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
            }
        }
        for succ in selected_instructions::terminator_successors(&block.terminator) {
            let is_et_cont = matches!(
                succ.role,
                selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation
            );
            selected_instructions::compaction::successor_registers(succ, |role, reg| {
                let escapes = match role {
                    selected_instructions::compaction::EdgeRegister::Argument
                    | selected_instructions::compaction::EdgeRegister::Case => true,
                    selected_instructions::compaction::EdgeRegister::Structural => !is_et_cont,
                    selected_instructions::compaction::EdgeRegister::Parameter
                    | selected_instructions::compaction::EdgeRegister::CaseParameter => false,
                };
                if escapes && let Some(&orig) = ptr_origin.get(&reg) {
                    mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                }
            });
        }
    }

    // Resolve stack-passed pointer arguments against known direct internal calls.
    // Any outgoing pointer pass that does not match a unique known direct internal call
    // (for example an external or indirect call) escapes conservatively.
    if !outgoing_ptr_passes.is_empty() {
        let unknown_call_sites: FlatSet<semantic_vocabulary::InvocationSite> =
            unknown_call_sites_buf.into_iter().collect();
        for (site, arg_idx, orig) in outgoing_ptr_passes {
            if unknown_call_sites.contains(&site) {
                mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                continue;
            }
            let mut matched_callee: Option<usize> = None;
            let mut ambiguous = false;
            for call in &direct_calls {
                if call.invocation_sites.contains(&site) {
                    if matched_callee.is_some() {
                        ambiguous = true;
                        break;
                    }
                    matched_callee = Some(call.callee_idx);
                }
            }
            if !ambiguous && let Some(callee_idx) = matched_callee {
                record_direct_pass(
                    orig,
                    callee_idx,
                    ParamPtrNode::IncomingDeref(arg_idx),
                    &mut local_passed_to_call,
                    &mut local_escaped_mutably,
                    &mut param_mutated_at_8,
                    &mut param_forwarded,
                );
            } else {
                mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
            }
        }
    }

    if !outgoing_addr_taken.is_empty() {
        for &(site, arg_idx) in outgoing_addr_taken.iter() {
            outgoing_qwords.insert((site, arg_idx, 8), QwordLattice::Top);
            outgoing_ptrs.insert((site, arg_idx), None);
        }
    }

    FuncAnalysis {
        const_gpr,
        ptr_origin,
        vreg_qword,
        local_qwords,
        local_passed_to_call,
        local_escaped_mutably,
        outgoing_qwords,
        outgoing_ptrs,
        param_mutated_at_8,
        param_forwarded,
        direct_calls,
        untracked_direct_callees,
        has_encoded_scalar,
    }
}

/// Whole-module constant-codec specialization for `LoadEncodedScalar` / `StoreEncodedScalar`.
///
/// Proves when the `codec` operand of an encoded scalar load/store is a uniform constant
/// (either via an immutable local descriptor slot across blocks or across all direct callers
/// of an internal function) and materializes that constant right before the instruction so
/// `block_promotion` folds it into a direct `Load{8,16,32,64}` / `Store` instruction.
pub(super) fn specialize_encoded_scalar_codecs(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) {
    let n = functions.len();
    let has_encoded_scalar = |f: &SelectedFunction| {
        f.blocks.iter().any(|b| {
            b.instructions.iter().any(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            })
        })
    };
    let any_encoded_scalar = functions.iter().any(has_encoded_scalar);
    if !any_encoded_scalar {
        return;
    }
    let Some(mat_row) = environment.constraint(keys.materialize_i64) else {
        return;
    };
    if mat_row.operands.len() != 1
        || mat_row.operands[0].class != gpr64_class
        || mat_row.operands[0].fixed_view.is_some()
        || mat_row.operands[0].tied_to.is_some()
        || !mat_row.implicit_uses.is_empty()
        || !mat_row.implicit_defs.is_empty()
        || !mat_row.clobbers.is_empty()
    {
        return;
    }

    let machine_to_idx: FlatMap<MachineId, usize> = functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.machine, i))
        .collect();

    // Each summary reads the unchanged program. Keep the input order for
    // the caller lattice and its bounded worklist.
    let analyze = |scratch: &mut AnalyzeScratch, function: &SelectedFunction| {
        let analysis = analyze_function_with_scratch(function, &machine_to_idx, scratch);
        let mut taken_indices = Vec::new();
        let mut take_all = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                match inst.kind {
                    SelectedInstructionKind::ImageAddress {
                        reference:
                            selected_instructions::SelectedImageAddressReference::PrivateFunction {
                                identity,
                            },
                    } => {
                        if let Some(idx) = identity.callback_thunk_placement_index()
                            && idx < n
                        {
                            taken_indices.push(idx);
                        } else {
                            take_all = true;
                        }
                    }
                    SelectedInstructionKind::ImageAddress {
                        reference:
                            selected_instructions::SelectedImageAddressReference::NativeCodeLayout {
                                machine,
                            },
                    } => {
                        if let Some(&idx) = machine_to_idx.get(&machine) {
                            taken_indices.push(idx);
                        }
                    }
                    _ => {}
                }
            }
        }
        (analysis, taken_indices, take_all)
    };
    let mut scratch = AnalyzeScratch::default();
    let analyzed: Vec<(FuncAnalysis, Vec<usize>, bool)> =
        functions.iter().map(|f| analyze(&mut scratch, f)).collect();

    // 1. Determine which functions may be called externally / indirectly.
    let mut has_internal_caller = vec![false; n];
    let mut address_taken = vec![false; n];
    let mut analyses = Vec::with_capacity(n);
    for (a, taken_indices, take_all) in analyzed {
        for call in &a.direct_calls {
            has_internal_caller[call.callee_idx] = true;
        }
        for &callee_idx in &a.untracked_direct_callees {
            address_taken[callee_idx] = true;
        }
        if take_all {
            address_taken.fill(true);
        } else {
            for idx in taken_indices {
                address_taken[idx] = true;
            }
        }
        analyses.push(a);
    }

    let mut externally_callable = vec![false; n];
    if let Some(c) = contracts
        && let Some(execution) = c.execution()
    {
        let reach = execution.callable_invocations();
        for &m in &reach.roots {
            if let Some(&idx) = machine_to_idx.get(&m) {
                externally_callable[idx] = true;
            }
        }
        for &(entry, _) in execution.entry_callable_invocations() {
            if let Some(&idx) = machine_to_idx.get(&entry) {
                externally_callable[idx] = true;
            }
        }
        if let Some(&idx) = machine_to_idx.get(&execution.roots().entry) {
            externally_callable[idx] = true;
        }
        for reached in &reach.invocations {
            if !reached.targets_are_resolved() {
                externally_callable.fill(true);
                break;
            }
            if !matches!(
                reached.target,
                terminal_psi::execution::callable_reach::ReachedCallableTarget::Declaration(_)
            ) {
                for &m in &reached.selected_machines {
                    if let Some(&idx) = machine_to_idx.get(&m) {
                        externally_callable[idx] = true;
                    }
                }
            }
        }
        for (i, f) in functions.iter().enumerate() {
            let is_hw_entry = c.function_abi(f.machine).is_some_and(|abi| {
                abi.assembly_hardware_entry.is_some() || abi.assembly_return.is_some()
            });
            if !has_internal_caller[i] || address_taken[i] || is_hw_entry {
                externally_callable[i] = true;
            }
        }
    } else {
        // Without module execution contracts (standalone unit tests), only allow
        // intra-function local-slot specialization; never assume closed call graph.
        externally_callable.fill(true);
    }

    // 2. Fixed-point propagation of `param_mutated_at_8` across direct calls (register and stack).
    // Skip cloning and iterating entirely when no function mutates any parameter pointer at offset 8.
    let has_any_mutated_param = analyses
        .iter()
        .any(|analysis| !analysis.param_mutated_at_8.is_empty());
    let mut param_mutated_at_8: FunctionSetBuckets<ParamPtrNode> =
        FunctionSetBuckets::new(if has_any_mutated_param { n } else { 0 });
    if has_any_mutated_param {
        for (fn_idx, analysis) in analyses.iter().enumerate() {
            for &node in analysis.param_mutated_at_8.iter() {
                param_mutated_at_8.insert(fn_idx, node);
            }
        }
        let mut forwarded_param_edges: Vec<(usize, ParamPtrNode, usize, ParamPtrNode)> = Vec::new();
        for (caller_index, analysis) in analyses.iter().enumerate() {
            for (&caller_node, targets) in analysis.param_forwarded.iter() {
                for &(callee_index, callee_node) in targets {
                    forwarded_param_edges.push((
                        caller_index,
                        caller_node,
                        callee_index,
                        callee_node,
                    ));
                }
            }
        }
        if !forwarded_param_edges.is_empty() {
            propagate_param_mutated_worklist(&mut forwarded_param_edges, &mut param_mutated_at_8);
        }
    }

    // Finalize which local slots are provably NOT mutated at offset 8 by callees.
    let mut local_safe: FunctionSetBuckets<LocalStorageSlotId> = FunctionSetBuckets::new(n);
    for (fn_idx, analysis) in analyses.iter().enumerate() {
        for (slot, _) in analysis.local_qwords.keys() {
            if analysis.local_escaped_mutably.contains(&slot) {
                continue;
            }
            let mutated_by_callee = has_any_mutated_param
                && analysis
                    .local_passed_to_call
                    .get(&slot)
                    .is_some_and(|calls| {
                        calls.iter().any(|&(callee_idx, callee_node)| {
                            param_mutated_at_8.contains(callee_idx, callee_node)
                        })
                    });
            if !mutated_by_callee {
                local_safe.insert(fn_idx, slot);
            }
        }
    }

    // 3. Inter-procedural fixed-point for uniform constant codecs on internal function parameters.
    let lattices = propagate_interprocedural_const_lattices(
        &analyses,
        &externally_callable,
        &local_safe,
        &param_mutated_at_8,
        MAX_INTERPROCEDURAL_WORKLIST_POPS,
    );

    // 4. Rewrite: materialize resolved constant codecs directly before LoadEncodedScalar / StoreEncodedScalar.
    for f_idx in 0..n {
        if !analyses[f_idx].has_encoded_scalar {
            continue;
        }
        let mut next_inst_id = functions[f_idx]
            .blocks
            .iter()
            .flat_map(|b| {
                b.instructions
                    .iter()
                    .map(|i| i.id.0)
                    .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
            })
            .max()
            .map_or(0, |m| m.saturating_add(1));
        let mut next_vreg_id = functions[f_idx]
            .virtual_registers
            .iter()
            .map(|r| r.id.0)
            .max()
            .map_or(0, |m| m.saturating_add(1));
        let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(&functions[f_idx]);
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();

        for block in &mut functions[f_idx].blocks {
            if has_settlements && settled_blocks.contains(block.id.0) {
                continue;
            }
            let needs_rewrite = block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            });
            if !needs_rewrite {
                continue;
            }
            let old = std::mem::take(&mut block.instructions);
            let mut out = Vec::with_capacity(old.len() + 4);
            for mut inst in old {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                ) && inst.operands.len() == 6
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.operands[1].class == gpr64_class
                    && !inst.operands[1].early_clobber
                    && !inst
                        .operands
                        .iter()
                        .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                {
                    let codec_vreg = inst.operands[1].virtual_register;
                    if !analyses[f_idx].const_gpr.contains_key(&codec_vreg)
                        && let Some(&src) = analyses[f_idx].vreg_qword.get(&codec_vreg)
                        && let Some(codec) = resolve_qword(
                            &analyses,
                            &externally_callable,
                            &local_safe,
                            &param_mutated_at_8,
                            &lattices,
                            f_idx,
                            src,
                            4,
                        )
                        .as_const()
                        && matches!(codec & 0xff, 1 | 2 | 4 | 8)
                    {
                        let mat_id = SelectedInstructionId(next_inst_id);
                        next_inst_id = next_inst_id.saturating_add(1);
                        let const_vreg = VirtualRegisterId(next_vreg_id);
                        next_vreg_id = next_vreg_id.saturating_add(1);
                        added_vregs.push(VirtualRegister {
                            id: const_vreg,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64)
                                    .expect("u64 integer type"),
                            ),
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: mat_id,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: mat_id,
                            kind: SelectedInstructionKind::MaterializeI64 {
                                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                    codec,
                                )),
                            },
                            constraint: keys.materialize_i64,
                            operands: make_operands(mat_row, &[const_vreg]).into(),
                            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                            clobbers: (mat_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        inst.operands[1].virtual_register = const_vreg;
                    }
                }
                out.push(inst);
            }
            block.instructions = out;
        }
        functions[f_idx].virtual_registers.extend(added_vregs);
        lower_constant_codec_encoded_scalars(&mut functions[f_idx], environment, keys, gpr64_class);
    }
}

/// Lowers constant-codec `LoadEncodedScalar` and `StoreEncodedScalar` directly
/// to native `Load{8,16,32,64}` (+ `SignExtendI{8,16,32}`) / `Store` instructions,
/// and forwards direct same-block `Store(local_slot, val)` -> `LoadEncodedScalar(local_slot)`
/// scalar bit-cast roundtrips (e.g. `@bits as @i16`) into register-only extends.
fn lower_constant_codec_encoded_scalars(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) {
    let Some(copy_row) = environment.constraint(keys.copy_i64) else {
        return;
    };
    if copy_row.operands.len() != 2
        || copy_row
            .operands
            .iter()
            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
    {
        return;
    }
    let store_pair = keys.store.and_then(|key| {
        let row = environment.constraint(key)?;
        (row.operands.len() == 2
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none()))
        .then_some((key, row))
    });
    let multi_def = collect_multi_def_vregs(function);
    let mut obligation_read_insts = InstSet::new();
    for access in &function.memory_accesses {
        if is_obligation_memory_role(&access.role) {
            obligation_read_insts.insert(access.instruction);
        }
    }
    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .map_or(0, |m| m.saturating_add(1));
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0)
        .max()
        .map_or(0, |m| m.saturating_add(1));
    let mut added_vregs: Vec<VirtualRegister> = Vec::new();
    let mut rehomed_origins: Vec<(
        VirtualRegisterId,
        SelectedInstructionId,
        SelectedInstructionId,
        u16,
    )> = Vec::new();
    let mut deleted_mem_insts = InstSet::new();

    for block in &mut function.blocks {
        if !block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::LoadEncodedScalar
                    | SelectedInstructionKind::StoreEncodedScalar
            )
        }) {
            continue;
        }
        let mut const_gpr: VregMap<u64> = VregMap::new();
        let mut local_ptr: VregMap<(LocalStorageSlotId, u32)> = VregMap::new();
        let mut last_local_store: FlatMap<(LocalStorageSlotId, u32), (u8, VirtualRegisterId)> =
            FlatMap::new();
        let mut slot_stored_ptr: FlatMap<(LocalStorageSlotId, u32), (LocalStorageSlotId, u32)> =
            FlatMap::new();

        let old = std::mem::take(&mut block.instructions);
        let mut out = Vec::with_capacity(old.len() + 4);
        for inst in old {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "conservatively invalidate tracked local stores on all other selected instructions"
            )]
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !multi_def.contains(&dst)
                        && let Some(raw) = integer_value_to_u64(value)
                    {
                        const_gpr.insert(dst, raw);
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def.contains(&dst) {
                        if let Some(&val) = const_gpr.get(&src) {
                            const_gpr.insert(dst, val);
                        }
                        if let Some(&loc) = local_ptr.get(&src) {
                            local_ptr.insert(dst, loc);
                        }
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::WrappingAddI64Immediate { offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def.contains(&dst)
                        && let Some(&(slot, base_off)) = local_ptr.get(&src)
                        && let Ok(delta) = u32::try_from(offset)
                        && let Some(off) = base_off.checked_add(delta)
                    {
                        local_ptr.insert(dst, (slot, off));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::ByteViewAddress if inst.operands.len() == 3 => {
                    let base = inst.operands[0].virtual_register;
                    let offset_vreg = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if !multi_def.contains(&dst)
                        && let Some(&(slot, base_off)) = local_ptr.get(&base)
                        && let Some(&delta_u64) = const_gpr.get(&offset_vreg)
                        && let Ok(delta) = u32::try_from(delta_u64)
                        && let Some(off) = base_off.checked_add(delta)
                    {
                        local_ptr.insert(dst, (slot, off));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !multi_def.contains(&dst) {
                        local_ptr.insert(dst, (slot, byte_offset));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2 => {
                    let ptr = inst.operands[0].virtual_register;
                    let val = inst.operands[1].virtual_register;
                    if let Some(&(slot, base_off)) = local_ptr.get(&ptr) {
                        let off = base_off.saturating_add(byte_offset);
                        if !multi_def.contains(&val) {
                            last_local_store.insert((slot, off), (byte_size, val));
                            if byte_size == 8
                                && let Some(&target_loc) = local_ptr.get(&val)
                            {
                                slot_stored_ptr.insert((slot, off), target_loc);
                            } else {
                                slot_stored_ptr.remove(&(slot, off));
                            }
                        } else {
                            last_local_store.remove(&(slot, off));
                            slot_stored_ptr.remove(&(slot, off));
                        }
                    } else {
                        last_local_store.clear();
                        slot_stored_ptr.clear();
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Store32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Store16Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Store8Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1 => {
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "outer arm matches only Store64/Store32Frame/Store16Frame/Store8Frame"
                    )]
                    let byte_size = match inst.kind {
                        SelectedInstructionKind::Store8Frame { .. } => 1,
                        SelectedInstructionKind::Store16Frame { .. } => 2,
                        SelectedInstructionKind::Store32Frame { .. } => 4,
                        SelectedInstructionKind::Store64 { .. } => 8,
                        _ => unreachable!(),
                    };
                    let val = inst.operands[0].virtual_register;
                    if !multi_def.contains(&val) {
                        last_local_store.insert((slot, byte_offset), (byte_size, val));
                        if byte_size == 8
                            && let Some(&target_loc) = local_ptr.get(&val)
                        {
                            slot_stored_ptr.insert((slot, byte_offset), target_loc);
                        } else {
                            slot_stored_ptr.remove(&(slot, byte_offset));
                        }
                    } else {
                        last_local_store.remove(&(slot, byte_offset));
                        slot_stored_ptr.remove(&(slot, byte_offset));
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                    let ptr = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def.contains(&dst)
                        && let Some(&(slot, base_off)) = local_ptr.get(&ptr)
                        && let Some(&target_loc) =
                            slot_stored_ptr.get(&(slot, base_off.saturating_add(byte_offset)))
                    {
                        local_ptr.insert(dst, target_loc);
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !multi_def.contains(&dst)
                        && let Some(&target_loc) = slot_stored_ptr.get(&(slot, byte_offset))
                    {
                        local_ptr.insert(dst, target_loc);
                    }
                    out.push(inst);
                }
                SelectedInstructionKind::StoreEncodedScalar
                    if inst.operands.len() == 6
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && !inst
                            .operands
                            .iter()
                            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                        && let Some(&codec) = const_gpr.get(&inst.operands[1].virtual_register)
                        && (codec & !0x1ff) == 0
                        && matches!(codec & 0xff, 1 | 2 | 4 | 8)
                        && let Some((store_key, store_row)) = store_pair =>
                {
                    let byte_size = (codec & 0xff) as u8;
                    let ptr = inst.operands[0].virtual_register;
                    let val = inst.operands[2].virtual_register;
                    if let Some(&(slot, off)) = local_ptr.get(&ptr) {
                        if !multi_def.contains(&val) {
                            last_local_store.insert((slot, off), (byte_size, val));
                        } else {
                            last_local_store.remove(&(slot, off));
                        }
                    } else {
                        last_local_store.clear();
                    }
                    out.push(SelectedInstruction {
                        id: inst.id,
                        kind: SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size,
                        },
                        constraint: store_key,
                        operands: make_operands(store_row, &[ptr, val]).into(),
                        implicit_uses: (store_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (store_row.implicit_defs.as_slice()).into(),
                        clobbers: (store_row.clobbers.as_slice()).into(),
                        provenance: inst.provenance,
                    });
                }
                SelectedInstructionKind::LoadEncodedScalar
                    if inst.operands.len() == 6
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && !inst
                            .operands
                            .iter()
                            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                        && let Some(&codec) = const_gpr.get(&inst.operands[1].virtual_register)
                        && (codec & !0x1ff) == 0
                        && matches!(codec & 0xff, 1 | 2 | 4 | 8)
                        && let Some((load_kind, load_key)) = match (codec & 0xff) as u8 {
                            1 => keys
                                .load8
                                .map(|k| (SelectedInstructionKind::Load8 { byte_offset: 0 }, k)),
                            2 => keys
                                .load16
                                .map(|k| (SelectedInstructionKind::Load16 { byte_offset: 0 }, k)),
                            4 => keys
                                .load32
                                .map(|k| (SelectedInstructionKind::Load32 { byte_offset: 0 }, k)),
                            8 => keys
                                .load64
                                .map(|k| (SelectedInstructionKind::Load64 { byte_offset: 0 }, k)),
                            _ => None,
                        }
                        && let Some(load_row) = environment.constraint(load_key)
                        && load_row.operands.len() == 2
                        && load_row
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none()) =>
                {
                    let byte_size = (codec & 0xff) as u8;
                    let is_signed = (codec & 0x100) != 0 && byte_size < 8;
                    let ptr = inst.operands[0].virtual_register;
                    let dst = inst.operands[5].virtual_register;
                    let forwarded = if !multi_def.contains(&dst)
                        && !inst.provenance.has_any_obligations()
                        && !obligation_read_insts.contains(&inst.id)
                        && let Some(&(slot, off)) = local_ptr.get(&ptr)
                        && let Some(&(stored_size, src_vreg)) = last_local_store.get(&(slot, off))
                        && stored_size >= byte_size
                    {
                        Some(src_vreg)
                    } else {
                        None
                    };
                    if let Some(src_vreg) = forwarded {
                        let ext_kind = match (is_signed, byte_size) {
                            (true, 1) => SelectedInstructionKind::SignExtendI8,
                            (true, 2) => SelectedInstructionKind::SignExtendI16,
                            (true, 4) => SelectedInstructionKind::SignExtendI32,
                            (false, 1) => SelectedInstructionKind::ZeroExtendU8,
                            (false, 2) => SelectedInstructionKind::ZeroExtendU16,
                            (false, 4) => SelectedInstructionKind::ZeroExtendU32,
                            (_, 8) => SelectedInstructionKind::CopyI64,
                            _ => unreachable!(),
                        };
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: ext_kind,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[src_vreg, dst]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        deleted_mem_insts.insert(inst.id);
                    } else if is_signed {
                        let raw = VirtualRegisterId(next_vreg_id);
                        next_vreg_id = next_vreg_id.saturating_add(1);
                        added_vregs.push(VirtualRegister {
                            id: raw,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64)
                                    .expect("u64 integer type"),
                            ),
                            class: gpr64_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: inst.id,
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: load_kind,
                            constraint: load_key,
                            operands: make_operands(load_row, &[ptr, raw]).into(),
                            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                            clobbers: (load_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                        let ext_id = SelectedInstructionId(next_inst_id);
                        next_inst_id = next_inst_id.saturating_add(1);
                        let sign_ext_kind = match byte_size {
                            1 => SelectedInstructionKind::SignExtendI8,
                            2 => SelectedInstructionKind::SignExtendI16,
                            4 => SelectedInstructionKind::SignExtendI32,
                            _ => unreachable!(),
                        };
                        out.push(SelectedInstruction {
                            id: ext_id,
                            kind: sign_ext_kind,
                            constraint: keys.copy_i64,
                            operands: make_operands(copy_row, &[raw, dst]).into(),
                            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                            clobbers: (copy_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                        rehomed_origins.push((dst, inst.id, ext_id, 1));
                    } else {
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: load_kind,
                            constraint: load_key,
                            operands: make_operands(load_row, &[ptr, dst]).into(),
                            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                            clobbers: (load_row.clobbers.as_slice()).into(),
                            provenance: inst.provenance,
                        });
                    }
                }
                _ => {
                    if is_call_like_inst(&inst.kind)
                        || pointer_access(&inst.kind).is_some_and(|(w, _, _)| w)
                        || direct_frame_access(&inst.kind).is_some_and(|(_, w, _, _)| w)
                    {
                        last_local_store.clear();
                        slot_stored_ptr.clear();
                    }
                    out.push(inst);
                }
            }
        }
        block.instructions = out;
    }

    if !added_vregs.is_empty() {
        function.virtual_registers.extend(added_vregs);
    }
    for (vreg, old_inst, new_inst, new_operand) in rehomed_origins {
        if let Some(register) = function.virtual_registers.get_mut(vreg.0 as usize) {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only instruction-owned virtual register origins reference instruction ids"
            )]
            match &mut register.origin {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } if *instruction == old_inst => {
                    *instruction = new_inst;
                    *operand = new_operand;
                }
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                    if *instruction == old_inst =>
                {
                    *instruction = new_inst;
                }
                _ => {}
            }
        }
    }
    if !deleted_mem_insts.is_empty() {
        reconcile_memory_accesses_with(function, |_| None, |id| deleted_mem_insts.contains(&id));
    }
}

const MAX_INTERPROCEDURAL_WORKLIST_POPS: u8 = 8;

const LATTICE_BUCKET_EMPTY: u32 = u32::MAX;

/// Lazy flat intrusive `u32` set bucket chain indexed by function ordinal,
/// replacing `Vec<FlatSet<K>>` with at most two contiguous allocations (and
/// zero allocations when empty).
struct FunctionSetBuckets<K> {
    function_count: usize,
    heads: Vec<u32>,
    nodes: Vec<(usize, K, u32)>,
}

impl<K: Copy + Eq> FunctionSetBuckets<K> {
    fn new(function_count: usize) -> Self {
        Self {
            function_count,
            heads: Vec::new(),
            nodes: Vec::new(),
        }
    }

    #[inline]
    fn contains(&self, func_idx: usize, key: K) -> bool {
        let Some(&head) = self.heads.get(func_idx) else {
            return false;
        };
        let mut cursor = head;
        while cursor != LATTICE_BUCKET_EMPTY {
            let (_, node_key, next) = self.nodes[cursor as usize];
            if node_key == key {
                return true;
            }
            cursor = next;
        }
        false
    }

    fn insert(&mut self, func_idx: usize, key: K) -> bool {
        if func_idx >= self.function_count {
            return false;
        }
        if self.heads.is_empty() {
            self.heads.resize(self.function_count, LATTICE_BUCKET_EMPTY);
        }
        let mut cursor = self.heads[func_idx];
        while cursor != LATTICE_BUCKET_EMPTY {
            let (_, node_key, next) = self.nodes[cursor as usize];
            if node_key == key {
                return false;
            }
            cursor = next;
        }
        let node_id = u32::try_from(self.nodes.len()).expect("function set bucket fits in u32");
        assert!(
            node_id != LATTICE_BUCKET_EMPTY,
            "function set bucket sentinel overflow"
        );
        let prev_head = self.heads[func_idx];
        self.nodes.push((func_idx, key, prev_head));
        self.heads[func_idx] = node_id;
        true
    }
}

/// Lazy flat intrusive `u32` bucket chain indexed by function ordinal,
/// replacing `Vec<FlatMap<K, ConstLattice>>` with at most two contiguous
/// allocations (and zero allocations when no non-`Bottom` entry is joined).
struct FunctionLatticeBuckets<K> {
    function_count: usize,
    heads: Vec<u32>,
    nodes: Vec<(K, ConstLattice, u32)>,
}

impl<K: Copy + Eq> FunctionLatticeBuckets<K> {
    fn new(function_count: usize) -> Self {
        Self {
            function_count,
            heads: Vec::new(),
            nodes: Vec::new(),
        }
    }

    #[inline]
    fn get(&self, func_idx: usize, key: K) -> ConstLattice {
        let Some(&head) = self.heads.get(func_idx) else {
            return ConstLattice::Bottom;
        };
        let mut cursor = head;
        while cursor != LATTICE_BUCKET_EMPTY {
            let (node_key, val, next) = self.nodes[cursor as usize];
            if node_key == key {
                return val;
            }
            cursor = next;
        }
        ConstLattice::Bottom
    }

    /// Joins `incoming` into `(func_idx, key)` and returns `true` iff the
    /// stored lattice value changed.
    fn join(&mut self, func_idx: usize, key: K, incoming: ConstLattice) -> bool {
        if incoming == ConstLattice::Bottom || func_idx >= self.function_count {
            return false;
        }
        if self.heads.is_empty() {
            self.heads.resize(self.function_count, LATTICE_BUCKET_EMPTY);
        }
        let mut cursor = self.heads[func_idx];
        while cursor != LATTICE_BUCKET_EMPTY {
            let (node_key, val, next) = self.nodes[cursor as usize];
            if node_key == key {
                let next_val = val.join(incoming);
                if next_val != val {
                    self.nodes[cursor as usize].1 = next_val;
                    return true;
                }
                return false;
            }
            cursor = next;
        }
        let node_id =
            u32::try_from(self.nodes.len()).expect("codec lattice bucket count fits in u32");
        assert!(
            node_id != LATTICE_BUCKET_EMPTY,
            "codec lattice bucket sentinel overflow"
        );
        let prev_head = self.heads[func_idx];
        self.nodes.push((key, incoming, prev_head));
        self.heads[func_idx] = node_id;
        true
    }

    fn poison_all(&mut self) {
        for (_, val, _) in &mut self.nodes {
            *val = ConstLattice::Top;
        }
    }
}

struct InterproceduralCodecLattices {
    param_direct: FunctionLatticeBuckets<RegisterViewId>,
    param_deref8: FunctionLatticeBuckets<RegisterViewId>,
    incoming_direct8: FunctionLatticeBuckets<u32>,
    incoming_deref8: FunctionLatticeBuckets<u32>,
    failed_closed: bool,
}

impl InterproceduralCodecLattices {
    fn new(function_count: usize, allocate_tables: bool) -> Self {
        let count = if allocate_tables { function_count } else { 0 };
        Self {
            param_direct: FunctionLatticeBuckets::new(count),
            param_deref8: FunctionLatticeBuckets::new(count),
            incoming_direct8: FunctionLatticeBuckets::new(count),
            incoming_deref8: FunctionLatticeBuckets::new(count),
            failed_closed: false,
        }
    }

    fn poison_all(&mut self) {
        self.failed_closed = true;
        self.param_direct.poison_all();
        self.param_deref8.poison_all();
        self.incoming_direct8.poison_all();
        self.incoming_deref8.poison_all();
    }
}

fn resolve_qword(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: &FunctionSetBuckets<ParamPtrNode>,
    lattices: &InterproceduralCodecLattices,
    f_idx: usize,
    src: QwordSource,
    depth: u8,
) -> ConstLattice {
    let mut cur = src;
    let mut remaining = depth;
    loop {
        match cur {
            QwordSource::Const(c) => return ConstLattice::Const(c),
            QwordSource::EntryDirect(view) => {
                return if lattices.failed_closed || externally_callable[f_idx] {
                    ConstLattice::Top
                } else {
                    lattices.param_direct.get(f_idx, view)
                };
            }
            QwordSource::EntryDeref8(view) => {
                return if lattices.failed_closed
                    || externally_callable[f_idx]
                    || param_mutated_at_8.contains(f_idx, ParamPtrNode::EntryView(view))
                {
                    ConstLattice::Top
                } else {
                    lattices.param_deref8.get(f_idx, view)
                };
            }
            QwordSource::IncomingDirect8(param_idx) => {
                return if lattices.failed_closed
                    || externally_callable[f_idx]
                    || param_mutated_at_8.contains(f_idx, ParamPtrNode::IncomingDirect(param_idx))
                {
                    ConstLattice::Top
                } else {
                    lattices.incoming_direct8.get(f_idx, param_idx)
                };
            }
            QwordSource::IncomingDeref8(param_idx) => {
                return if lattices.failed_closed
                    || externally_callable[f_idx]
                    || param_mutated_at_8.contains(f_idx, ParamPtrNode::IncomingDeref(param_idx))
                {
                    ConstLattice::Top
                } else {
                    lattices.incoming_deref8.get(f_idx, param_idx)
                };
            }
            QwordSource::LocalSlot(slot, off) => {
                // `param_mutated_at_8` only proves that callees do not mutate bytes `[8, 16)`
                // of a pointer passed at offset 0. Any other offset of a slot passed to a call
                // may have been overwritten by the callee.
                if remaining == 0
                    || !local_safe.contains(f_idx, slot)
                    || (off != 8 && analyses[f_idx].local_passed_to_call.contains_key(&slot))
                {
                    return ConstLattice::Top;
                }
                match analyses[f_idx]
                    .local_qwords
                    .get(&(slot, off))
                    .copied()
                    .unwrap_or(QwordLattice::Top)
                {
                    QwordLattice::Known(next) => {
                        cur = next;
                        remaining -= 1;
                    }
                    QwordLattice::Bottom | QwordLattice::Top => return ConstLattice::Top,
                }
            }
        }
    }
}

fn resolve_ptr_deref8(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: &FunctionSetBuckets<ParamPtrNode>,
    lattices: &InterproceduralCodecLattices,
    f_idx: usize,
    orig: PtrOriginKind,
) -> ConstLattice {
    match orig {
        PtrOriginKind::Local { slot, offset } => {
            if let Some(off8) = offset.checked_add(8) {
                resolve_qword(
                    analyses,
                    externally_callable,
                    local_safe,
                    param_mutated_at_8,
                    lattices,
                    f_idx,
                    QwordSource::LocalSlot(slot, off8),
                    4,
                )
            } else {
                ConstLattice::Top
            }
        }
        PtrOriginKind::EntryView { view, offset: 0 } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
            param_mutated_at_8,
            lattices,
            f_idx,
            QwordSource::EntryDeref8(view),
            4,
        ),
        PtrOriginKind::Incoming {
            parameter_index,
            offset: 0,
        } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
            param_mutated_at_8,
            lattices,
            f_idx,
            QwordSource::IncomingDirect8(parameter_index),
            4,
        ),
        PtrOriginKind::IncomingDeref {
            parameter_index,
            offset: 0,
        } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
            param_mutated_at_8,
            lattices,
            f_idx,
            QwordSource::IncomingDeref8(parameter_index),
            4,
        ),
        PtrOriginKind::EntryView { .. }
        | PtrOriginKind::Incoming { .. }
        | PtrOriginKind::IncomingDeref { .. } => ConstLattice::Top,
    }
}

/// Bounded interprocedural fixpoint for uniform constant codecs on internal function parameters.
///
/// Fails closed by poisoning all interprocedural lattices to `ConstLattice::Top` if any function
/// reaches `max_pops` before convergence, so an unpropagated `Const -> Top` invalidation can never
/// leave a downstream callee with a stale constant codec.
fn propagate_interprocedural_const_lattices(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: &FunctionSetBuckets<ParamPtrNode>,
    max_pops: u8,
) -> InterproceduralCodecLattices {
    let n = analyses.len();
    let has_internal_callee = externally_callable.iter().any(|&ext| !ext)
        && analyses.iter().any(|a| !a.direct_calls.is_empty());
    let mut lattices = InterproceduralCodecLattices::new(n, has_internal_callee);
    if !has_internal_callee {
        return lattices;
    }

    // Collect register and stack-passed parameter indices referenced by each internal
    // callee so any caller missing an argument (or stripped invocation_sites) widens
    // that parameter to Top instead of silently contributing Bottom.
    let mut callee_entry_direct: Vec<Vec<RegisterViewId>> = vec![Vec::new(); n];
    let mut callee_entry_deref8: Vec<Vec<RegisterViewId>> = vec![Vec::new(); n];
    let mut callee_incoming_direct8: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut callee_incoming_deref8: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (callee_idx, analysis) in analyses.iter().enumerate() {
        if externally_callable[callee_idx] {
            continue;
        }
        let mut entry_direct = Vec::new();
        let mut entry_deref8 = Vec::new();
        let mut direct8 = Vec::new();
        let mut deref8 = Vec::new();
        let record_src = |src: QwordSource,
                          entry_direct: &mut Vec<RegisterViewId>,
                          entry_deref8: &mut Vec<RegisterViewId>,
                          direct8: &mut Vec<u32>,
                          deref8: &mut Vec<u32>| match src {
            QwordSource::EntryDirect(v) => entry_direct.push(v),
            QwordSource::EntryDeref8(v) => entry_deref8.push(v),
            QwordSource::IncomingDirect8(p) => direct8.push(p),
            QwordSource::IncomingDeref8(p) => deref8.push(p),
            QwordSource::Const(_) | QwordSource::LocalSlot(_, _) => {}
        };
        let record_ptr = |orig: PtrOriginKind,
                          entry_deref8: &mut Vec<RegisterViewId>,
                          direct8: &mut Vec<u32>,
                          deref8: &mut Vec<u32>| match orig {
            PtrOriginKind::EntryView { view, .. } => entry_deref8.push(view),
            PtrOriginKind::Incoming {
                parameter_index, ..
            } => direct8.push(parameter_index),
            PtrOriginKind::IncomingDeref {
                parameter_index, ..
            } => deref8.push(parameter_index),
            PtrOriginKind::Local { .. } => {}
        };
        for (_, &src) in analysis.vreg_qword.iter() {
            record_src(
                src,
                &mut entry_direct,
                &mut entry_deref8,
                &mut direct8,
                &mut deref8,
            );
        }
        for (_, &orig) in analysis.ptr_origin.iter() {
            record_ptr(orig, &mut entry_deref8, &mut direct8, &mut deref8);
        }
        for (_, &lat) in analysis.local_qwords.iter() {
            if let QwordLattice::Known(src) = lat {
                record_src(
                    src,
                    &mut entry_direct,
                    &mut entry_deref8,
                    &mut direct8,
                    &mut deref8,
                );
            }
        }
        for (_, &lat) in analysis.outgoing_qwords.iter() {
            if let QwordLattice::Known(src) = lat {
                record_src(
                    src,
                    &mut entry_direct,
                    &mut entry_deref8,
                    &mut direct8,
                    &mut deref8,
                );
            }
        }
        for (_, &maybe_orig) in analysis.outgoing_ptrs.iter() {
            if let Some(orig) = maybe_orig {
                record_ptr(orig, &mut entry_deref8, &mut direct8, &mut deref8);
            }
        }
        for node in analysis.param_forwarded.keys() {
            match node {
                ParamPtrNode::EntryView(v) => entry_deref8.push(v),
                ParamPtrNode::IncomingDirect(p) => direct8.push(p),
                ParamPtrNode::IncomingDeref(p) => deref8.push(p),
            }
        }
        entry_direct.sort_unstable();
        entry_direct.dedup();
        entry_deref8.sort_unstable();
        entry_deref8.dedup();
        direct8.sort_unstable();
        direct8.dedup();
        deref8.sort_unstable();
        deref8.dedup();
        callee_entry_direct[callee_idx] = entry_direct;
        callee_entry_deref8[callee_idx] = entry_deref8;
        callee_incoming_direct8[callee_idx] = direct8;
        callee_incoming_deref8[callee_idx] = deref8;
    }

    let mut has_internal_call = vec![false; n];
    let mut in_worklist = vec![false; n];
    let mut pop_counts = vec![0u8; n];
    let mut worklist = std::collections::VecDeque::new();
    for (caller_idx, caller_analysis) in analyses.iter().enumerate() {
        if caller_analysis
            .direct_calls
            .iter()
            .any(|call| !externally_callable[call.callee_idx])
        {
            has_internal_call[caller_idx] = true;
            in_worklist[caller_idx] = true;
            worklist.push_back(caller_idx);
        }
    }

    while let Some(caller_idx) = worklist.pop_front() {
        in_worklist[caller_idx] = false;
        if pop_counts[caller_idx] >= max_pops {
            lattices.poison_all();
            return lattices;
        }
        pop_counts[caller_idx] += 1;
        let caller_analysis = &analyses[caller_idx];
        for call in &caller_analysis.direct_calls {
            let callee = call.callee_idx;
            if externally_callable[callee] {
                continue;
            }
            let mut callee_changed = false;
            for &(view, arg_vreg) in &call.reg_args {
                let direct_val = caller_analysis.vreg_qword.get(&arg_vreg).copied().map_or(
                    ConstLattice::Top,
                    |src| {
                        resolve_qword(
                            analyses,
                            externally_callable,
                            local_safe,
                            param_mutated_at_8,
                            &lattices,
                            caller_idx,
                            src,
                            4,
                        )
                    },
                );
                if lattices.param_direct.join(callee, view, direct_val) {
                    callee_changed = true;
                }

                let deref8_val = caller_analysis.ptr_origin.get(&arg_vreg).copied().map_or(
                    ConstLattice::Top,
                    |orig| {
                        resolve_ptr_deref8(
                            analyses,
                            externally_callable,
                            local_safe,
                            param_mutated_at_8,
                            &lattices,
                            caller_idx,
                            orig,
                        )
                    },
                );
                if lattices.param_deref8.join(callee, view, deref8_val) {
                    callee_changed = true;
                }
            }
            let has_out_qwords = !caller_analysis.outgoing_qwords.is_empty();
            let has_out_ptrs = !caller_analysis.outgoing_ptrs.is_empty();
            if has_out_qwords || has_out_ptrs {
                for &site in &call.invocation_sites {
                    if has_out_qwords {
                        for &((row_site, arg_idx, off), lat) in caller_analysis
                            .outgoing_qwords
                            .range_from(|(row_site, _, _)| *row_site < site)
                        {
                            if row_site != site {
                                break;
                            }
                            if off == 8 {
                                let val = match lat {
                                    QwordLattice::Known(src) => resolve_qword(
                                        analyses,
                                        externally_callable,
                                        local_safe,
                                        param_mutated_at_8,
                                        &lattices,
                                        caller_idx,
                                        src,
                                        4,
                                    ),
                                    QwordLattice::Bottom | QwordLattice::Top => ConstLattice::Top,
                                };
                                if lattices.incoming_direct8.join(callee, arg_idx, val) {
                                    callee_changed = true;
                                }
                            }
                        }
                    }
                    if has_out_ptrs {
                        for &((row_site, arg_idx), maybe_orig) in caller_analysis
                            .outgoing_ptrs
                            .range_from(|(row_site, _)| *row_site < site)
                        {
                            if row_site != site {
                                break;
                            }
                            let val = maybe_orig.map_or(ConstLattice::Top, |orig| {
                                resolve_ptr_deref8(
                                    analyses,
                                    externally_callable,
                                    local_safe,
                                    param_mutated_at_8,
                                    &lattices,
                                    caller_idx,
                                    orig,
                                )
                            });
                            if lattices.incoming_deref8.join(callee, arg_idx, val) {
                                callee_changed = true;
                            }
                        }
                    }
                }
            }
            for &view in &callee_entry_direct[callee] {
                if !call.reg_args.iter().any(|&(v, _)| v == view)
                    && lattices.param_direct.join(callee, view, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            for &view in &callee_entry_deref8[callee] {
                if !call.reg_args.iter().any(|&(v, _)| v == view)
                    && lattices.param_deref8.join(callee, view, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            for &arg_idx in &callee_incoming_direct8[callee] {
                let caller_provided = call.invocation_sites.iter().any(|&site| {
                    caller_analysis
                        .outgoing_qwords
                        .contains_key(&(site, arg_idx, 8))
                });
                if !caller_provided
                    && lattices
                        .incoming_direct8
                        .join(callee, arg_idx, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            for &arg_idx in &callee_incoming_deref8[callee] {
                let caller_provided = call
                    .invocation_sites
                    .iter()
                    .any(|&site| caller_analysis.outgoing_ptrs.contains_key(&(site, arg_idx)));
                if !caller_provided
                    && lattices
                        .incoming_deref8
                        .join(callee, arg_idx, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            if callee_changed && has_internal_call[callee] && !in_worklist[callee] {
                if pop_counts[callee] >= max_pops {
                    lattices.poison_all();
                    return lattices;
                }
                in_worklist[callee] = true;
                worklist.push_back(callee);
            }
        }
    }

    lattices
}

/// O((V + E) log E) reverse-edge worklist BFS for propagating `param_mutated_at_8`
/// backward from callees to callers along forwarded parameter-pointer call edges.
fn propagate_param_mutated_worklist(
    forwarded_param_edges: &mut [(usize, ParamPtrNode, usize, ParamPtrNode)],
    param_mutated_at_8: &mut FunctionSetBuckets<ParamPtrNode>,
) {
    if !forwarded_param_edges
        .is_sorted_by_key(|&(_, _, callee_idx, callee_node)| (callee_idx, callee_node))
    {
        forwarded_param_edges
            .sort_unstable_by_key(|&(_, _, callee_idx, callee_node)| (callee_idx, callee_node));
    }
    let mut worklist: Vec<(usize, ParamPtrNode)> = param_mutated_at_8
        .nodes
        .iter()
        .map(|&(fn_index, node, _)| (fn_index, node))
        .collect();
    while let Some((callee_index, callee_node)) = worklist.pop() {
        let start = forwarded_param_edges.partition_point(|&(_, _, edge_callee, edge_node)| {
            (edge_callee, edge_node) < (callee_index, callee_node)
        });
        for &(caller_index, caller_node, edge_callee, edge_node) in &forwarded_param_edges[start..]
        {
            if edge_callee != callee_index || edge_node != callee_node {
                break;
            }
            if param_mutated_at_8.insert(caller_index, caller_node) {
                worklist.push((caller_index, caller_node));
            }
        }
    }
}

#[cfg(test)]
mod view_mutation_worklist_tests {
    use super::{
        ConstLattice, DirectCallInfo, FlatMap, FlatSet, FuncAnalysis, LocalStorageSlotId,
        MAX_INTERPROCEDURAL_WORKLIST_POPS, ParamPtrNode, PtrOriginKind, QwordLattice, QwordSource,
        RegisterViewId, VirtualRegisterId, VregMap, propagate_interprocedural_const_lattices,
        propagate_param_mutated_worklist, record_local_store_into, resolve_ptr_deref8,
        resolve_qword, store_overlaps_entry_view_offset_8,
    };
    use semantic_vocabulary::PlaceId;

    fn test_local_slot(id: u64) -> LocalStorageSlotId {
        LocalStorageSlotId::StructuralParameter {
            place: PlaceId::new(id).expect("non-zero place id"),
        }
    }

    fn empty_func_analysis() -> FuncAnalysis {
        FuncAnalysis {
            const_gpr: VregMap::new(),
            ptr_origin: VregMap::new(),
            vreg_qword: VregMap::new(),
            local_qwords: FlatMap::new(),
            local_passed_to_call: FlatMap::new(),
            local_escaped_mutably: FlatSet::new(),
            outgoing_qwords: FlatMap::new(),
            outgoing_ptrs: FlatMap::new(),
            param_mutated_at_8: FlatSet::new(),
            param_forwarded: FlatMap::new(),
            direct_calls: Vec::new(),
            untracked_direct_callees: Vec::new(),
            has_encoded_scalar: false,
        }
    }

    fn build_relay_chain_scenario(
        relay_count: usize,
        relay_codec: u64,
    ) -> (
        Vec<FuncAnalysis>,
        Vec<bool>,
        super::FunctionSetBuckets<LocalStorageSlotId>,
    ) {
        // Indices: 0 = leaf, 1..=relay_count = relays (reverse order so FIFO drains mid between
        // relays), relay_count + 1 = mid, relay_count + 2 = external entry.
        let leaf_idx = 0usize;
        let mid_idx = relay_count + 1;
        let entry_idx = relay_count + 2;
        let n = entry_idx + 1;

        let v0 = RegisterViewId(0);
        let v_tag = RegisterViewId(100);
        let arg_vreg = VirtualRegisterId(1);
        let tag_vreg = VirtualRegisterId(2);

        let mut analyses: Vec<FuncAnalysis> = (0..n).map(|_| empty_func_analysis()).collect();
        let mut externally_callable = vec![false; n];
        externally_callable[entry_idx] = true;
        let local_safe = super::FunctionSetBuckets::new(n);

        // entry calls mid(v0 = Const(4)) and r_0(v_tag = Const(relay_codec)).
        analyses[entry_idx]
            .vreg_qword
            .insert(arg_vreg, QwordSource::Const(4));
        analyses[entry_idx]
            .vreg_qword
            .insert(tag_vreg, QwordSource::Const(relay_codec));
        analyses[entry_idx].direct_calls.push(DirectCallInfo {
            callee_idx: mid_idx,
            reg_args: vec![(v0, arg_vreg)],
            invocation_sites: Vec::new(),
        });
        analyses[entry_idx].direct_calls.push(DirectCallInfo {
            callee_idx: relay_count,
            reg_args: vec![(v0, arg_vreg), (v_tag, tag_vreg)],
            invocation_sites: Vec::new(),
        });

        // mid forwards v0 to leaf.
        analyses[mid_idx]
            .vreg_qword
            .insert(arg_vreg, QwordSource::EntryDirect(v0));
        analyses[mid_idx].direct_calls.push(DirectCallInfo {
            callee_idx: leaf_idx,
            reg_args: vec![(v0, arg_vreg)],
            invocation_sites: Vec::new(),
        });

        // Each intermediate relay r_k updates a distinct view on mid and forwards v_tag to r_{k+1}.
        // The final relay (index 1) passes v_tag into mid's v0, conflicting with Const(4) when
        // relay_codec != 4.
        for k in 0..relay_count {
            let idx = relay_count - k;
            analyses[idx]
                .vreg_qword
                .insert(arg_vreg, QwordSource::EntryDirect(v0));
            analyses[idx]
                .vreg_qword
                .insert(tag_vreg, QwordSource::EntryDirect(v_tag));
            if k + 1 < relay_count {
                let fresh_view = RegisterViewId((k + 1) as u16);
                analyses[idx].direct_calls.push(DirectCallInfo {
                    callee_idx: mid_idx,
                    reg_args: vec![(v0, arg_vreg), (fresh_view, tag_vreg)],
                    invocation_sites: Vec::new(),
                });
                analyses[idx].direct_calls.push(DirectCallInfo {
                    callee_idx: idx - 1,
                    reg_args: vec![(v0, arg_vreg), (v_tag, tag_vreg)],
                    invocation_sites: Vec::new(),
                });
            } else {
                analyses[idx].direct_calls.push(DirectCallInfo {
                    callee_idx: mid_idx,
                    reg_args: vec![(v0, tag_vreg)],
                    invocation_sites: Vec::new(),
                });
            }
        }

        (analyses, externally_callable, local_safe)
    }

    #[test]
    fn interprocedural_worklist_propagates_within_pop_cap_and_fails_closed_on_cap_overflow() {
        let leaf_idx = 0usize;
        let v0 = RegisterViewId(0);

        // Positive twin: 6 relays keep mid within MAX_INTERPROCEDURAL_WORKLIST_POPS, so uniform
        // Const(4) propagates cleanly to leaf.
        let (analyses_ok, ext_ok, safe_ok) = build_relay_chain_scenario(6, 4);
        let no_mutated: super::FunctionSetBuckets<ParamPtrNode> = super::FunctionSetBuckets::new(0);
        let lattices_ok = propagate_interprocedural_const_lattices(
            &analyses_ok,
            &ext_ok,
            &safe_ok,
            &no_mutated,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        );
        assert!(!lattices_ok.failed_closed);
        assert_eq!(
            resolve_qword(
                &analyses_ok,
                &ext_ok,
                &safe_ok,
                &no_mutated,
                &lattices_ok,
                leaf_idx,
                QwordSource::EntryDirect(v0),
                4,
            ),
            ConstLattice::Const(4)
        );

        // Negative twin: 7 relays exhaust mid's pop cap right before the final relay widens
        // mid.v0 from Const(4) to Top. Failing closed must poison leaf.v0 to Top instead of
        // leaving the stale Const(4), while intraprocedural constants still resolve.
        let (analyses_cap, ext_cap, safe_cap) = build_relay_chain_scenario(7, 8);
        let lattices_cap = propagate_interprocedural_const_lattices(
            &analyses_cap,
            &ext_cap,
            &safe_cap,
            &no_mutated,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        );
        assert!(lattices_cap.failed_closed);
        assert_eq!(
            lattices_cap.param_direct.get(leaf_idx, v0),
            ConstLattice::Top
        );
        assert_eq!(
            resolve_qword(
                &analyses_cap,
                &ext_cap,
                &safe_cap,
                &no_mutated,
                &lattices_cap,
                leaf_idx,
                QwordSource::EntryDirect(v0),
                4,
            ),
            ConstLattice::Top
        );
        assert_eq!(
            resolve_qword(
                &analyses_cap,
                &ext_cap,
                &safe_cap,
                &no_mutated,
                &lattices_cap,
                leaf_idx,
                QwordSource::Const(4),
                4,
            ),
            ConstLattice::Const(4)
        );
    }

    #[test]
    fn view_mutation_worklist_propagates_across_chains_and_cycles() {
        let v1 = ParamPtrNode::EntryView(RegisterViewId(1));
        let v2 = ParamPtrNode::IncomingDeref(2);
        let v3 = ParamPtrNode::EntryView(RegisterViewId(3));
        let v4 = ParamPtrNode::IncomingDirect(4);
        // fn0(v1) -> fn1(v2) -> fn2(v3); cycle fn1(v2) -> fn0(v1); unrelated fn0(v4) -> fn2(v4).
        let mut edges = vec![
            (0, v1, 1, v2),
            (1, v2, 2, v3),
            (1, v2, 0, v1),
            (0, v4, 2, v4),
        ];
        let mut mutated = super::FunctionSetBuckets::new(3);
        mutated.insert(2, v3);
        propagate_param_mutated_worklist(&mut edges, &mut mutated);
        assert!(mutated.contains(2, v3));
        assert!(mutated.contains(1, v2));
        assert!(mutated.contains(0, v1));
        assert!(!mutated.contains(0, v4));
        assert!(!mutated.contains(2, v4));
    }

    #[test]
    fn resolve_qword_poisons_mutated_entry_view_and_incoming_params() {
        let v0 = RegisterViewId(0);
        let analyses = vec![empty_func_analysis()];
        let externally_callable = vec![false];
        let local_safe = super::FunctionSetBuckets::new(1);
        let mut lattices = super::InterproceduralCodecLattices::new(1, true);
        lattices.param_deref8.join(0, v0, ConstLattice::Const(4));
        lattices.incoming_direct8.join(0, 1, ConstLattice::Const(2));
        lattices.incoming_deref8.join(0, 2, ConstLattice::Const(8));

        let empty_mutated = super::FunctionSetBuckets::new(1);
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &empty_mutated,
                &lattices,
                0,
                QwordSource::EntryDeref8(v0),
                4,
            ),
            ConstLattice::Const(4)
        );
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &empty_mutated,
                &lattices,
                0,
                QwordSource::IncomingDirect8(1),
                4,
            ),
            ConstLattice::Const(2)
        );
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &empty_mutated,
                &lattices,
                0,
                QwordSource::IncomingDeref8(2),
                4,
            ),
            ConstLattice::Const(8)
        );

        let mut mutated = super::FunctionSetBuckets::new(1);
        mutated.insert(0, ParamPtrNode::EntryView(v0));
        mutated.insert(0, ParamPtrNode::IncomingDirect(1));
        mutated.insert(0, ParamPtrNode::IncomingDeref(2));
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &mutated,
                &lattices,
                0,
                QwordSource::EntryDeref8(v0),
                4,
            ),
            ConstLattice::Top
        );
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &mutated,
                &lattices,
                0,
                QwordSource::IncomingDirect8(1),
                4,
            ),
            ConstLattice::Top
        );
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &mutated,
                &lattices,
                0,
                QwordSource::IncomingDeref8(2),
                4,
            ),
            ConstLattice::Top
        );
    }

    #[test]
    fn function_lattice_buckets_lazy_join_poison_and_fail_closed() {
        let mut buckets: super::FunctionLatticeBuckets<u32> = super::FunctionLatticeBuckets::new(3);
        assert!(buckets.heads.is_empty());
        assert_eq!(buckets.get(0, 7), ConstLattice::Bottom);
        assert!(!buckets.join(0, 7, ConstLattice::Bottom));
        assert!(!buckets.join(3, 7, ConstLattice::Const(4)));
        assert!(buckets.heads.is_empty());

        // Bottom -> Const(4) -> Const(4) (idempotent) -> Const(8) (widens to Top).
        assert!(buckets.join(1, 7, ConstLattice::Const(4)));
        assert!(!buckets.join(1, 7, ConstLattice::Const(4)));
        assert_eq!(buckets.get(1, 7), ConstLattice::Const(4));
        assert!(buckets.join(1, 9, ConstLattice::Const(2)));
        assert_eq!(buckets.get(1, 9), ConstLattice::Const(2));
        assert!(buckets.join(1, 7, ConstLattice::Const(8)));
        assert_eq!(buckets.get(1, 7), ConstLattice::Top);
        assert!(!buckets.join(1, 7, ConstLattice::Const(4)));

        // poison_all widens every populated node in one flat sweep.
        buckets.poison_all();
        assert_eq!(buckets.get(1, 9), ConstLattice::Top);
        assert_eq!(buckets.get(2, 9), ConstLattice::Bottom);
    }

    #[test]
    fn function_set_buckets_lazy_insert_contains_and_fail_closed() {
        let mut sets: super::FunctionSetBuckets<u32> = super::FunctionSetBuckets::new(3);
        assert!(sets.heads.is_empty());
        assert!(!sets.contains(0, 5));
        assert!(!sets.insert(3, 5));
        assert!(sets.heads.is_empty());

        assert!(sets.insert(1, 5));
        assert!(!sets.insert(1, 5));
        assert!(sets.insert(1, 9));
        assert!(sets.contains(1, 5) && sets.contains(1, 9));
        assert!(!sets.contains(0, 5) && !sets.contains(2, 9));
        assert_eq!(sets.nodes.len(), 2);
    }

    #[test]
    fn resolve_ptr_deref8_distinguishes_incoming_direct_from_incoming_deref() {
        let analyses = vec![empty_func_analysis()];
        let externally_callable = vec![false];
        let local_safe = super::FunctionSetBuckets::new(1);
        let mutated = super::FunctionSetBuckets::new(1);
        let mut lattices = super::InterproceduralCodecLattices::new(1, true);
        lattices.incoming_direct8.join(0, 0, ConstLattice::Const(2));
        lattices.incoming_deref8.join(0, 0, ConstLattice::Const(8));

        assert_eq!(
            resolve_ptr_deref8(
                &analyses,
                &externally_callable,
                &local_safe,
                &mutated,
                &lattices,
                0,
                PtrOriginKind::Incoming {
                    parameter_index: 0,
                    offset: 0,
                },
            ),
            ConstLattice::Const(2)
        );
        assert_eq!(
            resolve_ptr_deref8(
                &analyses,
                &externally_callable,
                &local_safe,
                &mutated,
                &lattices,
                0,
                PtrOriginKind::IncomingDeref {
                    parameter_index: 0,
                    offset: 0,
                },
            ),
            ConstLattice::Const(8)
        );
    }

    #[test]
    fn analyze_function_tracks_outgoing_stack_ptr_escape_nonzero_offset_and_incoming_writes() {
        use register_model::RegisterOperandAccess;
        use selected_instructions::{
            FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlock,
            SelectedBlockId, SelectedBlockOrigin, SelectedCallTarget, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance,
            SelectedInstructionProvenanceData, SelectedOperand, SelectedTerminator,
            VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, InvocationSite, MachineId, OperationId,
            ScalarType,
        };
        use target::NativeTarget;
        use target_vocabulary::TerminalPsiProvenance;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let make_vreg = |id: u32| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let make_inst =
            |id: u32,
             kind: SelectedInstructionKind,
             operands: Vec<SelectedOperand>,
             prov: SelectedInstructionProvenance| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: keys.materialize_i64,
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: prov,
            };
        let def_op = |v: u32| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(v),
            class: gpr_class,
            access: RegisterOperandAccess::Def,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let use_op = |idx: u16, v: u32, fixed_view: Option<RegisterViewId>| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(v),
            class: gpr_class,
            access: RegisterOperandAccess::Use,
            fixed_view,
            tied_to: None,
            early_clobber: false,
        };

        let slot_ext_stack = test_local_slot(10);
        let slot_int_stack = test_local_slot(11);
        let slot_nonzero = test_local_slot(12);
        let ext_site = InvocationSite::Operation(OperationId::new(100).unwrap());
        let int_site = InvocationSite::Operation(OperationId::new(101).unwrap());
        let callee_machine = MachineId::new(2).unwrap();
        let view0 = RegisterViewId(0);

        let instructions = vec![
            // Local 10 passed on stack to an unmatched/external call -> must escape.
            make_inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_ext_stack),
                    byte_offset: 0,
                },
                vec![def_op(0)],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                1,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                        invocation_site: ext_site,
                        argument_index: 0,
                        role: OutgoingArgumentSlotRole::Argument,
                    }),
                    byte_offset: 0,
                },
                vec![use_op(0, 0, None)],
                SelectedInstructionProvenance::default(),
            ),
            // Local 11 passed on stack to matched internal callee -> recorded in local_passed_to_call.
            make_inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_int_stack),
                    byte_offset: 0,
                },
                vec![def_op(1)],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                3,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                        invocation_site: int_site,
                        argument_index: 3,
                        role: OutgoingArgumentSlotRole::Argument,
                    }),
                    byte_offset: 0,
                },
                vec![use_op(0, 1, None)],
                SelectedInstructionProvenance::default(),
            ),
            // Local 12 passed at nonzero offset (+8) in register to internal callee -> must escape.
            make_inst(
                4,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_nonzero),
                    byte_offset: 8,
                },
                vec![def_op(2)],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                5,
                SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Machine(callee_machine),
                },
                vec![use_op(0, 2, Some(view0))],
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    operations: vec![OperationId::new(101).unwrap()],
                    ..SelectedInstructionProvenanceData::default()
                }),
            ),
            // Incoming parameter 4 written directly at offset 8 -> marks IncomingDirect(4) mutated.
            make_inst(
                6,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(8),
                },
                vec![def_op(3)],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                7,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Incoming {
                        parameter_index: 4,
                        abi_stack_byte_offset: 0,
                    },
                    byte_offset: 8,
                },
                vec![use_op(0, 3, None)],
                SelectedInstructionProvenance::default(),
            ),
            // Incoming parameter 5 dereferenced at offset 0 and written at offset 8 -> marks IncomingDeref(5) mutated.
            make_inst(
                8,
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Incoming {
                        parameter_index: 5,
                        abi_stack_byte_offset: 16,
                    },
                    byte_offset: 0,
                },
                vec![def_op(4)],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                vec![use_op(0, 4, None), use_op(1, 3, None)],
                SelectedInstructionProvenance::default(),
            ),
        ];

        let entry_id = SelectedBlockId(0);
        let term = SelectedTerminator::Return {
            instruction: make_inst(
                10,
                SelectedInstructionKind::ReturnUnit,
                Vec::new(),
                SelectedInstructionProvenance::default(),
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: Vec::new(),
                },
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: (0..5).map(make_vreg).collect(),
            }),
            entry_block: entry_id,
            blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
                id: entry_id,
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: term,
            }]),
        };

        let mut machine_to_idx: FlatMap<MachineId, usize> = FlatMap::new();
        machine_to_idx.insert(MachineId::new(1).unwrap(), 0);
        machine_to_idx.insert(callee_machine, 1);

        let analysis = super::analyze_function(&func, &machine_to_idx);
        assert!(analysis.local_escaped_mutably.contains(&slot_ext_stack));
        assert!(!analysis.local_escaped_mutably.contains(&slot_int_stack));
        assert_eq!(
            analysis.local_passed_to_call.get(&slot_int_stack),
            Some(&vec![(1usize, ParamPtrNode::IncomingDeref(3))])
        );
        assert!(analysis.local_escaped_mutably.contains(&slot_nonzero));
        assert!(
            analysis
                .param_mutated_at_8
                .contains(&ParamPtrNode::IncomingDirect(4))
        );
        assert!(
            analysis
                .param_mutated_at_8
                .contains(&ParamPtrNode::IncomingDeref(5))
        );
    }

    #[test]
    fn unaligned_eight_byte_known_store_invalidates_overlapping_qword_and_escapes() {
        let slot = test_local_slot(1);
        let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
        let mut escaped: FlatSet<LocalStorageSlotId> = FlatSet::new();

        record_local_store_into(
            slot,
            8,
            8,
            Some(QwordSource::Const(4)),
            &mut local_qwords,
            &mut escaped,
        );
        assert_eq!(
            local_qwords.get(&(slot, 8)),
            Some(&QwordLattice::Known(QwordSource::Const(4)))
        );
        assert!(!escaped.contains(&slot));

        // Unaligned 8-byte known store at offset 4 overwrites bytes [8, 12): must poison (slot, 8) and escape.
        record_local_store_into(
            slot,
            4,
            8,
            Some(QwordSource::Const(0)),
            &mut local_qwords,
            &mut escaped,
        );
        assert_eq!(local_qwords.get(&(slot, 8)), Some(&QwordLattice::Top));
        assert!(escaped.contains(&slot));
    }

    #[test]
    fn zero_overflowing_and_wide_local_stores_fail_closed_and_escape() {
        let slot_zero = test_local_slot(2);
        let slot_wide = test_local_slot(3);
        let slot_ovf = test_local_slot(4);
        let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
        let mut escaped: FlatSet<LocalStorageSlotId> = FlatSet::new();

        record_local_store_into(
            slot_zero,
            8,
            8,
            Some(QwordSource::Const(4)),
            &mut local_qwords,
            &mut escaped,
        );
        record_local_store_into(slot_zero, 8, 0, None, &mut local_qwords, &mut escaped);
        assert_eq!(local_qwords.get(&(slot_zero, 8)), Some(&QwordLattice::Top));
        assert!(escaped.contains(&slot_zero));

        // Wide store (> 256 bytes) caps aligned insertions and escapes the slot.
        record_local_store_into(slot_wide, 0, 512, None, &mut local_qwords, &mut escaped);
        assert!(escaped.contains(&slot_wide));

        // Overflowing offset + byte_size escapes the slot.
        record_local_store_into(
            slot_ovf,
            u32::MAX - 3,
            8,
            None,
            &mut local_qwords,
            &mut escaped,
        );
        assert!(escaped.contains(&slot_ovf));
    }

    #[test]
    fn entry_view_offset_8_overlap_handles_exact_u64_and_zero_width() {
        assert!(store_overlaps_entry_view_offset_8(0, 8, 8));
        assert!(store_overlaps_entry_view_offset_8(4, 0, 8));
        assert!(!store_overlaps_entry_view_offset_8(0, 0, 8));
        assert!(!store_overlaps_entry_view_offset_8(0, 16, 8));
        assert!(store_overlaps_entry_view_offset_8(0, 0, 0));
        assert!(!store_overlaps_entry_view_offset_8(u32::MAX, 1, 8));
    }

    #[test]
    fn edge_terminator_and_address_binding_escape_local_pointers() {
        use register_model::RegisterOperandAccess;
        use selected_instructions::{
            FrameStorageSlotId, SelectedAddressBase, SelectedBlock, SelectedBlockId,
            SelectedBlockOrigin, SelectedFunction, SelectedFunctionContracts, SelectedInstruction,
            SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
            SelectedOperand, SelectedStructuralBinding, SelectedStructuralTransport,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
            SelectedValueTransport,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, PlaceId, ScalarType, ValueId};

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let gpr_class = env.constraint(frame_key).unwrap().operands[0].class;

        let slot_edge_arg = test_local_slot(20);
        let slot_addr_base = test_local_slot(21);
        let slot_addr_dest = test_local_slot(22);
        let slot_ret_ptr = test_local_slot(23);
        let slot_clean = test_local_slot(24);

        let def_op = |vreg: u32| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(vreg),
            access: RegisterOperandAccess::Def,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let use_op = |vreg: u32| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(vreg),
            access: RegisterOperandAccess::Use,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: frame_key,
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_edge_arg),
                        byte_offset: 0,
                    },
                    vec![def_op(0)],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_ret_ptr),
                        byte_offset: 0,
                    },
                    vec![def_op(1)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_clean),
                        byte_offset: 0,
                    },
                    vec![def_op(2)],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(3, SelectedInstructionKind::Jump, vec![]),
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    source_target: BlockId::new(2).unwrap(),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: vec![SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            argument: ValueId::new(1).unwrap(),
                            parameter: ValueId::new(2).unwrap(),
                            scalar_type: ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    64,
                                )
                                .unwrap(),
                            ),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(0),
                            parameter: VirtualRegisterId(3),
                        },
                    }],
                    structural_bindings: vec![SelectedStructuralBinding {
                        semantic: operation_operands::values::AbstractStructuralBinding {
                            parameter: PlaceId::new(22).unwrap(),
                            argument: terminal_psi::StructuralArgument::whole(
                                PlaceId::new(21).unwrap(),
                                terminal_psi::StructuralAccess::SharedBorrow,
                            ),
                        },
                        transport: SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Local(slot_addr_base),
                            byte_offset: 0,
                            byte_count: 16,
                            destination: slot_addr_dest,
                        },
                        source_indices: vec![],
                    }],
                    structural_case: None,
                    work: vec![],
                },
            },
        };
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(4, SelectedInstructionKind::ReturnScalar, vec![use_op(1)]),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: vec![],
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, b1].into(),
        };

        let analysis = super::analyze_function(&func, &FlatMap::new());
        assert!(
            analysis.local_escaped_mutably.contains(&slot_edge_arg),
            "pointer passed through successor Argument binding must escape"
        );
        assert!(
            analysis.local_escaped_mutably.contains(&slot_addr_base),
            "Local base published by Address structural binding must escape"
        );
        assert!(
            analysis.local_escaped_mutably.contains(&slot_addr_dest),
            "destination written by Address structural binding must escape"
        );
        assert!(
            analysis.local_escaped_mutably.contains(&slot_ret_ptr),
            "pointer returned by ReturnScalar terminator must escape"
        );
        assert!(
            !analysis.local_escaped_mutably.contains(&slot_clean),
            "control local slot without escaping pointer stays unescaped"
        );
    }

    #[test]
    fn analyze_function_counts_activation_owner_terminator_and_edge_parameter_defs() {
        use operation_evidence::provenance::ValueDefinitionSite;
        use register_environment::baseline_target_register_environment;
        use register_model::{RegisterConstraintKey, RegisterOperandAccess};
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedCaseDispatchSource,
            SelectedCasePayloadBinding, SelectedCasePayloadTransport, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
            SelectedStructuralCaseEdge, SelectedSuccessor, SelectedSuccessorRole,
            SelectedTerminator, SelectedValueBinding, SelectedValueTransport, VirtualRegister,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, ClosedScalarType, EdgeId, MachineId, PlaceId, ScalarType, StructuralCaseId,
            StructuralFieldId, ValueId,
        };
        use target::NativeTarget;
        use target_vocabulary::{LegalizedStructuralCasePayload, LegalizedValueDefinition};

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let mat_key = keys.materialize_i64;
        let jump_key = keys.jump;

        let u64_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );

        let def_op = |vreg: u32| SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(vreg),
            access: RegisterOperandAccess::Def,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32,
                       key: RegisterConstraintKey,
                       kind: SelectedInstructionKind,
                       operands: Vec<SelectedOperand>| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        // v0: true single-def constant (positive twin)
        // v1: ActivationOwner also written by MaterializeI64 (negative twin)
        // v2: written by MaterializeI64 and also by terminator Def (negative twin)
        // v3: written by MaterializeI64 and also by successor edge Parameter (negative twin)
        // v4: written by MaterializeI64 and also by structural CaseParameter (negative twin)
        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    mat_key,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(10),
                    },
                    vec![def_op(0)],
                ),
                mk_inst(
                    1,
                    mat_key,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(11),
                    },
                    vec![def_op(1)],
                ),
                mk_inst(
                    2,
                    mat_key,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(12),
                    },
                    vec![def_op(2)],
                ),
                mk_inst(
                    3,
                    mat_key,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(13),
                    },
                    vec![def_op(3)],
                ),
                mk_inst(
                    4,
                    mat_key,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(14),
                    },
                    vec![def_op(4)],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(5, jump_key, SelectedInstructionKind::Jump, vec![def_op(2)]),
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    source_target: BlockId::new(2).unwrap(),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: vec![SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            argument: ValueId::new(1).unwrap(),
                            parameter: ValueId::new(2).unwrap(),
                            scalar_type: u64_ty,
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(0),
                            parameter: VirtualRegisterId(3),
                        },
                    }],
                    structural_bindings: vec![],
                    structural_case: Some(SelectedStructuralCaseEdge {
                        source: SelectedCaseDispatchSource::Borrowed {
                            place: PlaceId::new(1).unwrap(),
                            pointer: VirtualRegisterId(0),
                            byte_size: 8,
                        },
                        case: StructuralCaseId::new(1).unwrap(),
                        case_tag: 0,
                        payloads: vec![SelectedCasePayloadBinding {
                            semantic: LegalizedStructuralCasePayload {
                                field: StructuralFieldId::new(1).unwrap(),
                                field_byte_offset: 0,
                                parameter: LegalizedValueDefinition {
                                    value: ValueId::new(3).unwrap(),
                                    scalar_type: ClosedScalarType::Boolean,
                                    definition_site: ValueDefinitionSite::BlockParameter {
                                        block: BlockId::new(2).unwrap(),
                                        position: 0,
                                    },
                                },
                            },
                            transport: SelectedCasePayloadTransport::Registers {
                                argument: VirtualRegisterId(0),
                                parameter: VirtualRegisterId(4),
                            },
                        }],
                        cleanup_actions: vec![],
                    }),
                    work: vec![],
                },
            },
        };
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    6,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    vec![],
                ),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: vec![],
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                    ),
                    mk_vreg(1, VirtualRegisterOrigin::ActivationOwner),
                    mk_vreg(
                        2,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        3,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        4,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 0,
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, b1].into(),
        };

        let analysis = super::analyze_function(&func, &FlatMap::new());
        assert_eq!(
            analysis.const_gpr.get(&VirtualRegisterId(0)).copied(),
            Some(10),
            "true single-def constant must remain available"
        );
        assert_eq!(
            analysis.const_gpr.get(&VirtualRegisterId(1)).copied(),
            None,
            "ActivationOwner redefined by an instruction must not be treated as SSA"
        );
        assert_eq!(
            analysis.const_gpr.get(&VirtualRegisterId(2)).copied(),
            None,
            "vreg redefined by terminator Def must not be treated as SSA"
        );
        assert_eq!(
            analysis.const_gpr.get(&VirtualRegisterId(3)).copied(),
            None,
            "vreg redefined by edge Parameter must not be treated as SSA"
        );
        assert_eq!(
            analysis.const_gpr.get(&VirtualRegisterId(4)).copied(),
            None,
            "vreg redefined by structural CaseParameter must not be treated as SSA"
        );
    }

    #[test]
    fn analyze_function_handles_store_encoded_scalar_multi_hop_copies_non_ssa_copy_and_outgoing_addr()
     {
        use register_model::RegisterOperandAccess;
        use selected_instructions::{
            FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlock,
            SelectedBlockId, SelectedBlockOrigin, SelectedFunction, SelectedFunctionContracts,
            SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
            SelectedInstructionProvenance, SelectedOperand, SelectedTerminator, VirtualRegister,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, InvocationSite, MachineId, OperationId,
            ScalarType,
        };
        use target::NativeTarget;
        use target_vocabulary::TerminalPsiProvenance;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_vreg = |id: u32, entry_fixed_view: Option<RegisterViewId>| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view,
        };
        let make_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: keys.materialize_i64,
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let def_op = |idx: u16, v: u32| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(v),
            class: gpr_class,
            access: RegisterOperandAccess::Def,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let use_op = |idx: u16, v: u32| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(v),
            class: gpr_class,
            access: RegisterOperandAccess::Use,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };

        let slot_store_enc_target = test_local_slot(30);
        let slot_store_enc_val = test_local_slot(31);
        let slot_multi_hop = test_local_slot(32);
        let slot_non_ssa_copy = test_local_slot(33);
        let entry_view = RegisterViewId(0);
        let out_site = InvocationSite::Operation(OperationId::new(200).unwrap());

        // v0: EntryView(0)
        // v1: FrameAddress(slot_store_enc_target)
        // v2: FrameAddress(slot_store_enc_val)
        // v3: FrameAddress(slot_multi_hop)
        // v4: CopyI64(v3) [placed AFTER v5 = CopyI64(v4) to test reverse multi-hop worklist]
        // v5: CopyI64(v4)
        // v6: FrameAddress(slot_non_ssa_copy)
        // v7: multi-def destination (defined twice)
        // v8: MaterializeI64(4)
        // v9: MaterializeI64(8)
        // v10: FrameAddress(Outgoing(out_site, 0))
        // v11, v12, v13: StoreEncodedScalar scratches
        let instructions = vec![
            make_inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(4),
                },
                vec![def_op(0, 8)],
            ),
            make_inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(8),
                },
                vec![def_op(0, 9)],
            ),
            make_inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_store_enc_target),
                    byte_offset: 0,
                },
                vec![def_op(0, 1)],
            ),
            make_inst(
                3,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_store_enc_val),
                    byte_offset: 0,
                },
                vec![def_op(0, 2)],
            ),
            // StoreEncodedScalar writing to `slot_store_enc_target` with value `slot_store_enc_val`:
            // must mark BOTH slots mutably escaped.
            make_inst(
                4,
                SelectedInstructionKind::StoreEncodedScalar,
                vec![
                    use_op(0, 1),
                    use_op(1, 8),
                    use_op(2, 2),
                    def_op(3, 11),
                    def_op(4, 12),
                    def_op(5, 13),
                ],
            ),
            // StoreEncodedScalar writing through EntryView(0): must mark EntryView(0) mutated at 8.
            make_inst(
                5,
                SelectedInstructionKind::StoreEncodedScalar,
                vec![
                    use_op(0, 0),
                    use_op(1, 8),
                    use_op(2, 9),
                    def_op(3, 11),
                    def_op(4, 12),
                    def_op(5, 13),
                ],
            ),
            // Reverse-ordered 2-hop chain v3 -> v4 -> v5 (+8) then Store(v5, 8) after Store(v3+8, 4):
            // must propagate v5 = Local(slot_multi_hop, 8) and widen (slot_multi_hop, 8) to Top.
            make_inst(
                6,
                SelectedInstructionKind::AddressOffset { byte_offset: 8 },
                vec![use_op(0, 4), def_op(1, 5)],
            ),
            make_inst(
                7,
                SelectedInstructionKind::CopyI64,
                vec![use_op(0, 3), def_op(1, 4)],
            ),
            make_inst(
                8,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_multi_hop),
                    byte_offset: 0,
                },
                vec![def_op(0, 3)],
            ),
            make_inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                vec![use_op(0, 3), use_op(1, 8)],
            ),
            make_inst(
                10,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![use_op(0, 5), use_op(1, 9)],
            ),
            // CopyI64 of local pointer into a multi-def vreg (v7) must mark slot_non_ssa_copy escaped.
            make_inst(
                11,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_non_ssa_copy),
                    byte_offset: 0,
                },
                vec![def_op(0, 6)],
            ),
            make_inst(
                12,
                SelectedInstructionKind::CopyI64,
                vec![use_op(0, 6), def_op(1, 7)],
            ),
            make_inst(
                13,
                SelectedInstructionKind::CopyI64,
                vec![use_op(0, 8), def_op(1, 7)],
            ),
            // Store64(Outgoing(out_site, 0), +8, 4) followed by FrameAddress(Outgoing(out_site, 0)):
            // must poison outgoing_qwords[(out_site, 0, 8)] to Top.
            make_inst(
                14,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                        invocation_site: out_site,
                        argument_index: 0,
                        role: OutgoingArgumentSlotRole::Argument,
                    }),
                    byte_offset: 8,
                },
                vec![use_op(0, 8)],
            ),
            make_inst(
                15,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                        invocation_site: out_site,
                        argument_index: 0,
                        role: OutgoingArgumentSlotRole::Argument,
                    }),
                    byte_offset: 0,
                },
                vec![def_op(0, 10)],
            ),
        ];

        let mut vregs: Vec<VirtualRegister> = (0..14).map(|id| make_vreg(id, None)).collect();
        vregs[0].entry_fixed_view = Some(entry_view);

        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: Vec::new(),
                },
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
            blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: make_inst(16, SelectedInstructionKind::ReturnUnit, Vec::new()),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let analysis = super::analyze_function(&func, &FlatMap::new());
        assert!(
            analysis
                .local_escaped_mutably
                .contains(&slot_store_enc_target),
            "StoreEncodedScalar target local slot must be marked escaped"
        );
        assert!(
            analysis.local_escaped_mutably.contains(&slot_store_enc_val),
            "local pointer stored by StoreEncodedScalar must be marked escaped"
        );
        assert!(
            analysis
                .param_mutated_at_8
                .contains(&ParamPtrNode::EntryView(entry_view)),
            "StoreEncodedScalar writing through EntryView must mark EntryView mutated"
        );
        assert_eq!(
            analysis.local_qwords.get(&(slot_multi_hop, 8)),
            Some(&QwordLattice::Top),
            "reverse multi-hop CopyI64/AddressOffset store must widen (slot_multi_hop, 8) to Top"
        );
        assert!(
            analysis.local_escaped_mutably.contains(&slot_non_ssa_copy),
            "CopyI64 of local pointer into multi-def register must escape slot"
        );
        assert_eq!(
            analysis.outgoing_qwords.get(&(out_site, 0, 8)),
            Some(&QwordLattice::Top),
            "FrameAddress(Outgoing) must poison outgoing_qwords to Top"
        );
    }

    #[test]
    fn analyze_function_records_call_aggregate_and_tail_call_as_untracked_callees() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedCallTarget,
            SelectedFunction, SelectedFunctionContracts, SelectedInstruction,
            SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
            SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId};
        use target::NativeTarget;
        use target_vocabulary::TerminalPsiProvenance;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let callee_agg = MachineId::new(2).unwrap();
        let callee_tail = MachineId::new(3).unwrap();
        let make_inst = |id: u32, kind: SelectedInstructionKind| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: keys.return_unit,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: Vec::new(),
                },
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
            blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![make_inst(
                    0,
                    SelectedInstructionKind::CallAggregate {
                        target: SelectedCallTarget::Machine(callee_agg),
                    },
                )],
                terminator: SelectedTerminator::TailCall {
                    instruction: make_inst(
                        1,
                        SelectedInstructionKind::TailCall {
                            target: SelectedCallTarget::Machine(callee_tail),
                        },
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let mut machine_to_idx: FlatMap<MachineId, usize> = FlatMap::new();
        machine_to_idx.insert(MachineId::new(1).unwrap(), 0);
        machine_to_idx.insert(callee_agg, 1);
        machine_to_idx.insert(callee_tail, 2);

        let analysis = super::analyze_function(&func, &machine_to_idx);
        assert!(
            analysis.untracked_direct_callees.contains(&1),
            "CallAggregate target must be recorded as an untracked direct callee"
        );
        assert!(
            analysis.untracked_direct_callees.contains(&2),
            "TailCall terminator target must be recorded as an untracked direct callee"
        );
    }

    #[test]
    fn local_slot_passed_to_callee_protects_only_offset_8_not_other_offsets() {
        let slot_called = test_local_slot(1);
        let slot_uncalled = test_local_slot(2);
        let mut caller = empty_func_analysis();
        caller
            .local_qwords
            .insert((slot_called, 0), QwordLattice::Known(QwordSource::Const(4)));
        caller
            .local_qwords
            .insert((slot_called, 8), QwordLattice::Known(QwordSource::Const(8)));
        caller.local_passed_to_call.insert(
            slot_called,
            vec![(1, ParamPtrNode::EntryView(RegisterViewId(0)))],
        );
        caller.local_qwords.insert(
            (slot_uncalled, 0),
            QwordLattice::Known(QwordSource::Const(4)),
        );

        let callee = empty_func_analysis();
        let analyses = vec![caller, callee];
        let externally_callable = vec![true, false];
        let mut local_safe = super::FunctionSetBuckets::new(2);
        local_safe.insert(0, slot_called);
        local_safe.insert(0, slot_uncalled);
        let no_mutated: super::FunctionSetBuckets<ParamPtrNode> = super::FunctionSetBuckets::new(0);
        let lattices = super::InterproceduralCodecLattices::new(2, false);

        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::LocalSlot(slot_called, 8),
                4,
            ),
            ConstLattice::Const(8),
            "offset 8 of a local slot passed to a non-mutating callee remains provably constant"
        );
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::LocalSlot(slot_called, 0),
                4,
            ),
            ConstLattice::Top,
            "non-offset-8 bytes of a local slot passed to a callee must fail closed to Top"
        );
        assert_eq!(
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::LocalSlot(slot_uncalled, 0),
                4,
            ),
            ConstLattice::Const(4),
            "non-offset-8 bytes of a local slot never passed to any call remain constant"
        );
    }

    #[test]
    fn derived_pointer_through_pure_alu_escapes_local_slot_while_address_offset_does_not() {
        use selected_instructions::{
            FrameStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
            SelectedFunction, SelectedFunctionContracts, SelectedInstruction,
            SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
            SelectedLocalStorageSlot, SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        };
        use target::NativeTarget;
        use target_vocabulary::TerminalPsiProvenance;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let fa_row = env.constraint(fa_key).unwrap();
        let add_key = keys.add_i64;
        let add_row = env.constraint(add_key).unwrap();
        let off_key = keys.address_offset.unwrap();
        let off_row = env.constraint(off_key).unwrap();
        let ret_key = keys.return_unit;
        let gpr = fa_row.operands[0].class;
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let slot = test_local_slot(7);

        let build = |derive_ptr: bool| {
            let dyn_off = VirtualRegisterId(0);
            let p_slot = VirtualRegisterId(1);
            let p_derived = VirtualRegisterId(2);
            let mut insts = vec![SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: (super::make_operands(fa_row, &[p_slot])).into(),
                implicit_uses: (fa_row.implicit_uses.as_slice()).into(),
                implicit_defs: (fa_row.implicit_defs.as_slice()).into(),
                clobbers: (fa_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }];
            if derive_ptr {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::WrappingAddI64,
                    constraint: add_key,
                    operands: (super::make_operands(add_row, &[p_slot, dyn_off, p_derived])).into(),
                    implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                    clobbers: (add_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            } else {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::AddressOffset { byte_offset: 8 },
                    constraint: off_key,
                    operands: (super::make_operands(off_row, &[p_slot, p_derived])).into(),
                    implicit_uses: (off_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (off_row.implicit_defs.as_slice()).into(),
                    clobbers: (off_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            let func = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: Vec::new(),
                        edges: Vec::new(),
                    },
                    structural: None,
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: slot,
                        byte_size: 16,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                    }],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: dyn_off,
                            scalar_type: i64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: p_slot,
                            scalar_type: i64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: p_derived,
                            scalar_type: i64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            };
            let machine_to_idx: FlatMap<MachineId, usize> = FlatMap::new();
            super::analyze_function(&func, &machine_to_idx)
        };

        assert!(
            build(true).local_escaped_mutably.contains(&slot),
            "WrappingAddI64 deriving an untracked pointer from FrameAddress must mark the local slot escaped"
        );
        assert!(
            !build(false).local_escaped_mutably.contains(&slot),
            "tracked AddressOffset derives a known pointer origin and must not escape the slot"
        );
    }

    #[test]
    fn unaligned_outgoing_store64_poisons_both_offset_0_and_offset_8() {
        use selected_instructions::{
            FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlock,
            SelectedBlockId, SelectedBlockOrigin, SelectedFunction, SelectedFunctionContracts,
            SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
            SelectedInstructionProvenance, SelectedLocalStorageSlot, SelectedTerminator,
            VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, InvocationSite, MachineId,
            OperationId, ScalarType, ValueId,
        };
        use target::NativeTarget;
        use target_vocabulary::TerminalPsiProvenance;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let fa_row = env.constraint(fa_key).unwrap();
        let mat_key = keys.materialize_i64;
        let mat_row = env.constraint(mat_key).unwrap();
        let st64_key = keys.store64.unwrap();
        let ret_key = keys.return_unit;
        let gpr = fa_row.operands[0].class;
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let use_op = |v: VirtualRegisterId| selected_instructions::SelectedOperand {
            operand: 0,
            virtual_register: v,
            access: register_model::RegisterOperandAccess::Use,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let slot = test_local_slot(9);
        let site = InvocationSite::Operation(OperationId::new(5).unwrap());
        let out_slot = OutgoingArgumentSlotId {
            invocation_site: site,
            argument_index: 0,
            role: OutgoingArgumentSlotRole::Argument,
        };

        let build = |with_unaligned_overlap: bool| {
            let dyn_v = VirtualRegisterId(0);
            let p_slot = VirtualRegisterId(1);
            let c4 = VirtualRegisterId(2);
            let mut insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: fa_key,
                    operands: (super::make_operands(fa_row, &[p_slot])).into(),
                    implicit_uses: (fa_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (fa_row.implicit_defs.as_slice()).into(),
                    clobbers: (fa_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(4),
                    },
                    constraint: mat_key,
                    operands: (super::make_operands(mat_row, &[c4])).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Outgoing(out_slot),
                        byte_offset: 0,
                    },
                    constraint: st64_key,
                    operands: (vec![use_op(p_slot)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Outgoing(out_slot),
                        byte_offset: 8,
                    },
                    constraint: st64_key,
                    operands: (vec![use_op(c4)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            if with_unaligned_overlap {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Outgoing(out_slot),
                        byte_offset: 4,
                    },
                    constraint: st64_key,
                    operands: (vec![use_op(dyn_v)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            let func = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: Vec::new(),
                        edges: Vec::new(),
                    },
                    structural: None,
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: slot,
                        byte_size: 16,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                    }],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: dyn_v,
                            scalar_type: i64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: p_slot,
                            scalar_type: i64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: c4,
                            scalar_type: i64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(5),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            };
            let machine_to_idx: FlatMap<MachineId, usize> = FlatMap::new();
            super::analyze_function(&func, &machine_to_idx)
        };

        let poisoned = build(true);
        assert_eq!(
            poisoned.outgoing_qwords.get(&(site, 0, 8)),
            Some(&QwordLattice::Top),
            "unaligned Store64 at offset 4 overlaps [8, 16) and must poison outgoing_qwords"
        );
        assert_eq!(
            poisoned.outgoing_ptrs.get(&(site, 0)),
            Some(&None),
            "unaligned Store64 at offset 4 overlaps [0, 8) and must poison outgoing_ptrs"
        );

        let clean = build(false);
        assert_eq!(
            clean.outgoing_qwords.get(&(site, 0, 8)),
            Some(&QwordLattice::Known(QwordSource::Const(4)))
        );
        assert_eq!(
            clean.outgoing_ptrs.get(&(site, 0)),
            Some(&Some(PtrOriginKind::Local { slot, offset: 0 }))
        );
    }

    #[test]
    fn missing_caller_outgoing_slot_widens_incoming_direct8_and_deref8_to_top() {
        use semantic_vocabulary::{InvocationSite, OperationId};

        let slot = test_local_slot(11);
        let site1 = InvocationSite::Operation(OperationId::new(1).unwrap());

        let build = |include_untracked_caller: bool| {
            // 0 = callee, 1 = caller_with_stores, 2 = caller_without_stores (optional)
            let mut callee = empty_func_analysis();
            callee
                .vreg_qword
                .insert(VirtualRegisterId(1), QwordSource::IncomingDirect8(0));
            callee
                .vreg_qword
                .insert(VirtualRegisterId(2), QwordSource::IncomingDeref8(1));

            let mut caller1 = empty_func_analysis();
            caller1
                .local_qwords
                .insert((slot, 8), QwordLattice::Known(QwordSource::Const(8)));
            caller1
                .outgoing_qwords
                .insert((site1, 0, 8), QwordLattice::Known(QwordSource::Const(4)));
            caller1
                .outgoing_ptrs
                .insert((site1, 1), Some(PtrOriginKind::Local { slot, offset: 0 }));
            caller1.direct_calls.push(DirectCallInfo {
                callee_idx: 0,
                reg_args: Vec::new(),
                invocation_sites: vec![site1],
            });

            let mut analyses = vec![callee, caller1];
            let mut externally_callable = vec![false, true];
            if include_untracked_caller {
                let mut caller2 = empty_func_analysis();
                caller2.direct_calls.push(DirectCallInfo {
                    callee_idx: 0,
                    reg_args: Vec::new(),
                    invocation_sites: Vec::new(),
                });
                analyses.push(caller2);
                externally_callable.push(true);
            }
            let n = analyses.len();
            let mut local_safe = super::FunctionSetBuckets::new(n);
            local_safe.insert(1, slot);
            let no_mutated: super::FunctionSetBuckets<ParamPtrNode> =
                super::FunctionSetBuckets::new(0);
            let lattices = propagate_interprocedural_const_lattices(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                MAX_INTERPROCEDURAL_WORKLIST_POPS,
            );
            (
                resolve_qword(
                    &analyses,
                    &externally_callable,
                    &local_safe,
                    &no_mutated,
                    &lattices,
                    0,
                    QwordSource::IncomingDirect8(0),
                    4,
                ),
                resolve_qword(
                    &analyses,
                    &externally_callable,
                    &local_safe,
                    &no_mutated,
                    &lattices,
                    0,
                    QwordSource::IncomingDeref8(1),
                    4,
                ),
            )
        };

        assert_eq!(
            build(true),
            (ConstLattice::Top, ConstLattice::Top),
            "caller with missing outgoing slot stores must widen IncomingDirect8 and IncomingDeref8 to Top"
        );
        assert_eq!(
            build(false),
            (ConstLattice::Const(4), ConstLattice::Const(8)),
            "when all callers provide uniform outgoing slot stores, both resolve cleanly"
        );
    }

    #[test]
    fn non_ssa_entry_fixed_view_marks_view_mutated_at_offset_8() {
        use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
            SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
        };
        use std::sync::Arc;

        let view = RegisterViewId(3);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let build = |redefine_entry_reg: bool| {
            let mut insts = Vec::new();
            if redefine_entry_reg {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    constraint: RegisterConstraintKey::instruction(0),
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Def,
                        class: RegisterClassId(0),
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            let func = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    local_storage_slots: Vec::new(),
                    structural_block_parameters: Vec::new(),
                    virtual_registers: vec![VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_ty,
                        class: RegisterClassId(0),
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(view),
                    }],
                }),
                entry_block: SelectedBlockId(0),
                blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: RegisterConstraintKey::instruction(1),
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            };
            let machine_to_idx: FlatMap<MachineId, usize> = FlatMap::new();
            super::analyze_function(&func, &machine_to_idx)
        };

        assert!(
            build(true)
                .param_mutated_at_8
                .contains(&ParamPtrNode::EntryView(view)),
            "non-SSA entry_fixed_view register must conservatively mark EntryView mutated at offset 8"
        );
        assert!(
            !build(false)
                .param_mutated_at_8
                .contains(&ParamPtrNode::EntryView(view)),
            "untouched SSA entry_fixed_view register must stay unmutated"
        );
    }

    #[test]
    fn missing_caller_register_arg_widens_entry_direct_and_deref8_to_top() {
        let slot = test_local_slot(19);
        let direct_view = RegisterViewId(0);
        let deref_view = RegisterViewId(1);

        let build = |include_missing_arg_caller: bool| {
            let mut callee = empty_func_analysis();
            callee
                .vreg_qword
                .insert(VirtualRegisterId(1), QwordSource::EntryDirect(direct_view));
            callee
                .vreg_qword
                .insert(VirtualRegisterId(2), QwordSource::EntryDeref8(deref_view));

            let mut caller1 = empty_func_analysis();
            caller1
                .vreg_qword
                .insert(VirtualRegisterId(10), QwordSource::Const(4));
            caller1
                .local_qwords
                .insert((slot, 8), QwordLattice::Known(QwordSource::Const(8)));
            caller1.ptr_origin.insert(
                VirtualRegisterId(11),
                PtrOriginKind::Local { slot, offset: 0 },
            );
            caller1.direct_calls.push(DirectCallInfo {
                callee_idx: 0,
                reg_args: vec![
                    (direct_view, VirtualRegisterId(10)),
                    (deref_view, VirtualRegisterId(11)),
                ],
                invocation_sites: Vec::new(),
            });

            let mut analyses = vec![callee, caller1];
            let mut externally_callable = vec![false, true];
            if include_missing_arg_caller {
                let mut caller2 = empty_func_analysis();
                caller2.direct_calls.push(DirectCallInfo {
                    callee_idx: 0,
                    reg_args: Vec::new(),
                    invocation_sites: Vec::new(),
                });
                analyses.push(caller2);
                externally_callable.push(true);
            }
            let n = analyses.len();
            let mut local_safe = super::FunctionSetBuckets::new(n);
            local_safe.insert(1, slot);
            let no_mutated: super::FunctionSetBuckets<ParamPtrNode> =
                super::FunctionSetBuckets::new(0);
            let lattices = propagate_interprocedural_const_lattices(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                MAX_INTERPROCEDURAL_WORKLIST_POPS,
            );
            (
                resolve_qword(
                    &analyses,
                    &externally_callable,
                    &local_safe,
                    &no_mutated,
                    &lattices,
                    0,
                    QwordSource::EntryDirect(direct_view),
                    4,
                ),
                resolve_qword(
                    &analyses,
                    &externally_callable,
                    &local_safe,
                    &no_mutated,
                    &lattices,
                    0,
                    QwordSource::EntryDeref8(deref_view),
                    4,
                ),
            )
        };

        assert_eq!(
            build(true),
            (ConstLattice::Top, ConstLattice::Top),
            "caller omitting register argument views must widen EntryDirect and EntryDeref8 to Top"
        );
        assert_eq!(
            build(false),
            (ConstLattice::Const(4), ConstLattice::Const(8)),
            "when all callers pass uniform register arguments, both resolve cleanly"
        );
    }
}
