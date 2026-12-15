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
    /// Local slots passed by pointer (at offset 0) to direct callees `(callee_idx, view)`.
    local_passed_to_call: FlatMap<LocalStorageSlotId, Vec<(usize, RegisterViewId)>>,
    /// Local slots whose address escaped to an unknown/non-direct consumer or was stored to memory.
    local_escaped_mutably: FlatSet<LocalStorageSlotId>,
    /// Outgoing argument slot qwords written before calls: `(invocation_site, argument_index, byte_offset)`.
    outgoing_qwords: FlatMap<(semantic_vocabulary::InvocationSite, u32, u32), QwordLattice>,
    /// Outgoing argument slot pointers written at offset 0: `(invocation_site, argument_index)`.
    outgoing_ptrs: FlatMap<(semantic_vocabulary::InvocationSite, u32), Option<PtrOriginKind>>,
    /// Entry views written at an offset overlapping `[8, 16)` or escaped to an unknown consumer.
    entry_view_mutated_at_8: FlatSet<RegisterViewId>,
    /// Direct calls where an entry view (at offset 0) is forwarded to `(callee_idx, callee_view)`.
    entry_view_forwarded: FlatMap<RegisterViewId, Vec<(usize, RegisterViewId)>>,
    /// All direct internal calls in this function.
    direct_calls: Vec<DirectCallInfo>,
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
        while cur < write_end && marked < MAX_ALIGNED_QWORD_INVALIDATIONS {
            let Ok(cur_u32) = u32::try_from(cur) else {
                break;
            };
            local_qwords.insert((slot, cur_u32), QwordLattice::Top);
            cur += 8;
            marked += 1;
        }
        if !is_aligned || cur < write_end {
            local_escaped_mutably.insert(slot);
        }
    }
}

#[inline]
fn store_overlaps_entry_view_offset_8(
    origin_offset: u32,
    byte_offset: u32,
    byte_size: u64,
) -> bool {
    if byte_size == 0 {
        return true;
    }
    let total_off = u64::from(origin_offset) + u64::from(byte_offset);
    let Some(end) = total_off.checked_add(byte_size) else {
        return true;
    };
    total_off < 16 && end > 8
}

fn analyze_function(
    function: &SelectedFunction,
    machine_to_idx: &FlatMap<MachineId, usize>,
) -> FuncAnalysis {
    let mut def_count: StampMap<u32> = StampMap::with_capacity(function.virtual_registers.len());
    let mut has_encoded_scalar = false;
    for reg in &function.virtual_registers {
        if reg.entry_fixed_view.is_some()
            || matches!(
                reg.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::BlockParameter { .. }
            )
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
    // edges; pass 2 replays only those edges for cross-block / backward-ordered propagation.
    let mut prop_edges: Vec<(VirtualRegisterId, VirtualRegisterId, Option<u32>)> = Vec::new();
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
                    if is_ssa(dst) {
                        match slot {
                            FrameStorageSlotId::Local(local) => {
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
                            } => {
                                ptr_origin.insert(
                                    dst,
                                    PtrOriginKind::Incoming {
                                        parameter_index,
                                        offset: byte_offset,
                                    },
                                );
                            }
                            FrameStorageSlotId::ActivationBase
                            | FrameStorageSlotId::Outgoing(_) => {}
                        }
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
    if !prop_edges.is_empty() && (const_gpr.len() > 0 || ptr_origin.len() > 0) {
        for &(src, dst, maybe_offset) in &prop_edges {
            match maybe_offset {
                None => {
                    if let Some(&c) = const_gpr.get(&src) {
                        const_gpr.insert(dst, c);
                    }
                    if let Some(&orig) = ptr_origin.get(&src) {
                        ptr_origin.insert(dst, orig);
                    }
                }
                Some(byte_offset) => {
                    if let Some(&orig) = ptr_origin.get(&src)
                        && let Some(shifted) = apply_ptr_offset(orig, byte_offset)
                    {
                        ptr_origin.insert(dst, shifted);
                    }
                }
            }
        }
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
    let mut load64_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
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
    // Second pass: only replay Load64 (if an IncomingDeref pointer was discovered) and CopyI64.
    if any_incoming_deref {
        for &(ptr, dst, byte_offset) in &load64_edges {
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
        for &(src, dst, maybe_offset) in &prop_edges {
            if maybe_offset.is_none()
                && let Some(&qw) = vreg_qword.get(&src)
            {
                vreg_qword.insert(dst, qw);
            }
        }
    }

    // Now scan all stores, structural edge writes, and calls.
    let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
    let mut local_passed_to_call: FlatMap<LocalStorageSlotId, Vec<(usize, RegisterViewId)>> =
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
    let mut entry_view_mutated_at_8: FlatSet<RegisterViewId> = FlatSet::new();
    let mut entry_view_forwarded: FlatMap<RegisterViewId, Vec<(usize, RegisterViewId)>> =
        FlatMap::new();
    let mut direct_calls: Vec<DirectCallInfo> = Vec::new();

    // Mark any local slot written by structural edge bindings as mutably escaped.
    for block in &function.blocks {
        for succ in selected_instructions::terminator_successors(&block.terminator) {
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                    selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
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

    for block in &function.blocks {
        for inst in &block.instructions {
            if let Some(callee_machine) = direct_call_machine(&inst.kind) {
                let Some(&callee_idx) = machine_to_idx.get(&callee_machine) else {
                    // Unknown callee: conservatively mark all operand pointer origins escaped.
                    for op in &inst.operands {
                        if let Some(&orig) = ptr_origin.get(&op.virtual_register) {
                            match orig {
                                PtrOriginKind::Local { slot, .. } => {
                                    local_escaped_mutably.insert(slot);
                                }
                                PtrOriginKind::EntryView { view, .. } => {
                                    entry_view_mutated_at_8.insert(view);
                                }
                                PtrOriginKind::Incoming { .. }
                                | PtrOriginKind::IncomingDeref { .. } => {}
                            }
                        }
                    }
                    continue;
                };
                let mut reg_args = Vec::new();
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && let Some(view) = op.fixed_view
                    {
                        reg_args.push((view, op.virtual_register));
                        if let Some(&orig) = ptr_origin.get(&op.virtual_register) {
                            match orig {
                                PtrOriginKind::Local { slot, .. } => {
                                    local_passed_to_call
                                        .entry(slot)
                                        .or_default()
                                        .push((callee_idx, view));
                                }
                                PtrOriginKind::EntryView {
                                    view: caller_view,
                                    offset,
                                } => {
                                    if offset == 0 {
                                        entry_view_forwarded
                                            .entry(caller_view)
                                            .or_default()
                                            .push((callee_idx, view));
                                    } else {
                                        entry_view_mutated_at_8.insert(caller_view);
                                    }
                                }
                                PtrOriginKind::Incoming { .. }
                                | PtrOriginKind::IncomingDeref { .. } => {}
                            }
                        }
                    }
                }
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
                            if byte_offset == 0 {
                                let cur_ptr = ptr_origin.get(&val).copied();
                                let ptr_entry = outgoing_ptrs
                                    .entry((out_slot.invocation_site, out_slot.argument_index))
                                    .or_insert(cur_ptr);
                                if *ptr_entry != cur_ptr {
                                    *ptr_entry = None;
                                }
                            }
                        }
                        _ => {}
                    }
                    // If the stored value is a pointer to a local slot or entry view, mark it escaped
                    // (except storing into an Outgoing argument slot, which is just passing an arg).
                    if !matches!(slot, FrameStorageSlotId::Outgoing(_))
                        && let Some(&orig) = ptr_origin.get(&val)
                    {
                        match orig {
                            PtrOriginKind::Local { slot: s, .. } => {
                                local_escaped_mutably.insert(s);
                            }
                            PtrOriginKind::EntryView { view, .. } => {
                                entry_view_mutated_at_8.insert(view);
                            }
                            PtrOriginKind::Incoming { .. }
                            | PtrOriginKind::IncomingDeref { .. } => {}
                        }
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
                                    entry_view_mutated_at_8.insert(view);
                                }
                            }
                            PtrOriginKind::Incoming { .. }
                            | PtrOriginKind::IncomingDeref { .. } => {}
                        }
                    }
                    if let Some(&orig) = ptr_origin.get(&val) {
                        match orig {
                            PtrOriginKind::Local { slot, .. } => {
                                local_escaped_mutably.insert(slot);
                            }
                            PtrOriginKind::EntryView { view, .. } => {
                                entry_view_mutated_at_8.insert(view);
                            }
                            PtrOriginKind::Incoming { .. }
                            | PtrOriginKind::IncomingDeref { .. } => {}
                        }
                    }
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. }
                | SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::FrameAddress { .. }
                | SelectedInstructionKind::MaterializeI64 { .. } => {}
                _ => {
                    // Direct frame writes on local slots invalidate/escape them.
                    if let Some((FrameStorageSlotId::Local(slot), true, byte_offset, width)) =
                        direct_frame_access(&inst.kind)
                    {
                        record_local_store(
                            slot,
                            byte_offset,
                            width as u32,
                            None,
                            &mut local_qwords,
                            &mut local_escaped_mutably,
                        );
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
                                        entry_view_mutated_at_8.insert(view);
                                    }
                                }
                                PtrOriginKind::Incoming { .. }
                                | PtrOriginKind::IncomingDeref { .. } => {}
                            }
                        }
                    } else if register_op_purity(&inst.kind).is_none()
                        && !matches!(
                            inst.kind,
                            SelectedInstructionKind::LoadEncodedScalar
                                | SelectedInstructionKind::StoreEncodedScalar
                        )
                    {
                        // Unknown side-effecting instruction: conservatively mark any pointer operand escaped.
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&op.virtual_register)
                            {
                                match orig {
                                    PtrOriginKind::Local { slot, .. } => {
                                        local_escaped_mutably.insert(slot);
                                    }
                                    PtrOriginKind::EntryView { view, .. } => {
                                        entry_view_mutated_at_8.insert(view);
                                    }
                                    PtrOriginKind::Incoming { .. }
                                    | PtrOriginKind::IncomingDeref { .. } => {}
                                }
                            }
                        }
                    }
                }
            }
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
        entry_view_mutated_at_8,
        entry_view_forwarded,
        direct_calls,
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
    if !functions.iter().any(|f| {
        f.blocks.iter().any(|b| {
            b.instructions.iter().any(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::LoadEncodedScalar
                        | SelectedInstructionKind::StoreEncodedScalar
                )
            })
        })
    }) {
        return;
    }
    let Some(mat_row) = environment.constraint(keys.materialize_i64) else {
        return;
    };
    if mat_row.operands.len() != 1
        || mat_row.operands[0].fixed_view.is_some()
        || mat_row.operands[0].tied_to.is_some()
    {
        return;
    }

    let n = functions.len();
    let mut machine_to_idx: FlatMap<MachineId, usize> = FlatMap::new();
    for (i, f) in functions.iter().enumerate() {
        machine_to_idx.insert(f.machine, i);
    }

    let analyses: Vec<FuncAnalysis> = functions
        .iter()
        .map(|f| analyze_function(f, &machine_to_idx))
        .collect();

    // 1. Determine which functions may be called externally / indirectly.
    let mut has_internal_caller = vec![false; n];
    let mut address_taken = vec![false; n];
    for (i, a) in analyses.iter().enumerate() {
        for call in &a.direct_calls {
            has_internal_caller[call.callee_idx] = true;
        }
        // Check if any function's address is taken via ImageAddress.
        for block in &functions[i].blocks {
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
                            address_taken[idx] = true;
                        }
                    }
                    SelectedInstructionKind::ImageAddress {
                        reference:
                            selected_instructions::SelectedImageAddressReference::NativeCodeLayout {
                                machine,
                            },
                    } => {
                        if let Some(&idx) = machine_to_idx.get(&machine) {
                            address_taken[idx] = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let mut externally_callable = vec![false; n];
    if let Some(c) = contracts
        && let Some(execution) = c.execution()
    {
        for &m in &execution.callable_invocations().roots {
            if let Some(&idx) = machine_to_idx.get(&m) {
                externally_callable[idx] = true;
            }
        }
        if let Some(&idx) = machine_to_idx.get(&execution.roots().entry) {
            externally_callable[idx] = true;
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

    // 2. Fixed-point propagation of `entry_view_mutated_at_8` across direct calls.
    // Skip cloning and iterating entirely when no function mutates any entry view at offset 8.
    let has_any_mutated_view = analyses
        .iter()
        .any(|analysis| !analysis.entry_view_mutated_at_8.is_empty());
    let mut view_mutated_at_8: Vec<FlatSet<RegisterViewId>> = if has_any_mutated_view {
        analyses
            .iter()
            .map(|analysis| analysis.entry_view_mutated_at_8.clone())
            .collect()
    } else {
        Vec::new()
    };
    if has_any_mutated_view {
        let mut forwarded_view_edges: Vec<(usize, RegisterViewId, usize, RegisterViewId)> =
            Vec::new();
        for (caller_index, analysis) in analyses.iter().enumerate() {
            for (&caller_view, targets) in analysis.entry_view_forwarded.iter() {
                for &(callee_index, callee_view) in targets {
                    forwarded_view_edges.push((
                        caller_index,
                        caller_view,
                        callee_index,
                        callee_view,
                    ));
                }
            }
        }
        if !forwarded_view_edges.is_empty() {
            propagate_view_mutated_worklist(&mut forwarded_view_edges, &mut view_mutated_at_8);
        }
    }

    // Finalize which local slots are provably NOT mutated at offset 8 by callees.
    let mut local_safe: Vec<FlatSet<LocalStorageSlotId>> = Vec::with_capacity(n);
    for analysis in &analyses {
        let mut safe = FlatSet::new();
        for (slot, _) in analysis.local_qwords.keys() {
            if analysis.local_escaped_mutably.contains(&slot) {
                continue;
            }
            let mutated_by_callee = has_any_mutated_view
                && analysis
                    .local_passed_to_call
                    .get(&slot)
                    .is_some_and(|calls| {
                        calls.iter().any(|&(callee_idx, callee_view)| {
                            view_mutated_at_8[callee_idx].contains(&callee_view)
                        })
                    });
            if !mutated_by_callee {
                safe.insert(slot);
            }
        }
        local_safe.push(safe);
    }

    // 3. Inter-procedural fixed-point for uniform constant codecs on internal function parameters.
    let lattices = propagate_interprocedural_const_lattices(
        &analyses,
        &externally_callable,
        &local_safe,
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
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();

        for block in &mut functions[f_idx].blocks {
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
                            operands: make_operands(mat_row, &[const_vreg]),
                            implicit_uses: mat_row.implicit_uses.clone(),
                            implicit_defs: mat_row.implicit_defs.clone(),
                            clobbers: mat_row.clobbers.clone(),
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
    }
}

const MAX_INTERPROCEDURAL_WORKLIST_POPS: u8 = 8;

struct InterproceduralCodecLattices {
    param_direct: Vec<FlatMap<RegisterViewId, ConstLattice>>,
    param_deref8: Vec<FlatMap<RegisterViewId, ConstLattice>>,
    incoming_direct8: Vec<FlatMap<u32, ConstLattice>>,
    incoming_deref8: Vec<FlatMap<u32, ConstLattice>>,
    failed_closed: bool,
}

impl InterproceduralCodecLattices {
    fn new(function_count: usize, allocate_tables: bool) -> Self {
        if allocate_tables {
            Self {
                param_direct: vec![FlatMap::new(); function_count],
                param_deref8: vec![FlatMap::new(); function_count],
                incoming_direct8: vec![FlatMap::new(); function_count],
                incoming_deref8: vec![FlatMap::new(); function_count],
                failed_closed: false,
            }
        } else {
            Self {
                param_direct: Vec::new(),
                param_deref8: Vec::new(),
                incoming_direct8: Vec::new(),
                incoming_deref8: Vec::new(),
                failed_closed: false,
            }
        }
    }

    fn poison_all(&mut self) {
        self.failed_closed = true;
        for table in &mut self.param_direct {
            for val in table.values_mut() {
                *val = ConstLattice::Top;
            }
        }
        for table in &mut self.param_deref8 {
            for val in table.values_mut() {
                *val = ConstLattice::Top;
            }
        }
        for table in &mut self.incoming_direct8 {
            for val in table.values_mut() {
                *val = ConstLattice::Top;
            }
        }
        for table in &mut self.incoming_deref8 {
            for val in table.values_mut() {
                *val = ConstLattice::Top;
            }
        }
    }
}

fn resolve_qword(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &[FlatSet<LocalStorageSlotId>],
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
                    lattices
                        .param_direct
                        .get(f_idx)
                        .and_then(|table| table.get(&view))
                        .copied()
                        .unwrap_or(ConstLattice::Bottom)
                };
            }
            QwordSource::EntryDeref8(view) => {
                return if lattices.failed_closed || externally_callable[f_idx] {
                    ConstLattice::Top
                } else {
                    lattices
                        .param_deref8
                        .get(f_idx)
                        .and_then(|table| table.get(&view))
                        .copied()
                        .unwrap_or(ConstLattice::Bottom)
                };
            }
            QwordSource::IncomingDirect8(param_idx) => {
                return if lattices.failed_closed || externally_callable[f_idx] {
                    ConstLattice::Top
                } else {
                    lattices
                        .incoming_direct8
                        .get(f_idx)
                        .and_then(|table| table.get(&param_idx))
                        .copied()
                        .unwrap_or(ConstLattice::Bottom)
                };
            }
            QwordSource::IncomingDeref8(param_idx) => {
                return if lattices.failed_closed || externally_callable[f_idx] {
                    ConstLattice::Top
                } else {
                    lattices
                        .incoming_deref8
                        .get(f_idx)
                        .and_then(|table| table.get(&param_idx))
                        .copied()
                        .unwrap_or(ConstLattice::Bottom)
                };
            }
            QwordSource::LocalSlot(slot, off) => {
                if remaining == 0 || !local_safe[f_idx].contains(&slot) {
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
    local_safe: &[FlatSet<LocalStorageSlotId>],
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
            lattices,
            f_idx,
            QwordSource::EntryDeref8(view),
            4,
        ),
        PtrOriginKind::Incoming {
            parameter_index,
            offset: 0,
        }
        | PtrOriginKind::IncomingDeref {
            parameter_index,
            offset: 0,
        } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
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
    local_safe: &[FlatSet<LocalStorageSlotId>],
    max_pops: u8,
) -> InterproceduralCodecLattices {
    let n = analyses.len();
    let has_internal_callee = externally_callable.iter().any(|&ext| !ext)
        && analyses.iter().any(|a| !a.direct_calls.is_empty());
    let mut lattices = InterproceduralCodecLattices::new(n, has_internal_callee);
    if !has_internal_callee {
        return lattices;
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
                            &lattices,
                            caller_idx,
                            src,
                            4,
                        )
                    },
                );
                let cur_direct = lattices.param_direct[callee]
                    .get(&view)
                    .copied()
                    .unwrap_or(ConstLattice::Bottom);
                let next_direct = cur_direct.join(direct_val);
                if next_direct != cur_direct {
                    lattices.param_direct[callee].insert(view, next_direct);
                    callee_changed = true;
                }

                let deref8_val = caller_analysis.ptr_origin.get(&arg_vreg).copied().map_or(
                    ConstLattice::Top,
                    |orig| {
                        resolve_ptr_deref8(
                            analyses,
                            externally_callable,
                            local_safe,
                            &lattices,
                            caller_idx,
                            orig,
                        )
                    },
                );
                let cur_deref8 = lattices.param_deref8[callee]
                    .get(&view)
                    .copied()
                    .unwrap_or(ConstLattice::Bottom);
                let next_deref8 = cur_deref8.join(deref8_val);
                if next_deref8 != cur_deref8 {
                    lattices.param_deref8[callee].insert(view, next_deref8);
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
                                        &lattices,
                                        caller_idx,
                                        src,
                                        4,
                                    ),
                                    QwordLattice::Bottom | QwordLattice::Top => ConstLattice::Top,
                                };
                                let cur = lattices.incoming_direct8[callee]
                                    .get(&arg_idx)
                                    .copied()
                                    .unwrap_or(ConstLattice::Bottom);
                                let next = cur.join(val);
                                if next != cur {
                                    lattices.incoming_direct8[callee].insert(arg_idx, next);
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
                                    &lattices,
                                    caller_idx,
                                    orig,
                                )
                            });
                            let cur = lattices.incoming_deref8[callee]
                                .get(&arg_idx)
                                .copied()
                                .unwrap_or(ConstLattice::Bottom);
                            let next = cur.join(val);
                            if next != cur {
                                lattices.incoming_deref8[callee].insert(arg_idx, next);
                                callee_changed = true;
                            }
                        }
                    }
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

/// O((V + E) log E) reverse-edge worklist BFS for propagating `entry_view_mutated_at_8`
/// backward from callees to callers along forwarded view-register call edges.
fn propagate_view_mutated_worklist(
    forwarded_view_edges: &mut [(usize, RegisterViewId, usize, RegisterViewId)],
    view_mutated_at_8: &mut [FlatSet<RegisterViewId>],
) {
    if !forwarded_view_edges
        .is_sorted_by_key(|&(_, _, callee_idx, callee_view)| (callee_idx, callee_view))
    {
        forwarded_view_edges
            .sort_unstable_by_key(|&(_, _, callee_idx, callee_view)| (callee_idx, callee_view));
    }
    let mut worklist: Vec<(usize, RegisterViewId)> = Vec::new();
    for (fn_index, mutated_views) in view_mutated_at_8.iter().enumerate() {
        for &view in mutated_views.iter() {
            worklist.push((fn_index, view));
        }
    }
    while let Some((callee_index, callee_view)) = worklist.pop() {
        let start = forwarded_view_edges.partition_point(|&(_, _, edge_callee, edge_view)| {
            (edge_callee, edge_view) < (callee_index, callee_view)
        });
        for &(caller_index, caller_view, edge_callee, edge_view) in &forwarded_view_edges[start..] {
            if edge_callee != callee_index || edge_view != callee_view {
                break;
            }
            if !view_mutated_at_8[caller_index].contains(&caller_view) {
                view_mutated_at_8[caller_index].insert(caller_view);
                worklist.push((caller_index, caller_view));
            }
        }
    }
}

#[cfg(test)]
mod view_mutation_worklist_tests {
    use super::{
        ConstLattice, DirectCallInfo, FlatMap, FlatSet, FuncAnalysis, LocalStorageSlotId,
        MAX_INTERPROCEDURAL_WORKLIST_POPS, QwordLattice, QwordSource, RegisterViewId,
        VirtualRegisterId, VregMap, propagate_interprocedural_const_lattices,
        propagate_view_mutated_worklist, record_local_store_into, resolve_qword,
        store_overlaps_entry_view_offset_8,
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
            entry_view_mutated_at_8: FlatSet::new(),
            entry_view_forwarded: FlatMap::new(),
            direct_calls: Vec::new(),
            has_encoded_scalar: false,
        }
    }

    fn build_relay_chain_scenario(
        relay_count: usize,
        relay_codec: u64,
    ) -> (
        Vec<FuncAnalysis>,
        Vec<bool>,
        Vec<FlatSet<LocalStorageSlotId>>,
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
        let local_safe = vec![FlatSet::new(); n];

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
            reg_args: vec![(v_tag, tag_vreg)],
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
                .insert(tag_vreg, QwordSource::EntryDirect(v_tag));
            if k + 1 < relay_count {
                let fresh_view = RegisterViewId((k + 1) as u16);
                analyses[idx].direct_calls.push(DirectCallInfo {
                    callee_idx: mid_idx,
                    reg_args: vec![(fresh_view, tag_vreg)],
                    invocation_sites: Vec::new(),
                });
                analyses[idx].direct_calls.push(DirectCallInfo {
                    callee_idx: idx - 1,
                    reg_args: vec![(v_tag, tag_vreg)],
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
        let lattices_ok = propagate_interprocedural_const_lattices(
            &analyses_ok,
            &ext_ok,
            &safe_ok,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        );
        assert!(!lattices_ok.failed_closed);
        assert_eq!(
            resolve_qword(
                &analyses_ok,
                &ext_ok,
                &safe_ok,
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
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        );
        assert!(lattices_cap.failed_closed);
        assert_eq!(
            lattices_cap.param_direct[leaf_idx].get(&v0),
            Some(&ConstLattice::Top)
        );
        assert_eq!(
            resolve_qword(
                &analyses_cap,
                &ext_cap,
                &safe_cap,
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
        let v1 = RegisterViewId(1);
        let v2 = RegisterViewId(2);
        let v3 = RegisterViewId(3);
        let v4 = RegisterViewId(4);
        // fn0(v1) -> fn1(v2) -> fn2(v3); cycle fn1(v2) -> fn0(v1); unrelated fn0(v4) -> fn2(v4).
        let mut edges = vec![
            (0, v1, 1, v2),
            (1, v2, 2, v3),
            (1, v2, 0, v1),
            (0, v4, 2, v4),
        ];
        let mut mutated = vec![FlatSet::new(), FlatSet::new(), FlatSet::new()];
        mutated[2].insert(v3);
        propagate_view_mutated_worklist(&mut edges, &mut mutated);
        assert!(mutated[2].contains(&v3));
        assert!(mutated[1].contains(&v2));
        assert!(mutated[0].contains(&v1));
        assert!(!mutated[0].contains(&v4));
        assert!(!mutated[2].contains(&v4));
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
}
