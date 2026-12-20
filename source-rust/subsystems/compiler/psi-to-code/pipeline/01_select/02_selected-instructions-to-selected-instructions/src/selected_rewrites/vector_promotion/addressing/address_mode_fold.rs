// Folds frame, displacement, shifted-index, common-base, sign-extended indexed-load, and
// x86-64 memory-source ALU addressing modes directly into selected loads and stores.

use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

/// Compact sorted vector map with O(1) in-order append, cache-friendly binary
/// search, and contiguous `retain`.
struct SortedFlatMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> SortedFlatMap<K, V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
    }

    fn retain(&mut self, mut predicate: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(k, v)| predicate(k, v));
    }
}

impl<K: Ord, V> SortedFlatMap<K, V> {
    fn get(&self, key: &K) -> Option<&V> {
        let idx = self.entries.partition_point(|(k, _)| k < key);
        self.entries
            .get(idx)
            .filter(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    fn insert(&mut self, key: K, value: V) {
        if let Some((last_key, last_value)) = self.entries.last_mut() {
            match (*last_key).cmp(&key) {
                std::cmp::Ordering::Less => {
                    self.entries.push((key, value));
                    return;
                }
                std::cmp::Ordering::Equal => {
                    *last_value = value;
                    return;
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.entries.push((key, value));
            return;
        }
        let idx = self.entries.partition_point(|(k, _)| k < &key);
        if let Some((existing_key, existing_value)) = self.entries.get_mut(idx)
            && *existing_key == key
        {
            *existing_value = value;
        } else {
            self.entries.insert(idx, (key, value));
        }
    }
}

/// Fold addressing arithmetic directly into target Load/Store addressing modes:
/// 1. `FrameAddress(Local(slot), off1)` + `AddressOffset(off2)` -> `FrameAddress(Local(slot), off1 + off2)`
/// 2. `AddressOffset(base, off1)` + `Load*`/`Store`/`PackedLoad*`/`PackedStore*`/`AddressOffset`
///    -> direct `[base, #off1 + off2]` when aligned and in range for the target ISA.
/// 3. `FrameAddress(Local(slot), off1)` + `Load{8,16,32,64}`/`Store(1|2|4|8)`/`PackedLoad128`/`PackedStore128`
///    -> direct `Load{8,16,32,64}Frame`/`Store{8,16,32}Frame`/`Store64`/`PackedLoad128Frame`/`PackedStore128Frame`
///    (direct `[sp, #imm]` / `disp(%rsp)` frame access).
/// 4. `ShiftLeftI64Immediate(scale)` + `WrappingAddI64`/`ExactAddI64`/`ByteViewAddress`
///    (or `AddShiftedLeftI64(scale)`) + `Load{8,16,32,64}`/`PackedLoad32ZeroExtend`/`PackedStore32` `{ byte_offset: 0 }`
///    -> `Load{8,16,32,64}Indexed` / `PackedLoad32ZeroExtendIndexed` / `PackedStore32Indexed`
///    (`ldr [base, idx, lsl #scale]`, `ldr s / str s [base, idx, lsl #2]`).
///
/// 5. AArch64 sibling scalar accesses to `[base, (index + k) << shift]`
///    share one `base + (index << shift)` and use immediate byte offsets.
///
/// Subsequent `dce_and_copy_prop` removes the now-dead `FrameAddress`, `AddressOffset`,
/// `ShiftLeftI64Immediate`, and address-addition instructions.
pub(super) fn fold_load_store_addressing_modes(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    fold_load_store_addressing_modes_with_policy(
        function,
        environment,
        keys,
        gpr64_class,
        is_multi_def,
        true,
    )
}

pub(super) fn fold_load_store_addressing_modes_with_policy(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    allow_address_offset_fold: bool,
) -> bool {
    let arch = environment.physical().model().architecture;
    let is_aarch64 = arch == target::Architecture::Aarch64;
    let is_x86_64 = arch == target::Architecture::X86_64;

    let mut local_slot_info: SortedFlatMap<LocalStorageSlotId, (u32, u16)> =
        SortedFlatMap::with_capacity(function.local_storage_slots.len());
    for s in &function.local_storage_slots {
        local_slot_info.insert(s.id, (s.byte_size, s.alignment));
    }
    let mut outgoing_slot_info: SortedFlatMap<
        selected_instructions::OutgoingArgumentSlotId,
        (u32, u16),
    > = SortedFlatMap::with_capacity(function.outgoing_arguments.len());
    for s in &function.outgoing_arguments {
        outgoing_slot_info.insert(s.id, (s.byte_size, s.alignment));
    }
    let protected_foreign_sites: Vec<semantic_vocabulary::InvocationSite> =
        if function.normalized_foreign_calls.is_empty() {
            Vec::new()
        } else {
            let mut sites: Vec<_> = function
                .normalized_foreign_calls
                .iter()
                .map(|call| call.invocation_site)
                .collect();
            if sites.len() > 1 {
                if !sites.is_sorted() {
                    sites.sort_unstable();
                }
                sites.dedup();
            }
            sites
        };

    // Protect instructions belonging to NormalizedForeignCall operations
    // (including pinned scalar-argument producers) and primitive-local
    // establishment pairs referenced by `SelectedMemoryAccessRole::AddressLocal`.
    let protected_foreign_ops = super::cleanup::collect_protected_foreign_ops(function);

    let has_calls = !function.calls.is_empty();
    let mut protected_address_op_slots: Vec<(
        semantic_vocabulary::OperationId,
        LocalStorageSlotId,
    )> = if has_calls {
        function
            .memory_accesses
            .iter()
            .filter_map(|ma| match (ma.role, ma.origin) {
                (
                    SelectedMemoryAccessRole::AddressLocal { slot },
                    selected_instructions::SelectedMemoryAccessOrigin::Operation(op),
                ) if ma.byte_offset == 0 => Some((op, slot)),
                _ => None,
            })
            .collect()
    } else {
        Vec::new()
    };
    if protected_address_op_slots.len() > 1 {
        if !protected_address_op_slots.is_sorted() {
            protected_address_op_slots.sort_unstable();
        }
        protected_address_op_slots.dedup();
    }

    // Protect instructions touching `AbiTransport` registers that belong to a
    // `NormalizedForeignCall` structural result: foreign-call result capture in
    // frame planning requires exact `FrameAddress` + `Store` sequences.
    let protected_foreign_places: Vec<semantic_vocabulary::PlaceId> =
        if function.normalized_foreign_calls.is_empty() {
            Vec::new()
        } else {
            let mut places: Vec<_> = function
                .normalized_foreign_calls
                .iter()
                .filter_map(|call| call.call.result.structural_home().map(|home| home.place()))
                .collect();
            if places.len() > 1 {
                if !places.is_sorted() {
                    places.sort_unstable();
                }
                places.dedup();
            }
            places
        };

    // Protect `StructuralObservation` loads (`liveness::edge_values::case_payload`
    // requires signed case-payload observation loads in `EdgeTransfer` blocks to
    // remain 2-operand `Load8`/`Load16`/`Load32`) and foreign-call `AbiTransport`
    // registers in one pass over `virtual_registers`.
    let mut protected_structural_obs_insts = StampSet::new();
    let mut protected_abi_transport_vregs = StampSet::new();
    let has_protected_foreign_places = !protected_foreign_places.is_empty();
    for r in &function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::StructuralObservation { instruction, .. } => {
                protected_structural_obs_insts.insert(instruction.0);
            }
            VirtualRegisterOrigin::AbiTransport { place, .. }
                if has_protected_foreign_places
                    && protected_foreign_places.binary_search(&place).is_ok() =>
            {
                protected_abi_transport_vregs.insert(r.id.0);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }

    let is_protected_addr_slot = |inst: &SelectedInstruction, slot: FrameStorageSlotId| {
        let FrameStorageSlotId::Local(local) = slot else {
            return false;
        };
        inst.provenance.operations.last().is_some_and(|&op| {
            protected_address_op_slots
                .binary_search(&(op, local))
                .is_ok()
        })
    };
    let can_fold = |inst: &SelectedInstruction| {
        !inst
            .provenance
            .operations
            .iter()
            .any(|op| protected_foreign_ops.binary_search(op).is_ok())
            && !protected_structural_obs_insts.contains(inst.id.0)
            && !inst.operands.iter().any(|op| {
                op.fixed_view.is_some()
                    || op.tied_to.is_some()
                    || op.early_clobber
                    || protected_abi_transport_vregs.contains(op.virtual_register.0)
            })
    };

    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut new_vregs: Vec<VirtualRegister> = Vec::new();
    let u64_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 type"));

    let mut alloc_scratch = |inst_id: SelectedInstructionId, operand: u16| -> VirtualRegisterId {
        let id = VirtualRegisterId(next_vreg_id);
        next_vreg_id += 1;
        new_vregs.push(VirtualRegister {
            id,
            scalar_type: u64_type,
            class: gpr64_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    };

    let mut changed = false;

    // Hoisted global single-def SSA maps (cleared in O(1) per pass).
    let mut global_frame_addr: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
    let mut global_incoming_addr: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
    let mut global_addr_off: StampMap<(VirtualRegisterId, u32)> = StampMap::new();
    let mut global_exact_add_imm: StampMap<(VirtualRegisterId, i64)> = StampMap::new();
    let mut global_shift_left: StampMap<(VirtualRegisterId, u8)> = StampMap::new();
    let mut global_add_pair: StampMap<(VirtualRegisterId, VirtualRegisterId)> = StampMap::new();
    let mut global_shifted_add: StampMap<(VirtualRegisterId, VirtualRegisterId, u8)> =
        StampMap::new();
    let mut global_copies: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut aarch64_pair_mate_mask: StampMap<u8> = StampMap::new();
    let mut keep_aarch64_outgoing_ptr = StampSet::new();

    // Hoisted local per-block maps (cleared per block without releasing capacity).
    let mut local_frame_addr: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
    let mut local_incoming_addr: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
    let mut local_addr_off: SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u32)> =
        SortedFlatMap::new();
    let mut local_exact_add_imm: SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, i64)> =
        SortedFlatMap::new();
    let mut local_shift_left: SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8)> =
        SortedFlatMap::new();
    let mut local_add_pair: SortedFlatMap<
        VirtualRegisterId,
        (VirtualRegisterId, VirtualRegisterId),
    > = SortedFlatMap::new();
    let mut local_shifted_add: SortedFlatMap<
        VirtualRegisterId,
        (VirtualRegisterId, VirtualRegisterId, u8),
    > = SortedFlatMap::new();
    // Hoisted per-block implicit register-unit liveness buffers (reused across
    // blocks and passes to avoid per-instruction `Vec` cloning).
    let mut live_implicit_after_bits: Vec<u128> = Vec::new();
    let mut live_implicit_overflow: Vec<(usize, register_model::RegisterUnitId)> = Vec::new();
    let mut live_overflow_scratch: Vec<register_model::RegisterUnitId> = Vec::new();

    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);

    for _pass in 0..3 {
        let mut pass_changed = false;
        let flags_live_on_entry =
            super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);

        global_frame_addr.clear();
        global_incoming_addr.clear();
        global_addr_off.clear();
        global_exact_add_imm.clear();
        global_shift_left.clear();
        global_add_pair.clear();
        global_shifted_add.clear();
        global_copies.clear();

        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Pre-scan collects only address/copy/shift producers; other instructions do not seed address-mode folding.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress { slot, byte_offset }
                        if inst.operands.len() == 1
                            && match slot {
                                FrameStorageSlotId::Local(_) => true,
                                FrameStorageSlotId::Incoming { .. } => byte_offset == 0,
                                FrameStorageSlotId::Outgoing(out) => protected_foreign_sites
                                    .binary_search(&out.invocation_site)
                                    .is_err(),
                                FrameStorageSlotId::ActivationBase => false,
                            } =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !is_multi_def(dst) {
                            global_frame_addr.insert(dst.0, (slot, byte_offset));
                        }
                    }
                    SelectedInstructionKind::FrameAddress {
                        slot: slot @ FrameStorageSlotId::Incoming { .. },
                        byte_offset,
                    } if is_x86_64 && inst.operands.len() == 1 => {
                        let dst = inst.operands[0].virtual_register;
                        if !is_multi_def(dst) {
                            global_incoming_addr.insert(dst.0, (slot, byte_offset));
                        }
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if base != dst && !is_multi_def(dst) && !is_multi_def(base) {
                            global_addr_off.insert(dst.0, (base, byte_offset));
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64Immediate { offset }
                        if (is_x86_64 || is_aarch64) && offset >= 0 && inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if base != dst && !is_multi_def(dst) && !is_multi_def(base) {
                            global_addr_off.insert(dst.0, (base, offset as u32));
                        }
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                        if is_x86_64 && inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let delta = match immediate {
                            IntegerValue::Unsigned(v) => i32::try_from(v).ok().map(i64::from),
                            IntegerValue::Signed(v) => i32::try_from(v).ok().map(i64::from),
                        };
                        if let Some(d) = delta
                            && base != dst
                            && !is_multi_def(dst)
                            && !is_multi_def(base)
                        {
                            global_exact_add_imm.insert(dst.0, (base, d));
                        }
                    }
                    SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
                        if is_x86_64 && inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let delta = match immediate {
                            IntegerValue::Unsigned(v) => {
                                i32::try_from(v).ok().map(|x| -i64::from(x))
                            }
                            IntegerValue::Signed(v) => i32::try_from(v)
                                .ok()
                                .and_then(|x| i64::from(x).checked_neg()),
                        };
                        if let Some(d) = delta
                            && base != dst
                            && !is_multi_def(dst)
                            && !is_multi_def(base)
                        {
                            global_exact_add_imm.insert(dst.0, (base, d));
                        }
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && matches!(shift, 1..=4) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if src != dst && !is_multi_def(dst) && !is_multi_def(src) {
                            global_shift_left.insert(dst.0, (src, shift));
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let a = inst.operands[0].virtual_register;
                        let b = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if a != dst
                            && b != dst
                            && !is_multi_def(dst)
                            && !is_multi_def(a)
                            && !is_multi_def(b)
                        {
                            global_add_pair.insert(dst.0, (a, b));
                        }
                    }
                    SelectedInstructionKind::AddShiftedLeftI64 { shift }
                    | SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::Add,
                        shift_kind: selected_instructions::ShiftDirection::Left,
                        shift,
                    } if inst.operands.len() == 3 && shift <= 4 => {
                        let base = inst.operands[0].virtual_register;
                        let idx = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if base != dst
                            && idx != dst
                            && !is_multi_def(dst)
                            && !is_multi_def(base)
                            && !is_multi_def(idx)
                        {
                            global_shifted_add.insert(dst.0, (base, idx, 1u8 << shift));
                        }
                    }
                    SelectedInstructionKind::CopyI64
                        if inst.operands.len() == 2
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none() =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if src != dst && !is_multi_def(src) && !is_multi_def(dst) {
                            global_copies.push((src, dst));
                        }
                    }
                    _ => {}
                }
            }
        }
        // Propagate single-def `CopyI64` aliases (for example inlined pointer
        // parameters carrying call-site provenance) through the global maps so
        // downstream loads/stores still fold addressing modes directly.
        for _ in 0..2 {
            let mut copy_changed = false;
            for &(src, dst) in &global_copies {
                if !global_frame_addr.contains_key(dst.0)
                    && let Some(&entry) = global_frame_addr.get(src.0)
                {
                    global_frame_addr.insert(dst.0, entry);
                    copy_changed = true;
                }
                if !global_incoming_addr.contains_key(dst.0)
                    && let Some(&entry) = global_incoming_addr.get(src.0)
                {
                    global_incoming_addr.insert(dst.0, entry);
                    copy_changed = true;
                }
                if !global_addr_off.contains_key(dst.0)
                    && let Some(&(base, off)) = global_addr_off.get(src.0)
                    && base != dst
                {
                    global_addr_off.insert(dst.0, (base, off));
                    copy_changed = true;
                }
                if !global_exact_add_imm.contains_key(dst.0)
                    && let Some(&(base, delta)) = global_exact_add_imm.get(src.0)
                    && base != dst
                {
                    global_exact_add_imm.insert(dst.0, (base, delta));
                    copy_changed = true;
                }
                if !global_shift_left.contains_key(dst.0)
                    && let Some(&(orig, shift)) = global_shift_left.get(src.0)
                    && orig != dst
                {
                    global_shift_left.insert(dst.0, (orig, shift));
                    copy_changed = true;
                }
                if !global_add_pair.contains_key(dst.0)
                    && let Some(&(a, b)) = global_add_pair.get(src.0)
                    && a != dst
                    && b != dst
                {
                    global_add_pair.insert(dst.0, (a, b));
                    copy_changed = true;
                }
                if !global_shifted_add.contains_key(dst.0)
                    && let Some(&(base, idx, scale)) = global_shifted_add.get(src.0)
                    && base != dst
                    && idx != dst
                {
                    global_shifted_add.insert(dst.0, (base, idx, scale));
                    copy_changed = true;
                }
            }
            if !copy_changed {
                break;
            }
        }

        // On AArch64, track pointer vregs that should stay materialized for `ldp`/`stp`:
        // - `aarch64_pair_mate_mask`: bitmask per base pointer of same-kind accesses at
        //   offset `stride` (bit 0 = Load64@8, bit 1 = Store8@8, bit 2 = PackedLoad128@16,
        //   bit 3 = PackedStore128@16), resolving `AddressOffset` chains so an offset-0
        //   access is not folded into `[base, idx, lsl #s]` when its pair mate exists.
        // - `keep_aarch64_outgoing_ptr`: `FrameAddress(Outgoing, _)` pointers that are
        //   already live for a call; keeping 8/16-byte loads/stores on the base pointer
        //   lets them pair into `ldp`/`stp` without extra `FrameAddress` instructions.
        aarch64_pair_mate_mask.clear();
        keep_aarch64_outgoing_ptr.clear();
        if is_aarch64 {
            aarch64_pair_mate_mask.prepare_len(function.virtual_registers.len());
            keep_aarch64_outgoing_ptr.prepare_len(function.virtual_registers.len());
            for block in &function.blocks {
                for inst in &block.instructions {
                    let is_copy = inst.kind == SelectedInstructionKind::CopyI64
                        && inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none();
                    if is_copy {
                        continue;
                    }
                    if inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        let (eff_base, eff_base_off) =
                            global_addr_off.get(ptr.0).copied().unwrap_or((ptr, 0));
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Pair-mate scanner only recognizes 8-byte scalar and 16-byte packed loads/stores at +16.
                        let mate_bit = match inst.kind {
                            SelectedInstructionKind::Load64 { byte_offset }
                                if eff_base_off.checked_add(byte_offset) == Some(8) =>
                            {
                                1u8 << 0
                            }
                            SelectedInstructionKind::Store {
                                byte_offset,
                                byte_size: 8,
                            } if eff_base_off.checked_add(byte_offset) == Some(8) => 1u8 << 1,
                            SelectedInstructionKind::PackedLoad128 { byte_offset }
                                if eff_base_off.checked_add(byte_offset) == Some(16) =>
                            {
                                1u8 << 2
                            }
                            SelectedInstructionKind::PackedStore128 { byte_offset }
                                if eff_base_off.checked_add(byte_offset) == Some(16) =>
                            {
                                1u8 << 3
                            }
                            _ => 0,
                        };
                        if mate_bit != 0 {
                            *aarch64_pair_mate_mask.get_or_insert_with(eff_base.0, || 0) |=
                                mate_bit;
                        }
                    }
                    let is_outgoing_mem_or_offset = inst.operands.len() == 2
                        && (inst.kind.pointer_access().is_some()
                            || matches!(inst.kind, SelectedInstructionKind::AddressOffset { .. }));
                    for (pos, op) in inst.operands.iter().enumerate() {
                        if !op.access.reads() {
                            continue;
                        }
                        if !(is_outgoing_mem_or_offset && pos == 0)
                            && matches!(
                                global_frame_addr.get(op.virtual_register.0),
                                Some((FrameStorageSlotId::Outgoing(_), _))
                            )
                        {
                            keep_aarch64_outgoing_ptr.insert(op.virtual_register.0);
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    if matches!(
                        global_frame_addr.get(op.virtual_register.0),
                        Some((FrameStorageSlotId::Outgoing(_), _))
                    ) {
                        keep_aarch64_outgoing_ptr.insert(op.virtual_register.0);
                    }
                }
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, reg| {
                        if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                            && matches!(
                                global_frame_addr.get(reg.0),
                                Some((FrameStorageSlotId::Outgoing(_), _))
                            )
                        {
                            keep_aarch64_outgoing_ptr.insert(reg.0);
                        }
                    });
                }
            }
            for _ in 0..2 {
                let mut prop_changed = false;
                for &(src, dst) in &global_copies {
                    let src_m = aarch64_pair_mate_mask.get(src.0).copied().unwrap_or(0);
                    let dst_m = aarch64_pair_mate_mask.get(dst.0).copied().unwrap_or(0);
                    let merged = src_m | dst_m;
                    if merged != src_m {
                        *aarch64_pair_mate_mask.get_or_insert_with(src.0, || 0) = merged;
                        prop_changed = true;
                    }
                    if merged != dst_m {
                        *aarch64_pair_mate_mask.get_or_insert_with(dst.0, || 0) = merged;
                        prop_changed = true;
                    }
                    if keep_aarch64_outgoing_ptr.contains(dst.0)
                        && keep_aarch64_outgoing_ptr.insert(src.0)
                    {
                        prop_changed = true;
                    }
                }
                if !prop_changed {
                    break;
                }
            }
        }

        let offset_admitted = |combined: u32, scale: u32, allow_unscaled_255: bool| -> bool {
            match arch {
                target::Architecture::Aarch64 => {
                    (combined.is_multiple_of(scale) && combined / scale <= 4095)
                        || (allow_unscaled_255 && combined <= 255)
                }
                target::Architecture::X86_64 => combined <= i32::MAX as u32,
                target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => false,
            }
        };

        for block in &mut function.blocks {
            // Track implicit register units (e.g. x86-64 `condition_flags`) live after
            // each instruction using a flat `u128` bitmask (with an overflow list only
            // for unit IDs >= 128) so rewriting into a frame form that clobbers flags
            // never interferes with a compare-to-branch window.
            let inst_count = block.instructions.len();
            live_implicit_after_bits.clear();
            live_implicit_after_bits.resize(inst_count, 0u128);
            live_implicit_overflow.clear();
            {
                let mut live_bits = 0u128;
                live_overflow_scratch.clear();
                let add_unit =
                    |unit: register_model::RegisterUnitId,
                     live_bits: &mut u128,
                     overflow: &mut Vec<register_model::RegisterUnitId>| {
                        let unit_index = unit.0 as usize;
                        if unit_index < 128 {
                            *live_bits |= 1u128 << unit_index;
                        } else if !overflow.contains(&unit) {
                            overflow.push(unit);
                        }
                    };
                let kill_unit =
                    |unit: register_model::RegisterUnitId,
                     live_bits: &mut u128,
                     overflow: &mut Vec<register_model::RegisterUnitId>| {
                        let unit_index = unit.0 as usize;
                        if unit_index < 128 {
                            *live_bits &= !(1u128 << unit_index);
                        } else if !overflow.is_empty() {
                            overflow.retain(|&candidate| candidate != unit);
                        }
                    };
                if !flag_units.is_empty()
                    && !super::strength_reduce::flags_dead_into_successors(
                        &block.terminator,
                        &flags_live_on_entry,
                    )
                {
                    for &unit in flag_units {
                        add_unit(unit, &mut live_bits, &mut live_overflow_scratch);
                    }
                }
                let term = selected_instructions::terminator_instruction(&block.terminator);
                if live_bits != 0 || !live_overflow_scratch.is_empty() {
                    for &unit in term.implicit_defs.iter().chain(&term.clobbers) {
                        kill_unit(unit, &mut live_bits, &mut live_overflow_scratch);
                    }
                }
                for &unit in &term.implicit_uses {
                    add_unit(unit, &mut live_bits, &mut live_overflow_scratch);
                }
                for (i, inst) in block.instructions.iter().enumerate().rev() {
                    live_implicit_after_bits[i] = live_bits;
                    if !live_overflow_scratch.is_empty() {
                        for &unit in &live_overflow_scratch {
                            live_implicit_overflow.push((i, unit));
                        }
                    }
                    if live_bits != 0 || !live_overflow_scratch.is_empty() {
                        for &unit in inst.implicit_defs.iter().chain(&inst.clobbers) {
                            kill_unit(unit, &mut live_bits, &mut live_overflow_scratch);
                        }
                    }
                    for &unit in &inst.implicit_uses {
                        add_unit(unit, &mut live_bits, &mut live_overflow_scratch);
                    }
                }
            }
            let has_implicit_overflow = !live_implicit_overflow.is_empty();

            // Local per-block maps also cover multi-def vregs safely within one block.
            local_frame_addr.clear();
            local_incoming_addr.clear();
            local_addr_off.clear();
            local_exact_add_imm.clear();
            local_shift_left.clear();
            local_add_pair.clear();
            local_shifted_add.clear();

            for (inst_idx, inst) in block.instructions.iter_mut().enumerate() {
                let live_after_bits = live_implicit_after_bits[inst_idx];
                let clobbers_live_unit =
                    |row: &register_model::RegisterInstructionConstraint,
                     existing_defs: &[register_model::RegisterUnitId],
                     existing_clobbers: &[register_model::RegisterUnitId]| {
                        if live_after_bits == 0 && !has_implicit_overflow {
                            return false;
                        }
                        row.clobbers.iter().chain(&row.implicit_defs).any(|unit| {
                            if existing_defs.contains(unit) || existing_clobbers.contains(unit) {
                                return false;
                            }
                            let unit_index = unit.0 as usize;
                            if unit_index < 128 {
                                (live_after_bits & (1u128 << unit_index)) != 0
                            } else {
                                live_implicit_overflow
                                    .iter()
                                    .any(|&(idx, candidate)| idx == inst_idx && candidate == *unit)
                            }
                        })
                    };
                if can_fold(inst) {
                    // 1. FrameAddress(Local/Outgoing(slot), off1) + AddressOffset(off2)
                    //    -> FrameAddress(slot, off1 + off2)
                    if allow_address_offset_fold
                        && let SelectedInstructionKind::AddressOffset { byte_offset: off2 } =
                            inst.kind
                        && inst.operands.len() == 2
                        && let Some(fa_key) = keys.frame_address
                        && let Some(fa_row) = environment.constraint(fa_key)
                        && !clobbers_live_unit(fa_row, &inst.implicit_defs, &inst.clobbers)
                    {
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(slot, off1)) = local_frame_addr
                            .get(ptr.0)
                            .or_else(|| global_frame_addr.get(ptr.0))
                            && !(is_aarch64
                                && matches!(slot, FrameStorageSlotId::Outgoing(_))
                                && keep_aarch64_outgoing_ptr.contains(ptr.0))
                            && let Some(sum) = off1.checked_add(off2)
                            && match slot {
                                FrameStorageSlotId::Local(local) => local_slot_info
                                    .get(&local)
                                    .is_some_and(|&(sz, _)| sum <= sz),
                                FrameStorageSlotId::Outgoing(out) => outgoing_slot_info
                                    .get(&out)
                                    .is_some_and(|&(sz, _)| sum < sz),
                                FrameStorageSlotId::ActivationBase
                                | FrameStorageSlotId::Incoming { .. } => false,
                            }
                        {
                            inst.kind = SelectedInstructionKind::FrameAddress {
                                slot,
                                byte_offset: sum,
                            };
                            inst.constraint = fa_key;
                            inst.operands = make_operands(fa_row, &[dst]);
                            inst.implicit_uses = fa_row.implicit_uses.clone();
                            inst.implicit_defs = fa_row.implicit_defs.clone();
                            inst.clobbers = fa_row.clobbers.clone();
                            pass_changed = true;
                        }
                    }

                    // 2. AddressOffset(base, off1) + Load*/Store/PackedLoad*/PackedStore*/AddressOffset
                    //    -> direct [base, #off1 + off2]
                    if allow_address_offset_fold && inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        if let Some(&(base, off1)) = local_addr_off
                            .get(&ptr)
                            .or_else(|| global_addr_off.get(ptr.0))
                        {
                            #[allow(clippy::wildcard_enum_match_arm)]
                            // Targeted offset-folding consumer recognizer; other instructions are left unchanged.
                            let fold_spec = match inst.kind {
                                SelectedInstructionKind::Load8 { byte_offset } => {
                                    Some((byte_offset, 1_u32, false))
                                }
                                SelectedInstructionKind::Load16 { byte_offset } => {
                                    Some((byte_offset, 2, false))
                                }
                                SelectedInstructionKind::Load32 { byte_offset } => {
                                    Some((byte_offset, 4, false))
                                }
                                SelectedInstructionKind::Load64 { byte_offset } => {
                                    Some((byte_offset, 8, false))
                                }
                                SelectedInstructionKind::Store {
                                    byte_offset,
                                    byte_size,
                                } if matches!(byte_size, 1 | 2 | 4 | 8) => {
                                    Some((byte_offset, u32::from(byte_size), false))
                                }
                                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
                                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                                    Some((byte_offset, 4, true))
                                }
                                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
                                | SelectedInstructionKind::PackedStore64 { byte_offset } => {
                                    Some((byte_offset, 8, true))
                                }
                                SelectedInstructionKind::PackedLoad128 { byte_offset }
                                | SelectedInstructionKind::PackedStore128 { byte_offset } => {
                                    Some((byte_offset, 16, true))
                                }
                                SelectedInstructionKind::PackedLoad256 { byte_offset }
                                | SelectedInstructionKind::PackedStore256 { byte_offset }
                                    if is_x86_64 =>
                                {
                                    Some((byte_offset, 32, true))
                                }
                                SelectedInstructionKind::AddressOffset { byte_offset } => {
                                    Some((byte_offset, 1, false))
                                }
                                _ => None,
                            };
                            if let Some((off2, scale, allow_unscaled)) = fold_spec
                                && let Some(combined) = off1.checked_add(off2)
                                && offset_admitted(combined, scale, allow_unscaled)
                            {
                                #[allow(clippy::wildcard_enum_match_arm)]
                                // Guarded by fold_spec above which enumerates the exact foldable kinds.
                                let new_kind = match inst.kind {
                                    SelectedInstructionKind::Load8 { .. } => {
                                        SelectedInstructionKind::Load8 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Load16 { .. } => {
                                        SelectedInstructionKind::Load16 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Load32 { .. } => {
                                        SelectedInstructionKind::Load32 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Load64 { .. } => {
                                        SelectedInstructionKind::Load64 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Store { byte_size, .. } => {
                                        SelectedInstructionKind::Store {
                                            byte_offset: combined,
                                            byte_size,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad32ZeroExtend { .. } => {
                                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore32 { .. } => {
                                        SelectedInstructionKind::PackedStore32 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad64ZeroExtend { .. } => {
                                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore64 { .. } => {
                                        SelectedInstructionKind::PackedStore64 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad128 { .. } => {
                                        SelectedInstructionKind::PackedLoad128 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore128 { .. } => {
                                        SelectedInstructionKind::PackedStore128 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad256 { .. } => {
                                        SelectedInstructionKind::PackedLoad256 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore256 { .. } => {
                                        SelectedInstructionKind::PackedStore256 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::AddressOffset { .. } => {
                                        SelectedInstructionKind::AddressOffset {
                                            byte_offset: combined,
                                        }
                                    }
                                    _ => unreachable!(),
                                };
                                inst.kind = new_kind;
                                inst.operands[0].virtual_register = base;
                                pass_changed = true;
                            }
                        }
                    }

                    // 3. FrameAddress(Local/Incoming/Outgoing, off1) + Load/Store -> direct frame form
                    if inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        let val_or_dst = inst.operands[1].virtual_register;
                        if let Some(&(slot, off1)) = local_frame_addr
                            .get(ptr.0)
                            .or_else(|| global_frame_addr.get(ptr.0))
                        {
                            let slot_bounds = match slot {
                                FrameStorageSlotId::Local(local) => local_slot_info
                                    .get(&local)
                                    .copied()
                                    .map(|(sz, al)| (Some(sz), al, true)),
                                FrameStorageSlotId::Outgoing(out) => outgoing_slot_info
                                    .get(&out)
                                    .copied()
                                    .map(|(sz, al)| (Some(sz), al, true)),
                                FrameStorageSlotId::Incoming { .. } => Some((None, 8u16, false)),
                                FrameStorageSlotId::ActivationBase => None,
                            };
                            if let Some((slot_size, slot_align, allow_store)) = slot_bounds
                                && (is_aarch64 || slot_align <= 16)
                            {
                                let in_frame_range = |sum: u32, width: u32| -> bool {
                                    let within_size = match slot_size {
                                        Some(sz) => sum.checked_add(width).is_some_and(|e| e <= sz),
                                        None => sum
                                            .checked_add(width)
                                            .is_some_and(|e| e <= i32::MAX as u32),
                                    };
                                    within_size && (!is_x86_64 || sum <= i32::MAX as u32)
                                };
                                let preserve_outgoing_for_pair = is_aarch64
                                    && matches!(slot, FrameStorageSlotId::Outgoing(_))
                                    && keep_aarch64_outgoing_ptr.contains(ptr.0);
                                #[allow(clippy::wildcard_enum_match_arm)] // Targeted frame-pointer load/store folding match; unmatched instructions are left unchanged.
                                let rewritten_frame = match inst.kind {
                                    SelectedInstructionKind::Load8 { byte_offset } => {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            in_frame_range(sum, 1)
                                                .then(|| {
                                                    keys.load8_frame.map(|k| {
                                                        (
                                                            SelectedInstructionKind::Load8Frame {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                })
                                                .flatten()
                                        })
                                    }
                                    SelectedInstructionKind::Load16 { byte_offset } => {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            in_frame_range(sum, 2)
                                                .then(|| {
                                                    keys.load16_frame.map(|k| {
                                                        (
                                                            SelectedInstructionKind::Load16Frame {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                })
                                                .flatten()
                                        })
                                    }
                                    SelectedInstructionKind::Load32 { byte_offset } => {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            in_frame_range(sum, 4)
                                                .then(|| {
                                                    keys.load32_frame.map(|k| {
                                                        (
                                                            SelectedInstructionKind::Load32Frame {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                })
                                                .flatten()
                                        })
                                    }
                                    SelectedInstructionKind::Load64 { byte_offset }
                                        if !preserve_outgoing_for_pair =>
                                    {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            in_frame_range(sum, 8)
                                                .then(|| {
                                                    keys.load64_frame.map(|k| {
                                                        (
                                                            SelectedInstructionKind::Load64Frame {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                })
                                                .flatten()
                                        })
                                    }
                                    SelectedInstructionKind::Store {
                                        byte_offset,
                                        byte_size,
                                    } if allow_store
                                        && !(is_protected_addr_slot(inst, slot)
                                            && byte_offset == 0
                                            && off1 == 0) =>
                                    {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            let width = u32::from(byte_size);
                                            if !in_frame_range(sum, width) {
                                                return None;
                                            }
                                            match byte_size {
                                                1 => keys.store8_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Store8Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                }),
                                                2 => keys.store16_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Store16Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                }),
                                                4 => keys.store32_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Store32Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                }),
                                                8 if !preserve_outgoing_for_pair
                                                    && ((is_x86_64 && slot_align <= 16)
                                                        || (is_aarch64
                                                            && slot_align >= 8
                                                            && sum.is_multiple_of(8))) =>
                                                {
                                                    keys.store64.map(|k| {
                                                        (
                                                            SelectedInstructionKind::Store64 {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                }
                                                _ => None,
                                            }
                                        })
                                    }
                                    SelectedInstructionKind::PackedLoad128 { byte_offset }
                                        if !preserve_outgoing_for_pair =>
                                    {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            in_frame_range(sum, 16)
                                                .then(|| {
                                                    keys.packed_load_128_frame.map(|k| {
                                                        (
                                                            SelectedInstructionKind::PackedLoad128Frame {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                })
                                                .flatten()
                                        })
                                    }
                                    SelectedInstructionKind::PackedStore128 { byte_offset }
                                        if allow_store && !preserve_outgoing_for_pair =>
                                    {
                                        off1.checked_add(byte_offset).and_then(|sum| {
                                            in_frame_range(sum, 16)
                                                .then(|| {
                                                    keys.packed_store_128_frame.map(|k| {
                                                        (
                                                            SelectedInstructionKind::PackedStore128Frame {
                                                                slot,
                                                                byte_offset: sum,
                                                            },
                                                            k,
                                                        )
                                                    })
                                                })
                                                .flatten()
                                        })
                                    }
                                    _ => None,
                                };
                                if let Some((new_kind, new_key)) = rewritten_frame
                                    && let Some(new_row) = environment.constraint(new_key)
                                    && matches!(new_row.operands.len(), 1 | 2)
                                    && !clobbers_live_unit(
                                        new_row,
                                        &inst.implicit_defs,
                                        &inst.clobbers,
                                    )
                                {
                                    let vregs: Vec<VirtualRegisterId> =
                                        if new_row.operands.len() == 2 {
                                            let scratch = alloc_scratch(inst.id, 1);
                                            vec![val_or_dst, scratch]
                                        } else {
                                            vec![val_or_dst]
                                        };
                                    inst.kind = new_kind;
                                    inst.constraint = new_key;
                                    inst.operands = make_operands(new_row, &vregs);
                                    inst.implicit_uses = new_row.implicit_uses.clone();
                                    inst.implicit_defs = new_row.implicit_defs.clone();
                                    inst.clobbers = new_row.clobbers.clone();
                                    pass_changed = true;
                                }
                            }
                        } else if is_x86_64
                            && let Some(&(slot, off1)) = local_incoming_addr
                                .get(ptr.0)
                                .or_else(|| global_incoming_addr.get(ptr.0))
                        {
                            #[allow(clippy::wildcard_enum_match_arm)]
                            // Targeted incoming-slot load folding match; unmatched instructions are left unchanged.
                            let rewritten_incoming = match inst.kind {
                                SelectedInstructionKind::Load8 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum <= i32::MAX as u32)
                                            .then(|| {
                                                keys.load8_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load8Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Load16 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum <= i32::MAX as u32)
                                            .then(|| {
                                                keys.load16_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load16Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Load32 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum <= i32::MAX as u32)
                                            .then(|| {
                                                keys.load32_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load32Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Load64 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum <= i32::MAX as u32)
                                            .then(|| {
                                                keys.load64_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load64Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                _ => None,
                            };
                            if let Some((new_kind, new_key)) = rewritten_incoming
                                && let Some(new_row) = environment.constraint(new_key)
                                && new_row.operands.len() == 1
                                && !clobbers_live_unit(new_row, &inst.implicit_defs, &inst.clobbers)
                            {
                                inst.kind = new_kind;
                                inst.constraint = new_key;
                                inst.operands = make_operands(new_row, &[val_or_dst]);
                                inst.implicit_uses = new_row.implicit_uses.clone();
                                inst.implicit_defs = new_row.implicit_defs.clone();
                                inst.clobbers = new_row.clobbers.clone();
                                pass_changed = true;
                            }
                        }
                    }

                    // 4. [base + index*scale + disp] -> Load*Indexed / LoadIndexed / StoreIndexed
                    //    / PackedLoad32ZeroExtendIndexed / PackedStore32Indexed
                    //    / PackedLoad128Indexed / PackedStore128Indexed
                    if inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        let val_or_dst = inst.operands[1].virtual_register;
                        #[derive(Clone, Copy)]
                        enum IndexedMemKind {
                            ScalarLoad(u8),
                            ScalarStore(u8),
                            PackedLoad32ZeroExtend,
                            PackedStore32,
                            PackedLoad128,
                            PackedStore128,
                        }
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Targeted indexed-memory folding recognizer; other instructions are left unchanged.
                        let mem_spec = match inst.kind {
                            SelectedInstructionKind::Load8 { byte_offset } => {
                                Some((IndexedMemKind::ScalarLoad(1), byte_offset))
                            }
                            SelectedInstructionKind::Load16 { byte_offset } => {
                                Some((IndexedMemKind::ScalarLoad(2), byte_offset))
                            }
                            SelectedInstructionKind::Load32 { byte_offset } => {
                                Some((IndexedMemKind::ScalarLoad(4), byte_offset))
                            }
                            SelectedInstructionKind::Load64 { byte_offset } => {
                                Some((IndexedMemKind::ScalarLoad(8), byte_offset))
                            }
                            SelectedInstructionKind::Store {
                                byte_offset,
                                byte_size,
                            } if (is_x86_64 || (is_aarch64 && byte_offset == 0))
                                && matches!(byte_size, 1 | 2 | 4 | 8) =>
                            {
                                Some((IndexedMemKind::ScalarStore(byte_size), byte_offset))
                            }
                            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 }
                                if is_aarch64 || is_x86_64 =>
                            {
                                Some((IndexedMemKind::PackedLoad32ZeroExtend, 0))
                            }
                            SelectedInstructionKind::PackedStore32 { byte_offset: 0 }
                                if is_aarch64 || is_x86_64 =>
                            {
                                Some((IndexedMemKind::PackedStore32, 0))
                            }
                            SelectedInstructionKind::PackedLoad128 { byte_offset }
                                if is_x86_64 || (is_aarch64 && byte_offset == 0) =>
                            {
                                Some((IndexedMemKind::PackedLoad128, byte_offset))
                            }
                            SelectedInstructionKind::PackedStore128 { byte_offset }
                                if is_x86_64 || (is_aarch64 && byte_offset == 0) =>
                            {
                                Some((IndexedMemKind::PackedStore128, byte_offset))
                            }
                            _ => None,
                        };
                        let has_aarch64_pair_mate = is_aarch64
                            && mem_spec.is_some_and(|(kind, off)| {
                                off == 0 && {
                                    let mask =
                                        aarch64_pair_mate_mask.get(ptr.0).copied().unwrap_or(0);
                                    match kind {
                                        IndexedMemKind::ScalarLoad(8) => (mask & (1 << 0)) != 0,
                                        IndexedMemKind::ScalarStore(8) => (mask & (1 << 1)) != 0,
                                        IndexedMemKind::PackedLoad128 => (mask & (1 << 2)) != 0,
                                        IndexedMemKind::PackedStore128 => (mask & (1 << 3)) != 0,
                                        IndexedMemKind::ScalarLoad(_)
                                        | IndexedMemKind::ScalarStore(_)
                                        | IndexedMemKind::PackedLoad32ZeroExtend
                                        | IndexedMemKind::PackedStore32 => false,
                                    }
                                }
                            });
                        if let Some((mem_kind, raw_offset)) = mem_spec
                            && !has_aarch64_pair_mate
                        {
                            let shift_admitted = |s: u8| -> bool {
                                if is_x86_64 {
                                    s <= 3
                                } else if is_aarch64 {
                                    match mem_kind {
                                        IndexedMemKind::ScalarLoad(w)
                                        | IndexedMemKind::ScalarStore(w) => (1u8 << s) == w,
                                        IndexedMemKind::PackedLoad32ZeroExtend
                                        | IndexedMemKind::PackedStore32 => s == 2,
                                        IndexedMemKind::PackedLoad128
                                        | IndexedMemKind::PackedStore128 => s == 4,
                                    }
                                } else {
                                    false
                                }
                            };
                            let base_idx_scale = if let Some(&(base, idx, scale)) =
                                local_shifted_add
                                    .get(&ptr)
                                    .or_else(|| global_shifted_add.get(ptr.0))
                            {
                                Some((base, idx, scale))
                            } else if let Some(&(a, b)) = local_add_pair
                                .get(&ptr)
                                .or_else(|| global_add_pair.get(ptr.0))
                            {
                                if let Some(&(idx, s)) = local_shift_left
                                    .get(&b)
                                    .or_else(|| global_shift_left.get(b.0))
                                    && shift_admitted(s)
                                {
                                    Some((a, idx, 1u8 << s))
                                } else if let Some(&(idx, s)) = local_shift_left
                                    .get(&a)
                                    .or_else(|| global_shift_left.get(a.0))
                                    && shift_admitted(s)
                                {
                                    Some((b, idx, 1u8 << s))
                                } else if is_aarch64 || is_x86_64 {
                                    Some((a, b, 1))
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                            if let Some((raw_base, idx, scale)) = base_idx_scale {
                                let (base, total_offset) = if is_x86_64
                                    && allow_address_offset_fold
                                    && let Some(&(orig_base, off1)) = local_addr_off
                                        .get(&raw_base)
                                        .or_else(|| global_addr_off.get(raw_base.0))
                                    && let Some(sum) = raw_offset.checked_add(off1)
                                {
                                    (orig_base, sum)
                                } else {
                                    (raw_base, raw_offset)
                                };
                                let indexed_choice = if is_aarch64 && total_offset == 0 {
                                    match (mem_kind, scale) {
                                        (IndexedMemKind::ScalarLoad(1), 1) => keys
                                            .load8_indexed
                                            .map(|k| (SelectedInstructionKind::Load8Indexed, k)),
                                        (IndexedMemKind::ScalarLoad(2), 2) => keys
                                            .scaled_indexed_load
                                            .map(|k| (SelectedInstructionKind::Load16Indexed, k)),
                                        (IndexedMemKind::ScalarLoad(4), 4) => keys
                                            .scaled_indexed_load
                                            .map(|k| (SelectedInstructionKind::Load32Indexed, k)),
                                        (IndexedMemKind::ScalarLoad(8), 8) => keys
                                            .scaled_indexed_load
                                            .map(|k| (SelectedInstructionKind::Load64Indexed, k)),
                                        (IndexedMemKind::ScalarLoad(byte_size), 1)
                                            if matches!(byte_size, 2 | 4 | 8) =>
                                        {
                                            keys.load_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::LoadIndexed {
                                                        byte_offset: 0,
                                                        byte_size,
                                                        scale: 1,
                                                        signed: false,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::ScalarStore(byte_size), s)
                                            if matches!(byte_size, 1 | 2 | 4 | 8)
                                                && (s == 1 || s == byte_size) =>
                                        {
                                            keys.store_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::StoreIndexed {
                                                        byte_offset: 0,
                                                        byte_size,
                                                        scale: s,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedLoad32ZeroExtend, 4) => {
                                            keys.packed_load32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedLoad32ZeroExtendIndexed,
                                                    k,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedStore32, 4) => {
                                            keys.packed_store32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedStore32Indexed,
                                                    k,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedLoad128, 1 | 16) => {
                                            keys.packed_load32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedLoad128Indexed {
                                                        byte_offset: 0,
                                                        scale,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedStore128, 1 | 16) => {
                                            keys.packed_store32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedStore128Indexed {
                                                        byte_offset: 0,
                                                        scale,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        (
                                            IndexedMemKind::ScalarLoad(_)
                                            | IndexedMemKind::ScalarStore(_)
                                            | IndexedMemKind::PackedLoad32ZeroExtend
                                            | IndexedMemKind::PackedStore32
                                            | IndexedMemKind::PackedLoad128
                                            | IndexedMemKind::PackedStore128,
                                            _,
                                        ) => None,
                                    }
                                } else if is_x86_64
                                    && scale <= 8
                                    && let Ok(disp) = i32::try_from(total_offset)
                                {
                                    match mem_kind {
                                        IndexedMemKind::ScalarLoad(byte_size)
                                            if disp == 0 && scale == byte_size =>
                                        {
                                            match byte_size {
                                                1 => keys.load8_indexed.map(|k| {
                                                    (SelectedInstructionKind::Load8Indexed, k)
                                                }),
                                                2 => keys.scaled_indexed_load.map(|k| {
                                                    (SelectedInstructionKind::Load16Indexed, k)
                                                }),
                                                4 => keys.scaled_indexed_load.map(|k| {
                                                    (SelectedInstructionKind::Load32Indexed, k)
                                                }),
                                                _ => keys.scaled_indexed_load.map(|k| {
                                                    (SelectedInstructionKind::Load64Indexed, k)
                                                }),
                                            }
                                        }
                                        IndexedMemKind::ScalarStore(byte_size) => {
                                            keys.store_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::StoreIndexed {
                                                        byte_offset: disp,
                                                        byte_size,
                                                        scale,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        IndexedMemKind::ScalarLoad(byte_size) => {
                                            keys.load_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::LoadIndexed {
                                                        byte_offset: disp,
                                                        byte_size,
                                                        scale,
                                                        signed: false,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedLoad32ZeroExtend
                                            if disp == 0 && scale == 4 =>
                                        {
                                            keys.packed_load32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedLoad32ZeroExtendIndexed,
                                                    k,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedStore32
                                            if disp == 0 && scale == 4 =>
                                        {
                                            keys.packed_store32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedStore32Indexed,
                                                    k,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedLoad128 => {
                                            keys.packed_load32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedLoad128Indexed {
                                                        byte_offset: disp,
                                                        scale,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedStore128 => {
                                            keys.packed_store32_indexed.map(|k| {
                                                (
                                                    SelectedInstructionKind::PackedStore128Indexed {
                                                        byte_offset: disp,
                                                        scale,
                                                    },
                                                    k,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedLoad32ZeroExtend
                                        | IndexedMemKind::PackedStore32 => None,
                                    }
                                } else {
                                    None
                                };
                                if let Some((idx_kind, idx_key)) = indexed_choice
                                    && let Some(idx_row) = environment.constraint(idx_key)
                                    && !clobbers_live_unit(
                                        idx_row,
                                        &inst.implicit_defs,
                                        &inst.clobbers,
                                    )
                                {
                                    inst.kind = idx_kind;
                                    inst.constraint = idx_key;
                                    inst.operands =
                                        make_operands(idx_row, &[base, idx, val_or_dst]);
                                    inst.implicit_uses = idx_row.implicit_uses.clone();
                                    inst.implicit_defs = idx_row.implicit_defs.clone();
                                    inst.clobbers = idx_row.clobbers.clone();
                                    pass_changed = true;
                                }
                            }
                        }
                    }

                    // 5. x86-64: Fold `AddressOffset(orig_base, off1)` on base and/or
                    //    proof-checked `Exact{Add,Subtract}I64Immediate(orig_idx, delta)` on
                    //    index into already-indexed `Load{8,16,32,64}Indexed`, `LoadIndexed`,
                    //    or `StoreIndexed` so `[orig_base + orig_idx*scale + disp]` is emitted
                    //    directly without materializing intermediate `lea` addresses.
                    if is_x86_64 && allow_address_offset_fold && inst.operands.len() == 3 {
                        let raw_base = inst.operands[0].virtual_register;
                        let raw_idx = inst.operands[1].virtual_register;
                        let val_or_dst = inst.operands[2].virtual_register;
                        let base_fold = local_addr_off
                            .get(&raw_base)
                            .or_else(|| global_addr_off.get(raw_base.0))
                            .copied();
                        let idx_fold = local_exact_add_imm
                            .get(&raw_idx)
                            .or_else(|| global_exact_add_imm.get(raw_idx.0))
                            .copied();
                        if base_fold.is_some() || idx_fold.is_some() {
                            let (orig_base, base_off) = base_fold.unwrap_or((raw_base, 0));
                            let (orig_idx, idx_delta) = idx_fold.unwrap_or((raw_idx, 0));
                            #[allow(clippy::wildcard_enum_match_arm)]
                            // Targeted indexed load/store offset-accumulation recognizer; other instructions are skipped.
                            let indexed_spec: Option<(
                                bool,
                                bool,
                                i32,
                                u8,
                                u8,
                                bool,
                            )> = match inst.kind {
                                SelectedInstructionKind::Load8Indexed => {
                                    Some((false, false, 0, 1, 1, false))
                                }
                                SelectedInstructionKind::Load16Indexed => {
                                    Some((false, false, 0, 2, 2, false))
                                }
                                SelectedInstructionKind::Load32Indexed => {
                                    Some((false, false, 0, 4, 4, false))
                                }
                                SelectedInstructionKind::Load64Indexed => {
                                    Some((false, false, 0, 8, 8, false))
                                }
                                SelectedInstructionKind::LoadIndexed {
                                    byte_offset,
                                    byte_size,
                                    scale,
                                    signed,
                                } => Some((false, false, byte_offset, byte_size, scale, signed)),
                                SelectedInstructionKind::StoreIndexed {
                                    byte_offset,
                                    byte_size,
                                    scale,
                                } => Some((true, false, byte_offset, byte_size, scale, false)),
                                SelectedInstructionKind::PackedLoad128Indexed {
                                    byte_offset,
                                    scale,
                                } => Some((false, true, byte_offset, 16, scale, false)),
                                SelectedInstructionKind::PackedStore128Indexed {
                                    byte_offset,
                                    scale,
                                } => Some((true, true, byte_offset, 16, scale, false)),
                                _ => None,
                            };
                            if let Some((
                                is_store,
                                is_packed128,
                                cur_disp,
                                byte_size,
                                scale,
                                signed,
                            )) = indexed_spec
                                && let Some(scaled_idx_off) =
                                    idx_delta.checked_mul(i64::from(scale))
                                && let Some(total) = i64::from(cur_disp)
                                    .checked_add(i64::from(base_off))
                                    .and_then(|s| s.checked_add(scaled_idx_off))
                                && let Ok(disp) = i32::try_from(total)
                            {
                                let choice = if is_packed128 {
                                    if is_store {
                                        keys.packed_store32_indexed.map(|k| {
                                            (
                                                SelectedInstructionKind::PackedStore128Indexed {
                                                    byte_offset: disp,
                                                    scale,
                                                },
                                                k,
                                            )
                                        })
                                    } else {
                                        keys.packed_load32_indexed.map(|k| {
                                            (
                                                SelectedInstructionKind::PackedLoad128Indexed {
                                                    byte_offset: disp,
                                                    scale,
                                                },
                                                k,
                                            )
                                        })
                                    }
                                } else if is_store {
                                    keys.store_indexed.map(|k| {
                                        (
                                            SelectedInstructionKind::StoreIndexed {
                                                byte_offset: disp,
                                                byte_size,
                                                scale,
                                            },
                                            k,
                                        )
                                    })
                                } else {
                                    keys.load_indexed.map(|k| {
                                        (
                                            SelectedInstructionKind::LoadIndexed {
                                                byte_offset: disp,
                                                byte_size,
                                                scale,
                                                signed,
                                            },
                                            k,
                                        )
                                    })
                                };
                                if let Some((new_kind, new_key)) = choice
                                    && let Some(new_row) = environment.constraint(new_key)
                                    && !clobbers_live_unit(
                                        new_row,
                                        &inst.implicit_defs,
                                        &inst.clobbers,
                                    )
                                {
                                    inst.kind = new_kind;
                                    inst.constraint = new_key;
                                    inst.operands =
                                        make_operands(new_row, &[orig_base, orig_idx, val_or_dst]);
                                    inst.implicit_uses = new_row.implicit_uses.clone();
                                    inst.implicit_defs = new_row.implicit_defs.clone();
                                    inst.clobbers = new_row.clobbers.clone();
                                    pass_changed = true;
                                }
                            }
                        }
                    }

                    // 6. Fold `ShiftLeftI64Immediate(idx, shift)` + `WrappingAddI64` /
                    //    `ByteViewAddress` -> `AddShiftedLeftI64 { shift }`
                    //    (x86-64 `lea dst, [base + idx*scale]` for `1..=3`,
                    //    AArch64 `add dst, base, idx, lsl #shift` for `1..=63`).
                    let max_add_shift = if is_x86_64 { 3 } else { 63 };
                    if (is_x86_64 || is_aarch64)
                        && matches!(
                            inst.kind,
                            SelectedInstructionKind::WrappingAddI64
                                | SelectedInstructionKind::ExactAddI64 { .. }
                                | SelectedInstructionKind::ByteViewAddress
                        )
                        && inst.operands.len() == 3
                        && let Some(add_row) = environment.constraint(keys.add_i64)
                        && add_row.operands.len() == 3
                        && add_row
                            .operands
                            .iter()
                            .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
                        && !clobbers_live_unit(add_row, &inst.implicit_defs, &inst.clobbers)
                    {
                        let a = inst.operands[0].virtual_register;
                        let b = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let folded = if let Some(&(idx, shift)) = local_shift_left
                            .get(&b)
                            .or_else(|| global_shift_left.get(b.0))
                            && (1..=max_add_shift).contains(&shift)
                        {
                            Some((a, idx, shift))
                        } else if let Some(&(idx, shift)) = local_shift_left
                            .get(&a)
                            .or_else(|| global_shift_left.get(a.0))
                            && (1..=max_add_shift).contains(&shift)
                        {
                            Some((b, idx, shift))
                        } else {
                            None
                        };
                        if let Some((base, idx, shift)) = folded {
                            inst.kind = SelectedInstructionKind::AddShiftedLeftI64 { shift };
                            inst.constraint = keys.add_i64;
                            inst.operands = make_operands(add_row, &[base, idx, dst]);
                            inst.implicit_uses = add_row.implicit_uses.clone();
                            inst.implicit_defs = add_row.implicit_defs.clone();
                            inst.clobbers = add_row.clobbers.clone();
                            pass_changed = true;
                        }
                    }
                }

                // Invalidate local maps for any register defined by this instruction.
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        let def = op.virtual_register;
                        local_frame_addr.remove(def.0);
                        local_incoming_addr.remove(def.0);
                        local_addr_off.retain(|&k, &mut (b, _)| k != def && b != def);
                        local_exact_add_imm.retain(|&k, &mut (b, _)| k != def && b != def);
                        local_shift_left.retain(|&k, &mut (s, _)| k != def && s != def);
                        local_add_pair.retain(|&k, &mut (a, b)| k != def && a != def && b != def);
                        local_shifted_add
                            .retain(|&k, &mut (a, b, _)| k != def && a != def && b != def);
                    }
                }

                // Record new local definitions.
                #[allow(clippy::wildcard_enum_match_arm)]
                // Local address-tracking only records address/copy/shift producers; other instructions are already invalidated above.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress { slot, byte_offset }
                        if inst.operands.len() == 1
                            && match slot {
                                FrameStorageSlotId::Local(_) => true,
                                FrameStorageSlotId::Incoming { .. } => byte_offset == 0,
                                FrameStorageSlotId::Outgoing(out) => protected_foreign_sites
                                    .binary_search(&out.invocation_site)
                                    .is_err(),
                                FrameStorageSlotId::ActivationBase => false,
                            } =>
                    {
                        local_frame_addr
                            .insert(inst.operands[0].virtual_register.0, (slot, byte_offset));
                    }
                    SelectedInstructionKind::FrameAddress {
                        slot: slot @ FrameStorageSlotId::Incoming { .. },
                        byte_offset,
                    } if is_x86_64 && inst.operands.len() == 1 => {
                        local_incoming_addr
                            .insert(inst.operands[0].virtual_register.0, (slot, byte_offset));
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if base != dst {
                            local_addr_off.insert(dst, (base, byte_offset));
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64Immediate { offset }
                        if (is_x86_64 || is_aarch64) && offset >= 0 && inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if base != dst {
                            local_addr_off.insert(dst, (base, offset as u32));
                        }
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                        if is_x86_64 && inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let delta = match immediate {
                            IntegerValue::Unsigned(v) => i32::try_from(v).ok().map(i64::from),
                            IntegerValue::Signed(v) => i32::try_from(v).ok().map(i64::from),
                        };
                        if let Some(d) = delta
                            && base != dst
                        {
                            local_exact_add_imm.insert(dst, (base, d));
                        }
                    }
                    SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
                        if is_x86_64 && inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let delta = match immediate {
                            IntegerValue::Unsigned(v) => {
                                i32::try_from(v).ok().map(|x| -i64::from(x))
                            }
                            IntegerValue::Signed(v) => i32::try_from(v)
                                .ok()
                                .and_then(|x| i64::from(x).checked_neg()),
                        };
                        if let Some(d) = delta
                            && base != dst
                        {
                            local_exact_add_imm.insert(dst, (base, d));
                        }
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && matches!(shift, 1..=4) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if src != dst {
                            local_shift_left.insert(dst, (src, shift));
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let a = inst.operands[0].virtual_register;
                        let b = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if a != dst && b != dst {
                            local_add_pair.insert(dst, (a, b));
                        }
                    }
                    SelectedInstructionKind::AddShiftedLeftI64 { shift }
                    | SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::Add,
                        shift_kind: selected_instructions::ShiftDirection::Left,
                        shift,
                    } if inst.operands.len() == 3 && shift <= 4 => {
                        let base = inst.operands[0].virtual_register;
                        let idx = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if base != dst && idx != dst {
                            local_shifted_add.insert(dst, (base, idx, 1u8 << shift));
                        }
                    }
                    SelectedInstructionKind::CopyI64
                        if inst.operands.len() == 2
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none() =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if src != dst {
                            if let Some(&entry) = local_frame_addr
                                .get(src.0)
                                .or_else(|| global_frame_addr.get(src.0))
                            {
                                local_frame_addr.insert(dst.0, entry);
                            }
                            if let Some(&entry) = local_incoming_addr
                                .get(src.0)
                                .or_else(|| global_incoming_addr.get(src.0))
                            {
                                local_incoming_addr.insert(dst.0, entry);
                            }
                            if let Some(&(base, off)) = local_addr_off
                                .get(&src)
                                .or_else(|| global_addr_off.get(src.0))
                                && base != dst
                            {
                                local_addr_off.insert(dst, (base, off));
                            }
                            if let Some(&(base, delta)) = local_exact_add_imm
                                .get(&src)
                                .or_else(|| global_exact_add_imm.get(src.0))
                                && base != dst
                            {
                                local_exact_add_imm.insert(dst, (base, delta));
                            }
                            if let Some(&(orig, shift)) = local_shift_left
                                .get(&src)
                                .or_else(|| global_shift_left.get(src.0))
                                && orig != dst
                            {
                                local_shift_left.insert(dst, (orig, shift));
                            }
                            if let Some(&(a, b)) = local_add_pair
                                .get(&src)
                                .or_else(|| global_add_pair.get(src.0))
                                && a != dst
                                && b != dst
                            {
                                local_add_pair.insert(dst, (a, b));
                            }
                            if let Some(&(base, idx, scale)) = local_shifted_add
                                .get(&src)
                                .or_else(|| global_shifted_add.get(src.0))
                                && base != dst
                                && idx != dst
                            {
                                local_shifted_add.insert(dst, (base, idx, scale));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        if !pass_changed {
            break;
        }
        changed = true;
    }

    if is_aarch64 {
        changed |= fold_aarch64_common_base(
            function,
            environment,
            keys,
            &is_multi_def,
            can_fold,
            alloc_scratch,
        );
    }

    if !new_vregs.is_empty() {
        function.virtual_registers.extend(new_vregs);
    }

    // Fuse single-kind sign-extended indexed loads (`Load{8,16,32}Indexed` or
    // `LoadIndexed { byte_size: 1|2|4, signed: false }` whose EVERY use is a matching
    // `SignExtendI{8,16,32}`) into MOVSX/MOVSXD or LDRSB/LDRSH/LDRSW
    // and rewrite the sign-extension users to `CopyI64` for subsequent DCE/copy-prop.
    let mut has_unsigned_indexed_load = false;
    let mut has_sign_extend_consumer = false;
    if is_x86_64 || is_aarch64 {
        'sext_precheck: for block in &function.blocks {
            for inst in &block.instructions {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::Load8Indexed
                        | SelectedInstructionKind::Load16Indexed
                        | SelectedInstructionKind::Load32Indexed
                        | SelectedInstructionKind::LoadIndexed {
                            byte_size: 1 | 2 | 4,
                            signed: false,
                            ..
                        }
                ) {
                    has_unsigned_indexed_load = true;
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::SignExtendI8
                        | SelectedInstructionKind::SignExtendI16
                        | SelectedInstructionKind::SignExtendI32
                ) {
                    has_sign_extend_consumer = true;
                }
                if has_unsigned_indexed_load && has_sign_extend_consumer {
                    break 'sext_precheck;
                }
            }
        }
    }
    if has_unsigned_indexed_load
        && has_sign_extend_consumer
        && let Some(copy_row) = environment.constraint(keys.copy_i64)
        && copy_row.operands.len() == 2
        && copy_row.implicit_uses.is_empty()
        && copy_row.implicit_defs.is_empty()
        && copy_row.clobbers.is_empty()
        && copy_row
            .operands
            .iter()
            .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
    {
        let load_idx_pair = keys.load_indexed.and_then(|k| {
            environment.constraint(k).and_then(|row| {
                (row.operands.len() == 3
                    && row
                        .operands
                        .iter()
                        .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
                    && row.implicit_uses.is_empty()
                    && row.implicit_defs.is_empty()
                    && row.clobbers.is_empty())
                .then_some((k, row))
            })
        });
        let mut bad_vregs = StampSet::new();
        let mut sext_width: StampMap<u8> = StampMap::new();
        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted sign-extension consumer recognizer; other instructions return None.
                let sext_bytes = match inst.kind {
                    SelectedInstructionKind::SignExtendI8 => Some(1u8),
                    SelectedInstructionKind::SignExtendI16 => Some(2u8),
                    SelectedInstructionKind::SignExtendI32 => Some(4u8),
                    _ => None,
                };
                if let Some(w) = sext_bytes
                    && can_fold(inst)
                    && inst.operands.len() == 2
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Def
                    && inst.operands[0].class == copy_row.operands[0].class
                    && inst.operands[1].class == copy_row.operands[1].class
                    && inst
                        .operands
                        .iter()
                        .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber)
                {
                    let src = inst.operands[0].virtual_register;
                    if let Some(&prev) = sext_width.get(src.0) {
                        if prev != w {
                            bad_vregs.insert(src.0);
                        }
                    } else {
                        sext_width.insert(src.0, w);
                    }
                } else {
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            bad_vregs.insert(op.virtual_register.0);
                        }
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            for op in &term.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    bad_vregs.insert(op.virtual_register.0);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |_, r| {
                    bad_vregs.insert(r.0);
                });
            }
        }
        let mut upgraded = StampSet::new();
        let mut any_upgraded = false;
        for block in &mut function.blocks {
            for inst in &mut block.instructions {
                if !can_fold(inst)
                    || inst.operands.len() != 3
                    || !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.clobbers.is_empty()
                    || inst
                        .operands
                        .iter()
                        .any(|o| o.fixed_view.is_some() || o.tied_to.is_some() || o.early_clobber)
                {
                    continue;
                }
                let base = inst.operands[0].virtual_register;
                let idx = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                if is_multi_def(dst) || bad_vregs.contains(dst.0) {
                    continue;
                }
                let Some(&want_bytes) = sext_width.get(dst.0) else {
                    continue;
                };
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted load-to-signed-load upgrade match; non-load instructions are left unchanged.
                match inst.kind {
                    SelectedInstructionKind::LoadIndexed {
                        byte_offset,
                        byte_size,
                        scale,
                        signed: false,
                    } if byte_size == want_bytes => {
                        inst.kind = SelectedInstructionKind::LoadIndexed {
                            byte_offset,
                            byte_size,
                            scale,
                            signed: true,
                        };
                        upgraded.insert(dst.0);
                        any_upgraded = true;
                    }
                    SelectedInstructionKind::Load8Indexed
                    | SelectedInstructionKind::Load16Indexed
                    | SelectedInstructionKind::Load32Indexed => {
                        let bs = if inst.kind == SelectedInstructionKind::Load8Indexed {
                            1u8
                        } else if inst.kind == SelectedInstructionKind::Load16Indexed {
                            2u8
                        } else {
                            4u8
                        };
                        if bs == want_bytes
                            && let Some((load_idx_key, load_idx_row)) = load_idx_pair
                        {
                            inst.kind = SelectedInstructionKind::LoadIndexed {
                                byte_offset: 0,
                                byte_size: bs,
                                scale: bs,
                                signed: true,
                            };
                            inst.constraint = load_idx_key;
                            inst.operands = make_operands(load_idx_row, &[base, idx, dst]);
                            inst.implicit_uses = load_idx_row.implicit_uses.clone();
                            inst.implicit_defs = load_idx_row.implicit_defs.clone();
                            inst.clobbers = load_idx_row.clobbers.clone();
                            upgraded.insert(dst.0);
                            any_upgraded = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if any_upgraded {
            for block in &mut function.blocks {
                for inst in &mut block.instructions {
                    if matches!(
                        inst.kind,
                        SelectedInstructionKind::SignExtendI8
                            | SelectedInstructionKind::SignExtendI16
                            | SelectedInstructionKind::SignExtendI32
                    ) && inst.operands.len() == 2
                        && upgraded.contains(inst.operands[0].virtual_register.0)
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        inst.kind = SelectedInstructionKind::CopyI64;
                        inst.constraint = keys.copy_i64;
                        inst.operands = make_operands(copy_row, &[src, dst]);
                        inst.implicit_uses = copy_row.implicit_uses.clone();
                        inst.implicit_defs = copy_row.implicit_defs.clone();
                        inst.clobbers = copy_row.clobbers.clone();
                    }
                }
            }
            changed = true;
        }
    }
    changed
}

struct CommonBaseAccess {
    address: (VirtualRegisterId, VirtualRegisterId, u8),
    instruction: usize,
    old_index: VirtualRegisterId,
    kind: SelectedInstructionKind,
    constraint: RegisterConstraintKey,
}

fn aarch64_index_offset(kind: SelectedInstructionKind) -> Option<u32> {
    #[allow(clippy::wildcard_enum_match_arm)] // Only immediate additions seed index factoring.
    match kind {
        SelectedInstructionKind::AddressOffset { byte_offset } => Some(byte_offset),
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => u32::try_from(offset).ok(),
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => match immediate {
            IntegerValue::Unsigned(offset) => u32::try_from(offset).ok(),
            IntegerValue::Signed(offset) => u32::try_from(offset).ok(),
        },
        _ => None,
    }
}

fn aarch64_immediate_access(
    kind: SelectedInstructionKind,
    index_offset: u32,
    keys: &SelectedConstraintKeys,
) -> Option<(u8, SelectedInstructionKind, RegisterConstraintKey)> {
    use SelectedInstructionKind as Kind;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only scalar register-offset forms have counterparts here.
    let (width, scale, store) = match kind {
        Kind::Load8Indexed => (1, 1, false),
        Kind::Load16Indexed => (2, 2, false),
        Kind::Load32Indexed => (4, 4, false),
        Kind::Load64Indexed => (8, 8, false),
        Kind::LoadIndexed {
            byte_size,
            scale,
            byte_offset: 0,
            signed: false,
        } => (byte_size, scale, false),
        Kind::StoreIndexed {
            byte_size,
            scale,
            byte_offset: 0,
        } => (byte_size, scale, true),
        _ => return None,
    };
    if !matches!(width, 1 | 2 | 4 | 8) || (scale != 1 && scale != width) {
        return None;
    }
    let byte_offset = index_offset.checked_mul(u32::from(scale))?;
    let width_bytes = u32::from(width);
    if !byte_offset.is_multiple_of(width_bytes) || byte_offset / width_bytes > 4095 {
        return None;
    }
    let (kind, key) = match (store, width) {
        (true, _) => (
            Kind::Store {
                byte_offset,
                byte_size: width,
            },
            keys.store,
        ),
        (false, 1) => (Kind::Load8 { byte_offset }, keys.load8),
        (false, 2) => (Kind::Load16 { byte_offset }, keys.load16),
        (false, 4) => (Kind::Load32 { byte_offset }, keys.load32),
        (false, 8) => (Kind::Load64 { byte_offset }, keys.load64),
        _ => unreachable!(),
    };
    Some((scale, kind, key?))
}

/// Share `base + (index << shift)` across scalar accesses to `index + k`.
/// Keep each memory instruction at its original position. The caller's DCE
/// removes index additions whose results have no remaining uses.
fn fold_aarch64_common_base(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    can_fold: impl Fn(&SelectedInstruction) -> bool,
    mut alloc_scratch: impl FnMut(SelectedInstructionId, u16) -> VirtualRegisterId,
) -> bool {
    let Some(add_row) = environment.constraint(keys.add_i64) else {
        return false;
    };
    if add_row.operands.len() != 3
        || add_row
            .operands
            .iter()
            .any(|op| op.fixed_view.is_some() || op.tied_to.is_some())
        || !add_row.implicit_uses.is_empty()
        || !add_row.implicit_defs.is_empty()
        || !add_row.clobbers.is_empty()
    {
        return false;
    }

    let has_any_indexed_pair_candidate = function.blocks.iter().any(|block| {
        let mut count = 0usize;
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::Load8Indexed
                    | SelectedInstructionKind::Load16Indexed
                    | SelectedInstructionKind::Load32Indexed
                    | SelectedInstructionKind::Load64Indexed
                    | SelectedInstructionKind::LoadIndexed {
                        byte_offset: 0,
                        signed: false,
                        ..
                    }
                    | SelectedInstructionKind::StoreIndexed { byte_offset: 0, .. }
            ) {
                count += 1;
                if count >= 2 {
                    return true;
                }
            }
        }
        false
    });
    if !has_any_indexed_pair_candidate {
        return false;
    }

    let has_settlements = !function.boundary_settlements.is_empty();
    let mut settled_blocks = StampSet::new();
    if has_settlements {
        for settlement in &function.boundary_settlements {
            settled_blocks.insert(settlement.block.0);
        }
    }
    let use_counts = cleanup::collect_vreg_use_counts(function);
    let mut next_inst = function
        .blocks
        .iter()
        .flat_map(block_instructions)
        .map(|inst| inst.id.0)
        .max()
        .unwrap_or(0)
        + 1;
    let mut offsets = StampMap::new();
    let mut candidates = Vec::new();
    let mut folded_uses = StampMap::new();
    let mut insertions = Vec::new();
    let mut changed = false;

    for block in &mut function.blocks {
        // Settlement positions are indexed within the original block.
        if has_settlements && settled_blocks.contains(block.id.0) {
            continue;
        }
        offsets.clear();
        candidates.clear();
        for (instruction, inst) in block.instructions.iter().enumerate() {
            if !can_fold(inst) {
                continue;
            }
            if let [src, dst] = inst.operands.as_slice()
                && let Some(offset) = aarch64_index_offset(inst.kind)
                && !is_multi_def(src.virtual_register)
                && !is_multi_def(dst.virtual_register)
                && src.virtual_register != dst.virtual_register
            {
                offsets.insert(dst.virtual_register.0, (src.virtual_register, offset));
            }
            let [base, idx, _] = inst.operands.as_slice() else {
                continue;
            };
            let base = base.virtual_register;
            let old_index = idx.virtual_register;
            if is_multi_def(base) || is_multi_def(old_index) {
                continue;
            }
            let (index, offset) = offsets.get(old_index.0).copied().unwrap_or((old_index, 0));
            if let Some((scale, kind, constraint)) =
                aarch64_immediate_access(inst.kind, offset, keys)
                && let Some(row) = environment.constraint(constraint)
                && row.operands.len() == 2
                && row.implicit_uses == inst.implicit_uses
                && row.implicit_defs == inst.implicit_defs
                && row.clobbers == inst.clobbers
            {
                candidates.push(CommonBaseAccess {
                    address: (base, index, scale),
                    instruction,
                    old_index,
                    kind,
                    constraint,
                });
            }
        }

        if !candidates.is_sorted_by_key(|access| (access.address, access.instruction)) {
            candidates.sort_unstable_by_key(|access| (access.address, access.instruction));
        }
        for group in candidates.chunk_by(|a, b| a.address == b.address) {
            if group.len() < 2 {
                continue;
            }
            let (base, index, scale) = group[0].address;
            // Pay for the shared ADD with at least one dead index ADD. A result
            // used outside this group remains live, including on outgoing edges.
            folded_uses.clear();
            for access in group.iter().filter(|access| access.old_index != index) {
                *folded_uses.get_or_insert_with(access.old_index.0, || 0) += 1;
            }
            if !group.iter().any(|access| {
                let id = access.old_index.0;
                folded_uses.contains_key(id) && folded_uses.get(id) == use_counts.get(id)
            }) {
                continue;
            }

            // At the first access both inputs are available, and because they
            // are single-def values the sum still holds at every later access.
            let id = SelectedInstructionId(next_inst);
            next_inst += 1;
            let shared = alloc_scratch(id, 2);
            let kind = if scale == 1 {
                SelectedInstructionKind::WrappingAddI64
            } else {
                SelectedInstructionKind::AddShiftedLeftI64 {
                    shift: scale.trailing_zeros() as u8,
                }
            };
            insertions.push((
                group[0].instruction,
                SelectedInstruction {
                    id,
                    kind,
                    constraint: keys.add_i64,
                    operands: make_operands(add_row, &[base, index, shared]),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ));
            for access in group {
                let inst = &mut block.instructions[access.instruction];
                let val_or_dst = inst.operands[2].virtual_register;
                let row = environment
                    .constraint(access.constraint)
                    .expect("admitted immediate access");
                inst.kind = access.kind;
                inst.constraint = access.constraint;
                inst.operands = make_operands(row, &[shared, val_or_dst]);
            }
        }

        if !insertions.is_empty() {
            changed = true;
            if !insertions.is_sorted_by_key(|(position, _)| *position) {
                insertions.sort_unstable_by_key(|(position, _)| *position);
            }
            let merged_capacity = block.instructions.len() + insertions.len();
            let original_vec =
                std::mem::replace(&mut block.instructions, Vec::with_capacity(merged_capacity));
            let mut original = original_vec.into_iter();
            let mut copied = 0;
            for (position, add) in insertions.drain(..) {
                block
                    .instructions
                    .extend(original.by_ref().take(position - copied));
                block.instructions.push(add);
                copied = position;
            }
            block.instructions.extend(original);
        }
    }
    changed
}

/// Fuses single-use same-block `Load64`/`Load8` instructions directly into
/// x86-64 memory-source `CompareMemI64`, `CompareMemI64Immediate`, and `AddMemI64`
/// instructions when no intervening memory effect, trap, or live flag conflict exists.
pub(super) fn fold_x86_scalar_memory_alu_operands(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    mut on_mem_remap: impl FnMut(SelectedInstructionId, SelectedInstructionId),
) -> bool {
    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return false;
    }
    let cmp_mem_row = keys
        .compare_mem_i64
        .and_then(|k| environment.constraint(k).map(|r| (k, r)));
    let cmp_mem_imm_row = keys
        .compare_mem_i64_immediate
        .and_then(|k| environment.constraint(k).map(|r| (k, r)));
    let add_mem_row = keys
        .add_mem_i64
        .and_then(|k| environment.constraint(k).map(|r| (k, r)));
    if cmp_mem_row.is_none() && cmp_mem_imm_row.is_none() && add_mem_row.is_none() {
        return false;
    }
    if !function.blocks.iter().any(|block| {
        block.instructions.len() >= 2
            && block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64 { .. } | SelectedInstructionKind::Load8 { .. }
                )
            })
    }) {
        return false;
    }
    let Some(flags_units) = environment
        .physical()
        .model()
        .view_named("condition_flags")
        .map(|v| v.units.as_slice())
    else {
        return false;
    };
    let touches_flags =
        |units: &[register_model::RegisterUnitId]| units.iter().any(|u| flags_units.contains(u));

    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flags_units);
    let use_counts = cleanup::collect_vreg_use_counts(function);
    let protected_foreign_ops = super::cleanup::collect_protected_foreign_ops(function);
    let has_protected_foreign_ops = !protected_foreign_ops.is_empty();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut protected_structural_obs_insts = StampSet::new();
    for register in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralObservation { instruction, .. } = register.origin {
            protected_structural_obs_insts.insert(instruction.0);
        }
    }

    let is_trap_and_memory_free = |inst: &SelectedInstruction| -> bool {
        register_op_purity(&inst.kind).is_some()
            || matches!(
                inst.kind,
                SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ExtendIntegerWord(_)
                    | SelectedInstructionKind::BitwiseAndI64
                    | SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::BitwiseNotI64
                    | SelectedInstructionKind::Bmi1TrailingZerosU64
                    | SelectedInstructionKind::Bmi1TrailingZerosU32
                    | SelectedInstructionKind::TrailingZerosU64
                    | SelectedInstructionKind::TrailingZerosU32
                    | SelectedInstructionKind::LeadingZerosU64
                    | SelectedInstructionKind::LeadingZerosU32
                    | SelectedInstructionKind::SwapBytesU64
                    | SelectedInstructionKind::SwapBytesU32
                    | SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                    | SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64
                    | SelectedInstructionKind::CompareI64Immediate { .. }
                    | SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
                    | SelectedInstructionKind::MaterializeBooleanU64LessThan
                    | SelectedInstructionKind::MaterializeBooleanI64LessThan
                    | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                    | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                    | SelectedInstructionKind::SelectI64 { .. }
            )
    };

    let mut changed = false;
    let mut removed: Vec<bool> = Vec::new();
    for block in &mut function.blocks {
        let len = block.instructions.len();
        if len < 2 || (has_settlements && settled_blocks.contains(block.id.0)) {
            continue;
        }
        removed.clear();
        removed.resize(len, false);
        let mut block_removed = false;

        for load_idx in 0..len {
            if removed[load_idx] {
                continue;
            }
            let (width, byte_offset, base, loaded, is_protected, load_has_work, load_has_obl) = {
                let load = &block.instructions[load_idx];
                if load.operands.len() != 2
                    || !load.implicit_uses.is_empty()
                    || !load.implicit_defs.is_empty()
                    || !load.clobbers.is_empty()
                    || !load.provenance.edges.is_empty()
                    || load
                        .operands
                        .iter()
                        .any(|o| o.fixed_view.is_some() || o.tied_to.is_some() || o.early_clobber)
                {
                    continue;
                }
                let is_prot = (has_protected_foreign_ops
                    && load
                        .provenance
                        .operations
                        .iter()
                        .any(|op| protected_foreign_ops.binary_search(op).is_ok()))
                    || protected_structural_obs_insts.contains(load.id.0)
                    || origin_index.has_other(load.id, load.operands[1].virtual_register);
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted post-index load folding recognizes only Load8 and Load64; other kinds are skipped.
                let (w, off) = match load.kind {
                    SelectedInstructionKind::Load64 { byte_offset } => (8u8, byte_offset),
                    SelectedInstructionKind::Load8 { byte_offset } => (1u8, byte_offset),
                    _ => continue,
                };
                (
                    w,
                    off,
                    load.operands[0].virtual_register,
                    load.operands[1].virtual_register,
                    is_prot,
                    !load.provenance.work.is_empty(),
                    load.provenance.has_any_obligations(),
                )
            };
            if is_protected {
                continue;
            }
            let Ok(disp) = i32::try_from(byte_offset) else {
                continue;
            };
            if base == loaded
                || is_multi_def(loaded)
                || is_multi_def(base)
                || use_counts.get(loaded.0).copied().unwrap_or(0) != 1
            {
                continue;
            }

            // Locate the sole use later in this same block while ensuring no intervening
            // memory effect, trap, call, barrier, or redefinition of `base`.
            let mut target_use: Option<usize> = None;
            let mut safe = true;
            for (mid_idx, mid) in block.instructions.iter().enumerate().skip(load_idx + 1) {
                if removed[mid_idx] {
                    continue;
                }
                let uses_loaded_count = mid
                    .operands
                    .iter()
                    .filter(|o| {
                        matches!(
                            o.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) && o.virtual_register == loaded
                    })
                    .count();
                if uses_loaded_count > 0 {
                    if uses_loaded_count == 1
                        && mid.implicit_uses.is_empty()
                        && !mid.operands.iter().any(|o| {
                            o.fixed_view.is_some() || o.tied_to.is_some() || o.early_clobber
                        })
                        && (!has_protected_foreign_ops
                            || !mid
                                .provenance
                                .operations
                                .iter()
                                .any(|op| protected_foreign_ops.binary_search(op).is_ok()))
                    {
                        target_use = Some(mid_idx);
                    }
                    break;
                }
                if !is_trap_and_memory_free(mid)
                    || mid.kind.effect().may_trap
                    || ((load_has_work || load_has_obl)
                        && (mid.provenance.has_any_obligations()
                            || (load_has_obl && !mid.provenance.work.is_empty())))
                {
                    safe = false;
                    break;
                }
                if mid.operands.iter().any(|o| {
                    matches!(
                        o.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && o.virtual_register == base
                }) {
                    safe = false;
                    break;
                }
            }
            let Some(use_idx) = target_use.filter(|_| safe) else {
                continue;
            };

            let dummy_vreg = VirtualRegisterId(0);
            #[allow(clippy::wildcard_enum_match_arm)]
            // Targeted constant-index folding recognizer; other instructions are skipped.
            let replacement = match block.instructions[use_idx].kind {
                SelectedInstructionKind::CompareI64 if width == 8 => {
                    if let (Some((key, row)), [op0, op1]) =
                        (cmp_mem_row, block.instructions[use_idx].operands.as_slice())
                    {
                        let r0 = op0.virtual_register;
                        let r1 = op1.virtual_register;
                        if r0 == loaded && r1 != loaded {
                            Some((
                                SelectedInstructionKind::CompareMemI64 {
                                    byte_offset: disp,
                                    mem_on_left: true,
                                },
                                key,
                                row,
                                [r1, base, dummy_vreg],
                                2usize,
                            ))
                        } else if r1 == loaded && r0 != loaded {
                            Some((
                                SelectedInstructionKind::CompareMemI64 {
                                    byte_offset: disp,
                                    mem_on_left: false,
                                },
                                key,
                                row,
                                [r0, base, dummy_vreg],
                                2usize,
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::CompareI64Immediate { immediate } => {
                    if let Some((key, row)) = cmp_mem_imm_row {
                        if width == 8 {
                            let fits_i32 = match immediate {
                                IntegerValue::Signed(v) => i32::try_from(v).is_ok(),
                                IntegerValue::Unsigned(v) => i32::try_from(v).is_ok(),
                            };
                            fits_i32.then_some((
                                SelectedInstructionKind::CompareMemI64Immediate {
                                    immediate,
                                    byte_offset: disp,
                                    byte_size: 8,
                                },
                                key,
                                row,
                                [base, dummy_vreg, dummy_vreg],
                                1usize,
                            ))
                        } else {
                            // `Load8` zero-extends to 64 bits: folding into 8-bit `cmp [mem], imm8`
                            // preserves ZF and unsigned CF iff imm fits `u8` and all flag consumers
                            // before the next flag kill only observe unsigned/equality conditions.
                            let fits_u8 = integer_value_to_u64(immediate).is_some_and(|v| v <= 255);
                            let mut unsigned_or_eq_only = fits_u8;
                            if unsigned_or_eq_only {
                                let mut killed = false;
                                for (k_idx, after) in
                                    block.instructions.iter().enumerate().skip(use_idx + 1)
                                {
                                    if removed[k_idx] {
                                        continue;
                                    }
                                    if touches_flags(&after.implicit_uses)
                                        && !matches!(
                                            after.kind,
                                            SelectedInstructionKind::MaterializeBooleanEqual
                                                | SelectedInstructionKind::MaterializeBooleanNotEqual
                                                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                                                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                                        )
                                    {
                                        unsigned_or_eq_only = false;
                                        break;
                                    }
                                    if touches_flags(&after.implicit_defs)
                                        || touches_flags(&after.clobbers)
                                    {
                                        killed = true;
                                        break;
                                    }
                                }
                                if unsigned_or_eq_only && !killed {
                                    unsigned_or_eq_only = matches!(
                                        terminator_instruction(&block.terminator).kind,
                                        SelectedInstructionKind::ConditionalBranchZero
                                            | SelectedInstructionKind::ConditionalBranchNonZero
                                            | SelectedInstructionKind::ConditionalBranchU64LessThan
                                            | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                                            | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
                                            | SelectedInstructionKind::ConditionalBranchU64GreaterThan
                                    ) && super::strength_reduce::flags_dead_into_successors(
                                        &block.terminator,
                                        &flags_live_on_entry,
                                    );
                                }
                            }
                            unsigned_or_eq_only.then_some((
                                SelectedInstructionKind::CompareMemI64Immediate {
                                    immediate,
                                    byte_offset: disp,
                                    byte_size: 1,
                                },
                                key,
                                row,
                                [base, dummy_vreg, dummy_vreg],
                                1usize,
                            ))
                        }
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::WrappingAddI64
                | SelectedInstructionKind::ExactAddI64 { .. }
                    if width == 8 =>
                {
                    // `AddMemI64` clobbers RFLAGS, so only fuse when RFLAGS is provably dead.
                    let mut flags_live_into_reader = false;
                    let mut flags_dead = false;
                    for (k_idx, after) in block.instructions.iter().enumerate().skip(use_idx + 1) {
                        if removed[k_idx] {
                            continue;
                        }
                        if touches_flags(&after.implicit_uses) {
                            flags_live_into_reader = true;
                            break;
                        }
                        if touches_flags(&after.implicit_defs) || touches_flags(&after.clobbers) {
                            flags_dead = true;
                            break;
                        }
                    }
                    if !flags_live_into_reader
                        && !flags_dead
                        && !touches_flags(&terminator_instruction(&block.terminator).implicit_uses)
                    {
                        flags_dead = matches!(block.terminator, SelectedTerminator::Return { .. });
                    }
                    if flags_dead
                        && let (Some((key, row)), [op0, op1, op2]) =
                            (add_mem_row, block.instructions[use_idx].operands.as_slice())
                    {
                        let r0 = op0.virtual_register;
                        let r1 = op1.virtual_register;
                        let dst = op2.virtual_register;
                        if r0 == loaded && r1 != loaded {
                            Some((
                                SelectedInstructionKind::AddMemI64 { byte_offset: disp },
                                key,
                                row,
                                [r1, base, dst],
                                3usize,
                            ))
                        } else if r1 == loaded && r0 != loaded {
                            Some((
                                SelectedInstructionKind::AddMemI64 { byte_offset: disp },
                                key,
                                row,
                                [r0, base, dst],
                                3usize,
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };

            if let Some((new_kind, new_key, new_row, new_vregs, new_vreg_count)) = replacement
                && block.instructions[use_idx]
                    .implicit_defs
                    .iter()
                    .all(|u| new_row.implicit_defs.contains(u))
            {
                let mut merged_prov = block.instructions[use_idx].provenance.clone();
                cleanup::merge_provenance_into(
                    &mut merged_prov,
                    block.instructions[load_idx].provenance.clone(),
                );
                if merged_prov.work_settles_only_claimed_sites() {
                    let load_id = block.instructions[load_idx].id;
                    let _ = std::mem::take(&mut block.instructions[load_idx].provenance);
                    removed[load_idx] = true;
                    block_removed = true;
                    let consumer = &mut block.instructions[use_idx];
                    consumer.kind = new_kind;
                    consumer.constraint = new_key;
                    consumer.operands = make_operands(new_row, &new_vregs[..new_vreg_count]);
                    consumer.implicit_uses.clone_from(&new_row.implicit_uses);
                    consumer.implicit_defs.clone_from(&new_row.implicit_defs);
                    consumer.clobbers.clone_from(&new_row.clobbers);
                    consumer.provenance = merged_prov;
                    on_mem_remap(load_id, consumer.id);
                    changed = true;
                }
            }
        }

        if block_removed {
            let mut idx = 0usize;
            block.instructions.retain(|_| {
                let keep = !removed[idx];
                idx += 1;
                keep
            });
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ValueId,
    };
    use target::NativeTarget;

    #[test]
    fn fold_x86_scalar_memory_alu_respects_cross_block_flags_spills_and_settlements() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let flags_units = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units
            .clone();

        let make_func = |succ_reads_flags: bool, spill_loaded: bool, with_settlement: bool| {
            let succ_insts = if succ_reads_flags {
                vec![SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::MaterializeBooleanI64LessThan,
                    constraint: keys.materialize_boolean,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: flags_units.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                }]
            } else {
                vec![]
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: if spill_loaded {
                        vec![SelectedLocalStorageSlot {
                            id: LocalStorageSlotId::Spill {
                                register: VirtualRegisterId(1),
                            },
                            byte_size: 8,
                            alignment: 8,
                        }]
                    } else {
                        vec![]
                    },
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: if with_settlement {
                        vec![SelectedBoundarySettlement {
                            block: SelectedBlockId(0),
                            instruction_index: 2,
                            settlement:
                                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                                    edge: EdgeId::new(1).unwrap(),
                                    execution:
                                        target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                            target_vocabulary::CompilerBuiltinExecution::ZeroedRun,
                                        ),
                                    boundary: semantic_vocabulary::BoundaryMachineId::new(1)
                                        .unwrap(),
                                    source: ValueId::new(1).unwrap(),
                                },
                        }]
                    } else {
                        vec![]
                    },
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(10),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![
                            SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::Load8 { byte_offset: 0 },
                                constraint: keys.load8.unwrap(),
                                operands: vec![
                                    SelectedOperand {
                                        operand: 0,
                                        virtual_register: VirtualRegisterId(0),
                                        access: RegisterOperandAccess::Use,
                                        class: gpr,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    },
                                    SelectedOperand {
                                        operand: 1,
                                        virtual_register: VirtualRegisterId(1),
                                        access: RegisterOperandAccess::Def,
                                        class: gpr,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    },
                                ],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::CompareI64Immediate {
                                    immediate: IntegerValue::Unsigned(5),
                                },
                                constraint: keys.compare_i64_immediate,
                                operands: vec![SelectedOperand {
                                    operand: 0,
                                    virtual_register: VirtualRegisterId(1),
                                    access: RegisterOperandAccess::Use,
                                    class: gpr,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                }],
                                implicit_uses: vec![],
                                implicit_defs: flags_units.clone(),
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                        ],
                        terminator: SelectedTerminator::ConditionalBranchZero {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::ConditionalBranchZero,
                                constraint: keys.conditional_branch,
                                operands: vec![],
                                implicit_uses: flags_units.clone(),
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_zero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: vec![],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                            when_nonzero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: vec![],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: succ_insts,
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(11),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: vec![],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(12),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: vec![],
                                implicit_uses: vec![],
                                implicit_defs: vec![],
                                clobbers: vec![],
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

        let mut cross_block_flags = make_func(true, false, false);
        assert!(
            !fold_x86_scalar_memory_alu_operands(
                &mut cross_block_flags,
                &env,
                &keys,
                |_| false,
                |_, _| {},
            ),
            "must not narrow 64-bit Load8+CompareI64Immediate when a successor reads RFLAGS"
        );

        let mut spill_ref = make_func(false, true, false);
        assert!(
            !fold_x86_scalar_memory_alu_operands(&mut spill_ref, &env, &keys, |_| false, |_, _| {},),
            "must not fold Load8 whose result is referenced by a spill slot"
        );

        let mut settled = make_func(false, false, true);
        assert!(
            !fold_x86_scalar_memory_alu_operands(&mut settled, &env, &keys, |_| false, |_, _| {},),
            "must not fold inside a block with boundary settlements"
        );

        let mut plain = make_func(false, false, false);
        assert!(
            fold_x86_scalar_memory_alu_operands(&mut plain, &env, &keys, |_| false, |_, _| {}),
            "should fold Load8+CompareI64Immediate when flags are dead into successors"
        );
        assert_eq!(plain.blocks[0].instructions.len(), 1);
        assert_eq!(
            plain.blocks[0].instructions[0].kind,
            SelectedInstructionKind::CompareMemI64Immediate {
                immediate: IntegerValue::Unsigned(5),
                byte_offset: 0,
                byte_size: 1,
            }
        );
    }

    #[test]
    fn fold_load_store_addressing_modes_respects_cross_block_live_flags_and_protected_sext_loads() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let flags_units = env
            .constraint(keys.compare_i64)
            .unwrap()
            .implicit_defs
            .clone();
        let frame_address_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let local_slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };

        let make_cross_block_flags_fn = |succ_reads_flags: bool| {
            let v_arg = VirtualRegisterId(0);
            let v_ptr = VirtualRegisterId(1);
            let v_loaded = VirtualRegisterId(2);
            let v_bool = VirtualRegisterId(3);
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(local_slot),
                            byte_offset: 0,
                        },
                        constraint: frame_address_key,
                        operands: make_operands(
                            env.constraint(frame_address_key).unwrap(),
                            &[v_ptr],
                        ),
                        implicit_uses: env
                            .constraint(frame_address_key)
                            .unwrap()
                            .implicit_uses
                            .clone(),
                        implicit_defs: vec![],
                        clobbers: env.constraint(frame_address_key).unwrap().clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: make_operands(
                            env.constraint(keys.compare_i64_zero).unwrap(),
                            &[v_arg],
                        ),
                        implicit_uses: vec![],
                        implicit_defs: flags_units.clone(),
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                        constraint: load64_key,
                        operands: make_operands(
                            env.constraint(load64_key).unwrap(),
                            &[v_ptr, v_loaded],
                        ),
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            };
            let b1_insts = if succ_reads_flags {
                vec![SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::MaterializeBooleanEqual,
                    constraint: keys.materialize_boolean,
                    operands: make_operands(
                        env.constraint(keys.materialize_boolean).unwrap(),
                        &[v_bool],
                    ),
                    implicit_uses: flags_units.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                }]
            } else {
                vec![]
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: b1_insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: local_slot,
                        byte_size: 8,
                        alignment: 8,
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_arg,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_ptr,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_loaded,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_bool,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(5),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1].into(),
            }
        };

        // 1a. Live flags in successor block must prevent folding Load64 -> Load64Frame on x86-64.
        let mut func_live = make_cross_block_flags_fn(true);
        assert!(
            !fold_load_store_addressing_modes(&mut func_live, &env, &keys, gpr, |_| false),
            "must not fold Load64 into flag-clobbering Load64Frame when successor reads flags"
        );
        assert!(matches!(
            func_live.blocks[0].instructions[2].kind,
            SelectedInstructionKind::Load64 { byte_offset: 0 }
        ));

        // 1b. Dead flags in successor allow folding Load64 -> Load64Frame.
        let mut func_dead = make_cross_block_flags_fn(false);
        assert!(
            fold_load_store_addressing_modes(&mut func_dead, &env, &keys, gpr, |_| false),
            "should fold Load64 into Load64Frame when flags are dead in successor"
        );
        assert!(matches!(
            func_dead.blocks[0].instructions[2].kind,
            SelectedInstructionKind::Load64Frame { byte_offset: 0, .. }
        ));

        // 2. Protected StructuralObservation indexed load must not be upgraded into signed LoadIndexed.
        let load8_indexed_key = keys.load8_indexed.unwrap();
        let make_sext_fn = |structural_obs: bool| {
            let v_base = VirtualRegisterId(0);
            let v_idx = VirtualRegisterId(1);
            let v_raw = VirtualRegisterId(2);
            let v_sext = VirtualRegisterId(3);
            let raw_origin = if structural_obs {
                VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(1),
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 2,
                }
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_base,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_idx,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(3).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_raw,
                            class: gpr,
                            scalar_type: ty,
                            origin: raw_origin,
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_sext,
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Load8Indexed,
                            constraint: load8_indexed_key,
                            operands: make_operands(
                                env.constraint(load8_indexed_key).unwrap(),
                                &[v_base, v_idx, v_raw],
                            ),
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::SignExtendI8,
                            constraint: keys.extend_integer_word,
                            operands: make_operands(
                                env.constraint(keys.extend_integer_word).unwrap(),
                                &[v_raw, v_sext],
                            ),
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: env
                                .constraint(keys.extend_integer_word)
                                .unwrap()
                                .clobbers
                                .clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut func_obs = make_sext_fn(true);
        assert!(
            !fold_load_store_addressing_modes(&mut func_obs, &env, &keys, gpr, |_| false),
            "must not upgrade protected StructuralObservation Load8Indexed into signed LoadIndexed"
        );
        assert_eq!(
            func_obs.blocks[0].instructions[0].kind,
            SelectedInstructionKind::Load8Indexed
        );

        let mut func_plain = make_sext_fn(false);
        assert!(
            fold_load_store_addressing_modes(&mut func_plain, &env, &keys, gpr, |_| false),
            "should upgrade unprotected Load8Indexed + SignExtendI8 into signed LoadIndexed"
        );
        assert!(matches!(
            func_plain.blocks[0].instructions[0].kind,
            SelectedInstructionKind::LoadIndexed {
                byte_size: 1,
                signed: true,
                ..
            }
        ));
        assert_eq!(
            func_plain.blocks[0].instructions[1].kind,
            SelectedInstructionKind::CopyI64
        );
    }

    #[test]
    fn fold_x86_scalar_memory_alu_guards_inlined_obligations_edges_and_unclaimed_work() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use semantic_vocabulary::{ObligationId, OperationId};

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let gpr = load64_row.operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let op1 = OperationId::new(1).unwrap();
        let op2 = OperationId::new(2).unwrap();
        let mut claimed_work = SelectedInstructionProvenance::default();
        claimed_work.operations.push(op1);
        claimed_work.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 1,
        });
        let mut mid_work = SelectedInstructionProvenance::default();
        mid_work.operations.push(op2);
        mid_work.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op2),
            units: 1,
        });
        let mut inlined_obl = SelectedInstructionProvenance::default();
        inlined_obl
            .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());

        let build = |load_prov: SelectedInstructionProvenance,
                     mid_prov: SelectedInstructionProvenance| {
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: (0..4)
                        .map(|id| VirtualRegister {
                            id: VirtualRegisterId(id),
                            class: gpr,
                            scalar_type: ty,
                            origin: if id < 2 {
                                VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                                    parameter_index: id as usize,
                                }
                            } else {
                                VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(id + 20),
                                    operand: 0,
                                }
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        })
                        .collect(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                            constraint: load64_key,
                            operands: make_operands(
                                load64_row,
                                &[VirtualRegisterId(0), VirtualRegisterId(2)],
                            ),
                            implicit_uses: load64_row.implicit_uses.clone(),
                            implicit_defs: load64_row.implicit_defs.clone(),
                            clobbers: load64_row.clobbers.clone(),
                            provenance: load_prov,
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(
                                add_row,
                                &[
                                    VirtualRegisterId(1),
                                    VirtualRegisterId(1),
                                    VirtualRegisterId(3),
                                ],
                            ),
                            implicit_uses: add_row.implicit_uses.clone(),
                            implicit_defs: add_row.implicit_defs.clone(),
                            clobbers: add_row.clobbers.clone(),
                            provenance: mid_prov,
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::CompareI64,
                            constraint: keys.compare_i64,
                            operands: make_operands(
                                cmp_row,
                                &[VirtualRegisterId(2), VirtualRegisterId(1)],
                            ),
                            implicit_uses: cmp_row.implicit_uses.clone(),
                            implicit_defs: cmp_row.implicit_defs.clone(),
                            clobbers: cmp_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Vec::new(),
                            implicit_uses: Vec::new(),
                            implicit_defs: Vec::new(),
                            clobbers: Vec::new(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        // Positive baseline: claimed work on Load64 folds across clean WrappingAddI64 into CompareMemI64.
        let mut ok_fn = build(
            claimed_work.clone(),
            SelectedInstructionProvenance::default(),
        );
        assert!(
            fold_x86_scalar_memory_alu_operands(&mut ok_fn, &env, &keys, |_| false, |_, _| {}),
            "clean work-bearing Load64 should fold into CompareMemI64"
        );
        assert!(matches!(
            ok_fn.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::CompareMemI64 { .. }
        ));

        // Negative 1: work-bearing Load64 must not fold across intervening inlined_obligations.
        let mut mid_obl_fn = build(claimed_work.clone(), inlined_obl.clone());
        assert!(
            !fold_x86_scalar_memory_alu_operands(
                &mut mid_obl_fn,
                &env,
                &keys,
                |_| false,
                |_, _| {}
            ),
            "work-bearing Load64 must not cross intervening inlined_obligations"
        );

        // Negative 2: Load64 carrying inlined_obligations must not cross intervening work.
        let mut load_obl_fn = build(inlined_obl, mid_work);
        assert!(
            !fold_x86_scalar_memory_alu_operands(
                &mut load_obl_fn,
                &env,
                &keys,
                |_| false,
                |_, _| {}
            ),
            "obligation-bearing Load64 must not cross intervening work"
        );

        // Negative 3: Load64 with unclaimed work settlement site must not merge into consumer.
        let mut unclaimed_work = SelectedInstructionProvenance::default();
        unclaimed_work.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 1,
        });
        let mut unclaimed_fn = build(unclaimed_work, SelectedInstructionProvenance::default());
        assert!(
            !fold_x86_scalar_memory_alu_operands(
                &mut unclaimed_fn,
                &env,
                &keys,
                |_| false,
                |_, _| {}
            ),
            "Load64 with unclaimed work site must not fold"
        );

        // Negative 4: Load64 with non-empty provenance.edges must not sink.
        let mut edge_prov = SelectedInstructionProvenance::default();
        edge_prov.edges.push(EdgeId::new(7).unwrap());
        let mut edge_fn = build(edge_prov, SelectedInstructionProvenance::default());
        assert!(
            !fold_x86_scalar_memory_alu_operands(&mut edge_fn, &env, &keys, |_| false, |_, _| {}),
            "Load64 with edge provenance must not sink across instructions"
        );

        // Negative 5: consumer carrying an early_clobber operand must not fold.
        let mut ec_consumer_fn = build(
            SelectedInstructionProvenance::default(),
            SelectedInstructionProvenance::default(),
        );
        ec_consumer_fn.blocks[0]
            .instructions
            .last_mut()
            .unwrap()
            .operands[0]
            .early_clobber = true;
        assert!(
            !fold_x86_scalar_memory_alu_operands(
                &mut ec_consumer_fn,
                &env,
                &keys,
                |_| false,
                |_, _| {}
            ),
            "consumer carrying an early_clobber operand must not fold Load64 into CompareMemI64"
        );
    }
}
