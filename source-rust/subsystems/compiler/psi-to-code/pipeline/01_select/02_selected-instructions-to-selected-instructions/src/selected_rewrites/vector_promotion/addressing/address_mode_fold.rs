// Folds frame, displacement, shifted-index, common-base, sign-extended indexed-load, and
// x86-64 memory-source ALU addressing modes directly into selected loads and stores.

use super::*;
use crate::selected_rewrites::address_and_load_rewrites::address_fold::admission::fold_displacement;
use selected_instructions::scratch::{StampMap, StampSet};

/// A definition kills expressions that name the register as a result or input.
/// Check those versions at the point of use instead of walking every live
/// expression on each write. Only registers producing this kind need payloads.
struct LocalExpressions<Value> {
    indices: StampMap<usize>,
    rows: Vec<(usize, Value)>,
}

impl<Value> Default for LocalExpressions<Value> {
    fn default() -> Self {
        Self {
            indices: StampMap::new(),
            rows: Vec::new(),
        }
    }
}

impl<Value: Copy> LocalExpressions<Value> {
    fn clear(&mut self) {
        self.indices.clear();
        self.rows.clear();
    }

    fn insert(&mut self, destination: VirtualRegisterId, position: usize, value: Value) {
        self.indices.insert(destination.0, self.rows.len());
        self.rows.push((position, value));
    }

    fn get<const INPUTS: usize>(
        &self,
        destination: VirtualRegisterId,
        definitions: &StampMap<usize>,
        inputs: impl FnOnce(Value) -> [VirtualRegisterId; INPUTS],
    ) -> Option<&Value> {
        let (position, value) = &self.rows[*self.indices.get(destination.0)?];
        let overwritten = |register: VirtualRegisterId| {
            definitions
                .get(register.0)
                .is_some_and(|latest| latest > position)
        };
        if overwritten(destination) || inputs(*value).into_iter().any(overwritten) {
            return None;
        }
        Some(value)
    }
}

#[test]
fn block_local_expression_tracks_both_inputs_and_result() {
    let base = VirtualRegisterId(2);
    let index = VirtualRegisterId(u32::MAX);
    let destination = VirtualRegisterId(7);
    let mut definitions = StampMap::new();
    let mut sums = LocalExpressions::default();
    for changed in [base, index, destination] {
        definitions.clear();
        sums.clear();
        let lookup = |sums: &LocalExpressions<_>, definitions: &StampMap<_>| {
            sums.get(destination, definitions, |(base, index)| [base, index])
                .copied()
        };
        assert_eq!(lookup(&sums, &definitions), None);
        definitions.insert(destination.0, 1);
        sums.insert(destination, 1, (base, index));
        definitions.insert(10, 2);
        assert_eq!(lookup(&sums, &definitions), Some((base, index)));
        definitions.insert(changed.0, 3);
        assert_eq!(lookup(&sums, &definitions), None);
        sums.insert(destination, 4, (index, base));
        assert_eq!(lookup(&sums, &definitions), Some((index, base)));
    }
}

/// Compact sorted vector map with O(1) in-order append and binary search.
struct SortedFlatMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for SortedFlatMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> SortedFlatMap<K, V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
    }

    fn push_raw(&mut self, key: K, value: V) {
        self.entries.push((key, value));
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

    fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    fn sort_and_dedup(&mut self) {
        if self.entries.len() > 1 {
            if !self.entries.is_sorted_by(|(a, _), (b, _)| a <= b) {
                self.entries.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
            }
            self.entries.dedup_by(|(a, _), (b, _)| a == b);
        }
    }

    fn finish_slots(&mut self) {
        if !self
            .entries
            .is_sorted_by(|(left, _), (right, _)| left < right)
        {
            // Stable sorting in reverse insertion order keeps the latest value.
            self.entries.reverse();
            self.entries
                .sort_by(|(left, _), (right, _)| left.cmp(right));
            self.entries.dedup_by(|(left, _), (right, _)| left == right);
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
#[derive(Default)]
pub(super) struct AddressFoldScratch {
    flags: crate::selected_rewrites::vector_promotion::strength_reduce::FlagLivenessScratch,
    common_base: common_base::CommonBaseScratch,
    settled_blocks: StampSet,
    use_counts: StampMap<usize>,
    origins: selected_instructions::compaction::OriginInstructionIndex,
    foreign_operations: ScratchArena<semantic_vocabulary::OperationId>,
    removed: ScratchArena<bool>,
    protected_foreign_places: ScratchArena<semantic_vocabulary::PlaceId>,
    new_vregs: ScratchArena<VirtualRegister>,
    global_copies: ScratchArena<(VirtualRegisterId, VirtualRegisterId)>,
    live_implicit_overflow: ScratchArena<(usize, register_model::RegisterUnitId)>,
    live_overflow_scratch: ScratchArena<register_model::RegisterUnitId>,

    local_slot_info: SortedFlatMap<LocalStorageSlotId, (u32, u16)>,
    outgoing_slot_info: SortedFlatMap<selected_instructions::OutgoingArgumentSlotId, (u32, u16)>,
    protected_foreign_sites: SortedFlatMap<semantic_vocabulary::InvocationSite, ()>,
    protected_address_op_slots:
        SortedFlatMap<(semantic_vocabulary::OperationId, LocalStorageSlotId), ()>,
    protected_block_address_insts: StampSet,
    protected_structural_obs_insts: StampSet,
    protected_abi_transport_vregs: StampSet,
    global_frame_addr: StampMap<(FrameStorageSlotId, u32)>,
    global_incoming_addr: StampMap<(FrameStorageSlotId, u32)>,
    global_addr_off: StampMap<(VirtualRegisterId, u32)>,
    global_exact_add_imm: StampMap<(VirtualRegisterId, i64)>,
    global_shift_left: StampMap<(VirtualRegisterId, u8)>,
    global_add_pair: StampMap<(VirtualRegisterId, VirtualRegisterId)>,
    global_shifted_add: StampMap<(VirtualRegisterId, VirtualRegisterId, u8)>,
    aarch64_pair_mate_mask: StampMap<u8>,
    keep_aarch64_outgoing_ptr: StampSet,
    local_frame_addr: StampMap<(FrameStorageSlotId, u32)>,
    local_incoming_addr: StampMap<(FrameStorageSlotId, u32)>,
    local_definitions: StampMap<usize>,
    local_addr_off: LocalExpressions<(VirtualRegisterId, u32)>,
    local_exact_add_imm: LocalExpressions<(VirtualRegisterId, i64)>,
    local_shift_left: LocalExpressions<(VirtualRegisterId, u8)>,
    local_add_pair: LocalExpressions<(VirtualRegisterId, VirtualRegisterId)>,
    local_shifted_add: LocalExpressions<(VirtualRegisterId, VirtualRegisterId, u8)>,
    live_implicit_after_bits: StampMap<u128>,
    bad_vregs: StampSet,
    sext_width: StampMap<u8>,
    upgraded: StampSet,
}

impl AddressFoldScratch {
    pub(super) fn fold_load_store_addressing_modes(
        &mut self,
        function: &mut SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        gpr64_class: RegisterClassId,
        is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
        allow_address_offset_fold: bool,
    ) -> bool {
        fold_addressing_modes(
            function,
            environment,
            keys,
            gpr64_class,
            is_multi_def,
            allow_address_offset_fold,
            self,
        )
    }
}

#[cfg(test)]
pub(super) fn fold_load_store_addressing_modes(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    AddressFoldScratch::default().fold_load_store_addressing_modes(
        function,
        environment,
        keys,
        gpr64_class,
        &is_multi_def,
        true,
    )
}

fn fold_addressing_modes(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    allow_address_offset_fold: bool,
    scratch: &mut AddressFoldScratch,
) -> bool {
    let arch = environment.physical().model().architecture;
    let is_aarch64 = arch == target::Architecture::Aarch64;
    let is_x86_64 = arch == target::Architecture::X86_64;

    let local_slot_info = &mut scratch.local_slot_info;
    local_slot_info.clear();
    for storage_slot in &function.local_storage_slots {
        local_slot_info.push_raw(
            storage_slot.id,
            (storage_slot.byte_size, storage_slot.alignment),
        );
    }
    local_slot_info.finish_slots();
    let outgoing_slot_info = &mut scratch.outgoing_slot_info;
    outgoing_slot_info.clear();
    for storage_slot in &function.outgoing_arguments {
        outgoing_slot_info.push_raw(
            storage_slot.id,
            (storage_slot.byte_size, storage_slot.alignment),
        );
    }
    outgoing_slot_info.finish_slots();
    let protected_foreign_sites = &mut scratch.protected_foreign_sites;
    protected_foreign_sites.clear();
    let protected_foreign_ops = scratch.foreign_operations.reset();
    let protected_foreign_places = scratch.protected_foreign_places.reset();
    if !function.normalized_foreign_calls.is_empty() {
        for call in &function.normalized_foreign_calls {
            protected_foreign_sites.push_raw(call.invocation_site, ());
            if let Some(home) = call.call.result.structural_home() {
                protected_foreign_places.push(home.place());
            }
        }
        protected_foreign_sites.sort_and_dedup();
        // Protect instructions belonging to NormalizedForeignCall operations
        // (including pinned scalar-argument producers).
        cleanup::collect_protected_foreign_ops_into(function, protected_foreign_ops);
        if protected_foreign_places.len() > 1 {
            if !protected_foreign_places.is_sorted() {
                protected_foreign_places.sort_unstable();
            }
            protected_foreign_places.dedup();
        }
    }

    // Protect primitive-local establishment pairs referenced by `SelectedMemoryAccessRole::AddressLocal`.
    let has_calls = !function.calls.is_empty();
    let protected_address_op_slots = &mut scratch.protected_address_op_slots;
    protected_address_op_slots.clear();
    let protected_block_address_insts = &mut scratch.protected_block_address_insts;
    protected_block_address_insts.clear();
    if has_calls {
        for ma in &function.memory_accesses {
            if ma.byte_offset != 0 {
                continue;
            }
            if let SelectedMemoryAccessRole::AddressLocal { slot } = ma.role {
                use selected_instructions::SelectedMemoryAccessOrigin;
                if let SelectedMemoryAccessOrigin::Operation(operation) = ma.origin {
                    protected_address_op_slots.push_raw((operation, slot), ());
                } else if let SelectedMemoryAccessOrigin::Block(_) = ma.origin {
                    protected_block_address_insts.insert(ma.instruction.0);
                }
            }
        }
    }
    protected_address_op_slots.sort_and_dedup();

    // Protect `StructuralObservation` loads (`liveness::edge_values::case_payload`
    // requires signed case-payload observation loads in `EdgeTransfer` blocks to
    // remain 2-operand `Load8`/`Load16`/`Load32`) and foreign-call `AbiTransport`
    // registers (foreign-call result capture in frame planning requires exact
    // `FrameAddress` + `Store` sequences) in one pass over `virtual_registers`.
    let protected_structural_obs_insts = &mut scratch.protected_structural_obs_insts;
    let protected_abi_transport_vregs = &mut scratch.protected_abi_transport_vregs;
    protected_structural_obs_insts.clear();
    protected_abi_transport_vregs.clear();
    let has_protected_foreign_places = !protected_foreign_places.is_empty();
    let mut highest_register = 0u32;
    for virtual_register in &function.virtual_registers {
        highest_register = highest_register.max(virtual_register.id.0);
        match virtual_register.origin {
            VirtualRegisterOrigin::StructuralObservation { instruction, .. } => {
                protected_structural_obs_insts.insert(instruction.0);
            }
            VirtualRegisterOrigin::AbiTransport { place, .. }
                if has_protected_foreign_places
                    && protected_foreign_places.binary_search(&place).is_ok() =>
            {
                protected_abi_transport_vregs.insert(virtual_register.id.0);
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
        if protected_block_address_insts.contains(inst.id.0) {
            return true;
        }
        let FrameStorageSlotId::Local(local) = slot else {
            return false;
        };
        inst.provenance
            .operations_slice()
            .last()
            .is_some_and(|&address_operation| {
                protected_address_op_slots.contains_key(&(address_operation, local))
            })
    };
    let can_fold = |inst: &SelectedInstruction| {
        (protected_foreign_ops.is_empty()
            || !inst
                .provenance
                .operations_slice()
                .iter()
                .any(|foreign_operation| {
                    protected_foreign_ops
                        .binary_search(foreign_operation)
                        .is_ok()
                }))
            && !protected_structural_obs_insts.contains(inst.id.0)
            && !inst.operands.iter().any(|operand| {
                operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
                    || protected_abi_transport_vregs.contains(operand.virtual_register.0)
            })
    };

    let mut next_vreg_id = highest_register.saturating_add(1);
    let new_vregs = scratch.new_vregs.reset();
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
    let global_frame_addr = &mut scratch.global_frame_addr;
    let global_incoming_addr = &mut scratch.global_incoming_addr;
    let global_addr_off = &mut scratch.global_addr_off;
    let global_exact_add_imm = &mut scratch.global_exact_add_imm;
    let global_shift_left = &mut scratch.global_shift_left;
    let global_add_pair = &mut scratch.global_add_pair;
    let global_shifted_add = &mut scratch.global_shifted_add;
    let global_copies = scratch.global_copies.reset();
    let aarch64_pair_mate_mask = &mut scratch.aarch64_pair_mate_mask;
    let keep_aarch64_outgoing_ptr = &mut scratch.keep_aarch64_outgoing_ptr;

    // Hoisted local per-block maps (cleared per block without releasing capacity).
    let local_frame_addr = &mut scratch.local_frame_addr;
    let local_incoming_addr = &mut scratch.local_incoming_addr;
    let local_definitions = &mut scratch.local_definitions;
    let local_addr_off = &mut scratch.local_addr_off;
    let local_exact_add_imm = &mut scratch.local_exact_add_imm;
    let local_shift_left = &mut scratch.local_shift_left;
    let local_add_pair = &mut scratch.local_add_pair;
    let local_shifted_add = &mut scratch.local_shifted_add;
    // Hoisted per-block implicit register-unit liveness map (O(1) stamp clear per block).
    let live_implicit_after_bits = &mut scratch.live_implicit_after_bits;

    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);

    for _pass in 0..3 {
        let mut pass_changed = false;
        let flags_live_on_entry = scratch.flags.compute(&function.blocks, flag_units);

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
                // Pre-scan collects only address/copy/shift producers; other instructions do not seed address-mode folding.
                if let SelectedInstructionKind::FrameAddress { slot, byte_offset } = inst.kind
                    && inst.operands.len() == 1
                    && match slot.expand() {
                        FrameStorageSlotId::Local(_) => true,
                        FrameStorageSlotId::Incoming { .. } => byte_offset == 0,
                        FrameStorageSlotId::Outgoing(out) => {
                            !protected_foreign_sites.contains_key(&out.invocation_site)
                        }
                        FrameStorageSlotId::ActivationBase => false,
                    }
                {
                    let destination_register = inst.operands[0].virtual_register;
                    if !is_multi_def(destination_register) {
                        global_frame_addr
                            .insert(destination_register.0, (slot.expand(), byte_offset));
                    }
                } else if let SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } = inst.kind
                    && let slot @ FrameStorageSlotId::Incoming { .. } = packed_slot.expand()
                    && is_x86_64
                    && inst.operands.len() == 1
                {
                    let destination_register = inst.operands[0].virtual_register;
                    if !is_multi_def(destination_register) {
                        global_incoming_addr.insert(destination_register.0, (slot, byte_offset));
                    }
                } else if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if base != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(base)
                    {
                        global_addr_off.insert(destination_register.0, (base, byte_offset));
                    }
                } else if let SelectedInstructionKind::WrappingAddI64Immediate { offset } =
                    inst.kind
                    && (is_x86_64 || is_aarch64)
                    && offset >= 0
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if base != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(base)
                    {
                        global_addr_off.insert(destination_register.0, (base, offset as u32));
                    }
                } else if let SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } =
                    inst.kind
                    && is_x86_64
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let delta = match immediate.into_integer_value() {
                        IntegerValue::Unsigned(immediate_value) => {
                            i32::try_from(immediate_value).ok().map(i64::from)
                        }
                        IntegerValue::Signed(immediate_value) => {
                            i32::try_from(immediate_value).ok().map(i64::from)
                        }
                    };
                    if let Some(d) = delta
                        && base != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(base)
                    {
                        global_exact_add_imm.insert(destination_register.0, (base, d));
                    }
                } else if let SelectedInstructionKind::ExactSubtractI64Immediate {
                    immediate, ..
                } = inst.kind
                    && is_x86_64
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let delta = match immediate.into_integer_value() {
                        IntegerValue::Unsigned(immediate_value) => i32::try_from(immediate_value)
                            .ok()
                            .map(|signed_immediate| -i64::from(signed_immediate)),
                        IntegerValue::Signed(immediate_value) => i32::try_from(immediate_value)
                            .ok()
                            .and_then(|signed_immediate| i64::from(signed_immediate).checked_neg()),
                    };
                    if let Some(d) = delta
                        && base != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(base)
                    {
                        global_exact_add_imm.insert(destination_register.0, (base, d));
                    }
                } else if let SelectedInstructionKind::ShiftLeftI64Immediate { shift } = inst.kind
                    && inst.operands.len() == 2
                    && matches!(shift, 1..=4)
                {
                    let source_register = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if source_register != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(source_register)
                    {
                        global_shift_left.insert(destination_register.0, (source_register, shift));
                    }
                } else if let SelectedInstructionKind::WrappingAddI64
                | SelectedInstructionKind::ExactAddI64 { .. }
                | SelectedInstructionKind::ByteViewAddress = inst.kind
                    && inst.operands.len() == 3
                {
                    let left_register = inst.operands[0].virtual_register;
                    let right_register = inst.operands[1].virtual_register;
                    let destination_register = inst.operands[2].virtual_register;
                    if left_register != destination_register
                        && right_register != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(left_register)
                        && !is_multi_def(right_register)
                    {
                        global_add_pair
                            .insert(destination_register.0, (left_register, right_register));
                    }
                } else if let SelectedInstructionKind::AddShiftedLeftI64 { shift }
                | SelectedInstructionKind::ShiftedAluI64 {
                    op: selected_instructions::ShiftedAluOp::Add,
                    shift_kind: selected_instructions::ShiftDirection::Left,
                    shift,
                } = inst.kind
                    && inst.operands.len() == 3
                    && shift <= 4
                {
                    let base = inst.operands[0].virtual_register;
                    let idx = inst.operands[1].virtual_register;
                    let destination_register = inst.operands[2].virtual_register;
                    if base != destination_register
                        && idx != destination_register
                        && !is_multi_def(destination_register)
                        && !is_multi_def(base)
                        && !is_multi_def(idx)
                    {
                        global_shifted_add
                            .insert(destination_register.0, (base, idx, 1u8 << shift));
                    }
                } else if let SelectedInstructionKind::CopyI64 = inst.kind
                    && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                {
                    let source_register = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if source_register != destination_register
                        && !is_multi_def(source_register)
                        && !is_multi_def(destination_register)
                    {
                        global_copies.push((source_register, destination_register));
                    }
                }
            }
        }
        // Propagate single-def `CopyI64` aliases (for example inlined pointer
        // parameters carrying call-site provenance) through the global maps so
        // downstream loads/stores still fold addressing modes directly.
        for _ in 0..2 {
            let mut copy_changed = false;
            for &(source_register, destination_register) in global_copies.iter() {
                if !global_frame_addr.contains_key(destination_register.0)
                    && let Some(&entry) = global_frame_addr.get(source_register.0)
                {
                    global_frame_addr.insert(destination_register.0, entry);
                    copy_changed = true;
                }
                if !global_incoming_addr.contains_key(destination_register.0)
                    && let Some(&entry) = global_incoming_addr.get(source_register.0)
                {
                    global_incoming_addr.insert(destination_register.0, entry);
                    copy_changed = true;
                }
                if !global_addr_off.contains_key(destination_register.0)
                    && let Some(&(base, off)) = global_addr_off.get(source_register.0)
                    && base != destination_register
                {
                    global_addr_off.insert(destination_register.0, (base, off));
                    copy_changed = true;
                }
                if !global_exact_add_imm.contains_key(destination_register.0)
                    && let Some(&(base, delta)) = global_exact_add_imm.get(source_register.0)
                    && base != destination_register
                {
                    global_exact_add_imm.insert(destination_register.0, (base, delta));
                    copy_changed = true;
                }
                if !global_shift_left.contains_key(destination_register.0)
                    && let Some(&(orig, shift)) = global_shift_left.get(source_register.0)
                    && orig != destination_register
                {
                    global_shift_left.insert(destination_register.0, (orig, shift));
                    copy_changed = true;
                }
                if !global_add_pair.contains_key(destination_register.0)
                    && let Some(&(left_register, right_register)) =
                        global_add_pair.get(source_register.0)
                    && left_register != destination_register
                    && right_register != destination_register
                {
                    global_add_pair.insert(destination_register.0, (left_register, right_register));
                    copy_changed = true;
                }
                if !global_shifted_add.contains_key(destination_register.0)
                    && let Some(&(base, idx, scale)) = global_shifted_add.get(source_register.0)
                    && base != destination_register
                    && idx != destination_register
                {
                    global_shifted_add.insert(destination_register.0, (base, idx, scale));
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
                        let mate_bit =
                            match inst.kind {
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
                                | SelectedInstructionKind::PackedStore128Streaming {
                                    byte_offset,
                                } if eff_base_off.checked_add(byte_offset) == Some(16) => 1u8 << 3,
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
                    for (pos, operand) in inst.operands.iter().enumerate() {
                        if !operand.access.reads() {
                            continue;
                        }
                        if !(is_outgoing_mem_or_offset && pos == 0)
                            && matches!(
                                global_frame_addr.get(operand.virtual_register.0),
                                Some((FrameStorageSlotId::Outgoing(_), _))
                            )
                        {
                            keep_aarch64_outgoing_ptr.insert(operand.virtual_register.0);
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for operand in &term.operands {
                    if matches!(
                        global_frame_addr.get(operand.virtual_register.0),
                        Some((FrameStorageSlotId::Outgoing(_), _))
                    ) {
                        keep_aarch64_outgoing_ptr.insert(operand.virtual_register.0);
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
                for &(source_register, destination_register) in global_copies.iter() {
                    let src_m = aarch64_pair_mate_mask
                        .get(source_register.0)
                        .copied()
                        .unwrap_or(0);
                    let dst_m = aarch64_pair_mate_mask
                        .get(destination_register.0)
                        .copied()
                        .unwrap_or(0);
                    let merged = src_m | dst_m;
                    if merged != src_m {
                        *aarch64_pair_mate_mask.get_or_insert_with(source_register.0, || 0) =
                            merged;
                        prop_changed = true;
                    }
                    if merged != dst_m {
                        *aarch64_pair_mate_mask.get_or_insert_with(destination_register.0, || 0) =
                            merged;
                        prop_changed = true;
                    }
                    if keep_aarch64_outgoing_ptr.contains(destination_register.0)
                        && keep_aarch64_outgoing_ptr.insert(source_register.0)
                    {
                        prop_changed = true;
                    }
                }
                if !prop_changed {
                    break;
                }
            }
        }

        for block in &mut function.blocks {
            // Track implicit register units (e.g. x86-64 `condition_flags`) live after
            // each instruction using a stamp-cleared `u128` bitmask map (with an overflow
            // list only for unit IDs >= 128) so rewriting into a frame form that clobbers
            // flags never interferes with a compare-to-branch window.
            live_implicit_after_bits.clear();
            // Suffix instructions contribute to liveness, but their local
            // definitions cannot feed any remaining fold in this block.
            let Some(last_fold) = block.instructions.iter().rposition(can_fold) else {
                continue;
            };
            let live_implicit_overflow = scratch.live_implicit_overflow.reset();
            {
                let mut live_bits = 0u128;
                let scratch_overflow = scratch.live_overflow_scratch.reset();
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
                        flags_live_on_entry,
                    )
                {
                    for &unit in flag_units {
                        add_unit(unit, &mut live_bits, scratch_overflow);
                    }
                }
                let term = selected_instructions::terminator_instruction(&block.terminator);
                if live_bits != 0 || !scratch_overflow.is_empty() {
                    for &unit in term.implicit_defs.iter().chain(&term.clobbers) {
                        kill_unit(unit, &mut live_bits, scratch_overflow);
                    }
                }
                for &unit in &term.implicit_uses {
                    add_unit(unit, &mut live_bits, scratch_overflow);
                }
                for (i, inst) in block.instructions.iter().enumerate().rev() {
                    if live_bits != 0 {
                        live_implicit_after_bits.insert(i as u32, live_bits);
                    }
                    if !scratch_overflow.is_empty() {
                        for &unit in scratch_overflow.iter() {
                            live_implicit_overflow.push((i, unit));
                        }
                    }
                    if live_bits != 0 || !scratch_overflow.is_empty() {
                        for &unit in inst.implicit_defs.iter().chain(&inst.clobbers) {
                            kill_unit(unit, &mut live_bits, scratch_overflow);
                        }
                    }
                    for &unit in &inst.implicit_uses {
                        add_unit(unit, &mut live_bits, scratch_overflow);
                    }
                }
            }
            let has_implicit_overflow = !live_implicit_overflow.is_empty();

            // Local per-block maps also cover multi-def vregs safely within one block.
            local_frame_addr.clear();
            local_incoming_addr.clear();
            local_definitions.clear();
            local_addr_off.clear();
            local_exact_add_imm.clear();
            local_shift_left.clear();
            local_add_pair.clear();
            local_shifted_add.clear();

            for (inst_idx, inst) in block.instructions[..=last_fold].iter_mut().enumerate() {
                let live_after_bits = live_implicit_after_bits
                    .get(inst_idx as u32)
                    .copied()
                    .unwrap_or(0);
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
                        let destination_register = inst.operands[1].virtual_register;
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
                                    .is_some_and(|&(storage_size, _)| sum <= storage_size),
                                FrameStorageSlotId::Outgoing(out) => outgoing_slot_info
                                    .get(&out)
                                    .is_some_and(|&(storage_size, _)| sum < storage_size),
                                FrameStorageSlotId::ActivationBase
                                | FrameStorageSlotId::Incoming { .. } => false,
                            }
                        {
                            inst.kind = SelectedInstructionKind::FrameAddress {
                                slot: slot.into(),
                                byte_offset: sum,
                            };
                            inst.constraint = fa_key;
                            inst.operands = make_operands(fa_row, &[destination_register]).into();
                            inst.implicit_uses = (fa_row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (fa_row.implicit_defs.as_slice()).into();
                            inst.clobbers = (fa_row.clobbers.as_slice()).into();
                            pass_changed = true;
                        }
                    }

                    // 2. AddressOffset(base, off1) + Load*/Store/PackedLoad*/PackedStore*/AddressOffset
                    //    -> direct [base, #off1 + off2]
                    if allow_address_offset_fold && inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        if let Some(&(base, off1)) = local_addr_off
                            .get(ptr, local_definitions, |(base, _)| [base])
                            .or_else(|| global_addr_off.get(ptr.0))
                            && let Ok(new_kind) = fold_displacement(inst.kind, off1, arch, true)
                        {
                            inst.kind = new_kind;
                            inst.operands[0].virtual_register = base;
                            pass_changed = true;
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
                                    .map(|(storage_size, storage_alignment)| {
                                        (Some(storage_size), storage_alignment, true)
                                    }),
                                FrameStorageSlotId::Outgoing(out) => outgoing_slot_info
                                    .get(&out)
                                    .copied()
                                    .map(|(storage_size, storage_alignment)| {
                                        (Some(storage_size), storage_alignment, true)
                                    }),
                                FrameStorageSlotId::Incoming { .. } => Some((None, 8u16, false)),
                                FrameStorageSlotId::ActivationBase => None,
                            };
                            if let Some((slot_size, slot_align, allow_store)) = slot_bounds
                                && (is_aarch64 || slot_align <= 16)
                            {
                                let in_frame_range = |sum: u32, width: u32| -> bool {
                                    let within_size = match slot_size {
                                        Some(available_size) => sum
                                            .checked_add(width)
                                            .is_some_and(|end_offset| end_offset <= available_size),
                                        None => sum.checked_add(width).is_some_and(|end_offset| {
                                            end_offset <= i32::MAX as u32
                                        }),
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
                                                    keys.load8_frame.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::Load8Frame {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                                    keys.load16_frame.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::Load16Frame {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                                    keys.load32_frame.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::Load32Frame {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                                    keys.load64_frame.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::Load64Frame {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                                1 => keys.store8_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Store8Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
                                                    )
                                                }),
                                                2 => keys.store16_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Store16Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
                                                    )
                                                }),
                                                4 => keys.store32_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Store32Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
                                                    )
                                                }),
                                                8 if !preserve_outgoing_for_pair
                                                    && ((is_x86_64 && slot_align <= 16)
                                                        || (is_aarch64
                                                            && slot_align >= 8
                                                            && sum.is_multiple_of(8))) =>
                                                {
                                                    keys.store64.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::Store64 {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                                    keys.packed_load_128_frame.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::PackedLoad128Frame {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                                    keys.packed_store_128_frame.map(|encoding_key| {
                                                        (
                                                            SelectedInstructionKind::PackedStore128Frame {
                                                                slot: slot.into(),
                                                                byte_offset: sum,
                                                            },
                                                            encoding_key,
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
                                    let vregs: &[VirtualRegisterId] = if new_row.operands.len() == 2
                                    {
                                        let scratch = alloc_scratch(inst.id, 1);
                                        &[val_or_dst, scratch]
                                    } else {
                                        &[val_or_dst]
                                    };
                                    inst.kind = new_kind;
                                    inst.constraint = new_key;
                                    inst.operands = make_operands(new_row, vregs).into();
                                    inst.implicit_uses = (new_row.implicit_uses.as_slice()).into();
                                    inst.implicit_defs = (new_row.implicit_defs.as_slice()).into();
                                    inst.clobbers = (new_row.clobbers.as_slice()).into();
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
                                                keys.load8_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Load8Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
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
                                                keys.load16_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Load16Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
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
                                                keys.load32_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Load32Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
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
                                                keys.load64_frame.map(|encoding_key| {
                                                    (
                                                        SelectedInstructionKind::Load64Frame {
                                                            slot: slot.into(),
                                                            byte_offset: sum,
                                                        },
                                                        encoding_key,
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
                                inst.operands = make_operands(new_row, &[val_or_dst]).into();
                                inst.implicit_uses = (new_row.implicit_uses.as_slice()).into();
                                inst.implicit_defs = (new_row.implicit_defs.as_slice()).into();
                                inst.clobbers = (new_row.clobbers.as_slice()).into();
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
                            let shift_admitted = |scale_shift: u8| -> bool {
                                if is_x86_64 {
                                    scale_shift <= 3
                                } else if is_aarch64 {
                                    match mem_kind {
                                        IndexedMemKind::ScalarLoad(w)
                                        | IndexedMemKind::ScalarStore(w) => {
                                            (1u8 << scale_shift) == w
                                        }
                                        IndexedMemKind::PackedLoad32ZeroExtend
                                        | IndexedMemKind::PackedStore32 => scale_shift == 2,
                                        IndexedMemKind::PackedLoad128
                                        | IndexedMemKind::PackedStore128 => scale_shift == 4,
                                    }
                                } else {
                                    false
                                }
                            };
                            let base_idx_scale = if let Some(&(base, idx, scale)) =
                                local_shifted_add
                                    .get(ptr, local_definitions, |(base, index, _)| [base, index])
                                    .or_else(|| global_shifted_add.get(ptr.0))
                            {
                                Some((base, idx, scale))
                            } else if let Some(&(left_register, right_register)) = local_add_pair
                                .get(ptr, local_definitions, |(base, index)| [base, index])
                                .or_else(|| global_add_pair.get(ptr.0))
                            {
                                if let Some(&(idx, scale_shift)) = local_shift_left
                                    .get(right_register, local_definitions, |(base, _)| [base])
                                    .or_else(|| global_shift_left.get(right_register.0))
                                    && shift_admitted(scale_shift)
                                {
                                    Some((left_register, idx, 1u8 << scale_shift))
                                } else if let Some(&(idx, scale_shift)) = local_shift_left
                                    .get(left_register, local_definitions, |(base, _)| [base])
                                    .or_else(|| global_shift_left.get(left_register.0))
                                    && shift_admitted(scale_shift)
                                {
                                    Some((right_register, idx, 1u8 << scale_shift))
                                } else if is_aarch64 || is_x86_64 {
                                    Some((left_register, right_register, 1))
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
                                        .get(raw_base, local_definitions, |(base, _)| [base])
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
                                            .map(|encoding_key| (SelectedInstructionKind::Load8Indexed, encoding_key)),
                                        (IndexedMemKind::ScalarLoad(2), 2) => keys
                                            .scaled_indexed_load
                                            .map(|encoding_key| (SelectedInstructionKind::Load16Indexed, encoding_key)),
                                        (IndexedMemKind::ScalarLoad(4), 4) => keys
                                            .scaled_indexed_load
                                            .map(|encoding_key| (SelectedInstructionKind::Load32Indexed, encoding_key)),
                                        (IndexedMemKind::ScalarLoad(8), 8) => keys
                                            .scaled_indexed_load
                                            .map(|encoding_key| (SelectedInstructionKind::Load64Indexed, encoding_key)),
                                        (IndexedMemKind::ScalarLoad(byte_size), 1)
                                            if matches!(byte_size, 2 | 4 | 8) =>
                                        {
                                            keys.load_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::LoadIndexed {
                                                        byte_offset: 0,
                                                        byte_size,
                                                        scale: 1,
                                                        signed: false,
                                                    },
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::ScalarStore(byte_size), address_scale)
                                            if matches!(byte_size, 1 | 2 | 4 | 8)
                                                && (address_scale == 1 || address_scale == byte_size) =>
                                        {
                                            keys.store_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::StoreIndexed {
                                                        byte_offset: 0,
                                                        byte_size,
                                                        scale: address_scale,
                                                    },
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedLoad32ZeroExtend, 4) => {
                                            keys.packed_load32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedLoad32ZeroExtendIndexed,
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedStore32, 4) => {
                                            keys.packed_store32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedStore32Indexed,
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedLoad128, 1 | 16) => {
                                            keys.packed_load32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedLoad128Indexed {
                                                        byte_offset: 0,
                                                        scale,
                                                    },
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        (IndexedMemKind::PackedStore128, 1 | 16) => {
                                            keys.packed_store32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedStore128Indexed {
                                                        byte_offset: 0,
                                                        scale,
                                                    },
                                                    encoding_key,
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
                                                1 => keys.load8_indexed.map(|encoding_key| {
                                                    (SelectedInstructionKind::Load8Indexed, encoding_key)
                                                }),
                                                2 => keys.scaled_indexed_load.map(|encoding_key| {
                                                    (SelectedInstructionKind::Load16Indexed, encoding_key)
                                                }),
                                                4 => keys.scaled_indexed_load.map(|encoding_key| {
                                                    (SelectedInstructionKind::Load32Indexed, encoding_key)
                                                }),
                                                _ => keys.scaled_indexed_load.map(|encoding_key| {
                                                    (SelectedInstructionKind::Load64Indexed, encoding_key)
                                                }),
                                            }
                                        }
                                        IndexedMemKind::ScalarStore(byte_size) => {
                                            keys.store_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::StoreIndexed {
                                                        byte_offset: disp,
                                                        byte_size,
                                                        scale,
                                                    },
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        IndexedMemKind::ScalarLoad(byte_size) => {
                                            keys.load_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::LoadIndexed {
                                                        byte_offset: disp,
                                                        byte_size,
                                                        scale,
                                                        signed: false,
                                                    },
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedLoad32ZeroExtend
                                            if disp == 0 && scale == 4 =>
                                        {
                                            keys.packed_load32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedLoad32ZeroExtendIndexed,
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedStore32
                                            if disp == 0 && scale == 4 =>
                                        {
                                            keys.packed_store32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedStore32Indexed,
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedLoad128 => {
                                            keys.packed_load32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedLoad128Indexed {
                                                        byte_offset: disp,
                                                        scale,
                                                    },
                                                    encoding_key,
                                                )
                                            })
                                        }
                                        IndexedMemKind::PackedStore128 => {
                                            keys.packed_store32_indexed.map(|encoding_key| {
                                                (
                                                    SelectedInstructionKind::PackedStore128Indexed {
                                                        byte_offset: disp,
                                                        scale,
                                                    },
                                                    encoding_key,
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
                                        make_operands(idx_row, &[base, idx, val_or_dst]).into();
                                    inst.implicit_uses = (idx_row.implicit_uses.as_slice()).into();
                                    inst.implicit_defs = (idx_row.implicit_defs.as_slice()).into();
                                    inst.clobbers = (idx_row.clobbers.as_slice()).into();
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
                            .get(raw_base, local_definitions, |(base, _)| [base])
                            .or_else(|| global_addr_off.get(raw_base.0))
                            .copied();
                        let idx_fold = local_exact_add_imm
                            .get(raw_idx, local_definitions, |(base, _)| [base])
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
                                    .and_then(|base_displacement| {
                                        base_displacement.checked_add(scaled_idx_off)
                                    })
                                && let Ok(disp) = i32::try_from(total)
                            {
                                let choice = if is_packed128 {
                                    if is_store {
                                        keys.packed_store32_indexed.map(|encoding_key| {
                                            (
                                                SelectedInstructionKind::PackedStore128Indexed {
                                                    byte_offset: disp,
                                                    scale,
                                                },
                                                encoding_key,
                                            )
                                        })
                                    } else {
                                        keys.packed_load32_indexed.map(|encoding_key| {
                                            (
                                                SelectedInstructionKind::PackedLoad128Indexed {
                                                    byte_offset: disp,
                                                    scale,
                                                },
                                                encoding_key,
                                            )
                                        })
                                    }
                                } else if is_store {
                                    keys.store_indexed.map(|encoding_key| {
                                        (
                                            SelectedInstructionKind::StoreIndexed {
                                                byte_offset: disp,
                                                byte_size,
                                                scale,
                                            },
                                            encoding_key,
                                        )
                                    })
                                } else {
                                    keys.load_indexed.map(|encoding_key| {
                                        (
                                            SelectedInstructionKind::LoadIndexed {
                                                byte_offset: disp,
                                                byte_size,
                                                scale,
                                                signed,
                                            },
                                            encoding_key,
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
                                        make_operands(new_row, &[orig_base, orig_idx, val_or_dst])
                                            .into();
                                    inst.implicit_uses = (new_row.implicit_uses.as_slice()).into();
                                    inst.implicit_defs = (new_row.implicit_defs.as_slice()).into();
                                    inst.clobbers = (new_row.clobbers.as_slice()).into();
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
                        && add_row.operands.iter().all(|operand| {
                            operand.tied_to.is_none() && operand.fixed_view.is_none()
                        })
                        && !clobbers_live_unit(add_row, &inst.implicit_defs, &inst.clobbers)
                    {
                        let left_register = inst.operands[0].virtual_register;
                        let right_register = inst.operands[1].virtual_register;
                        let destination_register = inst.operands[2].virtual_register;
                        let folded = if let Some(&(idx, shift)) = local_shift_left
                            .get(right_register, local_definitions, |(base, _)| [base])
                            .or_else(|| global_shift_left.get(right_register.0))
                            && (1..=max_add_shift).contains(&shift)
                        {
                            Some((left_register, idx, shift))
                        } else if let Some(&(idx, shift)) = local_shift_left
                            .get(left_register, local_definitions, |(base, _)| [base])
                            .or_else(|| global_shift_left.get(left_register.0))
                            && (1..=max_add_shift).contains(&shift)
                        {
                            Some((right_register, idx, shift))
                        } else {
                            None
                        };
                        if let Some((base, idx, shift)) = folded {
                            inst.kind = SelectedInstructionKind::AddShiftedLeftI64 { shift };
                            inst.constraint = keys.add_i64;
                            inst.operands =
                                make_operands(add_row, &[base, idx, destination_register]).into();
                            inst.implicit_uses = (add_row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (add_row.implicit_defs.as_slice()).into();
                            inst.clobbers = (add_row.clobbers.as_slice()).into();
                            pass_changed = true;
                        }
                    }
                }

                // Invalidate local maps for any register defined by this instruction.
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        let def = operand.virtual_register;
                        local_frame_addr.remove(def.0);
                        local_incoming_addr.remove(def.0);
                        local_definitions.insert(def.0, inst_idx);
                    }
                }

                // Record new local definitions.
                // Local address-tracking only records address/copy/shift producers; other instructions are already invalidated above.
                if let SelectedInstructionKind::FrameAddress { slot, byte_offset } = inst.kind
                    && inst.operands.len() == 1
                    && match slot.expand() {
                        FrameStorageSlotId::Local(_) => true,
                        FrameStorageSlotId::Incoming { .. } => byte_offset == 0,
                        FrameStorageSlotId::Outgoing(out) => {
                            !protected_foreign_sites.contains_key(&out.invocation_site)
                        }
                        FrameStorageSlotId::ActivationBase => false,
                    }
                {
                    local_frame_addr.insert(
                        inst.operands[0].virtual_register.0,
                        (slot.expand(), byte_offset),
                    );
                } else if let SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } = inst.kind
                    && let slot @ FrameStorageSlotId::Incoming { .. } = packed_slot.expand()
                    && is_x86_64
                    && inst.operands.len() == 1
                {
                    local_incoming_addr
                        .insert(inst.operands[0].virtual_register.0, (slot, byte_offset));
                } else if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if base != destination_register {
                        local_addr_off.insert(destination_register, inst_idx, (base, byte_offset));
                    }
                } else if let SelectedInstructionKind::WrappingAddI64Immediate { offset } =
                    inst.kind
                    && (is_x86_64 || is_aarch64)
                    && offset >= 0
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if base != destination_register {
                        local_addr_off.insert(
                            destination_register,
                            inst_idx,
                            (base, offset as u32),
                        );
                    }
                } else if let SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } =
                    inst.kind
                    && is_x86_64
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let delta = match immediate.into_integer_value() {
                        IntegerValue::Unsigned(immediate_value) => {
                            i32::try_from(immediate_value).ok().map(i64::from)
                        }
                        IntegerValue::Signed(immediate_value) => {
                            i32::try_from(immediate_value).ok().map(i64::from)
                        }
                    };
                    if let Some(d) = delta
                        && base != destination_register
                    {
                        local_exact_add_imm.insert(destination_register, inst_idx, (base, d));
                    }
                } else if let SelectedInstructionKind::ExactSubtractI64Immediate {
                    immediate, ..
                } = inst.kind
                    && is_x86_64
                    && inst.operands.len() == 2
                {
                    let base = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let delta = match immediate.into_integer_value() {
                        IntegerValue::Unsigned(immediate_value) => i32::try_from(immediate_value)
                            .ok()
                            .map(|signed_immediate| -i64::from(signed_immediate)),
                        IntegerValue::Signed(immediate_value) => i32::try_from(immediate_value)
                            .ok()
                            .and_then(|signed_immediate| i64::from(signed_immediate).checked_neg()),
                    };
                    if let Some(d) = delta
                        && base != destination_register
                    {
                        local_exact_add_imm.insert(destination_register, inst_idx, (base, d));
                    }
                } else if let SelectedInstructionKind::ShiftLeftI64Immediate { shift } = inst.kind
                    && inst.operands.len() == 2
                    && matches!(shift, 1..=4)
                {
                    let source_register = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if source_register != destination_register {
                        local_shift_left.insert(
                            destination_register,
                            inst_idx,
                            (source_register, shift),
                        );
                    }
                } else if let SelectedInstructionKind::WrappingAddI64
                | SelectedInstructionKind::ExactAddI64 { .. }
                | SelectedInstructionKind::ByteViewAddress = inst.kind
                    && inst.operands.len() == 3
                {
                    let left_register = inst.operands[0].virtual_register;
                    let right_register = inst.operands[1].virtual_register;
                    let destination_register = inst.operands[2].virtual_register;
                    if left_register != destination_register
                        && right_register != destination_register
                    {
                        local_add_pair.insert(
                            destination_register,
                            inst_idx,
                            (left_register, right_register),
                        );
                    }
                } else if let SelectedInstructionKind::AddShiftedLeftI64 { shift }
                | SelectedInstructionKind::ShiftedAluI64 {
                    op: selected_instructions::ShiftedAluOp::Add,
                    shift_kind: selected_instructions::ShiftDirection::Left,
                    shift,
                } = inst.kind
                    && inst.operands.len() == 3
                    && shift <= 4
                {
                    let base = inst.operands[0].virtual_register;
                    let idx = inst.operands[1].virtual_register;
                    let destination_register = inst.operands[2].virtual_register;
                    if base != destination_register && idx != destination_register {
                        local_shifted_add.insert(
                            destination_register,
                            inst_idx,
                            (base, idx, 1u8 << shift),
                        );
                    }
                } else if let SelectedInstructionKind::CopyI64 = inst.kind
                    && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                {
                    let source_register = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if source_register != destination_register {
                        if let Some(&entry) = local_frame_addr
                            .get(source_register.0)
                            .or_else(|| global_frame_addr.get(source_register.0))
                        {
                            local_frame_addr.insert(destination_register.0, entry);
                        }
                        if let Some(&entry) = local_incoming_addr
                            .get(source_register.0)
                            .or_else(|| global_incoming_addr.get(source_register.0))
                        {
                            local_incoming_addr.insert(destination_register.0, entry);
                        }
                        if let Some(&(base, off)) = local_addr_off
                            .get(source_register, local_definitions, |(base, _)| [base])
                            .or_else(|| global_addr_off.get(source_register.0))
                            && base != destination_register
                        {
                            local_addr_off.insert(destination_register, inst_idx, (base, off));
                        }
                        if let Some(&(base, delta)) = local_exact_add_imm
                            .get(source_register, local_definitions, |(base, _)| [base])
                            .or_else(|| global_exact_add_imm.get(source_register.0))
                            && base != destination_register
                        {
                            local_exact_add_imm.insert(
                                destination_register,
                                inst_idx,
                                (base, delta),
                            );
                        }
                        if let Some(&(orig, shift)) = local_shift_left
                            .get(source_register, local_definitions, |(base, _)| [base])
                            .or_else(|| global_shift_left.get(source_register.0))
                            && orig != destination_register
                        {
                            local_shift_left.insert(destination_register, inst_idx, (orig, shift));
                        }
                        if let Some(&(left_register, right_register)) = local_add_pair
                            .get(source_register, local_definitions, |(base, index)| {
                                [base, index]
                            })
                            .or_else(|| global_add_pair.get(source_register.0))
                            && left_register != destination_register
                            && right_register != destination_register
                        {
                            local_add_pair.insert(
                                destination_register,
                                inst_idx,
                                (left_register, right_register),
                            );
                        }
                        if let Some(&(base, idx, scale)) = local_shifted_add
                            .get(source_register, local_definitions, |(base, index, _)| {
                                [base, index]
                            })
                            .or_else(|| global_shifted_add.get(source_register.0))
                            && base != destination_register
                            && idx != destination_register
                        {
                            local_shifted_add.insert(
                                destination_register,
                                inst_idx,
                                (base, idx, scale),
                            );
                        }
                    }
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
            &mut scratch.common_base,
        );
    }

    if !new_vregs.is_empty() {
        function.virtual_registers.append(new_vregs);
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
            .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
    {
        let load_idx_pair = keys.load_indexed.and_then(|encoding_key| {
            environment.constraint(encoding_key).and_then(|row| {
                (row.operands.len() == 3
                    && row
                        .operands
                        .iter()
                        .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
                    && row.implicit_uses.is_empty()
                    && row.implicit_defs.is_empty()
                    && row.clobbers.is_empty())
                .then_some((encoding_key, row))
            })
        });
        let bad_vregs = &mut scratch.bad_vregs;
        bad_vregs.clear();
        let sext_width = &mut scratch.sext_width;
        sext_width.clear();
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
                    && inst.operands.iter().all(|operand| {
                        operand.fixed_view.is_none()
                            && operand.tied_to.is_none()
                            && !operand.early_clobber
                    })
                {
                    let source_register = inst.operands[0].virtual_register;
                    if let Some(&prev) = sext_width.get(source_register.0) {
                        if prev != w {
                            bad_vregs.insert(source_register.0);
                        }
                    } else {
                        sext_width.insert(source_register.0, w);
                    }
                } else {
                    for operand in &inst.operands {
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            bad_vregs.insert(operand.virtual_register.0);
                        }
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            for operand in &term.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    bad_vregs.insert(operand.virtual_register.0);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |_, successor_register| {
                    bad_vregs.insert(successor_register.0);
                });
            }
        }
        let upgraded = &mut scratch.upgraded;
        upgraded.clear();
        let mut any_upgraded = false;
        for block in &mut function.blocks {
            for inst in &mut block.instructions {
                if !can_fold(inst)
                    || inst.operands.len() != 3
                    || !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.clobbers.is_empty()
                    || inst.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || operand.early_clobber
                    })
                {
                    continue;
                }
                let base = inst.operands[0].virtual_register;
                let idx = inst.operands[1].virtual_register;
                let destination_register = inst.operands[2].virtual_register;
                if is_multi_def(destination_register) || bad_vregs.contains(destination_register.0)
                {
                    continue;
                }
                let Some(&want_bytes) = sext_width.get(destination_register.0) else {
                    continue;
                };
                // Targeted load-to-signed-load upgrade match; non-load instructions are left unchanged.
                if let SelectedInstructionKind::LoadIndexed {
                    byte_offset,
                    byte_size,
                    scale,
                    signed: false,
                } = inst.kind
                    && byte_size == want_bytes
                {
                    inst.kind = SelectedInstructionKind::LoadIndexed {
                        byte_offset,
                        byte_size,
                        scale,
                        signed: true,
                    };
                    upgraded.insert(destination_register.0);
                    any_upgraded = true;
                } else if let SelectedInstructionKind::Load8Indexed
                | SelectedInstructionKind::Load16Indexed
                | SelectedInstructionKind::Load32Indexed = inst.kind
                {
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
                        inst.operands =
                            make_operands(load_idx_row, &[base, idx, destination_register]).into();
                        inst.implicit_uses = (load_idx_row.implicit_uses.as_slice()).into();
                        inst.implicit_defs = (load_idx_row.implicit_defs.as_slice()).into();
                        inst.clobbers = (load_idx_row.clobbers.as_slice()).into();
                        upgraded.insert(destination_register.0);
                        any_upgraded = true;
                    }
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
                        let source_register = inst.operands[0].virtual_register;
                        let destination_register = inst.operands[1].virtual_register;
                        inst.kind = SelectedInstructionKind::CopyI64;
                        inst.constraint = keys.copy_i64;
                        inst.operands =
                            make_operands(copy_row, &[source_register, destination_register])
                                .into();
                        inst.implicit_uses = (copy_row.implicit_uses.as_slice()).into();
                        inst.implicit_defs = (copy_row.implicit_defs.as_slice()).into();
                        inst.clobbers = (copy_row.clobbers.as_slice()).into();
                    }
                }
            }
            changed = true;
        }
    }
    changed
}

#[path = "address_mode_fold/common_base.rs"]
mod common_base;
#[cfg(test)]
#[path = "address_mode_fold/tests.rs"]
mod tests;
#[path = "address_mode_fold/x86_memory_alu_fold.rs"]
mod x86_memory_alu_fold;
pub(super) use x86_memory_alu_fold::fold_x86_scalar_memory_alu_operands_in;

use common_base::fold_aarch64_common_base;
#[cfg(test)]
pub(super) fn fold_x86_scalar_memory_alu_operands(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    on_mem_remap: impl FnMut(SelectedInstructionId, SelectedInstructionId),
) -> bool {
    x86_memory_alu_fold::fold_x86_scalar_memory_alu_operands_in(
        &mut AddressFoldScratch::default(),
        function,
        environment,
        keys,
        is_multi_def,
        on_mem_remap,
    )
}
