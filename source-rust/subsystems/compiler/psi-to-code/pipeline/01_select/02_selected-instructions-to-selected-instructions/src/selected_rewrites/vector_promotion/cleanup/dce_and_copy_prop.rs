// Fixed-point copy propagation, frame-load CSE, and dead instruction/edge-binding removal.

use super::*;
use crate::selected_rewrites::carries_exact_token;
use selected_instructions::compaction::RegisterReference;

/// Offsets prove non-overlap only relative to the very same address.
/// A different pointer can alias any byte of the stored interval.
fn disjoint_pointer_access(
    (load_base, load_offset, load_width): (VirtualRegisterId, u32, u8),
    (store_base, store_offset, store_width): (VirtualRegisterId, u32, u8),
) -> bool {
    load_base == store_base
        && (u64::from(load_offset) + u64::from(load_width) <= u64::from(store_offset)
            || u64::from(store_offset) + u64::from(store_width) <= u64::from(load_offset))
}

/// Exact `u64` interval non-overlap check for cached frame-slot loads against a write
/// (backported from `cleanup.omg::invalidate_overlapping_frame_loads`).
#[inline]
fn disjoint_frame_range(
    load_offset: u32,
    load_width: u8,
    write_offset: u32,
    write_width: u32,
) -> bool {
    load_width > 0
        && write_width > 0
        && (u64::from(load_offset) + u64::from(load_width) <= u64::from(write_offset)
            || u64::from(write_offset) + u64::from(write_width) <= u64::from(load_offset))
}

const NO_REG_POS: u32 = u32::MAX;
const NO_PROT_SLOT: u32 = u32::MAX;
const UNSEEN_BLOCK: u32 = u32::MAX - 1;
const MULTI_BLOCK: u32 = u32::MAX;

#[inline]
fn bump_use(counts: &mut Vec<u32>, register: VirtualRegisterId) {
    let index = register.0 as usize;
    if index >= counts.len() {
        counts.resize(index + 1, 0);
    }
    counts[index] += 1;
}

/// All forwarding substitutions and removals target reads in the census.
#[inline]
fn retire_read(counts: &mut [u32], register: VirtualRegisterId) -> bool {
    let count = counts
        .get_mut(register.0 as usize)
        .expect("removed read was counted");
    *count = count.checked_sub(1).expect("removed read was still live");
    *count == 0
}

#[inline]
fn forward_read(
    counts: &mut Vec<u32>,
    operand: &mut SelectedOperand,
    replacement: VirtualRegisterId,
) {
    retire_read(counts, operand.virtual_register);
    bump_use(counts, replacement);
    operand.virtual_register = replacement;
}

fn collect_spill_uses_dense(
    function: &SelectedFunction,
    counts: &mut Vec<u32>,
    mut visit_register: impl FnMut(usize, &VirtualRegister),
) {
    let mut initial_len = function.virtual_registers.len().max(1);
    for register in &function.virtual_registers {
        initial_len = initial_len.max(register.id.0 as usize + 1);
    }
    counts.clear();
    counts.resize(initial_len, 0);
    for (position, reg) in function.virtual_registers.iter().enumerate() {
        visit_register(position, reg);
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            bump_use(counts, register);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            bump_use(counts, register);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            bump_use(counts, register);
        }
    }
}

fn collect_vreg_use_counts_dense(function: &SelectedFunction, counts: &mut Vec<u32>) {
    collect_spill_uses_dense(function, counts, |_, _| {});
    selected_instructions::compaction::register_references(function, |register, reference| {
        if counts_as_use(reference) {
            bump_use(counts, register);
        }
    });
}

enum DeadInstruction {
    Register { scalar: bool },
    Load,
}

const VREG_FLAG_HARD_FIXED: u8 = 1;
const VREG_FLAG_COPY_SRC: u8 = 2;
const VREG_FLAG_FIXED_ENTRY: u8 = 4;
const VREG_FLAG_DEFINED: u8 = 8;
const VREG_FLAG_MULTIPLE: u8 = 16;
const VREG_FLAG_FORWARD_DST: u8 = 32;
const VREG_FLAG_BOOL_MAT_DEF: u8 = 64;

/// Remember a register's only block until a second block mentions it.
#[inline]
fn record_vreg_block(map: &mut Vec<u32>, register: VirtualRegisterId, block: usize) {
    let index = register.0 as usize;
    let block_u32 = block as u32;
    if index >= map.len() {
        map.resize(index + 1, UNSEEN_BLOCK);
    }
    let entry = &mut map[index];
    if *entry == UNSEEN_BLOCK {
        *entry = block_u32;
    } else if *entry != block_u32 {
        *entry = MULTI_BLOCK;
    }
}

/// Collect frame-pointer candidates in program order during the operand
/// census. Only the completed census can rule out multiple definitions.
#[inline]
fn record_frame_pointer_candidate(
    instruction: &SelectedInstruction,
    roots: &mut Vec<(VirtualRegisterId, FrameStorageSlotId, u32)>,
    edges: &mut Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
) {
    if let SelectedInstructionKind::FrameAddress { slot, byte_offset } = instruction.kind
        && let [destination] = instruction.operands.as_slice()
        && destination.access == RegisterOperandAccess::Def
        && destination.fixed_view.is_none()
        && destination.tied_to.is_none()
        && !destination.early_clobber
        && instruction.implicit_defs.is_empty()
    {
        roots.push((destination.virtual_register, slot.expand(), byte_offset));
    } else if matches!(
        instruction.kind,
        SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
    ) && let [source, destination] = instruction.operands.as_slice()
        && source.access == RegisterOperandAccess::Use
        && destination.access == RegisterOperandAccess::Def
        && source.fixed_view.is_none()
        && destination.fixed_view.is_none()
        && source.tied_to.is_none()
        && destination.tied_to.is_none()
        && !source.early_clobber
        && !destination.early_clobber
        && instruction.clobbers.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.implicit_uses.is_empty()
    {
        let offset =
            if let SelectedInstructionKind::AddressOffset { byte_offset } = instruction.kind {
                byte_offset
            } else {
                0
            };
        edges.push((
            source.virtual_register,
            destination.virtual_register,
            offset,
        ));
    }
}

/// A register can keep two different instructions alive, its physical
/// definition and the origin that carries its proof. Index both on the
/// first cascading deletion. Positions stay valid until the final retain.
#[derive(Default)]
struct DeletionWorklist {
    definitions: StampMap<(usize, usize)>,
    locations: StampMap<(usize, usize)>,
    pending: ScratchArena<(usize, usize)>,
}

impl DeletionWorklist {
    fn index(&mut self, function: &SelectedFunction) {
        self.definitions.clear();
        self.locations.clear();
        for (block_index, block) in function.blocks.iter().enumerate() {
            for (position, instruction) in block.instructions.iter().enumerate() {
                let site = (block_index, position);
                self.locations.insert(instruction.id.0, site);
                for register in instruction.vreg_defs() {
                    // Multiple definitions are ineligible for removal.
                    self.definitions.insert(register.0, site);
                }
            }
        }
    }
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct DceScratch {
    view_places: ScratchArena<semantic_vocabulary::PlaceId>,
    borrowed_types: ScratchArena<semantic_vocabulary::StructuralTypeId>,
    write_place_pairs: ScratchArena<(SelectedInstructionId, semantic_vocabulary::PlaceId)>,
    protected_ids: ScratchArena<VirtualRegisterId>,
    vreg_flags: ScratchArena<u8>,
    blocks_with_copies: ScratchArena<bool>,
    block_has_forward_work: ScratchArena<bool>,
    block_has_bool_branch_op: ScratchArena<bool>,
    prot_in_worklist: ScratchArena<bool>,
    protected_foreign_ops_buf: ScratchArena<semantic_vocabulary::OperationId>,
    protected_foreign_return_insts: ScratchArena<SelectedInstructionId>,
    frame_roots: ScratchArena<(VirtualRegisterId, FrameStorageSlotId, u32)>,
    fptr_edges: ScratchArena<(VirtualRegisterId, VirtualRegisterId, u32)>,
    frame_anchors: ScratchArena<SelectedInstructionId>,
    escaped_slots_buf: ScratchArena<FrameStorageSlotId>,
    et_accessed_slots: ScratchArena<LocalStorageSlotId>,
    prot_succ_offsets: ScratchArena<usize>,
    prot_succ_targets: ScratchArena<usize>,
    prot_pred_offsets: ScratchArena<usize>,
    prot_pred_targets: ScratchArena<usize>,
    prot_write_cursors: ScratchArena<usize>,
    prot_worklist: ScratchArena<usize>,
    high_tied: ScratchArena<usize>,
    drop_indices: ScratchArena<usize>,
    drop_transfer: ScratchArena<bool>,
    transferred_provs: ScratchArena<SelectedInstructionProvenance>,
    to_term: ScratchArena<SelectedInstructionProvenance>,
    to_host: ScratchArena<SelectedInstructionProvenance>,
    block_params: ScratchArena<u64>,
    protected_use_before_def: ScratchArena<u64>,
    protected_def: ScratchArena<u64>,
    protected_live_in: ScratchArena<u64>,
    protected_live_out: ScratchArena<u64>,

    register_positions: Vec<u32>,
    block_id_to_idx: StampMap<usize>,
    vreg_to_prot_slot: Vec<u32>,
    plain_reads: StampMap<bool>,
    obligation_read_insts: StampSet,
    vreg_single_block: Vec<u32>,
    frame_slot_ptr: StampMap<(FrameStorageSlotId, u32)>,
    cse_removable_loads: StampSet,
    copy_map: StampMap<VirtualRegisterId>,
    float_to_bits_src: StampMap<(VirtualRegisterId, bool)>,
    ext_source: StampMap<(VirtualRegisterId, u8)>,
    known_frame_loads: FlatMap<(FrameStorageSlotId, u32, u8), VirtualRegisterId>,
    known_ptr_loads: FlatMap<(VirtualRegisterId, u32, u8), VirtualRegisterId>,
    known_view_loads: FlatMap<(semantic_vocabulary::PlaceId, u32), VirtualRegisterId>,
    known_byte_view_addrs: FlatMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    protected_origin_insts: StampMap<usize>,
    deletions: DeletionWorklist,
    removed_offsets: ScratchArena<usize>,
    removed_positions: ScratchArena<bool>,
    changed_blocks: ScratchArena<usize>,
    last_use_in_block: StampMap<usize>,
    defined_in_block: StampSet,
    use_counts: Vec<u32>,
    dropped_reads: ScratchArena<VirtualRegisterId>,
    const_u64: StampMap<usize>,
    dse_scratch: DseScratch,
    view_param_places: FlatSet<semantic_vocabulary::PlaceId>,
    view_stack_by_value: FlatSet<semantic_vocabulary::PlaceId>,
    view_abi_zero: StampMap<semantic_vocabulary::PlaceId>,
    view_incoming_addr: StampSet,
    view_param_ptr: StampMap<(semantic_vocabulary::PlaceId, u32)>,
    view_param_edges: ScratchArena<(VirtualRegisterId, VirtualRegisterId, u32)>,
    view_param_queue: ScratchArena<VirtualRegisterId>,
    settled_blocks_buf: StampSet,
}

#[derive(Clone, Copy)]
pub(in crate::selected_rewrites::vector_promotion) struct DceInputs<'a> {
    pub(in crate::selected_rewrites::vector_promotion) slot_sizes: &'a SlotMap<usize>,
    pub(in crate::selected_rewrites::vector_promotion) non_escaping_slots:
        &'a FlatSet<LocalStorageSlotId>,
    pub(in crate::selected_rewrites::vector_promotion) structural_edge_read_slots:
        &'a FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    pub(in crate::selected_rewrites::vector_promotion) allow_store_forwarding: bool,
    pub(in crate::selected_rewrites::vector_promotion) run_dse: bool,
}

#[derive(Clone, Copy, Default)]
pub(in crate::selected_rewrites::vector_promotion) struct DceOutcome {
    pub(in crate::selected_rewrites::vector_promotion) changed: bool,
    pub(in crate::selected_rewrites::vector_promotion) deleted_mem_or_addr: bool,
    pub(in crate::selected_rewrites::vector_promotion) may_expose_bool_branch: bool,
    pub(in crate::selected_rewrites::vector_promotion) may_expose_const_branch: bool,
    pub(in crate::selected_rewrites::vector_promotion) may_expose_rotate: bool,
}

impl DceScratch {
    pub(in crate::selected_rewrites::vector_promotion) fn run(
        &mut self,
        function: &mut SelectedFunction,
        inputs: DceInputs<'_>,
        is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
        is_folded_ext_load: &impl Fn(SelectedInstructionId) -> bool,
    ) -> bool {
        self.run_detailed(function, inputs, is_multi_def, is_folded_ext_load)
            .changed
    }

    pub(in crate::selected_rewrites::vector_promotion) fn run_detailed(
        &mut self,
        function: &mut SelectedFunction,
        inputs: DceInputs<'_>,
        is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
        is_folded_ext_load: &impl Fn(SelectedInstructionId) -> bool,
    ) -> DceOutcome {
        run_dce_and_copy_prop(function, inputs, is_multi_def, is_folded_ext_load, self)
    }
}

#[cfg(test)]
pub(in crate::selected_rewrites::vector_promotion) fn dce_and_copy_prop(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    is_folded_ext_load: impl Fn(SelectedInstructionId) -> bool,
) -> bool {
    DceScratch::default().run(
        function,
        DceInputs {
            slot_sizes,
            non_escaping_slots,
            structural_edge_read_slots,
            allow_store_forwarding: true,
            run_dse: true,
        },
        &is_multi_def,
        &is_folded_ext_load,
    )
}

fn run_dce_and_copy_prop(
    function: &mut SelectedFunction,
    inputs: DceInputs<'_>,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    is_folded_ext_load: &impl Fn(SelectedInstructionId) -> bool,
    scratch: &mut DceScratch,
) -> DceOutcome {
    let DceInputs {
        slot_sizes,
        non_escaping_slots,
        structural_edge_read_slots,
        allow_store_forwarding,
        run_dse: dse_enabled,
    } = inputs;
    // Index the contract rows while counting spill reads. Their class, type
    // and proof origin remain available in place for each forwarding round.
    let mut max_vreg = function.virtual_registers.len().max(1);
    for register in &function.virtual_registers {
        max_vreg = max_vreg.max(register.id.0 as usize + 1);
    }
    let register_positions = &mut scratch.register_positions;
    register_positions.clear();
    register_positions.resize(max_vreg, NO_REG_POS);
    let vreg_flags = scratch.vreg_flags.reset();
    vreg_flags.resize(max_vreg, 0);
    let use_counts = &mut scratch.use_counts;
    collect_spill_uses_dense(function, use_counts, |position, register| {
        let index = register.id.0 as usize;
        register_positions[index] = position as u32;
        if register.entry_fixed_view.is_some() {
            vreg_flags[index] |= VREG_FLAG_FIXED_ENTRY;
        }
    });
    let num_blocks = function.blocks.len();
    let blocks_with_copies = scratch.blocks_with_copies.filled(num_blocks, false);
    let block_has_forward_work = scratch.block_has_forward_work.filled(num_blocks, false);
    let block_has_bool_branch_op = scratch.block_has_bool_branch_op.filled(num_blocks, false);
    let vreg_single_block = &mut scratch.vreg_single_block;
    vreg_single_block.clear();
    if num_blocks > 1 {
        vreg_single_block.resize(max_vreg, UNSEEN_BLOCK);
    }
    let mut record_block = |register, block| {
        if num_blocks > 1 {
            record_vreg_block(vreg_single_block, register, block);
        }
    };
    let frame_roots = scratch.frame_roots.reset();
    let fptr_edges = scratch.fptr_edges.reset();
    let mut may_have_et_binding = false;
    let mut has_any_structural_binding = false;
    let mut has_any_frame_address = false;
    let mut has_any_address_offset = false;
    let mut has_descriptor_load = false;
    let mut has_any_cse_load = false;
    let mut has_any_copy = false;
    let mut has_any_store_or_zero = false;
    let mut has_zero_or_copy = false;
    let mut has_foreign_call = false;
    // Collect every read during the first operand visit. Forwarding and
    // deletion update these counts, including repeated and UseDef reads.
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (position, inst) in block_instructions(block).enumerate() {
            if position < block.instructions.len() {
                record_frame_pointer_candidate(inst, frame_roots, fptr_edges);
            }
            if !block_has_forward_work[block_index]
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::SignExtendI32
                        | SelectedInstructionKind::ZeroExtendU32
                        | SelectedInstructionKind::SignExtendI16
                        | SelectedInstructionKind::ZeroExtendU16
                        | SelectedInstructionKind::SignExtendI8
                        | SelectedInstructionKind::ZeroExtendU8
                        | SelectedInstructionKind::Float32ToBits
                        | SelectedInstructionKind::Float64ToBits
                        | SelectedInstructionKind::BitsToFloat32
                        | SelectedInstructionKind::BitsToFloat64
                        | SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::PackedCopy128Reg
                        | SelectedInstructionKind::PackedCopy256Reg
                        | SelectedInstructionKind::PackedCopy512Reg
                        | SelectedInstructionKind::ByteViewAddress
                        | SelectedInstructionKind::Load64Frame { .. }
                        | SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::PackedLoad128 { .. }
                        | SelectedInstructionKind::PackedLoad256 { .. }
                        | SelectedInstructionKind::PackedLoad512 { .. }
                        | SelectedInstructionKind::Store64 { .. }
                        | SelectedInstructionKind::Store { byte_size: 8, .. }
                        | SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore256 { .. }
                        | SelectedInstructionKind::PackedStore512 { .. }
                )
            {
                block_has_forward_work[block_index] = true;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            ) {
                has_foreign_call = true;
            }
            has_descriptor_load |= matches!(inst.kind, SelectedInstructionKind::Load64 { .. });
            has_any_cse_load |= matches!(
                inst.kind,
                SelectedInstructionKind::Load64Frame { .. }
                    | SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::PackedLoad128 { .. }
                    | SelectedInstructionKind::PackedLoad256 { .. }
                    | SelectedInstructionKind::PackedLoad512 { .. }
            );
            if matches!(
                inst.kind,
                SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
                    | SelectedInstructionKind::MaterializeBooleanU64LessThan
                    | SelectedInstructionKind::MaterializeBooleanI64LessThan
                    | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                    | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
            ) {
                block_has_bool_branch_op[block_index] = true;
                if let Some(dst_op) = inst.operands.first()
                    && let Some(slot) = vreg_flags.get_mut(dst_op.virtual_register.0 as usize)
                {
                    *slot |= VREG_FLAG_BOOL_MAT_DEF;
                }
            } else if matches!(
                inst.kind,
                SelectedInstructionKind::CompareI64
                    | SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate { .. }
                    | SelectedInstructionKind::BranchIfNonZeroI64
            ) {
                block_has_bool_branch_op[block_index] = true;
            }
            let forward_dst = if matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::PackedCopy128Reg
                    | SelectedInstructionKind::PackedCopy256Reg
                    | SelectedInstructionKind::PackedCopy512Reg
                    | SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::BitsToFloat64
                    | SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::PackedLoad128 { .. }
                    | SelectedInstructionKind::PackedLoad256 { .. }
                    | SelectedInstructionKind::PackedLoad512 { .. }
            ) {
                inst.operands.get(1)
            } else if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress) {
                inst.operands.get(2)
            } else if matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. }) {
                inst.operands.first()
            } else {
                None
            };
            if let Some(dst_op) = forward_dst
                && let Some(slot) = vreg_flags.get_mut(dst_op.virtual_register.0 as usize)
            {
                *slot |= VREG_FLAG_FORWARD_DST;
            }
            if dse_enabled
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::CopyBytes
                )
            {
                has_zero_or_copy = true;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::PackedCopy128Reg
                    | SelectedInstructionKind::PackedCopy256Reg
                    | SelectedInstructionKind::PackedCopy512Reg
            ) {
                has_any_copy = true;
                blocks_with_copies[block_index] = true;
                if let Some(src_op) = inst.operands.first()
                    && let Some(slot) = vreg_flags.get_mut(src_op.virtual_register.0 as usize)
                {
                    *slot |= VREG_FLAG_COPY_SRC;
                }
            } else if matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }) {
                has_any_frame_address = true;
            } else if matches!(inst.kind, SelectedInstructionKind::AddressOffset { .. }) {
                has_any_address_offset = true;
            } else if dse_enabled
                && !has_any_store_or_zero
                && (matches!(
                    inst.kind,
                    SelectedInstructionKind::ZeroBytes
                        | SelectedInstructionKind::CopyBytes
                        | SelectedInstructionKind::Store64 { .. }
                ) || direct_frame_access(&inst.kind).is_some_and(|(_, writes, ..)| writes)
                    || pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                    || packed_op_spec(&inst.kind).is_some())
            {
                has_any_store_or_zero = true;
            }
            for op in &inst.operands {
                let reference = if position < block.instructions.len() {
                    RegisterReference::Instruction(op.access)
                } else {
                    RegisterReference::Terminator(op.access)
                };
                if counts_as_use(reference) {
                    bump_use(use_counts, op.virtual_register);
                }
                record_block(op.virtual_register, block_index);
                if let Some(flags) = vreg_flags.get_mut(op.virtual_register.0 as usize) {
                    if op.fixed_view.is_some() || op.tied_to.is_some() {
                        *flags |= VREG_FLAG_HARD_FIXED | VREG_FLAG_FIXED_ENTRY;
                    }
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        *flags |= if *flags & VREG_FLAG_DEFINED == 0 {
                            VREG_FLAG_DEFINED
                        } else {
                            VREG_FLAG_MULTIPLE
                        };
                    }
                }
            }
        }
        // Stage 07 assigns every edge-transfer argument and its target block
        // parameter to one `SameHomeComponent` and refuses if any two members
        // interfere (`UnsupportedEdgeTransfer`). Keep edge-transfer registers out
        // of copy/CSE substitution whenever substitution could extend a member's
        // live range across another member's definition.
        for succ in terminator_successors(&block.terminator) {
            if !succ.structural_bindings.is_empty() {
                has_any_structural_binding = true;
                if !may_have_et_binding
                    && matches!(
                        succ.role,
                        selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation
                    )
                    && succ.structural_bindings.iter().any(|sb| {
                        !matches!(
                            sb.transport,
                            selected_instructions::SelectedStructuralTransport::Unused
                        )
                    })
                {
                    may_have_et_binding = true;
                }
            }
            successor_registers(succ, |role, register| {
                if counts_as_use(RegisterReference::Edge(role)) {
                    bump_use(use_counts, register);
                }
                record_block(register, block_index);
                if matches!(
                    role,
                    EdgeRegister::Argument
                        | EdgeRegister::Parameter
                        | EdgeRegister::Case
                        | EdgeRegister::CaseParameter
                ) && let Some(slot) = vreg_flags.get_mut(register.0 as usize)
                {
                    *slot |= VREG_FLAG_FIXED_ENTRY;
                }
            });
        }
    }
    let is_multi_def = |v: VirtualRegisterId| -> bool {
        is_multi_def(v)
            || vreg_flags
                .get(v.0 as usize)
                .is_some_and(|flags| flags & VREG_FLAG_MULTIPLE != 0)
    };
    let is_fixed_entry = |v: VirtualRegisterId| -> bool {
        vreg_flags
            .get(v.0 as usize)
            .is_some_and(|&flags| (flags & VREG_FLAG_FIXED_ENTRY) != 0)
    };
    let is_hard_fixed = |v: VirtualRegisterId| -> bool {
        vreg_flags
            .get(v.0 as usize)
            .is_some_and(|&flags| (flags & VREG_FLAG_HARD_FIXED) != 0)
    };

    let view_places = scratch.view_places.reset();
    let borrowed_types = scratch.borrowed_types.reset();
    // Only a Load64 can populate the descriptor load table.
    if has_descriptor_load {
        licm::collect_borrowed_view_places_into(function, view_places, borrowed_types);
    }
    // Ordinary place reads can carry work. The dead-load path below transfers
    // that work to a surviving instruction or the block terminator. Exclude
    // any load with an additional kind of memory access (such as a seal).
    let plain_reads = &mut scratch.plain_reads;
    plain_reads.clear();
    let obligation_read_insts = &mut scratch.obligation_read_insts;
    obligation_read_insts.clear();
    let write_place_pairs = scratch.write_place_pairs.reset();
    let track_write_places = !view_places.is_empty();
    let frame_anchors = scratch.frame_anchors.reset();
    let has_calls = !function.calls.is_empty();
    for access in &function.memory_accesses {
        if has_calls
            && matches!(access.role, SelectedMemoryAccessRole::AddressLocal { .. })
            && access.byte_offset == 0
        {
            frame_anchors.push(access.instruction);
        }
        *plain_reads.get_or_insert_with(access.instruction.0, || true) &= matches!(
            access.role,
            SelectedMemoryAccessRole::ReadPlace | SelectedMemoryAccessRole::ReadLocal { .. }
        );
        if licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction.0);
        }
        if track_write_places && matches!(access.role, SelectedMemoryAccessRole::WritePlace) {
            write_place_pairs.push((access.instruction, access.place));
        }
    }
    if write_place_pairs.len() > 1 {
        if !write_place_pairs.is_sorted() {
            write_place_pairs.sort_unstable();
        }
        write_place_pairs.dedup();
    }
    let has_written_place = |inst_id: SelectedInstructionId,
                             place: semantic_vocabulary::PlaceId|
     -> bool {
        !write_place_pairs.is_empty() && write_place_pairs.binary_search(&(inst_id, place)).is_ok()
    };

    let frame_slot_ptr = &mut scratch.frame_slot_ptr;
    let cse_removable_loads = &mut scratch.cse_removable_loads;
    let copy_map = &mut scratch.copy_map;
    let float_to_bits_src = &mut scratch.float_to_bits_src;
    let ext_source = &mut scratch.ext_source;
    let known_frame_loads = &mut scratch.known_frame_loads;
    let known_ptr_loads = &mut scratch.known_ptr_loads;
    let known_view_loads = &mut scratch.known_view_loads;
    let known_byte_view_addrs = &mut scratch.known_byte_view_addrs;
    let last_use_in_block = &mut scratch.last_use_in_block;
    let defined_in_block = &mut scratch.defined_in_block;
    let dropped_reads = scratch.dropped_reads.reset();
    let const_u64 = &mut scratch.const_u64;
    const_u64.clear();

    let block_id_to_index = &mut scratch.block_id_to_idx;
    block_id_to_index.clear();
    // Only track protected liveness for `fixed_entry && !hard_fixed` vregs that
    // actually appear as the source of a copy instruction; no other register is
    // ever queried against `protected_live_out`.
    let protected_ids = scratch.protected_ids.reset();
    let vreg_to_prot_slot = &mut scratch.vreg_to_prot_slot;
    vreg_to_prot_slot.clear();
    if has_any_copy {
        for (vid, &flags) in vreg_flags.iter().enumerate() {
            if (flags & (VREG_FLAG_FIXED_ENTRY | VREG_FLAG_HARD_FIXED | VREG_FLAG_COPY_SRC))
                == (VREG_FLAG_FIXED_ENTRY | VREG_FLAG_COPY_SRC)
            {
                if vreg_to_prot_slot.is_empty() {
                    vreg_to_prot_slot.resize(max_vreg, NO_PROT_SLOT);
                }
                vreg_to_prot_slot[vid] = protected_ids.len() as u32;
                protected_ids.push(VirtualRegisterId(vid as u32));
            }
        }
    }
    let prot_words = protected_ids.len().div_ceil(64);
    let has_protected_candidates = prot_words > 0;
    let prot_succ_offsets = scratch.prot_succ_offsets.reset();
    let prot_succ_targets = scratch.prot_succ_targets.reset();
    let prot_pred_offsets = scratch.prot_pred_offsets.reset();
    let prot_pred_targets = scratch.prot_pred_targets.reset();
    let prot_write_cursors = scratch.prot_write_cursors.reset();
    let prot_worklist = scratch.prot_worklist.reset();
    let prot_in_worklist = scratch.prot_in_worklist.reset();
    let protected_live_out = scratch.protected_live_out.reset();
    let mut prot_cfg_built = false;
    let mut prot_has_edges = false;

    // Protect every instruction belonging to a NormalizedForeignCall operation
    // (argument setup, stack restore, scalar/structural result normalization,
    // and each scalar argument's pinned `defining_operation`) so Stage 03
    // `foreign_call_plans` always sees the exact producer and transport.
    let protected_foreign_ops_buf = scratch.protected_foreign_ops_buf.reset();
    if has_foreign_call || !function.normalized_foreign_calls.is_empty() {
        collect_protected_foreign_ops_into(function, protected_foreign_ops_buf);
    }
    let protected_foreign_ops: &[semantic_vocabulary::OperationId] = protected_foreign_ops_buf;
    let protected_foreign_return_insts = scratch.protected_foreign_return_insts.reset();
    if !function.normalized_foreign_calls.is_empty() {
        collect_foreign_transport_into(function, protected_foreign_return_insts);
    }

    let has_settlements = !function.boundary_settlements.is_empty();
    let settled_blocks = &mut scratch.settled_blocks_buf;
    settled_blocks.clear();
    if has_settlements {
        for settlement in &function.boundary_settlements {
            settled_blocks.insert(settlement.block.0);
        }
    }

    let mut has_view_param_ptr = false;
    let mut need_ptr_rebuild = true;
    let mut need_view_ptr_rebuild = !view_places.is_empty();
    let mut need_escaped_rebuild = has_any_cse_load;
    let mut et_dirty = may_have_et_binding;
    // The first operand census already recorded block membership and frame pointers.
    let mut refresh_operands = false;
    let mut refresh_vreg_blocks = false;
    let mut refresh_frame_ptrs = false;
    let mut need_dead_store_pass = dse_enabled;
    let mut need_prot_rebuild = has_protected_candidates;
    let has_structural_or_inlined_slots = slot_sizes.iter().any(|(slot, &byte_size)| {
        byte_size > 0
            && matches!(
                slot,
                LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
            )
    });
    let mut any_changed = false;
    let mut any_deleted_mem_or_addr = false;
    let mut may_expose_bool_branch = false;
    let mut may_expose_const_branch = false;
    let mut may_expose_rotate = false;
    let escaped_slots_buf = scratch.escaped_slots_buf.reset();
    let transferred_provs = scratch.transferred_provs.reset();
    let drop_indices = scratch.drop_indices.reset();
    let et_accessed_slots = scratch.et_accessed_slots.reset();
    let view_param_places = &mut scratch.view_param_places;
    let view_stack_by_value = &mut scratch.view_stack_by_value;
    let view_abi_zero = &mut scratch.view_abi_zero;
    let view_incoming_addr = &mut scratch.view_incoming_addr;
    let view_param_ptr = &mut scratch.view_param_ptr;
    let view_param_edges = scratch.view_param_edges.retained();
    let view_param_queue = scratch.view_param_queue.retained();
    let mut has_view_param_places = false;
    if !view_places.is_empty() {
        view_param_places.clear();
        view_stack_by_value.clear();
        if let Some(structural) = &function.structural {
            for parameter in structural.parameters.iter() {
                if view_places.binary_search(&parameter.semantic.place).is_ok() {
                    view_param_places.insert(parameter.semantic.place);
                    if matches!(
                        parameter.target.placement.locations.first(),
                        Some(calling_conventions::ValueLocation::Stack { .. })
                    ) {
                        view_stack_by_value.insert(parameter.semantic.place);
                    }
                }
            }
        }
        for (_, parameters) in &function.structural_block_parameters {
            for parameter in parameters.iter() {
                if view_places.binary_search(&parameter.place).is_ok() {
                    view_param_places.insert(parameter.place);
                }
            }
        }
        has_view_param_places = !view_param_places.is_empty();
    }
    loop {
        let mut changed = false;
        let mut operands_changed = false;
        let mut pointer_operands_changed = false;
        let mut touched_frame_ptr = false;
        let mut ext_forwarded = false;
        let mut deleted_any = false;
        let mut deleted_addr_this_round = false;
        let mut deleted_memory_instruction = false;
        let mut touched_protected = false;
        let mut dead_may_affect_forward = false;
        let mut dse_changed = false;
        let mut et_changed_outer = false;
        let is_prot = |v: VirtualRegisterId| {
            has_protected_candidates
                && vreg_to_prot_slot
                    .get(v.0 as usize)
                    .copied()
                    .unwrap_or(NO_PROT_SLOT)
                    != NO_PROT_SLOT
        };

        if need_view_ptr_rebuild && has_view_param_places {
            view_param_ptr.clear();
            view_abi_zero.clear();
            view_incoming_addr.clear();
            view_param_queue.clear();
            let mut has_abi_zero = false;
            let mut seeded_any = false;
            for register in &function.virtual_registers {
                match register.origin {
                    VirtualRegisterOrigin::StructuralParameter { place, .. }
                        if view_param_places.contains(&place) && !is_multi_def(register.id) =>
                    {
                        if view_param_ptr.insert(register.id.0, (place, 0)).is_none() {
                            view_param_queue.push(register.id);
                            seeded_any = true;
                        }
                    }
                    VirtualRegisterOrigin::AbiTransport {
                        place,
                        byte_offset: 0,
                        ..
                    } if view_param_places.contains(&place) => {
                        view_abi_zero.insert(register.id.0, place);
                        has_abi_zero = true;
                    }
                    VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::AbiTransport { .. }
                    | VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::ActivationOwner
                    | VirtualRegisterOrigin::BlockParameter { .. }
                    | VirtualRegisterOrigin::InstructionScratch { .. }
                    | VirtualRegisterOrigin::StructuralObservation { .. }
                    | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                    | VirtualRegisterOrigin::SpillAddress { .. }
                    | VirtualRegisterOrigin::InstructionResult { .. } => {}
                }
            }
            if (seeded_any && (has_any_copy || has_any_address_offset)) || has_abi_zero {
                view_param_edges.clear();
                let mut any_incoming_addr = false;
                for block in &function.blocks {
                    for inst in &block.instructions {
                        if let SelectedInstructionKind::FrameAddress { slot, byte_offset } =
                            inst.kind
                        {
                            if has_abi_zero
                                && matches!(slot.expand(), FrameStorageSlotId::Incoming { .. })
                                && let Some(dst_op) = inst.operands.first()
                            {
                                let destination = dst_op.virtual_register;
                                if !is_multi_def(destination) {
                                    if let Some(&place) = view_abi_zero.get(destination.0)
                                        && view_stack_by_value.contains(&place)
                                        && view_param_ptr
                                            .insert(destination.0, (place, byte_offset))
                                            .is_none()
                                    {
                                        view_param_queue.push(destination);
                                        seeded_any = true;
                                    }
                                    if byte_offset == 0 {
                                        view_incoming_addr.insert(destination.0);
                                        any_incoming_addr = true;
                                    }
                                }
                            }
                        } else if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                            && inst.operands.len() == 2
                        {
                            let destination = inst.operands[1].virtual_register;
                            if !is_multi_def(destination) {
                                view_param_edges.push((
                                    inst.operands[0].virtual_register,
                                    destination,
                                    0,
                                ));
                            }
                        } else if let SelectedInstructionKind::AddressOffset { byte_offset } =
                            inst.kind
                            && inst.operands.len() == 2
                        {
                            let destination = inst.operands[1].virtual_register;
                            if !is_multi_def(destination) {
                                view_param_edges.push((
                                    inst.operands[0].virtual_register,
                                    destination,
                                    byte_offset,
                                ));
                            }
                        }
                    }
                }
                if any_incoming_addr {
                    for block in &function.blocks {
                        for inst in &block.instructions {
                            if let SelectedInstructionKind::Load64 { byte_offset: 0 } = inst.kind
                                && inst.operands.len() == 2
                                && view_incoming_addr.contains(inst.operands[0].virtual_register.0)
                            {
                                let destination = inst.operands[1].virtual_register;
                                if !is_multi_def(destination)
                                    && let Some(&place) = view_abi_zero.get(destination.0)
                                    && !view_stack_by_value.contains(&place)
                                    && view_param_ptr.insert(destination.0, (place, 0)).is_none()
                                {
                                    view_param_queue.push(destination);
                                    seeded_any = true;
                                }
                            }
                        }
                    }
                }
                if seeded_any && !view_param_edges.is_empty() {
                    view_param_edges.sort_unstable_by_key(|edge| edge.0.0);
                    let mut head = 0usize;
                    while head < view_param_queue.len() {
                        let source = view_param_queue[head];
                        head += 1;
                        let Some(&(place, base_off)) = view_param_ptr.get(source.0) else {
                            continue;
                        };
                        let start = view_param_edges.partition_point(|edge| edge.0.0 < source.0);
                        for &(edge_src, destination, add_off) in &view_param_edges[start..] {
                            if edge_src != source {
                                break;
                            }
                            if let Some(sum) = base_off.checked_add(add_off)
                                && !view_param_ptr.contains_key(destination.0)
                            {
                                view_param_ptr.insert(destination.0, (place, sum));
                                view_param_queue.push(destination);
                            }
                        }
                    }
                }
            }
            has_view_param_ptr = seeded_any;
        }
        let view_desc_load_key =
            |inst: &SelectedInstruction| -> Option<(semantic_vocabulary::PlaceId, u32)> {
                if !has_view_param_ptr {
                    return None;
                }
                let SelectedInstructionKind::Load64 { byte_offset } = inst.kind else {
                    return None;
                };
                if inst.operands.len() != 2
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Def
                    || !inst.clobbers.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.implicit_uses.is_empty()
                    || obligation_read_insts.contains(inst.id.0)
                {
                    return None;
                }
                let &(place, base_off) = view_param_ptr.get(inst.operands[0].virtual_register.0)?;
                let total_off = base_off.checked_add(byte_offset)?;
                matches!(total_off, 0 | 8).then_some((place, total_off))
            };

        if refresh_operands && (refresh_vreg_blocks || refresh_frame_ptrs) {
            if refresh_vreg_blocks {
                vreg_single_block.fill(UNSEEN_BLOCK);
            }
            if refresh_frame_ptrs {
                frame_roots.clear();
                fptr_edges.clear();
            }
            for (b_idx, block) in function.blocks.iter().enumerate() {
                for (position, inst) in block_instructions(block).enumerate() {
                    if refresh_frame_ptrs && position < block.instructions.len() {
                        record_frame_pointer_candidate(inst, frame_roots, fptr_edges);
                    }
                    if refresh_vreg_blocks {
                        for operand in &inst.operands {
                            record_vreg_block(vreg_single_block, operand.virtual_register, b_idx);
                        }
                    }
                }
                if !refresh_vreg_blocks {
                    continue;
                }
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, register| {
                        if matches!(
                            role,
                            EdgeRegister::Argument
                                | EdgeRegister::Parameter
                                | EdgeRegister::Structural
                                | EdgeRegister::Case
                                | EdgeRegister::CaseParameter
                        ) {
                            record_vreg_block(vreg_single_block, register, b_idx);
                        }
                    });
                }
            }
        }

        // Function-wide FrameAddress -> (FrameStorageSlotId, byte_offset) tracking,
        // plus read-only slot detection so immutable Parameter/Local slots can reuse
        // Load64 / PackedLoad128 across stores to unrelated pointers and delete dead loads.
        if need_ptr_rebuild {
            frame_slot_ptr.clear();
            if has_any_frame_address {
                for &(destination, slot, byte_offset) in frame_roots.iter() {
                    if !is_multi_def(destination) {
                        frame_slot_ptr.insert(destination.0, (slot, byte_offset));
                    }
                }
                fptr_edges.retain(|&(_, destination, _)| !is_multi_def(destination));
                for _ in 0..4 {
                    let mut added = false;
                    for &(src, destination_register, add_off) in fptr_edges.iter() {
                        if let Some(&(slot, base_off)) = frame_slot_ptr.get(src.0)
                            && let Some(sum) = base_off.checked_add(add_off)
                            && !frame_slot_ptr.contains_key(destination_register.0)
                        {
                            frame_slot_ptr.insert(destination_register.0, (slot, sum));
                            added = true;
                        }
                    }
                    if !added {
                        break;
                    }
                }
            }
        }
        if need_escaped_rebuild && has_any_cse_load {
            escaped_slots_buf.clear();
            if has_any_frame_address || has_any_structural_binding {
                for block in &function.blocks {
                    if has_any_frame_address {
                        for inst in &block.instructions {
                            if let SelectedInstructionKind::FrameAddress { slot, .. } = inst.kind
                                && (inst.operands.is_empty()
                                    || !frame_slot_ptr
                                        .contains_key(inst.operands[0].virtual_register.0))
                            {
                                escaped_slots_buf.push(slot.expand());
                            }
                            for (pos, op) in inst.operands.iter().enumerate() {
                                if matches!(op.access, RegisterOperandAccess::Def) {
                                    continue;
                                }
                                let Some(&(slot, _)) = frame_slot_ptr.get(op.virtual_register.0)
                                else {
                                    continue;
                                };
                                let safe_propagated_pointer = pos == 0
                                    && matches!(
                                        inst.kind,
                                        SelectedInstructionKind::CopyI64
                                            | SelectedInstructionKind::AddressOffset { .. }
                                    )
                                    && inst.operands.len() == 2
                                    && frame_slot_ptr
                                        .contains_key(inst.operands[1].virtual_register.0);
                                let safe_use = safe_propagated_pointer
                                    || (pos == 0
                                        && (matches!(
                                            inst.kind,
                                            SelectedInstructionKind::CopyBytes
                                                | SelectedInstructionKind::ZeroBytes
                                        ) || pointer_access(&inst.kind).is_some()))
                                    || (pos == 1
                                        && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                                    || packed_op_spec(&inst.kind)
                                        .is_some_and(|spec| pos <= spec.in_count);
                                if !safe_use {
                                    escaped_slots_buf.push(slot);
                                }
                            }
                        }
                        let term = terminator_instruction(&block.terminator);
                        for op in &term.operands {
                            if let Some(&(slot, _)) = frame_slot_ptr.get(op.virtual_register.0) {
                                escaped_slots_buf.push(slot);
                            }
                        }
                    }
                    for succ in terminator_successors(&block.terminator) {
                        if has_any_frame_address {
                            successor_registers(succ, |role, register| {
                                if !matches!(
                                    role,
                                    EdgeRegister::Parameter | EdgeRegister::CaseParameter
                                ) && let Some(&(slot, _)) = frame_slot_ptr.get(register.0)
                                {
                                    escaped_slots_buf.push(slot);
                                }
                            });
                        }
                        for sb in &succ.structural_bindings {
                            if let selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Local(s),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Local(s),
                            ..
                        } = sb.transport
                        {
                            escaped_slots_buf.push(FrameStorageSlotId::Local(s));
                        }
                        }
                    }
                }
            }
            if escaped_slots_buf.len() > 1 {
                if !escaped_slots_buf.is_sorted() {
                    escaped_slots_buf.sort_unstable();
                }
                escaped_slots_buf.dedup();
            }
            need_escaped_rebuild = false;
        }
        let escaped_slots_slice = escaped_slots_buf.as_slice();
        let is_escaped_slot = |slot: &FrameStorageSlotId| -> bool {
            !escaped_slots_slice.is_empty() && escaped_slots_slice.binary_search(slot).is_ok()
        };

        // Protected live-out sets are built lazily inside `within_live_range`
        // only when an eligible `fixed_entry && !hard_fixed` copy source actually
        // queries liveness in a block that has successors.
        let ensure_protected_liveness =
            |function: &SelectedFunction,
             prot_cfg_built: &mut bool,
             prot_has_edges: &mut bool,
             need_prot_rebuild: &mut bool,
             block_id_to_index: &mut StampMap<usize>,
             prot_succ_offsets: &mut Vec<usize>,
             prot_succ_targets: &mut Vec<usize>,
             prot_pred_offsets: &mut Vec<usize>,
             prot_pred_targets: &mut Vec<usize>,
             prot_write_cursors: &mut Vec<usize>,
             prot_worklist: &mut Vec<usize>,
             prot_in_worklist: &mut Vec<bool>,
             protected_live_out: &mut Vec<u64>,
             block_params: &mut ScratchArena<u64>,
             protected_use_before_def_arena: &mut ScratchArena<u64>,
             protected_def_arena: &mut ScratchArena<u64>,
             protected_live_in_arena: &mut ScratchArena<u64>| {
                if !*prot_cfg_built {
                    *prot_cfg_built = true;
                    block_id_to_index.clear();
                    for (index, block) in function.blocks.iter().enumerate() {
                        block_id_to_index.insert(block.id.0, index);
                    }
                    prot_succ_offsets.clear();
                    prot_succ_offsets.reserve(num_blocks + 1);
                    prot_succ_targets.clear();
                    for block in &function.blocks {
                        prot_succ_offsets.push(prot_succ_targets.len());
                        for succ in terminator_successors(&block.terminator) {
                            let target_index = block_id_to_index
                                .get(succ.block.0)
                                .copied()
                                .unwrap_or(usize::MAX);
                            if target_index != usize::MAX {
                                prot_succ_targets.push(target_index);
                            }
                        }
                    }
                    prot_succ_offsets.push(prot_succ_targets.len());
                    *prot_has_edges = !prot_succ_targets.is_empty();
                    if *prot_has_edges {
                        prot_pred_offsets.clear();
                        prot_pred_targets.clear();
                        prot_write_cursors.clear();
                        build_predecessor_csr_into(
                            num_blocks,
                            prot_succ_offsets,
                            prot_succ_targets,
                            prot_write_cursors,
                            prot_pred_offsets,
                            prot_pred_targets,
                        );
                        prot_in_worklist.clear();
                        prot_in_worklist.resize(num_blocks, false);
                    }
                }
                if !*prot_has_edges || !*need_prot_rebuild {
                    return;
                }
                *need_prot_rebuild = false;
                let prot_table_len = num_blocks * prot_words;
                let block_parameters = block_params.filled(prot_table_len, 0u64);
                let protected_use_before_def =
                    protected_use_before_def_arena.filled(prot_table_len, 0u64);
                let protected_def = protected_def_arena.filled(prot_table_len, 0u64);
                let protected_live_in = protected_live_in_arena.filled(prot_table_len, 0u64);
                protected_live_out.clear();
                protected_live_out.resize(prot_table_len, 0);
                for (b_idx, block) in function.blocks.iter().enumerate() {
                    let b_row = b_idx * prot_words;
                    for succ in terminator_successors(&block.terminator) {
                        let t_idx = block_id_to_index
                            .get(succ.block.0)
                            .copied()
                            .unwrap_or(usize::MAX);
                        if t_idx == usize::MAX {
                            continue;
                        }
                        let t_row = t_idx * prot_words;
                        successor_registers(succ, |role, register| {
                            let raw_slot = vreg_to_prot_slot
                                .get(register.0 as usize)
                                .copied()
                                .unwrap_or(NO_PROT_SLOT);
                            if raw_slot == NO_PROT_SLOT {
                                return;
                            }
                            let slot = raw_slot as usize;
                            match role {
                                EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                                    block_parameters[t_row + (slot >> 6)] |= 1u64 << (slot & 63);
                                }
                                EdgeRegister::Argument
                                | EdgeRegister::Structural
                                | EdgeRegister::Case => {
                                    protected_live_out[b_row + (slot >> 6)] |= 1u64 << (slot & 63);
                                }
                            }
                        });
                    }
                }
                for (b_idx, block) in function.blocks.iter().enumerate() {
                    let row = b_idx * prot_words;
                    for inst in &block.instructions {
                        for op in &inst.operands {
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            ) {
                                let raw_slot = vreg_to_prot_slot
                                    .get(op.virtual_register.0 as usize)
                                    .copied()
                                    .unwrap_or(NO_PROT_SLOT);
                                if raw_slot != NO_PROT_SLOT {
                                    let slot = raw_slot as usize;
                                    if (protected_def[row + (slot >> 6)] & (1u64 << (slot & 63)))
                                        == 0
                                    {
                                        protected_use_before_def[row + (slot >> 6)] |=
                                            1u64 << (slot & 63);
                                    }
                                }
                            }
                        }
                        for op in &inst.operands {
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) {
                                let raw_slot = vreg_to_prot_slot
                                    .get(op.virtual_register.0 as usize)
                                    .copied()
                                    .unwrap_or(NO_PROT_SLOT);
                                if raw_slot != NO_PROT_SLOT {
                                    let slot = raw_slot as usize;
                                    protected_def[row + (slot >> 6)] |= 1u64 << (slot & 63);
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
                            let raw_slot = vreg_to_prot_slot
                                .get(op.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(NO_PROT_SLOT);
                            if raw_slot != NO_PROT_SLOT {
                                let slot = raw_slot as usize;
                                if (protected_def[row + (slot >> 6)] & (1u64 << (slot & 63))) == 0 {
                                    protected_use_before_def[row + (slot >> 6)] |=
                                        1u64 << (slot & 63);
                                }
                            }
                        }
                    }
                }
                solve_protected_liveness_worklist(
                    num_blocks,
                    prot_words,
                    prot_succ_offsets,
                    prot_succ_targets,
                    prot_pred_offsets,
                    prot_pred_targets,
                    block_parameters,
                    protected_use_before_def,
                    protected_def,
                    protected_live_in,
                    protected_live_out,
                    prot_worklist,
                    prot_in_worklist,
                );
            };

        let registers = &function.contracts.virtual_registers;
        let register_of = |id: VirtualRegisterId| {
            register_positions
                .get(id.0 as usize)
                .copied()
                .filter(|&position| position != NO_REG_POS)
                .map(|position| &registers[position as usize])
        };
        let reg_class_of = |id| register_of(id).map(|register| register.class);
        let scalar_type_of = |id| register_of(id).map(|register| register.scalar_type);
        let source_value_of = |id| {
            register_of(id).and_then(|register| match register.origin {
                VirtualRegisterOrigin::EntryParameter { source_value, .. }
                | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                | VirtualRegisterOrigin::InstructionResult { source_value, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => {
                    Some(source_value)
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::AbiTransport { .. } => None,
            })
        };

        // Propagate CopyI64, CSE identical Load64/PackedLoad128/PackedLoad256, and forward
        // same-block PackedStore256 -> PackedLoad256 on FrameAddress slots.
        cse_removable_loads.clear();
        for b_idx in 0..num_blocks {
            // This loop removes instructions and substitutes operands. It
            // cannot introduce a copy, extend, float-bits, load64, or store64
            // into a block that previously had none.
            if !block_has_forward_work[b_idx] {
                continue;
            }
            let block = &function.blocks[b_idx];
            let can_transfer_edges_in_block = !(has_settlements
                && settled_blocks.contains(block.id.0))
                && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                && matches!(block.terminator, SelectedTerminator::Jump { .. })
                && !terminator_successors(&block.terminator)
                    .iter()
                    .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
            // Only an eligible fixed-entry root needs this block's exact use
            // positions. Derive them once, before forwarding mutates operands.
            let mut positions_ready = false;
            let mut within_live_range =
                |root: VirtualRegisterId, destination_register: VirtualRegisterId| {
                    if !positions_ready {
                        positions_ready = true;
                        last_use_in_block.clear();
                        defined_in_block.clear();
                        for (inst_idx, inst) in block.instructions.iter().enumerate() {
                            for op in &inst.operands {
                                let vid = op.virtual_register.0;
                                if (vid as usize) < max_vreg {
                                    if matches!(
                                        op.access,
                                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                                    ) {
                                        last_use_in_block.insert(vid, inst_idx);
                                    }
                                    if matches!(
                                        op.access,
                                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                                    ) {
                                        defined_in_block.insert(vid);
                                    }
                                }
                            }
                        }
                        let term = terminator_instruction(&block.terminator);
                        for op in &term.operands {
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            ) && (op.virtual_register.0 as usize) < max_vreg
                            {
                                last_use_in_block.insert(op.virtual_register.0, usize::MAX);
                            }
                        }
                        if has_protected_candidates
                            && !terminator_successors(&block.terminator).is_empty()
                        {
                            ensure_protected_liveness(
                                function,
                                &mut prot_cfg_built,
                                &mut prot_has_edges,
                                &mut need_prot_rebuild,
                                block_id_to_index,
                                prot_succ_offsets,
                                prot_succ_targets,
                                prot_pred_offsets,
                                prot_pred_targets,
                                prot_write_cursors,
                                prot_worklist,
                                prot_in_worklist,
                                protected_live_out,
                                &mut scratch.block_params,
                                &mut scratch.protected_use_before_def,
                                &mut scratch.protected_def,
                                &mut scratch.protected_live_in,
                            );
                            if prot_has_edges {
                                let b_row = b_idx * prot_words;
                                for word_index in 0..prot_words {
                                    let mut live_bits = protected_live_out[b_row + word_index];
                                    while live_bits != 0 {
                                        let slot =
                                            (word_index << 6) + live_bits.trailing_zeros() as usize;
                                        live_bits &= live_bits - 1;
                                        last_use_in_block.insert(protected_ids[slot].0, usize::MAX);
                                    }
                                }
                            }
                        }
                    }
                    !defined_in_block.contains(root.0)
                        && last_use_in_block
                            .get(destination_register.0)
                            .copied()
                            .is_some_and(|du| {
                                last_use_in_block
                                    .get(root.0)
                                    .copied()
                                    .is_some_and(|ru| du <= ru)
                            })
                };
            copy_map.clear();
            let mut has_copy = false;
            known_frame_loads.clear();
            known_ptr_loads.clear();
            known_view_loads.clear();
            known_byte_view_addrs.clear();
            float_to_bits_src.clear();
            ext_source.clear();
            let mut has_ext = false;
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted integer-extend peephole; other instructions are ignored.
                if let Some(ext_bytes) = match inst.kind {
                    SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ZeroExtendU32 => Some(4u8),
                    SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::ZeroExtendU16 => Some(2u8),
                    SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::ZeroExtendU8 => Some(1u8),
                    _ => None,
                } && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && is_pure_scalar_provenance(&inst.provenance)
                {
                    let src = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let root = copy_map.get(src.0).copied().unwrap_or(src);
                    if root != destination_register
                        && !is_multi_def(root)
                        && !is_multi_def(destination_register)
                        && !is_fixed_entry(root)
                        && !is_fixed_entry(destination_register)
                        && reg_class_of(root) == reg_class_of(destination_register)
                    {
                        ext_source.insert(destination_register.0, (root, ext_bytes));
                        has_ext = true;
                    }
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::Float32ToBits | SelectedInstructionKind::Float64ToBits
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                {
                    let is_f64 = matches!(inst.kind, SelectedInstructionKind::Float64ToBits);
                    let expected_type = if is_f64 {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64)
                    } else {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary32)
                    };
                    let src = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let root = copy_map.get(src.0).copied().unwrap_or(src);
                    if !is_multi_def(root)
                        && !is_multi_def(destination_register)
                        && !is_fixed_entry(root)
                        && scalar_type_of(root) == Some(expected_type)
                    {
                        float_to_bits_src.insert(destination_register.0, (root, is_f64));
                    }
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::BitsToFloat32 | SelectedInstructionKind::BitsToFloat64
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && is_pure_provenance(&inst.provenance)
                    && !has_protected_foreign_op(inst, protected_foreign_ops)
                {
                    let is_f64 = matches!(inst.kind, SelectedInstructionKind::BitsToFloat64);
                    let expected_type = if is_f64 {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64)
                    } else {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary32)
                    };
                    let src = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let root_bits = copy_map.get(src.0).copied().unwrap_or(src);
                    if let Some(&(xmm_src, src_is_f64)) = float_to_bits_src.get(root_bits.0)
                        && src_is_f64 == is_f64
                        && xmm_src != destination_register
                        && !is_multi_def(destination_register)
                        && !is_fixed_entry(destination_register)
                        && scalar_type_of(destination_register) == Some(expected_type)
                        && reg_class_of(xmm_src) == reg_class_of(destination_register)
                        && (num_blocks == 1
                            || vreg_single_block
                                .get(destination_register.0 as usize)
                                .copied()
                                == Some(b_idx as u32))
                    {
                        copy_map.insert(destination_register.0, xmm_src);
                        has_copy = true;
                    }
                }
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::PackedCopy128Reg
                        | SelectedInstructionKind::PackedCopy512Reg
                        | SelectedInstructionKind::PackedCopy256Reg
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && !inst.provenance.has_any_obligations()
                    && ((matches!(inst.kind, SelectedInstructionKind::CopyI64)
                        && !matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. }))
                        || (matches!(
                            inst.kind,
                            SelectedInstructionKind::PackedCopy128Reg
                                | SelectedInstructionKind::PackedCopy512Reg
                                | SelectedInstructionKind::PackedCopy256Reg
                        ) && inst.provenance.edges_slice().is_empty()))
                    && !has_protected_foreign_op(inst, protected_foreign_ops)
                {
                    let src = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    let root = copy_map.get(src.0).copied().unwrap_or(src);
                    if src != destination_register
                        && root != destination_register
                        && !is_multi_def(src)
                        && !is_multi_def(root)
                        && !is_multi_def(destination_register)
                        && !is_fixed_entry(destination_register)
                        && reg_class_of(root) == reg_class_of(destination_register)
                        && (num_blocks == 1
                            || vreg_single_block
                                .get(destination_register.0 as usize)
                                .copied()
                                == Some(b_idx as u32))
                        && (!is_fixed_entry(root)
                            || (!is_hard_fixed(root)
                                && within_live_range(root, destination_register)))
                    {
                        copy_map.insert(destination_register.0, root);
                        has_copy = true;
                    }
                } else if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                    && inst.operands.len() == 3
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && !inst.operands[2].early_clobber
                    && is_pure_scalar_provenance(&inst.provenance)
                    && !has_protected_foreign_op(inst, protected_foreign_ops)
                {
                    let a = copy_map
                        .get(inst.operands[0].virtual_register.0)
                        .copied()
                        .unwrap_or(inst.operands[0].virtual_register);
                    let b = copy_map
                        .get(inst.operands[1].virtual_register.0)
                        .copied()
                        .unwrap_or(inst.operands[1].virtual_register);
                    let destination_register = inst.operands[2].virtual_register;
                    if !is_multi_def(a)
                        && !is_multi_def(b)
                        && !is_multi_def(destination_register)
                        && !is_fixed_entry(destination_register)
                    {
                        let key = (a, b);
                        if let Some(prev) =
                            known_byte_view_addrs.lookup_or_insert(key, destination_register)
                            && prev != destination_register
                            && !is_fixed_entry(prev)
                            && reg_class_of(prev) == reg_class_of(destination_register)
                            && (num_blocks == 1
                                || vreg_single_block
                                    .get(destination_register.0 as usize)
                                    .copied()
                                    == Some(b_idx as u32))
                        {
                            copy_map.insert(destination_register.0, prev);
                            has_copy = true;
                        }
                    }
                } else if let SelectedInstructionKind::Load64Frame { slot, byte_offset } = inst.kind
                {
                    if !inst.operands.is_empty()
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && inst.operands[1..].iter().all(|o| {
                            !matches!(
                                o.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            )
                        })
                        && (is_pure_provenance(&inst.provenance)
                            || (plain_reads.get(inst.id.0) == Some(&true)
                                && !inst.provenance.has_any_obligations()
                                && (inst.provenance.edges_slice().is_empty()
                                    || can_transfer_edges_in_block)
                                && inst.implicit_uses.is_empty()
                                && inst.implicit_defs.is_empty()
                                && inst.clobbers.is_empty()))
                        && !obligation_read_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, protected_foreign_ops)
                    {
                        let destination_register = inst.operands[0].virtual_register;
                        let is_edge_structural_observation =
                            matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                                && matches!(
                                    register_of(destination_register)
                                        .map(|register| register.origin),
                                    Some(VirtualRegisterOrigin::StructuralObservation { .. })
                                );
                        if !is_edge_structural_observation
                            && !is_multi_def(destination_register)
                            && !is_fixed_entry(destination_register)
                        {
                            let key = (slot.expand(), byte_offset, 8u8);
                            if let Some(prev) =
                                known_frame_loads.lookup_or_insert(key, destination_register)
                            {
                                let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                if prev != destination_register
                                    && !is_fixed_entry(root)
                                    && reg_class_of(root) == reg_class_of(destination_register)
                                    && (num_blocks == 1
                                        || vreg_single_block
                                            .get(destination_register.0 as usize)
                                            .copied()
                                            == Some(b_idx as u32))
                                {
                                    copy_map.insert(destination_register.0, root);
                                    has_copy = true;
                                    cse_removable_loads.insert(inst.id.0);
                                }
                            }
                        }
                    }
                } else if let SelectedInstructionKind::Load64 { byte_offset }
                | SelectedInstructionKind::PackedLoad128 { byte_offset }
                | SelectedInstructionKind::PackedLoad512 { byte_offset }
                | SelectedInstructionKind::PackedLoad256 { byte_offset } = inst.kind
                {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("branch matches Load64/PackedLoad128/PackedLoad256")
                        .2 as u8;
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && (is_pure_provenance(&inst.provenance)
                            || (plain_reads.get(inst.id.0) == Some(&true)
                                && !inst.provenance.has_any_obligations()
                                && (inst.provenance.edges_slice().is_empty()
                                    || can_transfer_edges_in_block)
                                && inst.operands[0].access == RegisterOperandAccess::Use
                                && inst.operands[1].access == RegisterOperandAccess::Def
                                && inst.implicit_uses.is_empty()
                                && inst.implicit_defs.is_empty()
                                && inst.clobbers.is_empty()
                                && view_desc_load_key(inst).is_none()))
                        && !obligation_read_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, protected_foreign_ops)
                    {
                        let destination_register = inst.operands[1].virtual_register;
                        let is_edge_structural_observation =
                            matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                                && matches!(
                                    register_of(destination_register)
                                        .map(|register| register.origin),
                                    Some(VirtualRegisterOrigin::StructuralObservation { .. })
                                );
                        if !is_edge_structural_observation
                            && let Some(&(slot, base_off)) =
                                frame_slot_ptr.get(inst.operands[0].virtual_register.0)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            if !is_multi_def(destination_register)
                                && !is_fixed_entry(destination_register)
                            {
                                let key = (slot, total_off, width);
                                if let Some(prev) =
                                    known_frame_loads.lookup_or_insert(key, destination_register)
                                {
                                    let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                    if prev != destination_register
                                        && !is_fixed_entry(root)
                                        && reg_class_of(root) == reg_class_of(destination_register)
                                        && (num_blocks == 1
                                            || vreg_single_block
                                                .get(destination_register.0 as usize)
                                                .copied()
                                                == Some(b_idx as u32))
                                    {
                                        copy_map.insert(destination_register.0, root);
                                        has_copy = true;
                                    }
                                }
                            }
                        } else if !is_edge_structural_observation
                            && let Some(view_key) = view_desc_load_key(inst)
                            && !is_multi_def(destination_register)
                            && !is_fixed_entry(destination_register)
                        {
                            if let Some(prev) =
                                known_view_loads.lookup_or_insert(view_key, destination_register)
                            {
                                let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                if prev != destination_register
                                    && !is_fixed_entry(root)
                                    && reg_class_of(root) == reg_class_of(destination_register)
                                    && (num_blocks == 1
                                        || vreg_single_block
                                            .get(destination_register.0 as usize)
                                            .copied()
                                            == Some(b_idx as u32))
                                {
                                    copy_map.insert(destination_register.0, root);
                                    has_copy = true;
                                }
                            }
                        } else if !is_edge_structural_observation
                            && !is_multi_def(destination_register)
                            && !is_fixed_entry(destination_register)
                        {
                            let raw_pointer = inst.operands[0].virtual_register;
                            let pointer =
                                copy_map.get(raw_pointer.0).copied().unwrap_or(raw_pointer);
                            if !is_multi_def(pointer) {
                                let key = (pointer, byte_offset, width);
                                if let Some(prev) =
                                    known_ptr_loads.lookup_or_insert(key, destination_register)
                                {
                                    let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                    if prev != destination_register
                                        && !is_fixed_entry(root)
                                        && reg_class_of(root) == reg_class_of(destination_register)
                                        && (num_blocks == 1
                                            || vreg_single_block
                                                .get(destination_register.0 as usize)
                                                .copied()
                                                == Some(b_idx as u32))
                                    {
                                        copy_map.insert(destination_register.0, root);
                                        has_copy = true;
                                        cse_removable_loads.insert(inst.id.0);
                                    }
                                }
                            }
                        }
                    }
                } else if let SelectedInstructionKind::PackedStore512 { byte_offset }
                | SelectedInstructionKind::PackedStore256 { byte_offset }
                | SelectedInstructionKind::PackedStore128 { byte_offset }
                | SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: 8,
                } = inst.kind
                {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("branch matches PackedStore256/PackedStore128/Store(8)")
                        .2 as u8;
                    if let Some(&(slot, base_off)) = inst
                        .operands
                        .first()
                        .and_then(|o| frame_slot_ptr.get(o.virtual_register.0))
                    {
                        if is_escaped_slot(&slot) {
                            known_ptr_loads.clear();
                        }
                        if let Some(total_off) = base_off.checked_add(byte_offset) {
                            let write_width = u32::from(width);
                            known_frame_loads.retain(|&(s, o, lw), _| {
                                s != slot || disjoint_frame_range(o, lw, total_off, write_width)
                            });
                            if allow_store_forwarding
                                && has_any_cse_load
                                && inst.operands.len() == 2
                                && inst.operands[0].access == RegisterOperandAccess::Use
                                && inst.operands[1].access == RegisterOperandAccess::Use
                                && inst.operands[0].fixed_view.is_none()
                                && inst.operands[1].fixed_view.is_none()
                                && !inst.operands[0].early_clobber
                                && !inst.operands[1].early_clobber
                            {
                                let src = inst.operands[1].virtual_register;
                                let root = copy_map.get(src.0).copied().unwrap_or(src);
                                if !is_multi_def(root) && !is_fixed_entry(root) {
                                    known_frame_loads.insert((slot, total_off, width), root);
                                }
                            }
                        } else {
                            if !known_frame_loads.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| s != slot);
                            }
                        }
                    } else {
                        if !known_frame_loads.is_empty() && !escaped_slots_slice.is_empty() {
                            known_frame_loads.retain(|&(s, _, _), _| !is_escaped_slot(&s));
                        }
                        if let Some(address) = inst.operands.first()
                            && address.access == RegisterOperandAccess::Use
                        {
                            let raw = address.virtual_register;
                            let base = copy_map.get(raw.0).copied().unwrap_or(raw);
                            known_ptr_loads.retain(|&load, _| {
                                !is_multi_def(base)
                                    && disjoint_pointer_access(load, (base, byte_offset, width))
                            });
                        } else {
                            known_ptr_loads.clear();
                        }
                    }
                    if !known_view_loads.is_empty()
                        && has_view_param_ptr
                        && let Some(&(place, _)) = inst
                            .operands
                            .first()
                            .and_then(|o| view_param_ptr.get(o.virtual_register.0))
                    {
                        known_view_loads.retain(|&(p, _), _| p != place);
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if let SelectedInstructionKind::Store64 { slot, byte_offset } = inst.kind {
                    if !known_frame_loads.is_empty() {
                        known_frame_loads.retain(|&(s, o, lw), _| {
                            s != slot.expand() || disjoint_frame_range(o, lw, byte_offset, 8)
                        });
                    }
                    if is_escaped_slot(&slot.expand()) {
                        known_ptr_loads.clear();
                    }
                    if allow_store_forwarding
                        && has_any_cse_load
                        && !inst.operands.is_empty()
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[0].fixed_view.is_none()
                        && !inst.operands[0].early_clobber
                    {
                        let src = inst.operands[0].virtual_register;
                        let root = copy_map.get(src.0).copied().unwrap_or(src);
                        if !is_multi_def(root) && !is_fixed_entry(root) {
                            known_frame_loads.insert((slot.expand(), byte_offset, 8), root);
                        }
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if !known_frame_loads.is_empty()
                    || !known_ptr_loads.is_empty()
                    || !known_view_loads.is_empty()
                {
                    if let Some((slot, true, ..)) = direct_frame_access(&inst.kind) {
                        if !known_frame_loads.is_empty() {
                            known_frame_loads.retain(|&(s, _, _), _| s != slot);
                        }
                        if is_escaped_slot(&slot) {
                            known_ptr_loads.clear();
                        }
                        if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                            known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                        }
                    } else if pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyBytes | SelectedInstructionKind::ZeroBytes
                        )
                    {
                        let destination_index =
                            usize::from(matches!(inst.kind, SelectedInstructionKind::CopyBytes));
                        if let Some(&(slot, base_off)) = inst
                            .operands
                            .get(destination_index)
                            .and_then(|o| frame_slot_ptr.get(o.virtual_register.0))
                        {
                            if let Some((true, byte_offset, width)) = pointer_access(&inst.kind)
                                && let Some(total_off) = base_off.checked_add(byte_offset)
                                && let Ok(w32) = u32::try_from(width)
                            {
                                known_frame_loads.retain(|&(s, o, lw), _| {
                                    s != slot || disjoint_frame_range(o, lw, total_off, w32)
                                });
                            } else if !known_frame_loads.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| s != slot);
                            }
                            if is_escaped_slot(&slot) {
                                known_ptr_loads.clear();
                            }
                        } else {
                            if !known_frame_loads.is_empty() && !escaped_slots_slice.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| !is_escaped_slot(&s));
                            }
                            known_ptr_loads.clear();
                        }
                        if !known_view_loads.is_empty()
                            && has_view_param_ptr
                            && let Some(&(place, _)) = inst
                                .operands
                                .get(destination_index)
                                .and_then(|o| view_param_ptr.get(o.virtual_register.0))
                        {
                            known_view_loads.retain(|&(p, _), _| p != place);
                        }
                        if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                            known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                        }
                    } else if let Some(spec) = packed_op_spec(&inst.kind) {
                        if let Some(&(slot, _)) = inst
                            .operands
                            .get(spec.in_count)
                            .and_then(|o| frame_slot_ptr.get(o.virtual_register.0))
                        {
                            if !known_frame_loads.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| s != slot);
                            }
                            if is_escaped_slot(&slot) {
                                known_ptr_loads.clear();
                            }
                        } else {
                            if !known_frame_loads.is_empty() && !escaped_slots_slice.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| !is_escaped_slot(&s));
                            }
                            known_ptr_loads.clear();
                        }
                        if !known_view_loads.is_empty()
                            && has_view_param_ptr
                            && let Some(&(place, _)) = inst
                                .operands
                                .get(spec.in_count)
                                .and_then(|o| view_param_ptr.get(o.virtual_register.0))
                        {
                            known_view_loads.retain(|&(p, _), _| p != place);
                        }
                        if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                            known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                        }
                    } else if !inst.kind.preserves_external_loads() {
                        known_frame_loads.clear();
                        known_ptr_loads.clear();
                        known_view_loads.clear();
                    }
                }
            }
            if has_copy || has_ext {
                let block = &mut function.blocks[b_idx];
                for inst in &mut block.instructions {
                    if has_copy {
                        let mut tied_mask = 0u64;
                        let high_tied = scratch.high_tied.reset();
                        for o in &inst.operands {
                            if let Some(tied) = o.tied_to {
                                let pos = usize::from(tied);
                                if pos < 64 {
                                    tied_mask |= 1u64 << pos;
                                } else {
                                    high_tied.push(pos);
                                }
                            }
                        }
                        let is_exact_arithmetic = carries_exact_token(&inst.kind);
                        for (op_pos, op) in inst.operands.iter_mut().enumerate() {
                            let is_tied_source = if op_pos < 64 {
                                (tied_mask & (1u64 << op_pos)) != 0
                            } else {
                                high_tied.contains(&op_pos)
                            };
                            if matches!(op.access, RegisterOperandAccess::Use)
                                && op.fixed_view.is_none()
                                && op.tied_to.is_none()
                                && !is_tied_source
                                && let Some(&rep) = copy_map.get(op.virtual_register.0)
                                && (!is_exact_arithmetic
                                    || source_value_of(op.virtual_register).is_none()
                                    || source_value_of(op.virtual_register) == source_value_of(rep))
                            {
                                let old_reg = op.virtual_register;
                                forward_read(use_counts, op, rep);
                                if is_prot(old_reg) || is_prot(rep) {
                                    touched_protected = true;
                                }
                                if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CopyI64
                                        | SelectedInstructionKind::AddressOffset { .. }
                                        | SelectedInstructionKind::Load64 { byte_offset: 0 }
                                ) {
                                    pointer_operands_changed = true;
                                }
                                if has_any_frame_address
                                    && (frame_slot_ptr.contains_key(old_reg.0)
                                        || frame_slot_ptr.contains_key(rep.0))
                                {
                                    touched_frame_ptr = true;
                                }
                                if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CompareI64
                                        | SelectedInstructionKind::CompareI64Immediate { .. }
                                        | SelectedInstructionKind::CompareI64Zero
                                        | SelectedInstructionKind::CopyI64
                                ) {
                                    may_expose_const_branch = true;
                                }
                                if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CompareI64
                                        | SelectedInstructionKind::CompareI64Immediate { .. }
                                        | SelectedInstructionKind::CompareI64Zero
                                        | SelectedInstructionKind::BranchIfNonZeroI64
                                ) || vreg_flags
                                    .get(old_reg.0 as usize)
                                    .is_some_and(|&f| (f & VREG_FLAG_BOOL_MAT_DEF) != 0)
                                {
                                    may_expose_bool_branch = true;
                                }
                                may_expose_rotate = true;
                                changed = true;
                                operands_changed = true;
                            }
                        }
                    }
                    if has_ext {
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Targeted narrow-store extension bypass; unmatched instructions keep their original operands.
                        let narrow_store: Option<(usize, u8)> = match inst.kind {
                            SelectedInstructionKind::Store { byte_size, .. }
                                if byte_size < 8 && inst.operands.len() == 2 =>
                            {
                                Some((1, byte_size))
                            }
                            SelectedInstructionKind::StoreIndexed { byte_size, .. }
                                if byte_size < 8 && inst.operands.len() == 3 =>
                            {
                                Some((2, byte_size))
                            }
                            SelectedInstructionKind::Store8Frame { .. }
                                if !inst.operands.is_empty() =>
                            {
                                Some((0, 1))
                            }
                            SelectedInstructionKind::Store16Frame { .. }
                                if !inst.operands.is_empty() =>
                            {
                                Some((0, 2))
                            }
                            SelectedInstructionKind::Store32Frame { .. }
                                if !inst.operands.is_empty() =>
                            {
                                Some((0, 4))
                            }
                            _ => None,
                        };
                        if let Some((val_idx, store_bytes)) = narrow_store {
                            let op = &mut inst.operands[val_idx];
                            if matches!(op.access, RegisterOperandAccess::Use)
                                && op.fixed_view.is_none()
                                && op.tied_to.is_none()
                                && let Some(&(raw_src, ext_bytes)) =
                                    ext_source.get(op.virtual_register.0)
                                && store_bytes <= ext_bytes
                                && reg_class_of(raw_src) == reg_class_of(op.virtual_register)
                            {
                                let old_reg = op.virtual_register;
                                forward_read(use_counts, op, raw_src);
                                if is_prot(old_reg) || is_prot(raw_src) {
                                    touched_protected = true;
                                }
                                if has_any_frame_address
                                    && (frame_slot_ptr.contains_key(old_reg.0)
                                        || frame_slot_ptr.contains_key(raw_src.0))
                                {
                                    touched_frame_ptr = true;
                                }
                                if vreg_flags
                                    .get(old_reg.0 as usize)
                                    .is_some_and(|&f| (f & VREG_FLAG_BOOL_MAT_DEF) != 0)
                                {
                                    may_expose_bool_branch = true;
                                }
                                ext_forwarded = true;
                                may_expose_rotate = true;
                                changed = true;
                                operands_changed = true;
                            }
                        }
                    }
                }
            }
        }

        // Build `protected_origin_insts` lazily on the first dead-instruction
        // candidate (or before DSE) so rounds with zero dead instructions skip
        // scanning all virtual registers.
        let protected_origin_insts = &mut scratch.protected_origin_insts;
        let mut protected_origins_built = false;
        let ensure_protected_origins = |protected_origins_built: &mut bool,
                                        protected_origin_insts: &mut StampMap<usize>,
                                        virtual_registers: &[VirtualRegister],
                                        use_counts: &[u32]| {
            if *protected_origins_built {
                return;
            }
            *protected_origins_built = true;
            protected_origin_insts.clear();
            for register in virtual_registers {
                if let Some(instruction) = register.origin.origin_instruction()
                    && use_counts.get(register.id.0 as usize).copied().unwrap_or(0) != 0
                {
                    *protected_origin_insts.get_or_insert_with(instruction.0, || 0) += 1;
                }
            }
            // FrameAddress anchors for established views survive internal calls.
            for &anchor in frame_anchors.iter() {
                *protected_origin_insts.get_or_insert_with(anchor.0, || 0) += 1;
            }
        };
        let deletions = &mut scratch.deletions;
        deletions.pending.reset();
        // Only changed blocks need removal flags. Use original positions:
        // even a malformed duplicate ID must never remove another instruction.
        let removed_offsets = scratch.removed_offsets.filled(num_blocks, usize::MAX);
        let removed_positions = scratch.removed_positions.reset();
        let changed_blocks = scratch.changed_blocks.reset();
        let mut first_round = true;
        loop {
            let is_used = |register: VirtualRegisterId| {
                use_counts.get(register.0 as usize).copied().unwrap_or(0) != 0
            };
            let mut removal_kind = |inst: &SelectedInstruction| {
                // Instructions without explicit definitions may exist solely
                // for implicit effects. Check cheap L1 use/def arrays first to
                // reject ~95% of live/no-def instructions before touching
                // origin, obligation, or foreign-call protection tables.
                let mut has_definition = false;
                for operand in &inst.operands {
                    if operand.access.writes() {
                        has_definition = true;
                        if is_used(operand.virtual_register)
                            || is_multi_def(operand.virtual_register)
                        {
                            return None;
                        }
                    }
                }
                if !has_definition
                    || obligation_read_insts.contains(inst.id.0)
                    || (!protected_foreign_ops.is_empty()
                        && inst.provenance.operations_slice().iter().any(|operation| {
                            protected_foreign_ops.binary_search(operation).is_ok()
                        }))
                {
                    return None;
                }
                ensure_protected_origins(
                    &mut protected_origins_built,
                    protected_origin_insts,
                    &function.contracts.virtual_registers,
                    use_counts,
                );
                if protected_origin_insts.contains_key(inst.id.0) {
                    return None;
                }
                if let Some(scalar) = register_op_purity(&inst.kind) {
                    return Some(DeadInstruction::Register { scalar });
                }
                let removable_load = (pointer_access(&inst.kind)
                    .is_some_and(|(writes, ..)| !writes)
                    && ((!inst.operands.is_empty()
                        && frame_slot_ptr.contains_key(inst.operands[0].virtual_register.0))
                        || is_folded_ext_load(inst.id)
                        || cse_removable_loads.contains(inst.id.0)
                        || view_desc_load_key(inst).is_some()))
                    || (matches!(
                        inst.kind,
                        SelectedInstructionKind::Load32Indexed
                            | SelectedInstructionKind::Load64Indexed
                    ) && is_folded_ext_load(inst.id))
                    || (matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. })
                        && cse_removable_loads.contains(inst.id.0));
                removable_load.then_some(DeadInstruction::Load)
            };

            let drop_transfer = scratch.drop_transfer.reset();
            let mut all_blocks = 0..num_blocks;
            let mut pending = deletions
                .pending
                .as_slice()
                .chunk_by(|left, right| left.0 == right.0);
            while let Some((b_idx, sites)) = if first_round {
                all_blocks.next().map(|index| (index, &[][..]))
            } else {
                pending.next().map(|sites| (sites[0].0, sites))
            } {
                let block = &function.blocks[b_idx];
                if has_settlements && settled_blocks.contains(block.id.0) {
                    continue;
                }
                let can_transfer_to_term = !matches!(
                    block.terminator,
                    SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                ) && !terminator_successors(&block.terminator)
                    .iter()
                    .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
                let can_transfer_edges_to_term = can_transfer_to_term
                    && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                    && matches!(block.terminator, SelectedTerminator::Jump { .. });
                // A transfer host must survive this same deletion round.
                // Test both decisions against the same snapshot of register uses.
                let offset = removed_offsets[b_idx];
                let removed =
                    |position: usize| offset != usize::MAX && removed_positions[offset + position];
                let mut has_transfer_host_checked: Option<bool> = None;
                drop_indices.clear();
                drop_transfer.clear();
                let scan_end = if first_round {
                    block.instructions.len()
                } else {
                    0
                };
                for inst_idx in (0..scan_end).chain(sites.iter().map(|site| site.1)) {
                    let inst = &block.instructions[inst_idx];
                    if removed(inst_idx) {
                        continue;
                    }
                    let Some(removal) = removal_kind(inst) else {
                        continue;
                    };
                    let needs_work_transfer = !is_pure_provenance(&inst.provenance);
                    let needs_edge_transfer = !inst.provenance.edges_slice().is_empty();
                    let transfer_provenance = if !needs_work_transfer {
                        false
                    } else {
                        let need_host = !can_transfer_to_term
                            || (needs_edge_transfer && !can_transfer_edges_to_term);
                        let has_host = if need_host {
                            *has_transfer_host_checked.get_or_insert_with(|| {
                                block
                                    .instructions
                                    .iter()
                                    .enumerate()
                                    .any(|(position, cand)| {
                                        !removed(position)
                                            && is_provenance_transfer_host(
                                                cand,
                                                protected_foreign_ops,
                                                protected_foreign_return_insts,
                                            )
                                            && removal_kind(cand).is_none()
                                    })
                            })
                        } else {
                            false
                        };
                        let can_work = can_transfer_to_term || has_host;
                        let can_edges =
                            !needs_edge_transfer || can_transfer_edges_to_term || has_host;
                        if can_work && can_edges {
                            true
                        } else if matches!(removal, DeadInstruction::Register { scalar: true })
                            && is_pure_scalar_provenance(&inst.provenance)
                        {
                            false
                        } else {
                            continue;
                        }
                    };
                    deleted_any = true;
                    if matches!(removal, DeadInstruction::Load) {
                        deleted_memory_instruction = true;
                    } else if matches!(
                        inst.kind,
                        SelectedInstructionKind::FrameAddress { .. }
                            | SelectedInstructionKind::AddressOffset { .. }
                    ) {
                        any_deleted_mem_or_addr = true;
                        deleted_addr_this_round = true;
                        if matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }) {
                            touched_frame_ptr = true;
                        }
                    }
                    let mut reads_forward_dst = false;
                    for operand in &inst.operands {
                        if is_prot(operand.virtual_register) {
                            touched_protected = true;
                        }
                        if has_any_frame_address
                            && frame_slot_ptr.contains_key(operand.virtual_register.0)
                        {
                            touched_frame_ptr = true;
                        }
                        if operand.access.reads() {
                            dropped_reads.push(operand.virtual_register);
                            if let Some(&flags) =
                                vreg_flags.get(operand.virtual_register.0 as usize)
                            {
                                if (flags & VREG_FLAG_FORWARD_DST) != 0 {
                                    reads_forward_dst = true;
                                }
                                if (flags & VREG_FLAG_BOOL_MAT_DEF) != 0 {
                                    may_expose_bool_branch = true;
                                }
                            }
                        }
                    }
                    if block_has_bool_branch_op[b_idx] {
                        may_expose_bool_branch = true;
                    }
                    may_expose_rotate = true;
                    if !inst.kind.preserves_external_loads()
                        || ((blocks_with_copies[b_idx] || num_blocks > 1) && reads_forward_dst)
                    {
                        dead_may_affect_forward = true;
                    }
                    drop_indices.push(inst_idx);
                    drop_transfer.push(transfer_provenance);
                }
                if !drop_indices.is_empty() {
                    transferred_provs.clear();
                    let block = &mut function.blocks[b_idx];
                    if offset == usize::MAX {
                        changed_blocks.push(b_idx);
                        removed_offsets[b_idx] = removed_positions.len();
                        removed_positions
                            .resize(removed_positions.len() + block.instructions.len(), false);
                    }
                    let offset = removed_offsets[b_idx];
                    let removed = &mut removed_positions[offset..offset + block.instructions.len()];
                    for (&inst_idx, &transfer_provenance) in
                        drop_indices.iter().zip(drop_transfer.iter())
                    {
                        removed[inst_idx] = true;
                        if transfer_provenance {
                            transferred_provs
                                .push(std::mem::take(&mut block.instructions[inst_idx].provenance));
                        }
                    }
                    if !transferred_provs.is_empty() {
                        let is_conditional_branch_term = matches!(
                            block.terminator,
                            SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                        );
                        let is_removable_local_store = |inst: &SelectedInstruction| -> bool {
                            let frame_slot = match inst.kind.writes_frame_slot() {
                                Some(FrameStorageSlotId::Local(local)) => Some(local),
                                Some(
                                    FrameStorageSlotId::Incoming { .. }
                                    | FrameStorageSlotId::Outgoing(_)
                                    | FrameStorageSlotId::ActivationBase,
                                )
                                | None => pointer_access(&inst.kind)
                                    .filter(|&(writes, ..)| writes)
                                    .and_then(|_| inst.operands.first())
                                    .and_then(|op| frame_slot_ptr.get(op.virtual_register.0))
                                    .and_then(|&(slot, _)| match slot {
                                        FrameStorageSlotId::Local(local) => Some(local),
                                        FrameStorageSlotId::Incoming { .. }
                                        | FrameStorageSlotId::Outgoing(_)
                                        | FrameStorageSlotId::ActivationBase => None,
                                    }),
                            };
                            frame_slot.is_some_and(|slot| non_escaping_slots.contains(&slot))
                        };
                        // Do not search for a host if every transfer belongs to
                        // the terminator, even when an instruction survives.
                        let wants_host = transferred_provs.iter().any(|provenance| {
                            if provenance.edges_slice().is_empty() {
                                !can_transfer_to_term
                                    || (is_conditional_branch_term
                                        && provenance.has_any_obligations())
                            } else {
                                !can_transfer_edges_to_term
                                    || (is_conditional_branch_term
                                        && provenance.has_any_obligations())
                            }
                        });
                        let host_index = if wants_host {
                            let is_host = |(position, inst): (usize, &SelectedInstruction)| {
                                !removed[position]
                                    && is_provenance_transfer_host(
                                        inst,
                                        protected_foreign_ops,
                                        protected_foreign_return_insts,
                                    )
                            };
                            let mut candidates = block.instructions.iter().enumerate();
                            candidates
                                .clone()
                                .rposition(|(position, inst)| {
                                    is_host((position, inst))
                                        && !is_removable_local_store(inst)
                                        && !inst.kind.is_pure_flag_setter()
                                })
                                .or_else(|| {
                                    candidates.clone().rposition(|(position, inst)| {
                                        is_host((position, inst)) && !is_removable_local_store(inst)
                                    })
                                })
                                .or_else(|| candidates.rposition(is_host))
                        } else {
                            None
                        };
                        let to_term = scratch.to_term.reset();
                        let to_host = scratch.to_host.reset();
                        for mut p in transferred_provs.drain(..) {
                            // Keep dead-instruction obligations off conditional-branch terminators
                            // whenever a surviving host instruction exists in the block, so
                            // downstream `if_convert` is not blocked from converting diamonds.
                            let prefer_host = is_conditional_branch_term
                                && p.has_any_obligations()
                                && host_index.is_some();
                            if p.edges_slice().is_empty() {
                                if can_transfer_to_term && !prefer_host {
                                    to_term.push(p);
                                } else {
                                    to_host.push(p);
                                }
                            } else if can_transfer_edges_to_term {
                                if prefer_host {
                                    let mut host_obligations =
                                        SelectedInstructionProvenance::default();
                                    host_obligations
                                        .extend_obligations(p.obligations_slice().iter().copied());
                                    host_obligations.extend_inlined_obligations(
                                        p.inlined_obligations().iter().copied(),
                                    );
                                    p.clear_obligations();
                                    p.clear_inlined_obligations();
                                    to_host.push(host_obligations);
                                }
                                to_term.push(p);
                            } else {
                                to_host.push(p);
                            }
                        }
                        if !to_term.is_empty() {
                            let tp = term_prov_mut(&mut block.terminator);
                            merge_transfers(tp, to_term.drain(..));
                        }
                        if !to_host.is_empty()
                            && let Some(idx) = host_index
                        {
                            let host = &mut block.instructions[idx];
                            merge_transfers(&mut host.provenance, to_host.drain(..));
                        }
                    }
                    changed = true;
                }
            }
            // Apply removals after every block has picked its transfer host.
            // Each Use or UseDef contributes once, including repeated operands.
            dropped_reads.retain(|&register| retire_read(use_counts, register));
            if dropped_reads.is_empty() {
                break;
            }
            if first_round {
                deletions.index(function);
                first_round = false;
            }
            let pending = deletions.pending.reset();
            for register in dropped_reads.drain(..) {
                if let Some(&definition) = deletions.definitions.get(register.0) {
                    pending.push(definition);
                }
                if let Some(origin) =
                    register_of(register).and_then(|entry| entry.origin.origin_instruction())
                {
                    let users = protected_origin_insts
                        .get_mut(origin.0)
                        .expect("live register protects its origin");
                    *users -= 1;
                    if *users == 0 {
                        protected_origin_insts.remove(origin.0);
                        if let Some(&site) = deletions.locations.get(origin.0) {
                            pending.push(site);
                        }
                    }
                }
            }
            if pending.is_empty() {
                break;
            }
            // Source order within a round determines provenance transfer order.
            pending.sort_unstable();
            pending.dedup();
        }
        for &block_index in changed_blocks.iter() {
            let instructions = &mut function.blocks[block_index].instructions;
            let offset = removed_offsets[block_index];
            let mut removed = removed_positions[offset..offset + instructions.len()].iter();
            instructions.retain(|_| !*removed.next().expect("one removal flag per instruction"));
        }
        if deleted_memory_instruction {
            any_deleted_mem_or_addr = true;
        }
        if dse_enabled && (operands_changed || deleted_memory_instruction) {
            need_dead_store_pass = true;
        }
        if need_dead_store_pass {
            need_dead_store_pass = false;
            if !slot_sizes.is_empty()
                && has_any_store_or_zero
                && (!non_escaping_slots.is_empty() || has_structural_or_inlined_slots)
            {
                let entry_has_candidate_writes = has_structural_or_inlined_slots
                    && function
                        .blocks
                        .iter()
                        .find(|block| block.id == function.entry_block)
                        .is_some_and(|entry_block| {
                            let mut writes = 0u8;
                            for inst in &entry_block.instructions {
                                if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::ZeroBytes
                                        | SelectedInstructionKind::CopyBytes
                                ) || direct_frame_access(&inst.kind).is_some_and(
                                    |(slot, is_write, _, _)| {
                                        is_write && matches!(slot, FrameStorageSlotId::Local(_))
                                    },
                                ) || (pointer_access(&inst.kind)
                                    .is_some_and(|(is_write, _, _)| is_write)
                                    && !is_streaming_store(&inst.kind))
                                {
                                    writes += 1;
                                    if writes >= 2 {
                                        return true;
                                    }
                                }
                            }
                            false
                        });
                let run_dse = !non_escaping_slots.is_empty();
                if run_dse || entry_has_candidate_writes {
                    ensure_protected_origins(
                        &mut protected_origins_built,
                        protected_origin_insts,
                        &function.contracts.virtual_registers,
                        use_counts,
                    );
                    if has_zero_or_copy {
                        collect_const_u64_into(function, is_multi_def, const_u64);
                    }
                    if run_dse
                        && scratch.dse_scratch.eliminate_dead_local_stores(
                            function,
                            DseFacts {
                                slot_sizes,
                                local_slots: non_escaping_slots,
                                frame_slot_ptr,
                                structural_edge_read_slots,
                                const_u64,
                                protected_origin_insts,
                            },
                        )
                    {
                        changed = true;
                        dse_changed = true;
                        any_deleted_mem_or_addr = true;
                        touched_protected = true;
                    }
                    if entry_has_candidate_writes
                        && eliminate_entry_block_dead_zero_init(
                            &mut scratch.dse_scratch,
                            function,
                            slot_sizes,
                            frame_slot_ptr,
                            is_multi_def,
                            const_u64,
                            protected_origin_insts,
                        )
                    {
                        changed = true;
                        dse_changed = true;
                        any_deleted_mem_or_addr = true;
                        touched_protected = true;
                    }
                }
            }
        }
        if may_have_et_binding && et_dirty {
            et_dirty = false;
            let (et_changed, has_active) =
                slot_analysis::clear_dead_edge_transfer_structural_bindings_with_scratch(
                    function,
                    non_escaping_slots,
                    frame_slot_ptr,
                    et_accessed_slots,
                );
            may_have_et_binding = has_active;
            if et_changed {
                changed = true;
                et_changed_outer = true;
                any_deleted_mem_or_addr = true;
                touched_protected = true;
                if dse_enabled {
                    need_dead_store_pass = true;
                }
                need_escaped_rebuild = true;
                et_dirty = true;
            }
        }

        if changed {
            any_changed = true;
        }
        if touched_protected {
            need_prot_rebuild = true;
        }
        need_ptr_rebuild = pointer_operands_changed;
        need_view_ptr_rebuild = pointer_operands_changed && has_view_param_places;
        if touched_frame_ptr
            || pointer_operands_changed
            || deleted_memory_instruction
            || dse_changed
            || et_changed_outer
        {
            need_escaped_rebuild = has_any_cse_load;
        }
        if deleted_memory_instruction
            || deleted_addr_this_round
            || pointer_operands_changed
            || dse_changed
        {
            et_dirty = may_have_et_binding;
        }
        refresh_vreg_blocks =
            num_blocks > 1 && (ext_forwarded || deleted_any || dse_changed || et_changed_outer);
        refresh_frame_ptrs = has_any_frame_address && pointer_operands_changed;
        refresh_operands = refresh_vreg_blocks || refresh_frame_ptrs;
        // Store elimination and edge cleanup can remove reads outside the
        // instruction queue. Recount only when those passes changed the graph.
        if dse_changed || et_changed_outer {
            collect_vreg_use_counts_dense(function, use_counts);
        }
        if !changed
            || (!operands_changed
                && !deleted_memory_instruction
                && !dse_changed
                && !et_changed_outer
                && !dead_may_affect_forward
                && !touched_protected)
        {
            break;
        }
    }
    DceOutcome {
        changed: any_changed,
        deleted_mem_or_addr: any_deleted_mem_or_addr,
        may_expose_bool_branch,
        may_expose_const_branch,
        may_expose_rotate,
    }
}

#[cfg(test)]
mod pointer_load_tests {
    use super::*;

    #[test]
    fn only_disjoint_windows_on_the_same_pointer_survive_a_store() {
        let base = VirtualRegisterId(1);
        let other = VirtualRegisterId(2);
        let load = (base, 8, 8);
        assert!(disjoint_pointer_access(load, (base, 0, 8)));
        assert!(disjoint_pointer_access(load, (base, 16, 32)));
        assert!(!disjoint_pointer_access(load, (other, 0, 8)));
        assert!(!disjoint_pointer_access(load, (base, 8, 8)));
        assert!(!disjoint_pointer_access(load, (base, 1, 8)));
        assert!(!disjoint_pointer_access(load, (base, 15, 16)));
        assert!(!disjoint_pointer_access(load, (base, 0, 64)));
        assert!(!disjoint_pointer_access(
            (base, u32::MAX - 1, 8),
            (base, u32::MAX, 8),
        ));
    }

    #[test]
    fn disjoint_frame_range_avoids_u32_saturation_false_positives() {
        assert!(disjoint_frame_range(8, 8, 0, 8));
        assert!(disjoint_frame_range(8, 8, 16, 8));
        assert!(!disjoint_frame_range(8, 8, 12, 8));
        assert!(!disjoint_frame_range(u32::MAX - 1, 8, u32::MAX, 8));
        assert!(!disjoint_frame_range(u32::MAX, 8, u32::MAX - 1, 8));
        assert!(!disjoint_frame_range(8, 0, 16, 8));
        assert!(!disjoint_frame_range(8, 8, 16, 0));
    }
}
