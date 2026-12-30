// Register forms for memory-staged AArch64 structure transposes.
//
// The `omega::hardware/aarch64` bridges (`vld3q_u8`, `vld4q_u8`, `vst3q_u8_lanes`,
// `vst4q_u8_lanes`, `vst4_u8_lanes`) reach Stage 02 as the memory-to-memory forms
// `PackedDeinterleave{3,4}U8x16` / `PackedInterleave{3,4}U8x16` /
// `PackedInterleave4U8x8`. Stage 01 keeps at most two vector chunks per place
// (`VectorSsaPlan`), so these 32-, 48- and 64-byte results fall back to a stack
// temporary. Their native lowering is then `ld3 [src]; st1 [tmp]` and
// `ld1 [tmp]; st4 [dst]`: every 16 pixels bounce through the stack even when
// the planes already live in vector registers.
//
// This pass splits each staged transpose at its non-escaping local-slot side,
// then removes the copy that moves an interleave's staged output to its final
// destination:
//
// 1. Deinterleave. `PackedDeinterleaveNU8x16(src, local)` becomes
//    `PackedDeinterleaveNU8x16MemToRegs(src) -> r0..rN` plus one `PackedStore128`
//    per plane into `local`. Same-block store-to-load forwarding in
//    `dce_and_copy_prop` hands `r0..rN` to the plane readers, and dead-store
//    elimination drops the stores once nothing reads the slot.
// 2. Interleave. `PackedInterleaveN(local, dst)` becomes one plane value per
//    chunk followed by `PackedInterleaveN*RegsToMem(dst, r0..rN)`. A plane whose
//    bytes were last written in the same block by a `PackedStore128`, by the
//    `PackedToGpr64` / `PackedHighToGpr64` halves of one vector register, or by
//    two 64-bit GPR stores forwards that value directly (the GPR pair through
//    `PackedFromGpr64Pair`). Any other plane is read back with a `PackedLoad*`
//    from the slot, which preserves the original semantics.
// 3. Copy-out. When a register-form interleave writes a staging slot whose only
//    readers are a contiguous 16-byte load/store copy to another pointer, the
//    interleave moves to the last copy store and writes the destination
//    directly. The copy and the staging write disappear.
//
// Scope boundary: AArch64 only. A staged side must resolve to a non-escaping
// local slot through single-definition `FrameAddress` / `CopyI64` /
// `AddressOffset` chains. External sources and destinations already use the
// direct `ld3`/`st4` encodings and stay untouched. Every step fails closed:
// settled blocks, obligation-carrying provenance, constrained operands, missing
// constraint rows, memory-access records whose extent does not match the
// transpose footprint, intervening memory effects, and staging slots with any
// other reader all leave the instructions unchanged.

use super::*;

/// One staged transpose family and its register-form counterpart.
#[derive(Clone, Copy)]
struct TransposeForm {
    register_kind: SelectedInstructionKind,
    register_key: RegisterConstraintKey,
    plane_count: usize,
    plane_bytes: u32,
    direction: TransposeDirection,
}

impl TransposeForm {
    const fn footprint_bytes(self) -> u32 {
        self.plane_bytes * self.plane_count as u32
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TransposeDirection {
    /// Memory source, staged local destination (`ld3` / `ld4`).
    Deinterleave,
    /// Staged local source, memory destination (`st3` / `st4`).
    Interleave,
}

/// Map a staged memory-to-memory transpose to its register form, or `None`
/// when the instruction is not a transpose or the target lacks the row.
fn transpose_form(
    kind: &SelectedInstructionKind,
    packed_keys: &PackedRegKeys,
) -> Option<TransposeForm> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only staged structure transposes have register forms"
    )]
    let (register_kind, register_key, plane_count, plane_bytes, direction) = match kind {
        SelectedInstructionKind::PackedDeinterleave3U8x16 => (
            SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
            packed_keys.deinterleave3_u8x16_mem_to_regs?,
            3,
            16,
            TransposeDirection::Deinterleave,
        ),
        SelectedInstructionKind::PackedDeinterleave4U8x16 => (
            SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs,
            packed_keys.deinterleave4_u8x16_mem_to_regs?,
            4,
            16,
            TransposeDirection::Deinterleave,
        ),
        SelectedInstructionKind::PackedInterleave3U8x16 => (
            SelectedInstructionKind::PackedInterleave3U8x16RegsToMem,
            packed_keys.interleave3_u8x16_regs_to_mem?,
            3,
            16,
            TransposeDirection::Interleave,
        ),
        SelectedInstructionKind::PackedInterleave4U8x16 => (
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
            packed_keys.interleave4_u8x16_regs_to_mem?,
            4,
            16,
            TransposeDirection::Interleave,
        ),
        SelectedInstructionKind::PackedInterleave4U8x8 => (
            SelectedInstructionKind::PackedInterleave4U8x8RegsToMem,
            packed_keys.interleave4_u8x8_regs_to_mem?,
            4,
            8,
            TransposeDirection::Interleave,
        ),
        _ => return None,
    };
    Some(TransposeForm {
        register_kind,
        register_key,
        plane_count,
        plane_bytes,
        direction,
    })
}

/// Bytes written by a register-form interleave, or `None` for any other kind.
fn register_interleave_footprint(kind: &SelectedInstructionKind) -> Option<u32> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only register-form interleaves can absorb a copy-out"
    )]
    match kind {
        SelectedInstructionKind::PackedInterleave3U8x16RegsToMem => Some(48),
        SelectedInstructionKind::PackedInterleave4U8x16RegsToMem => Some(64),
        SelectedInstructionKind::PackedInterleave4U8x8RegsToMem => Some(32),
        _ => None,
    }
}

/// A non-escaping local slot pointer: `(slot, byte offset)`.
type LocalPointer = (LocalStorageSlotId, u32);

/// Resolve every single-definition virtual register that holds the address of
/// a non-escaping local slot. Chains through `CopyI64` and `AddressOffset`
/// may cross blocks, so the walk repeats until no new pointer appears.
fn collect_local_slot_pointers(
    function: &SelectedFunction,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> StampMap<LocalPointer> {
    let mut pointers: StampMap<LocalPointer> = StampMap::new();
    let mut pointer_count = 0usize;
    loop {
        let previous_count = pointer_count;
        for block in &function.blocks {
            for instruction in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "local-pointer provenance flows only through address arithmetic"
                )]
                let resolved = match instruction.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: packed_slot,
                        byte_offset,
                    } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                        && instruction.operands.len() == 1
                        && non_escaping_slots.contains(&slot) =>
                    {
                        Some((
                            instruction.operands[0].virtual_register,
                            (slot, byte_offset),
                        ))
                    }
                    SelectedInstructionKind::CopyI64 if instruction.operands.len() == 2 => pointers
                        .get(instruction.operands[0].virtual_register.0)
                        .copied()
                        .map(|origin| (instruction.operands[1].virtual_register, origin)),
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if instruction.operands.len() == 2 =>
                    {
                        pointers
                            .get(instruction.operands[0].virtual_register.0)
                            .copied()
                            .and_then(|(slot, base_offset)| {
                                base_offset.checked_add(byte_offset).map(|offset| {
                                    (instruction.operands[1].virtual_register, (slot, offset))
                                })
                            })
                    }
                    _ => None,
                };
                if let Some((destination, origin)) = resolved
                    && !is_multi_def(destination)
                    && !pointers.contains_key(destination.0)
                {
                    pointers.insert(destination.0, origin);
                    pointer_count += 1;
                }
            }
        }
        if pointer_count == previous_count {
            return pointers;
        }
    }
}

/// Whether an operand carries no allocation constraint the rewrite could drop.
fn operand_is_unconstrained(operand: &SelectedOperand) -> bool {
    operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
}

/// Whether an instruction can be moved or split without losing an obligation,
/// implicit register effect, or operand constraint.
fn instruction_is_plain(instruction: &SelectedInstruction) -> bool {
    instruction.operands.iter().all(operand_is_unconstrained)
        && instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && is_pure_provenance(&instruction.provenance)
}

/// Whether a staged memory-to-memory transpose has the plain `[source,
/// destination]` pointer shape the split relies on.
fn staged_transpose_is_plain(instruction: &SelectedInstruction) -> bool {
    instruction.operands.len() == 2
        && instruction
            .operands
            .iter()
            .all(|operand| operand.access == RegisterOperandAccess::Use)
        && instruction_is_plain(instruction)
}

/// Whether a memory-access role records a write.
fn is_write_role(role: &SelectedMemoryAccessRole) -> bool {
    match role {
        SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. } => true,
        SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
    }
}

/// Every memory-access record on the staged side of a transpose must cover
/// exactly the transpose footprint, so it can be split per plane without
/// widening or narrowing what the record claims.
fn staged_side_records_split_cleanly(
    function: &SelectedFunction,
    instruction: SelectedInstructionId,
    staged_side_is_write: bool,
    footprint_bytes: u32,
) -> bool {
    function
        .memory_accesses
        .iter()
        .filter(|access| {
            access.instruction == instruction && is_write_role(&access.role) == staged_side_is_write
        })
        .all(|access| access.byte_count == footprint_bytes)
}

/// Which 8 bytes of a value an 8-byte local cell holds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CellValue {
    /// The low (`Low`) or high (`High`) half of a 128-bit vector register.
    VectorHalf {
        vector: VirtualRegisterId,
        high: bool,
    },
    /// A whole 64-bit general-purpose register.
    General(VirtualRegisterId),
}

/// Where an interleave plane's bytes can be taken from without a reload.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PlaneSource {
    /// A vector register already holds the plane.
    Vector(VirtualRegisterId),
    /// Two GPRs hold the low and high halves of a 16-byte plane.
    GeneralPair {
        low: VirtualRegisterId,
        high: VirtualRegisterId,
    },
    /// One GPR holds an 8-byte plane.
    General(VirtualRegisterId),
}

/// Per-block forwarding state for interleave sources: `(slot, cell byte offset, value)`, newest last.
type CellWriterEntries = Vec<(LocalStorageSlotId, u32, CellValue)>;

fn forget_cell_slot(cells: &mut CellWriterEntries, slot: LocalStorageSlotId) {
    cells.retain(|cell| cell.0 != slot);
}

fn forget_cell_range(
    cells: &mut CellWriterEntries,
    slot: LocalStorageSlotId,
    byte_offset: u32,
    byte_count: u32,
) {
    let start = u64::from(byte_offset);
    let end = start + u64::from(byte_count);
    cells.retain(|cell| {
        let cell_start = u64::from(cell.1);
        cell.0 != slot || cell_start + 8 <= start || cell_start >= end
    });
}

fn record_cell(
    cells: &mut CellWriterEntries,
    slot: LocalStorageSlotId,
    byte_offset: u32,
    value: CellValue,
) {
    forget_cell_range(cells, slot, byte_offset, 8);
    cells.push((slot, byte_offset, value));
}

fn cell_value(
    cells: &[(LocalStorageSlotId, u32, CellValue)],
    slot: LocalStorageSlotId,
    byte_offset: u32,
) -> Option<CellValue> {
    cells
        .iter()
        .find(|cell| cell.0 == slot && cell.1 == byte_offset)
        .map(|cell| cell.2)
}

/// The forwardable source of `[byte_offset, byte_offset + plane_bytes)`.
fn plane_source_from_cells(
    cells: &[(LocalStorageSlotId, u32, CellValue)],
    slot: LocalStorageSlotId,
    byte_offset: u32,
    plane_bytes: u32,
) -> Option<PlaneSource> {
    let low = cell_value(cells, slot, byte_offset)?;
    if plane_bytes == 8 {
        return match low {
            CellValue::VectorHalf {
                vector,
                high: false,
            } => Some(PlaneSource::Vector(vector)),
            CellValue::General(general) => Some(PlaneSource::General(general)),
            CellValue::VectorHalf { high: true, .. } => None,
        };
    }
    if plane_bytes != 16 {
        return None;
    }
    let high = cell_value(cells, slot, byte_offset.checked_add(8)?)?;
    match (low, high) {
        (
            CellValue::VectorHalf {
                vector: low_vector,
                high: false,
            },
            CellValue::VectorHalf {
                vector: high_vector,
                high: true,
            },
        ) if low_vector == high_vector => Some(PlaneSource::Vector(low_vector)),
        (CellValue::General(low_general), CellValue::General(high_general)) => {
            Some(PlaneSource::GeneralPair {
                low: low_general,
                high: high_general,
            })
        }
        (CellValue::VectorHalf { .. }, CellValue::VectorHalf { .. })
        | (CellValue::VectorHalf { .. }, CellValue::General(_))
        | (CellValue::General(_), CellValue::VectorHalf { .. }) => None,
    }
}

/// Track the value each plain store writes into a local cell, and forget
/// every cell any other write may reach.
fn observe_cell_writers(
    cells: &mut CellWriterEntries,
    instruction: &SelectedInstruction,
    local_pointers: &StampMap<LocalPointer>,
    extracted_halves: &StampMap<CellValue>,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) {
    if is_call_like_inst(&instruction.kind) {
        cells.clear();
        return;
    }
    let local_at_operand = |operand_index: usize| {
        instruction
            .operands
            .get(operand_index)
            .and_then(|operand| local_pointers.get(operand.virtual_register.0).copied())
    };
    let plain_store = instruction.operands.len() == 2
        && instruction.operands.iter().all(operand_is_unconstrained);
    match instruction.kind {
        SelectedInstructionKind::PackedStore128 { byte_offset } if plain_store => {
            if let Some((slot, base_offset)) = local_at_operand(0) {
                let value = instruction.operands[1].virtual_register;
                let low_offset = base_offset.checked_add(byte_offset);
                let high_offset = low_offset.and_then(|offset| offset.checked_add(8));
                match (low_offset, high_offset) {
                    (Some(low_offset), Some(high_offset)) if !is_multi_def(value) => {
                        record_cell(
                            cells,
                            slot,
                            low_offset,
                            CellValue::VectorHalf {
                                vector: value,
                                high: false,
                            },
                        );
                        record_cell(
                            cells,
                            slot,
                            high_offset,
                            CellValue::VectorHalf {
                                vector: value,
                                high: true,
                            },
                        );
                    }
                    (Some(low_offset), _) => forget_cell_range(cells, slot, low_offset, 16),
                    (None, _) => forget_cell_slot(cells, slot),
                }
                return;
            }
        }
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size: 8,
        } if plain_store => {
            if let Some((slot, base_offset)) = local_at_operand(0) {
                let general = instruction.operands[1].virtual_register;
                match base_offset.checked_add(byte_offset) {
                    Some(offset) if !is_multi_def(general) => {
                        let value = extracted_halves
                            .get(general.0)
                            .copied()
                            .unwrap_or(CellValue::General(general));
                        record_cell(cells, slot, offset, value);
                    }
                    Some(offset) => forget_cell_range(cells, slot, offset, 8),
                    None => forget_cell_slot(cells, slot),
                }
                return;
            }
        }
        SelectedInstructionKind::MaterializeI64 { .. }
        | SelectedInstructionKind::CopyI64
        | selected_instructions::selected_instruction_family!(packed_memory)
        | selected_instructions::selected_instruction_family!(packed_float)
        | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
        | selected_instructions::selected_instruction_family!(packed_shifts)
        | selected_instructions::selected_instruction_family!(packed_width_changes)
        | selected_instructions::selected_instruction_family!(packed_permutation)
        | selected_instructions::selected_instruction_family!(packed_bitwise)
        | selected_instructions::selected_instruction_family!(packed_register)
        | selected_instructions::selected_instruction_family!(scalar_float)
        | selected_instructions::selected_instruction_family!(system)
        | selected_instructions::selected_instruction_family!(byte_sequence)
        | selected_instructions::selected_instruction_family!(frame_access)
        | selected_instructions::selected_instruction_family!(memory)
        | selected_instructions::selected_instruction_family!(branch)
        | selected_instructions::selected_instruction_family!(call_return)
        | selected_instructions::selected_instruction_family!(comparison)
        | selected_instructions::selected_instruction_family!(bit_count)
        | selected_instructions::selected_instruction_family!(shift)
        | selected_instructions::selected_instruction_family!(extension)
        | selected_instructions::selected_instruction_family!(bitwise)
        | selected_instructions::selected_instruction_family!(division)
        | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
    }
    if let Some((frame_slot, is_write, byte_offset, byte_count)) =
        direct_frame_access(&instruction.kind)
    {
        if is_write && let FrameStorageSlotId::Local(slot) = frame_slot {
            match u32::try_from(byte_count) {
                Ok(byte_count) => forget_cell_range(cells, slot, byte_offset, byte_count),
                Err(_) => forget_cell_slot(cells, slot),
            }
        }
        return;
    }
    if let Some((is_write, byte_offset, byte_count)) = pointer_access(&instruction.kind) {
        if is_write {
            let local_target = local_at_operand(0).and_then(|(slot, base_offset)| {
                base_offset
                    .checked_add(byte_offset)
                    .zip(u32::try_from(byte_count).ok())
                    .map(|(offset, byte_count)| (slot, offset, byte_count))
            });
            match local_target {
                Some((slot, offset, byte_count)) => {
                    forget_cell_range(cells, slot, offset, byte_count)
                }
                None => cells.clear(),
            }
        }
        return;
    }
    if instruction.kind.may_write_memory() {
        cells.clear();
    }
}

/// Shared context for building new selected instructions.
struct InstructionFactory<'environment> {
    environment: &'environment ValidatedTargetRegisterEnvironment,
    next_instruction_id: u32,
    next_register_id: u32,
}

impl<'environment> InstructionFactory<'environment> {
    fn new(
        function: &SelectedFunction,
        environment: &'environment ValidatedTargetRegisterEnvironment,
    ) -> Self {
        let next_instruction_id = function
            .blocks
            .iter()
            .flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| instruction.id.0)
                    .chain(std::iter::once(
                        terminator_instruction(&block.terminator).id.0,
                    ))
            })
            .max()
            .map_or(0, |maximum| maximum + 1);
        let next_register_id = function
            .virtual_registers
            .iter()
            .map(|register| register.id.0)
            .max()
            .map_or(0, |maximum| maximum + 1);
        Self {
            environment,
            next_instruction_id,
            next_register_id,
        }
    }

    fn allocate_instruction_id(&mut self) -> SelectedInstructionId {
        let id = SelectedInstructionId(self.next_instruction_id);
        self.next_instruction_id += 1;
        id
    }

    /// Allocate a fresh vector register for operand `operand_index` of `row`.
    fn allocate_register(
        &mut self,
        added_registers: &mut Vec<VirtualRegister>,
        row: &RegisterInstructionConstraint,
        instruction: SelectedInstructionId,
        operand_index: usize,
    ) -> Option<VirtualRegisterId> {
        let class = row.operands.get(operand_index)?.class;
        let register = VirtualRegisterId(self.next_register_id);
        self.next_register_id += 1;
        added_registers.push(VirtualRegister {
            id: register,
            scalar_type: packed_vector_scalar_type(),
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: u16::try_from(operand_index).ok()?,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        Some(register)
    }

    fn instruction(
        &self,
        id: SelectedInstructionId,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        operands: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Option<SelectedInstruction> {
        let row = self.environment.constraint(key)?;
        if row.operands.len() != operands.len() {
            return None;
        }
        Some(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, operands).into(),
            implicit_uses: row.implicit_uses.as_slice().into(),
            implicit_defs: row.implicit_defs.as_slice().into(),
            clobbers: row.clobbers.as_slice().into(),
            provenance,
        })
    }
}

/// One plane's share of a staged-side memory-access record, moved from the
/// original transpose to the instruction that now performs it.
#[derive(Clone, Copy)]
struct RecordSplit {
    original: SelectedInstructionId,
    replacement: SelectedInstructionId,
    relative_offset: u32,
    byte_count: u32,
    staged_side_is_write: bool,
}

/// A staged transpose chosen for rewriting, with forwarded plane sources for
/// interleaves.
struct PlannedTranspose {
    instruction_index: usize,
    form: TransposeForm,
    plane_sources: [Option<PlaneSource>; 4],
}

/// Promote every staged AArch64 structure transpose in `function` to its
/// register form, then retarget staged interleave outputs to their copy-out
/// destination. Returns whether any instruction changed.
pub(super) fn promote_structure_transposes(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    if environment.physical().model().architecture != target::Architecture::Aarch64
        || non_escaping_slots.is_empty()
    {
        return false;
    }
    let has_staged_transpose = function.instructions().any(|instruction| {
        transpose_form(&instruction.kind, packed_keys).is_some()
            || register_interleave_footprint(&instruction.kind).is_some()
    });
    if !has_staged_transpose {
        return false;
    }
    let local_pointers = collect_local_slot_pointers(function, non_escaping_slots, &is_multi_def);
    let split_changed = split_staged_transposes(
        function,
        environment,
        packed_keys,
        &local_pointers,
        &is_multi_def,
    );
    let coalesced = coalesce_interleave_copy_out(
        function,
        &local_pointers,
        structural_edge_read_slots,
        &is_multi_def,
    );
    split_changed || coalesced
}

/// Steps 1 and 2: split staged transposes at their local-slot side.
fn split_staged_transposes(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    local_pointers: &StampMap<LocalPointer>,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    if environment.constraint(packed_keys.store_128).is_none()
        || environment.constraint(packed_keys.load_128).is_none()
        || environment.constraint(packed_keys.load_64).is_none()
    {
        return false;
    }
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);

    // GPRs that hold one half of a single-definition vector register.
    let mut extracted_halves: StampMap<CellValue> = StampMap::new();
    for instruction in function.instructions() {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "only vector-half extractions feed interleave forwarding"
        )]
        let high = match instruction.kind {
            SelectedInstructionKind::PackedToGpr64 => Some(false),
            SelectedInstructionKind::PackedHighToGpr64 => Some(true),
            _ => None,
        };
        if let Some(high) = high
            && instruction.operands.len() == 2
            && instruction.operands.iter().all(operand_is_unconstrained)
        {
            let vector = instruction.operands[0].virtual_register;
            let general = instruction.operands[1].virtual_register;
            if !is_multi_def(vector) && !is_multi_def(general) {
                extracted_halves.insert(general.0, CellValue::VectorHalf { vector, high });
            }
        }
    }

    let mut added_registers: Vec<VirtualRegister> = Vec::new();
    let mut factory = InstructionFactory::new(function, environment);
    let mut record_splits: Vec<RecordSplit> = Vec::new();
    let mut cell_writers: CellWriterEntries = Vec::new();
    let mut any_changed = false;

    for block_index in 0..function.blocks.len() {
        if has_settlements && settled_blocks.contains(function.blocks[block_index].id.0) {
            continue;
        }
        // Decide every rewrite in this block against the unmodified stream.
        let mut planned: Vec<PlannedTranspose> = Vec::new();
        cell_writers.clear();
        for (instruction_index, instruction) in
            function.blocks[block_index].instructions.iter().enumerate()
        {
            if let Some(form) = transpose_form(&instruction.kind, packed_keys)
                && staged_transpose_is_plain(instruction)
            {
                let staged_operand = match form.direction {
                    TransposeDirection::Deinterleave => 1,
                    TransposeDirection::Interleave => 0,
                };
                if let Some(&(slot, base_offset)) =
                    local_pointers.get(instruction.operands[staged_operand].virtual_register.0)
                    && staged_side_records_split_cleanly(
                        function,
                        instruction.id,
                        form.direction == TransposeDirection::Deinterleave,
                        form.footprint_bytes(),
                    )
                {
                    let mut plane_sources = [None; 4];
                    if form.direction == TransposeDirection::Interleave {
                        for (plane_index, plane_source) in
                            plane_sources.iter_mut().take(form.plane_count).enumerate()
                        {
                            *plane_source = base_offset
                                .checked_add(form.plane_bytes * plane_index as u32)
                                .and_then(|plane_offset| {
                                    plane_source_from_cells(
                                        &cell_writers,
                                        slot,
                                        plane_offset,
                                        form.plane_bytes,
                                    )
                                });
                        }
                    }
                    planned.push(PlannedTranspose {
                        instruction_index,
                        form,
                        plane_sources,
                    });
                }
            }
            observe_cell_writers(
                &mut cell_writers,
                instruction,
                local_pointers,
                &extracted_halves,
                is_multi_def,
            );
        }
        if planned.is_empty() {
            continue;
        }

        let original = std::mem::take(&mut function.blocks[block_index].instructions);
        let mut rebuilt = Vec::with_capacity(original.len() + planned.len() * 5);
        let mut planned_cursor = 0usize;
        for (instruction_index, instruction) in original.into_iter().enumerate() {
            let Some(plan) = planned
                .get(planned_cursor)
                .filter(|plan| plan.instruction_index == instruction_index)
            else {
                rebuilt.push(instruction);
                continue;
            };
            planned_cursor += 1;
            let start_length = rebuilt.len();
            let start_splits = record_splits.len();
            let emitted = match plan.form.direction {
                TransposeDirection::Deinterleave => emit_register_deinterleave(
                    &mut factory,
                    &mut added_registers,
                    packed_keys,
                    &instruction,
                    plan.form,
                    &mut rebuilt,
                    &mut record_splits,
                ),
                TransposeDirection::Interleave => emit_register_interleave(
                    &mut factory,
                    &mut added_registers,
                    packed_keys,
                    &instruction,
                    plan,
                    &mut rebuilt,
                    &mut record_splits,
                ),
            };
            if emitted.is_some() {
                any_changed = true;
            } else {
                // A missing row or operand class: keep the staged form.
                rebuilt.truncate(start_length);
                record_splits.truncate(start_splits);
                rebuilt.push(instruction);
            }
        }
        function.blocks[block_index].instructions = rebuilt;
    }
    if !any_changed {
        return false;
    }
    function.virtual_registers.append(&mut added_registers);
    split_staged_side_records(function, &record_splits);
    true
}

/// `ld3`/`ld4` straight into registers, then one 128-bit store per plane into
/// the staging slot for the existing readers.
fn emit_register_deinterleave(
    factory: &mut InstructionFactory<'_>,
    added_registers: &mut Vec<VirtualRegister>,
    packed_keys: &PackedRegKeys,
    instruction: &SelectedInstruction,
    form: TransposeForm,
    rebuilt: &mut Vec<SelectedInstruction>,
    record_splits: &mut Vec<RecordSplit>,
) -> Option<()> {
    let register_row = factory.environment.constraint(form.register_key)?;
    let source = instruction.operands[0].virtual_register;
    let staging = instruction.operands[1].virtual_register;
    let mut register_operands = [source; 5];
    for plane_index in 0..form.plane_count {
        register_operands[1 + plane_index] = factory.allocate_register(
            added_registers,
            register_row,
            instruction.id,
            1 + plane_index,
        )?;
    }
    rebuilt.push(factory.instruction(
        instruction.id,
        form.register_kind,
        form.register_key,
        &register_operands[..=form.plane_count],
        instruction.provenance.clone(),
    )?);
    for plane_index in 0..form.plane_count {
        let store_id = factory.allocate_instruction_id();
        rebuilt.push(factory.instruction(
            store_id,
            SelectedInstructionKind::PackedStore128 {
                byte_offset: form.plane_bytes * plane_index as u32,
            },
            packed_keys.store_128,
            &[staging, register_operands[1 + plane_index]],
            SelectedInstructionProvenance::default(),
        )?);
        record_splits.push(RecordSplit {
            original: instruction.id,
            replacement: store_id,
            relative_offset: form.plane_bytes * plane_index as u32,
            byte_count: form.plane_bytes,
            staged_side_is_write: true,
        });
    }
    Some(())
}

/// Gather every plane into a register (forwarded or reloaded), then `st3`/`st4`
/// straight from registers to the destination.
fn emit_register_interleave(
    factory: &mut InstructionFactory<'_>,
    added_registers: &mut Vec<VirtualRegister>,
    packed_keys: &PackedRegKeys,
    instruction: &SelectedInstruction,
    plan: &PlannedTranspose,
    rebuilt: &mut Vec<SelectedInstruction>,
    record_splits: &mut Vec<RecordSplit>,
) -> Option<()> {
    let form = plan.form;
    let staging = instruction.operands[0].virtual_register;
    let destination = instruction.operands[1].virtual_register;
    let mut register_operands = [destination; 5];
    for plane_index in 0..form.plane_count {
        let plane_offset = form.plane_bytes * plane_index as u32;
        let plane_register = match plan.plane_sources[plane_index] {
            Some(PlaneSource::Vector(vector)) => vector,
            Some(PlaneSource::GeneralPair { low, high }) => {
                let combine_id = factory.allocate_instruction_id();
                let combine_row = factory
                    .environment
                    .constraint(packed_keys.from_gpr64_pair)?;
                let combined =
                    factory.allocate_register(added_registers, combine_row, combine_id, 2)?;
                rebuilt.push(factory.instruction(
                    combine_id,
                    SelectedInstructionKind::PackedFromGpr64Pair,
                    packed_keys.from_gpr64_pair,
                    &[low, high, combined],
                    SelectedInstructionProvenance::default(),
                )?);
                combined
            }
            Some(PlaneSource::General(general)) => {
                let move_id = factory.allocate_instruction_id();
                let move_row = factory
                    .environment
                    .constraint(packed_keys.from_gpr64_zero_extend)?;
                let moved = factory.allocate_register(added_registers, move_row, move_id, 1)?;
                rebuilt.push(factory.instruction(
                    move_id,
                    SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                    packed_keys.from_gpr64_zero_extend,
                    &[general, moved],
                    SelectedInstructionProvenance::default(),
                )?);
                moved
            }
            None => {
                let (load_kind, load_key) = if form.plane_bytes == 16 {
                    (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: plane_offset,
                        },
                        packed_keys.load_128,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: plane_offset,
                        },
                        packed_keys.load_64,
                    )
                };
                let load_id = factory.allocate_instruction_id();
                let load_row = factory.environment.constraint(load_key)?;
                let loaded = factory.allocate_register(added_registers, load_row, load_id, 1)?;
                rebuilt.push(factory.instruction(
                    load_id,
                    load_kind,
                    load_key,
                    &[staging, loaded],
                    SelectedInstructionProvenance::default(),
                )?);
                record_splits.push(RecordSplit {
                    original: instruction.id,
                    replacement: load_id,
                    relative_offset: plane_offset,
                    byte_count: form.plane_bytes,
                    staged_side_is_write: false,
                });
                loaded
            }
        };
        register_operands[1 + plane_index] = plane_register;
    }
    rebuilt.push(factory.instruction(
        instruction.id,
        form.register_kind,
        form.register_key,
        &register_operands[..=form.plane_count],
        instruction.provenance.clone(),
    )?);
    Some(())
}

/// Move each staged-side memory-access record from the original transpose to
/// the per-plane instruction that now performs that part of the access. A
/// forwarded plane performs no access, so its share of the record is dropped.
/// The non-staged side record stays on the transpose itself.
fn split_staged_side_records(function: &mut SelectedFunction, record_splits: &[RecordSplit]) {
    if record_splits.is_empty() {
        return;
    }
    let mut rewritten = Vec::with_capacity(function.memory_accesses.len() + record_splits.len());
    for access in function.memory_accesses.drain(..) {
        let staged_side_is_write = record_splits
            .iter()
            .find(|split| split.original == access.instruction)
            .map(|split| split.staged_side_is_write);
        let Some(staged_side_is_write) = staged_side_is_write else {
            rewritten.push(access);
            continue;
        };
        if is_write_role(&access.role) != staged_side_is_write {
            rewritten.push(access);
            continue;
        }
        for split in record_splits
            .iter()
            .filter(|split| split.original == access.instruction)
        {
            let mut plane_access = access.clone();
            plane_access.instruction = split.replacement;
            plane_access.byte_offset = access.byte_offset + split.relative_offset;
            plane_access.byte_count = split.byte_count;
            rewritten.push(plane_access);
        }
    }
    function.memory_accesses = rewritten;
}

/// Maximum 16-byte chunks covered by any register-form interleave (64 bytes = 4 chunks).
const MAX_COPY_OUT_CHUNKS: usize = 4;

/// Memory-access record moves for one coalesced copy-out.
struct CopyOutRetarget {
    interleave: SelectedInstructionId,
    chunk_count: usize,
    load_ids: [SelectedInstructionId; MAX_COPY_OUT_CHUNKS],
    store_ids: [SelectedInstructionId; MAX_COPY_OUT_CHUNKS],
}

impl CopyOutRetarget {
    fn load_ids(&self) -> &[SelectedInstructionId] {
        &self.load_ids[..self.chunk_count]
    }

    fn store_ids(&self) -> &[SelectedInstructionId] {
        &self.store_ids[..self.chunk_count]
    }
}

/// A contiguous 16-byte copy from a staging slot to another pointer.
struct CopyOut {
    chunk_count: usize,
    load_indices: [usize; MAX_COPY_OUT_CHUNKS],
    store_indices: [usize; MAX_COPY_OUT_CHUNKS],
    destination: VirtualRegisterId,
}

impl CopyOut {
    fn load_indices(&self) -> &[usize] {
        &self.load_indices[..self.chunk_count]
    }

    fn store_indices(&self) -> &[usize] {
        &self.store_indices[..self.chunk_count]
    }
}

/// Step 3: when a register-form interleave writes a staging slot that is read
/// only by a contiguous copy to another pointer, write that pointer directly.
fn coalesce_interleave_copy_out(
    function: &mut SelectedFunction,
    local_pointers: &StampMap<LocalPointer>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut use_counts = StampMap::new();
    cleanup::collect_vreg_use_counts_into(function, &mut use_counts);
    let mut any_changed = false;
    let mut retargets: Vec<CopyOutRetarget> = Vec::new();
    for block_index in 0..function.blocks.len() {
        if has_settlements && settled_blocks.contains(function.blocks[block_index].id.0) {
            continue;
        }
        let mut instruction_index = 0usize;
        while instruction_index < function.blocks[block_index].instructions.len() {
            let instructions = &function.blocks[block_index].instructions;
            let interleave = &instructions[instruction_index];
            let Some(footprint) = register_interleave_footprint(&interleave.kind) else {
                instruction_index += 1;
                continue;
            };
            let Some(&(slot, base_offset)) = interleave
                .operands
                .first()
                .and_then(|operand| local_pointers.get(operand.virtual_register.0))
            else {
                instruction_index += 1;
                continue;
            };
            let slot_is_edge_read = structural_edge_read_slots
                .iter()
                .any(|(_, slots)| slots.contains(&slot));
            let copy_out = if slot_is_edge_read || !instruction_is_plain(interleave) {
                None
            } else {
                match_copy_out(
                    instructions,
                    instruction_index,
                    CopyOutStaging {
                        slot,
                        base_offset,
                        footprint,
                    },
                    local_pointers,
                    &use_counts,
                    is_multi_def,
                )
            };
            let Some(copy_out) = copy_out.filter(|copy_out| {
                staging_slot_has_no_other_access(
                    function,
                    slot,
                    instructions[instruction_index].id,
                    copy_out.load_indices(),
                    block_index,
                    local_pointers,
                )
            }) else {
                instruction_index += 1;
                continue;
            };
            let block = &mut function.blocks[block_index];
            let last_store = *copy_out
                .store_indices()
                .last()
                .unwrap_or(&instruction_index);
            let mut moved = block.instructions[instruction_index].clone();
            moved.operands[0].virtual_register = copy_out.destination;
            let mut load_ids = [SelectedInstructionId(0); MAX_COPY_OUT_CHUNKS];
            for (slot_out, &index) in load_ids.iter_mut().zip(copy_out.load_indices()) {
                *slot_out = block.instructions[index].id;
            }
            let mut store_ids = [SelectedInstructionId(0); MAX_COPY_OUT_CHUNKS];
            for (slot_out, &index) in store_ids.iter_mut().zip(copy_out.store_indices()) {
                *slot_out = block.instructions[index].id;
            }
            retargets.push(CopyOutRetarget {
                interleave: moved.id,
                chunk_count: copy_out.chunk_count,
                load_ids,
                store_ids,
            });
            let mut removed = vec![false; block.instructions.len()];
            removed[instruction_index] = true;
            for &index in copy_out
                .load_indices()
                .iter()
                .chain(copy_out.store_indices().iter())
            {
                removed[index] = true;
            }
            let original = std::mem::take(&mut block.instructions);
            let mut rebuilt = Vec::with_capacity(original.len());
            for (index, instruction) in original.into_iter().enumerate() {
                if index == last_store {
                    rebuilt.push(moved.clone());
                } else if !removed[index] {
                    rebuilt.push(instruction);
                }
            }
            block.instructions = rebuilt;
            any_changed = true;
            // Resume after the moved interleave; earlier indices are unchanged.
            instruction_index = last_store
                .saturating_sub(copy_out.load_indices().len() + copy_out.store_indices().len())
                + 1;
        }
    }
    if any_changed {
        retarget_copy_out_records(function, &retargets);
    }
    any_changed
}

#[derive(Clone, Copy)]
struct CopyOutStaging {
    slot: LocalStorageSlotId,
    base_offset: u32,
    footprint: u32,
}

/// Match the copy that follows a register-form interleave: `footprint / 16`
/// `PackedLoad128` reads of the staging bytes, each feeding exactly one
/// `PackedStore128` to the same destination pointer at the same relative
/// offset (starting at 0). Only memory-free instructions may sit in between.
fn match_copy_out(
    instructions: &[SelectedInstruction],
    interleave_index: usize,
    staging: CopyOutStaging,
    local_pointers: &StampMap<LocalPointer>,
    use_counts: &StampMap<usize>,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> Option<CopyOut> {
    let CopyOutStaging {
        slot,
        base_offset,
        footprint,
    } = staging;
    let chunk_count = usize::try_from(footprint / 16).ok()?;
    if chunk_count == 0 || chunk_count > MAX_COPY_OUT_CHUNKS {
        return None;
    }
    let mut loaded_chunks = [(VirtualRegisterId(0), 0usize); MAX_COPY_OUT_CHUNKS];
    let mut loaded_count = 0usize;
    let mut load_indices = [usize::MAX; MAX_COPY_OUT_CHUNKS];
    let mut store_indices = [usize::MAX; MAX_COPY_OUT_CHUNKS];
    let mut destination: Option<VirtualRegisterId> = None;
    let mut stores_found = 0usize;
    for (index, instruction) in instructions.iter().enumerate().skip(interleave_index + 1) {
        let plain_pair = instruction.operands.len() == 2 && instruction_is_plain(instruction);
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "a copy-out is built only from 128-bit loads and stores"
        )]
        match instruction.kind {
            SelectedInstructionKind::PackedLoad128 { byte_offset } if plain_pair => {
                let (load_slot, load_base) = local_pointers
                    .get(instruction.operands[0].virtual_register.0)
                    .copied()?;
                let relative = load_base
                    .checked_add(byte_offset)?
                    .checked_sub(base_offset)?;
                if load_slot != slot || !relative.is_multiple_of(16) {
                    return None;
                }
                let chunk = usize::try_from(relative / 16).ok()?;
                if chunk >= chunk_count || load_indices[chunk] != usize::MAX {
                    return None;
                }
                let loaded = instruction.operands[1].virtual_register;
                if is_multi_def(loaded) || use_counts.get(loaded.0).copied() != Some(1) {
                    return None;
                }
                load_indices[chunk] = index;
                loaded_chunks[loaded_count] = (loaded, chunk);
                loaded_count += 1;
            }
            SelectedInstructionKind::PackedStore128 { byte_offset } if plain_pair => {
                let pointer = instruction.operands[0].virtual_register;
                let value = instruction.operands[1].virtual_register;
                let &(_, chunk) = loaded_chunks[..loaded_count]
                    .iter()
                    .find(|loaded| loaded.0 == value)?;
                if byte_offset != 16 * u32::try_from(chunk).ok()?
                    || store_indices[chunk] != usize::MAX
                    || is_multi_def(pointer)
                    || local_pointers
                        .get(pointer.0)
                        .is_some_and(|&(pointer_slot, _)| pointer_slot == slot)
                    || destination.is_some_and(|known| known != pointer)
                {
                    return None;
                }
                destination = Some(pointer);
                store_indices[chunk] = index;
                stores_found += 1;
                if stores_found == chunk_count {
                    let mut ordered_stores = store_indices;
                    ordered_stores[..chunk_count].sort_unstable();
                    return Some(CopyOut {
                        chunk_count,
                        load_indices,
                        store_indices: ordered_stores,
                        destination: destination?,
                    });
                }
            }
            _ => {
                let memory_free = matches!(
                    instruction.kind.effect().memory,
                    selected_instructions::MemoryEffect::None
                ) && !instruction.kind.is_call_or_barrier();
                if !memory_free {
                    return None;
                }
            }
        }
    }
    None
}

/// The staging slot must be touched only by the interleave, the matched copy
/// loads, and address arithmetic; anything else might observe the bytes the
/// coalesced interleave no longer writes.
fn staging_slot_has_no_other_access(
    function: &SelectedFunction,
    slot: LocalStorageSlotId,
    interleave: SelectedInstructionId,
    copy_loads: &[usize],
    copy_block_index: usize,
    local_pointers: &StampMap<LocalPointer>,
) -> bool {
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (index, instruction) in block.instructions.iter().enumerate() {
            if instruction.id == interleave
                || (block_index == copy_block_index && copy_loads.contains(&index))
            {
                continue;
            }
            if let Some((FrameStorageSlotId::Local(frame_slot), ..)) =
                direct_frame_access(&instruction.kind)
                && frame_slot == slot
            {
                return false;
            }
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "address arithmetic only derives staging pointers"
            )]
            let derives_address = matches!(
                instruction.kind,
                SelectedInstructionKind::FrameAddress { .. }
                    | SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
            );
            if derives_address {
                continue;
            }
            let uses_staging = instruction.operands.iter().any(|operand| {
                operand.access != RegisterOperandAccess::Def
                    && local_pointers
                        .get(operand.virtual_register.0)
                        .is_some_and(|&(pointer_slot, _)| pointer_slot == slot)
            });
            if uses_staging {
                return false;
            }
        }
        let terminator = terminator_instruction(&block.terminator);
        if terminator.operands.iter().any(|operand| {
            local_pointers
                .get(operand.virtual_register.0)
                .is_some_and(|&(pointer_slot, _)| pointer_slot == slot)
        }) {
            return false;
        }
    }
    true
}

/// The coalesced interleave now performs the copy stores' writes and none of
/// the staging accesses: move the store records onto it and drop the rest.
fn retarget_copy_out_records(function: &mut SelectedFunction, retargets: &[CopyOutRetarget]) {
    let mut rewritten = Vec::with_capacity(function.memory_accesses.len());
    for mut access in function.memory_accesses.drain(..) {
        let mut keep = true;
        for retarget in retargets {
            if access.instruction == retarget.interleave
                || retarget.load_ids().contains(&access.instruction)
            {
                keep = false;
                break;
            }
            if retarget.store_ids().contains(&access.instruction) {
                access.instruction = retarget.interleave;
                break;
            }
        }
        if keep {
            rewritten.push(access);
        }
    }
    function.memory_accesses = rewritten;
}
