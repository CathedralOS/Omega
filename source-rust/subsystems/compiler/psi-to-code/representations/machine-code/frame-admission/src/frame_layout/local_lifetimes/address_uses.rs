// Support module tracking a materialized local-slot address until overwritten, clobbered, or returned to admit only confined memory and non-escaping call uses.
use post_allocation_machine::{
    PhysicalAddressOperation as Op, PhysicalOperandFootprint, PostAllocationMachineFunction,
    PostAllocationMachineInstruction,
};
use register_model::{RegisterOperandAccess, RegisterUnitId, RegisterWriteSemantics};
use selected_instructions::{
    LocalStorageSlotId, SelectedAddressBase, SelectedCallTarget, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedMemoryAccessRole, SelectedStructuralTransport,
    SelectedTerminator, SelectedValueTransport, VirtualRegisterId, terminator_instruction,
    terminator_successors,
};

// Bitset fast path for register unit IDs < 128, falling back to slice scan only if high units exist.
struct PointerUnitMask<'a> {
    low_mask: u128,
    has_high: bool,
    units: &'a [RegisterUnitId],
}

impl<'a> PointerUnitMask<'a> {
    #[inline]
    fn from_units(units: &'a [RegisterUnitId]) -> Self {
        let mut low_mask = 0u128;
        let mut has_high = false;
        for &unit in units {
            if usize::from(unit.0) < 128 {
                low_mask |= 1u128 << unit.0;
            } else {
                has_high = true;
            }
        }
        Self {
            low_mask,
            has_high,
            units,
        }
    }

    #[inline]
    fn contains(&self, unit: RegisterUnitId) -> bool {
        if usize::from(unit.0) < 128 {
            (self.low_mask & (1u128 << unit.0)) != 0
        } else {
            self.has_high && self.units.contains(&unit)
        }
    }

    #[inline]
    fn intersects(&self, other: &[RegisterUnitId]) -> bool {
        other.iter().any(|&unit| self.contains(unit))
    }
}

fn overwritten(
    instruction: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    instruction.operands.iter().any(|operand| {
        operand.view == pointer.view
            && operand.write_units == pointer.storage_units
            && matches!(
                operand.write_semantics,
                Some(RegisterWriteSemantics::ExactView | RegisterWriteSemantics::ZeroExtendsParent)
            )
    })
}

fn fully_implicitly_defined(
    instruction: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    !pointer.storage_units.is_empty()
        && pointer
            .storage_units
            .iter()
            .all(|unit| instruction.implicit_unit_defs.contains(unit))
}

fn fully_clobbered(
    instruction: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    !pointer.storage_units.is_empty()
        && pointer.storage_units.iter().all(|unit| {
            instruction.unit_clobbers.contains(unit)
                || instruction.implicit_unit_clobbers.contains(unit)
        })
}

fn is_direct_internal_call(selected_instruction: &SelectedInstruction) -> bool {
    matches!(
        selected_instruction.kind,
        SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(_),
        } | SelectedInstructionKind::CallScalar {
            target: SelectedCallTarget::Machine(_),
        } | SelectedInstructionKind::CallAggregate {
            target: SelectedCallTarget::Machine(_),
        }
    )
}

fn is_opaque_call(selected_instruction: &SelectedInstruction) -> bool {
    matches!(
        selected_instruction.kind,
        SelectedInstructionKind::NormalizedForeignCall { .. }
            | SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Callable { .. },
            }
            | SelectedInstructionKind::CallScalar {
                target: SelectedCallTarget::Callable { .. },
            }
            | SelectedInstructionKind::CallAggregate {
                target: SelectedCallTarget::Callable { .. },
            }
    )
}

fn in_place_pointer_copy<'rows>(
    instruction: &PostAllocationMachineInstruction<'rows>,
    selected_instruction: &SelectedInstruction,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
) -> Option<&'rows PhysicalOperandFootprint> {
    if selected_instruction.kind != SelectedInstructionKind::CopyI64 {
        return None;
    }
    let [source, destination] = instruction.operands else {
        return None;
    };
    if !operand_matches_pointer(source, pointer)
        || destination.view != pointer.view
        || destination.storage_units != pointer.storage_units
        || destination.write_units != pointer.storage_units
        || destination.write_semantics != Some(RegisterWriteSemantics::ExactView)
        || pointer_units.intersects(&instruction.unit_clobbers)
        || pointer_units.intersects(&instruction.implicit_unit_clobbers)
    {
        return None;
    }
    Some(destination)
}

/// The pointer must occur only as the base. Storing the address itself
/// or using it as the index can expose it outside this access.
fn operand_matches_pointer(
    operand: &PhysicalOperandFootprint,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    operand.view == pointer.view && operand.read_units == pointer.storage_units
}

fn reads_only_as_base(
    base_operand: u16,
    instruction: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
) -> bool {
    instruction
        .operand_footprint(base_operand)
        .is_some_and(|operand| operand_matches_pointer(operand, pointer))
        && instruction.operands.iter().all(|operand| {
            operand.operand == base_operand || !pointer_units.intersects(&operand.read_units)
        })
}

/// A selected instruction can have several access rows. Keep all rows for an
/// instruction linked in declaration order, even when unrelated rows intervene.
/// A worker fills each table on first use and resets it for the next function.
#[derive(Default)]
pub(super) struct InstructionIndex {
    calls: selected_instructions::scratch::StampMap<usize>,
    first_access: selected_instructions::scratch::StampMap<u32>,
    next_access: selected_instructions::scratch::StampMap<u32>,
}

pub(super) struct AddressFacts<'function> {
    selected: &'function SelectedFunction,
    index: &'function mut InstructionIndex,
    calls_indexed: bool,
    accesses_indexed: bool,
}

impl InstructionIndex {
    pub(super) fn retained_bytes(&self) -> usize {
        self.calls.retained_bytes()
            + self.first_access.retained_bytes()
            + self.next_access.retained_bytes()
    }

    pub(super) fn bind<'function>(
        &'function mut self,
        selected: &'function SelectedFunction,
    ) -> Option<AddressFacts<'function>> {
        // Rows are addressed by u32. A non-representable roster cannot prove
        // confinement, so its frame homes must remain private.
        u32::try_from(selected.memory_accesses.len()).ok()?;
        Some(AddressFacts {
            selected,
            index: self,
            calls_indexed: false,
            accesses_indexed: false,
        })
    }
}

impl<'function> AddressFacts<'function> {
    fn accesses(
        &mut self,
        instruction: SelectedInstructionId,
    ) -> impl Iterator<Item = &'function selected_instructions::SelectedMemoryAccess> + '_ {
        if !self.accesses_indexed {
            self.index.first_access.clear();
            self.index.next_access.clear();
            for (row, access) in self.selected.memory_accesses.iter().enumerate().rev() {
                if let Some(next) = self
                    .index
                    .first_access
                    .insert(access.instruction.0, row as u32)
                {
                    self.index.next_access.insert(row as u32, next);
                }
            }
            self.accesses_indexed = true;
        }
        let first = self.index.first_access.get(instruction.0).copied();
        let next = &self.index.next_access;
        let rows = &self.selected.memory_accesses;
        std::iter::successors(first, move |&row| next.get(row).copied())
            .map(move |row| &rows[row as usize])
    }

    fn call(
        &mut self,
        instruction: SelectedInstructionId,
    ) -> Option<&'function selected_instructions::SelectedCallContract> {
        if !self.calls_indexed {
            self.index.calls.clear();
            for (row, call) in self.selected.calls.iter().enumerate() {
                self.index
                    .calls
                    .get_or_insert_with(call.instruction.0, || row);
            }
            self.calls_indexed = true;
        }
        self.index
            .calls
            .get(instruction.0)
            .map(|&row| &self.selected.calls[row])
    }
}

pub(super) struct LocalAddress {
    pub(super) slot: LocalStorageSlotId,
    pub(super) byte_offset: u32,
    pub(super) size: u32,
}

fn has_full_slot_write_access(
    facts: &mut AddressFacts<'_>,
    instruction_id: SelectedInstructionId,
    slot: LocalStorageSlotId,
    slot_byte_size: u32,
) -> bool {
    facts.accesses(instruction_id).any(|access| {
        access.byte_offset == 0
            && access.byte_count == slot_byte_size
            && match access.role {
                SelectedMemoryAccessRole::WriteLocal { slot: target_slot } => target_slot == slot,
                SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan => {
                    slot.structural_place() == Some(access.place)
                }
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
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
            }
    })
}

fn has_slot_read_access(
    facts: &mut AddressFacts<'_>,
    instruction_id: SelectedInstructionId,
    slot: LocalStorageSlotId,
) -> bool {
    facts
        .accesses(instruction_id)
        .any(|access| match access.role {
            SelectedMemoryAccessRole::ReadLocal { slot: target_slot } => target_slot == slot,
            SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. } => {
                slot.structural_place() == Some(access.place)
            }
            SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::WriteLocal { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
        })
}

fn constant_count_equals(
    selected: &SelectedFunction,
    block: usize,
    position: usize,
    count_operand_index: usize,
    expected_bytes: u32,
) -> bool {
    let Some(selected_inst) = selected.blocks[block].instructions.get(position) else {
        return false;
    };
    let Some(count_operand) = selected_inst.operands.get(count_operand_index) else {
        return false;
    };
    let count_register = count_operand.virtual_register;
    for earlier in selected.blocks[block].instructions[..position].iter().rev() {
        let defines_count = earlier.operands.iter().any(|operand| {
            operand.virtual_register == count_register
                && matches!(
                    operand.access,
                    register_model::RegisterOperandAccess::Def
                        | register_model::RegisterOperandAccess::UseDef
                )
        });
        if defines_count {
            return matches!(
                earlier.kind,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(bytes),
                } if bytes == u128::from(expected_bytes)
            ) || matches!(
                earlier.kind,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Signed(bytes),
                } if bytes == i128::from(expected_bytes)
            );
        }
    }
    false
}

struct TrackedPointer<'a> {
    pointer: &'a PhysicalOperandFootprint,
    pointer_units: &'a PointerUnitMask<'a>,
    slot: LocalStorageSlotId,
    base_offset: u32,
    slot_byte_size: u32,
    in_origin_block: bool,
    indexed: bool,
}

/// Admit only confined memory and non-escaping internal call uses through this pointer.
fn classify_pointer_use(
    instruction: &PostAllocationMachineInstruction,
    selected_instruction: &SelectedInstruction,
    facts: &mut AddressFacts<'_>,
    block: usize,
    position: usize,
    tracked: TrackedPointer<'_>,
) -> Option<(u32, u32, bool)> {
    let TrackedPointer {
        pointer,
        pointer_units,
        slot,
        base_offset,
        slot_byte_size,
        in_origin_block,
        indexed,
    } = tracked;
    match instruction.address() {
        Some(
            Op::Load { base_operand, .. }
            | Op::LoadIndexed { base_operand, .. }
            | Op::LoadPacked { base_operand, .. }
            | Op::CompareMemI64 { base_operand, .. }
            | Op::CompareMemI64Immediate { base_operand, .. }
            | Op::AddMemI64 { base_operand, .. },
        ) => {
            return reads_only_as_base(base_operand, instruction, pointer, pointer_units)
                .then_some((0, slot_byte_size, false));
        }
        Some(Op::Store {
            base_operand,
            byte_offset,
            byte_size,
        }) => {
            if !reads_only_as_base(base_operand, instruction, pointer, pointer_units) {
                return None;
            }
            if in_origin_block && !indexed {
                let start = base_offset.checked_add(byte_offset)?;
                let end = start.checked_add(u32::from(byte_size))?;
                if byte_size == 0 || end > slot_byte_size {
                    return None;
                }
                return Some((start, end, true));
            }
            return Some((0, slot_byte_size, false));
        }
        Some(Op::StorePacked {
            base_operand,
            byte_offset,
            width,
        }) => {
            if !reads_only_as_base(base_operand, instruction, pointer, pointer_units) {
                return None;
            }
            if in_origin_block && !indexed {
                let start = base_offset.checked_add(byte_offset)?;
                let end = start.checked_add(u32::from(width.byte_size()))?;
                if end > slot_byte_size {
                    return None;
                }
                return Some((start, end, true));
            }
            return Some((0, slot_byte_size, false));
        }
        Some(Op::StoreIndexed { base_operand, .. }) => {
            return reads_only_as_base(base_operand, instruction, pointer, pointer_units)
                .then_some((0, slot_byte_size, false));
        }
        Some(
            Op::AccessorScalarAccess { .. }
            | Op::SaveFloatingControl { .. }
            | Op::RestoreFloatingControl { .. }
            | Op::HostedWriteByteI32 { .. }
            | Op::AddressOffset { .. }
            | Op::Frame(_),
        ) => return None,
        None => {}
    }

    if indexed {
        return None;
    }

    if matches!(
        selected_instruction.kind,
        SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::VectorZeroBytes
    ) {
        if !reads_only_as_base(0, instruction, pointer, pointer_units) {
            return None;
        }
        let full_write = in_origin_block
            && base_offset == 0
            && (has_full_slot_write_access(facts, selected_instruction.id, slot, slot_byte_size)
                || constant_count_equals(facts.selected, block, position, 1, slot_byte_size));
        return Some((0, slot_byte_size, full_write));
    }
    if matches!(
        selected_instruction.kind,
        SelectedInstructionKind::CopyBytes | SelectedInstructionKind::VectorCopyBytes
    ) {
        let reads_source = instruction
            .operand_footprint(0)
            .is_some_and(|operand| pointer_units.intersects(&operand.read_units));
        let reads_dest = instruction
            .operand_footprint(1)
            .is_some_and(|operand| pointer_units.intersects(&operand.read_units));
        let reads_other = instruction.operands.iter().any(|operand| {
            operand.operand != 0
                && operand.operand != 1
                && pointer_units.intersects(&operand.read_units)
        });
        if reads_other || (reads_source && reads_dest) {
            return None;
        }
        if reads_source {
            let source_matches = instruction
                .operand_footprint(0)
                .is_some_and(|operand| operand_matches_pointer(operand, pointer));
            return source_matches.then_some((0, slot_byte_size, false));
        }
        if reads_dest {
            let dest_matches = instruction
                .operand_footprint(1)
                .is_some_and(|operand| operand_matches_pointer(operand, pointer));
            if !dest_matches {
                return None;
            }
            let full_write = in_origin_block
                && base_offset == 0
                && (has_full_slot_write_access(
                    facts,
                    selected_instruction.id,
                    slot,
                    slot_byte_size,
                ) || constant_count_equals(facts.selected, block, position, 2, slot_byte_size));
            return Some((0, slot_byte_size, full_write));
        }
        return None;
    }
    if matches!(
        selected_instruction.kind,
        SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(_),
        } | SelectedInstructionKind::CallScalar {
            target: SelectedCallTarget::Machine(_),
        } | SelectedInstructionKind::CallAggregate {
            target: SelectedCallTarget::Machine(_),
        }
    ) {
        let call_contract = facts.call(selected_instruction.id)?;
        if call_contract.call.suspension_crossing.is_some()
            || !call_contract.call.descriptor_origins.is_empty()
        {
            return None;
        }
        let mut read_count = 0usize;
        for operand in instruction.operands {
            if pointer_units.intersects(&operand.read_units) {
                if !operand_matches_pointer(operand, pointer) {
                    return None;
                }
                read_count += 1;
            }
        }
        if read_count == 0 {
            return None;
        }
        let is_indirect_sret_operand = !selected_instruction.operands.is_empty()
            && selected_instruction
                .operands
                .iter()
                .all(|operand| operand.access == RegisterOperandAccess::Use)
            && instruction
                .operands
                .last()
                .is_some_and(|last| operand_matches_pointer(last, pointer))
            && call_contract
                .call
                .result_placement
                .as_ref()
                .is_some_and(|placement| placement.shape.byte_size == slot_byte_size);
        let is_sret_write = in_origin_block
            && base_offset == 0
            && read_count == 1
            && matches!(
                selected_instruction.kind,
                SelectedInstructionKind::CallAggregate { .. }
            )
            && is_indirect_sret_operand
            && !has_slot_read_access(facts, selected_instruction.id, slot)
            && (call_contract
                .call
                .structural_result
                .as_ref()
                .is_some_and(|result| {
                    Some(result.place) == slot.structural_place()
                        && call_contract.owner.operation() == slot.operation()
                })
                || has_full_slot_write_access(
                    facts,
                    selected_instruction.id,
                    slot,
                    slot_byte_size,
                ));
        return Some((0, slot_byte_size, is_sret_write));
    }
    None
}

const INLINE_VISITED_LIMIT: usize = 128;
const INLINE_PENDING_LIMIT: usize = 16;

// Tracks visited blocks and the virtual register holding the confined pointer
// on entry to each visited block. Re-entering a block with a different virtual
// register fails closed so edge-transport escape checks stay sound across merges.
enum VisitedBlocks {
    Inline {
        mask: u128,
        common_vreg: Option<VirtualRegisterId>,
        overrides: Vec<(usize, VirtualRegisterId)>,
    },
    Large(Vec<Option<VirtualRegisterId>>),
}

enum VisitState {
    FirstVisit,
    AlreadyVisitedSameRegister,
    ConflictingRegister,
}

impl VisitedBlocks {
    #[inline]
    fn new(block_count: usize) -> Self {
        if block_count <= INLINE_VISITED_LIMIT {
            Self::Inline {
                mask: 0,
                common_vreg: None,
                overrides: Vec::new(),
            }
        } else {
            Self::Large(vec![None; block_count])
        }
    }

    #[inline]
    fn mark(&mut self, block: usize, virtual_register: VirtualRegisterId) -> VisitState {
        match self {
            Self::Inline {
                mask,
                common_vreg,
                overrides,
            } => {
                let bit = 1u128 << block;
                if (*mask & bit) != 0 {
                    let recorded = overrides
                        .iter()
                        .find_map(|&(override_block, register)| {
                            (override_block == block).then_some(register)
                        })
                        .or(*common_vreg);
                    if recorded == Some(virtual_register) {
                        VisitState::AlreadyVisitedSameRegister
                    } else {
                        VisitState::ConflictingRegister
                    }
                } else {
                    *mask |= bit;
                    match *common_vreg {
                        None => *common_vreg = Some(virtual_register),
                        Some(common) if common == virtual_register => {}
                        Some(_) => overrides.push((block, virtual_register)),
                    }
                    VisitState::FirstVisit
                }
            }
            Self::Large(entries) => match entries[block] {
                None => {
                    entries[block] = Some(virtual_register);
                    VisitState::FirstVisit
                }
                Some(existing) if existing == virtual_register => {
                    VisitState::AlreadyVisitedSameRegister
                }
                Some(_) => VisitState::ConflictingRegister,
            },
        }
    }
}

// Avoids heap allocation when the DFS worklist stays within 16 active blocks.
enum PendingBlocks<'a> {
    Inline {
        buf: [Option<(usize, &'a PhysicalOperandFootprint)>; INLINE_PENDING_LIMIT],
        len: usize,
    },
    Heap(Vec<(usize, &'a PhysicalOperandFootprint)>),
}

impl<'a> PendingBlocks<'a> {
    #[inline]
    const fn new() -> Self {
        Self::Inline {
            buf: [None; INLINE_PENDING_LIMIT],
            len: 0,
        }
    }

    #[inline]
    fn push(&mut self, block: usize, pointer: &'a PhysicalOperandFootprint) {
        match self {
            Self::Inline {
                buf: inline_entries,
                len,
            } => {
                if *len < INLINE_PENDING_LIMIT {
                    inline_entries[*len] = Some((block, pointer));
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(INLINE_PENDING_LIMIT * 2);
                    heap.extend(inline_entries[..*len].iter().flatten().copied());
                    heap.push((block, pointer));
                    *self = Self::Heap(heap);
                }
            }
            Self::Heap(heap) => heap.push((block, pointer)),
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<(usize, &'a PhysicalOperandFootprint)> {
        match self {
            Self::Inline {
                buf: inline_entries,
                len,
            } => {
                if *len == 0 {
                    None
                } else {
                    *len -= 1;
                    inline_entries[*len].take()
                }
            }
            Self::Heap(heap) => heap.pop(),
        }
    }
}

fn edge_escapes_pointer(
    edge: &selected_instructions::SelectedSuccessor,
    virtual_register: VirtualRegisterId,
) -> bool {
    if edge.bindings.iter().any(|binding| {
        matches!(
            binding.transport,
            SelectedValueTransport::Registers { argument, .. } if argument == virtual_register
        )
    }) {
        return true;
    }
    if edge
        .structural_bindings
        .iter()
        .any(|binding| match binding.transport {
            SelectedStructuralTransport::WholeValue { argument, .. } => {
                argument == virtual_register
            }
            SelectedStructuralTransport::Address {
                base: SelectedAddressBase::Register(argument),
                ..
            }
            | SelectedStructuralTransport::ScalarReference {
                base: SelectedAddressBase::Register(argument),
                ..
            } => argument == virtual_register,
            SelectedStructuralTransport::Unused
            | SelectedStructuralTransport::Address { .. }
            | SelectedStructuralTransport::ScalarReference { .. } => false,
        })
    {
        return true;
    }
    if let Some(case) = &edge.structural_case {
        if matches!(
            case.source,
            SelectedCaseDispatchSource::Borrowed { pointer, .. } if pointer == virtual_register
        ) {
            return true;
        }
        if case.payloads.iter().any(|payload| {
            matches!(
                payload.transport,
                SelectedCasePayloadTransport::Registers { argument, .. } if argument == virtual_register
            )
        }) {
            return true;
        }
    }
    false
}

fn enqueue_successors<'a>(
    selected: &SelectedFunction,
    block: usize,
    pointer: &'a PhysicalOperandFootprint,
    visited: &mut Option<VisitedBlocks>,
    pending: &mut PendingBlocks<'a>,
    block_count: usize,
) -> Option<()> {
    let term = &selected.blocks[block].terminator;
    if let SelectedTerminator::Return { instruction, .. } = term
        && matches!(
            instruction.kind,
            SelectedInstructionKind::ReturnUnit | SelectedInstructionKind::ReturnScalar
        )
    {
        // All return operands were checked above. No later instruction in
        // this invocation can consume the old bits left in the register.
        return Some(());
    }
    let successors = terminator_successors(term);
    if successors.is_empty() {
        return None;
    }
    let visited = visited.get_or_insert_with(|| VisitedBlocks::new(block_count));
    for edge in successors {
        if edge_escapes_pointer(edge, pointer.virtual_register) {
            return None;
        }
        let next = selected.block_index(edge.block)?;
        match visited.mark(next, pointer.virtual_register) {
            VisitState::FirstVisit => pending.push(next, pointer),
            VisitState::AlreadyVisitedSameRegister => {}
            VisitState::ConflictingRegister => return None,
        }
    }
    Some(())
}

fn selected_instruction_at(
    selected: &SelectedFunction,
    block: usize,
    point: usize,
) -> Option<&SelectedInstruction> {
    let selected_block = &selected.blocks[block];
    if point < selected_block.instructions.len() {
        Some(&selected_block.instructions[point])
    } else if point == selected_block.instructions.len() {
        Some(terminator_instruction(&selected_block.terminator))
    } else {
        None
    }
}

pub(super) fn confined_accesses(
    function: &PostAllocationMachineFunction,
    facts: &mut AddressFacts<'_>,
    origin: usize,
    point: usize,
    address: LocalAddress,
    mut record: impl FnMut(super::Access),
) -> Option<()> {
    let LocalAddress {
        slot,
        byte_offset,
        size,
    } = address;
    let selected = facts.selected;
    let [pointer] = function.blocks.at(origin).instructions.at(point).operands else {
        return None;
    };
    let units = pointer.storage_units.as_slice();
    if units.is_empty() || pointer.write_units.as_slice() != units {
        return None;
    }
    let pointer_units = PointerUnitMask::from_units(units);
    let mut pointer = pointer;
    let mut indexed = false;
    let mut crossed_direct_call_clobber = false;
    let mut budget = 4096usize;
    let mut killed = false;
    for (position, instruction) in function
        .blocks
        .at(origin)
        .instructions
        .iter()
        .enumerate()
        .skip(point + 1)
    {
        budget = budget.checked_sub(1)?;
        if pointer_units.intersects(&instruction.implicit_unit_uses) {
            return None;
        }
        if pointer_units.intersects(&instruction.unit_uses) {
            let selected_instruction = selected_instruction_at(selected, origin, position)?;
            if let Some(destination) =
                in_place_pointer_copy(&instruction, selected_instruction, pointer, &pointer_units)
            {
                pointer = destination;
                continue;
            }
            // An in-place index calculation leaves only one address to
            // track. A later load may read any byte of the original home.
            if instruction.address().is_none()
                && !indexed
                && matches!(
                    selected_instruction.kind,
                    SelectedInstructionKind::AddShiftedLeftI64 { .. }
                )
            {
                let [_, _, destination] = instruction.operands else {
                    return None;
                };
                if !reads_only_as_base(0, &instruction, pointer, &pointer_units)
                    || destination.view != pointer.view
                    || destination.storage_units.as_slice() != units
                    || destination.write_units.as_slice() != units
                    || destination.write_semantics != Some(RegisterWriteSemantics::ExactView)
                    || pointer_units.intersects(&instruction.unit_clobbers)
                    || pointer_units.intersects(&instruction.implicit_unit_clobbers)
                {
                    return None;
                }
                pointer = destination;
                indexed = true;
                continue;
            }
            let (start, end, write) = classify_pointer_use(
                &instruction,
                selected_instruction,
                facts,
                origin,
                position,
                TrackedPointer {
                    pointer,
                    pointer_units: &pointer_units,
                    slot,
                    base_offset: byte_offset,
                    slot_byte_size: size,
                    in_origin_block: !crossed_direct_call_clobber,
                    indexed,
                },
            )?;
            record(super::Access {
                block: origin as u32,
                point: position as u32,
                start,
                end,
                write,
            });
        }
        if overwritten(&instruction, pointer) || fully_implicitly_defined(&instruction, pointer) {
            killed = true;
            break;
        }
        if pointer_units.intersects(&instruction.unit_defs)
            || pointer_units.intersects(&instruction.implicit_unit_defs)
        {
            return None;
        }
        if pointer_units.intersects(&instruction.unit_clobbers)
            || pointer_units.intersects(&instruction.implicit_unit_clobbers)
        {
            let selected_instruction = selected_instruction_at(selected, origin, position)?;
            if is_opaque_call(selected_instruction) && fully_clobbered(&instruction, pointer) {
                killed = true;
                break;
            }
            // Direct internal calls retain conservative ABI clobber sets on
            // `PostAllocationMachineInstruction`, but IPRA may preserve
            // `pointer` across the call when the callee never writes it.
            // Never treat a direct call's conservative clobber as a must-kill:
            // keep walking so post-call accesses through `pointer` remain
            // tracked (and disallow killing writes past the call).
            if is_direct_internal_call(selected_instruction) {
                crossed_direct_call_clobber = true;
                continue;
            }
            return None;
        }
    }
    if killed {
        return Some(());
    }
    let mut visited = None;
    let mut pending = PendingBlocks::new();
    enqueue_successors(
        selected,
        origin,
        pointer,
        &mut visited,
        &mut pending,
        function.blocks.len(),
    )?;
    while let Some((block, mut block_pointer)) = pending.pop() {
        let mut block_killed = false;
        for (position, instruction) in function.blocks.at(block).instructions.iter().enumerate() {
            budget = budget.checked_sub(1)?;
            if pointer_units.intersects(&instruction.implicit_unit_uses) {
                return None;
            }
            if pointer_units.intersects(&instruction.unit_uses) {
                let selected_instruction = selected_instruction_at(selected, block, position)?;
                if let Some(destination) = in_place_pointer_copy(
                    &instruction,
                    selected_instruction,
                    block_pointer,
                    &pointer_units,
                ) {
                    block_pointer = destination;
                    continue;
                }
                let (start, end, write) = classify_pointer_use(
                    &instruction,
                    selected_instruction,
                    facts,
                    block,
                    position,
                    TrackedPointer {
                        pointer: block_pointer,
                        pointer_units: &pointer_units,
                        slot,
                        base_offset: byte_offset,
                        slot_byte_size: size,
                        in_origin_block: false,
                        indexed,
                    },
                )?;
                record(super::Access {
                    block: block as u32,
                    point: position as u32,
                    start,
                    end,
                    write,
                });
            }
            if overwritten(&instruction, block_pointer)
                || fully_implicitly_defined(&instruction, block_pointer)
            {
                block_killed = true;
                break;
            }
            if pointer_units.intersects(&instruction.unit_defs)
                || pointer_units.intersects(&instruction.implicit_unit_defs)
            {
                return None;
            }
            if pointer_units.intersects(&instruction.unit_clobbers)
                || pointer_units.intersects(&instruction.implicit_unit_clobbers)
            {
                let selected_instruction = selected_instruction_at(selected, block, position)?;
                if is_opaque_call(selected_instruction)
                    && fully_clobbered(&instruction, block_pointer)
                {
                    block_killed = true;
                    break;
                }
                if is_direct_internal_call(selected_instruction) {
                    continue;
                }
                return None;
            }
        }
        if block_killed {
            continue;
        }
        enqueue_successors(
            selected,
            block,
            block_pointer,
            &mut visited,
            &mut pending,
            function.blocks.len(),
        )?;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{
        RegisterClassId, RegisterConstraintKey, RegisterUnitList, RegisterViewId,
    };
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, PlaceId};
    use std::sync::Arc;

    #[test]
    fn frame_reset_counts_the_instruction_index_in_its_retained_budget() {
        let mut scratch = super::super::LocalOverlayScratch::default();
        let index = &mut scratch.instruction_index;
        index.calls.insert(3, 0);
        index.first_access.insert(1, 0);
        index.next_access.insert(u32::MAX, 1);
        let small = index.retained_bytes();
        assert!(small > 0);
        scratch.reset();
        assert_eq!(scratch.instruction_index.retained_bytes(), small);
        scratch.instruction_index.first_access.insert(65_535, 1);
        assert!(scratch.instruction_index.retained_bytes() > 256 * 1024);
        scratch.reset();
        assert_eq!(scratch.instruction_index.retained_bytes(), 0);
    }

    fn dummy_footprint(virtual_register: u32, view: u16, unit: u16) -> PhysicalOperandFootprint {
        let units = RegisterUnitList::from_slice(&[RegisterUnitId(unit)]);
        PhysicalOperandFootprint {
            operand: 0,
            virtual_register: VirtualRegisterId(virtual_register),
            class: RegisterClassId(0),
            view: RegisterViewId(view),
            access: RegisterOperandAccess::Def,
            storage_units: units,
            read_units: RegisterUnitList::default(),
            write_units: units,
            write_semantics: Some(RegisterWriteSemantics::ExactView),
        }
    }

    #[test]
    fn visited_and_pending_blocks_handle_inline_and_overflow() {
        let virtual_register_0 = VirtualRegisterId(0);
        let virtual_register_1 = VirtualRegisterId(1);
        let mut inline_visited = VisitedBlocks::new(128);
        assert!(matches!(
            inline_visited,
            VisitedBlocks::Inline { mask: 0, .. }
        ));
        assert!(matches!(
            inline_visited.mark(0, virtual_register_0),
            VisitState::FirstVisit
        ));
        assert!(matches!(
            inline_visited.mark(0, virtual_register_0),
            VisitState::AlreadyVisitedSameRegister
        ));
        assert!(matches!(
            inline_visited.mark(0, virtual_register_1),
            VisitState::ConflictingRegister
        ));
        assert!(matches!(
            inline_visited.mark(127, virtual_register_1),
            VisitState::FirstVisit
        ));
        assert!(matches!(
            inline_visited.mark(127, virtual_register_1),
            VisitState::AlreadyVisitedSameRegister
        ));
        assert!(matches!(
            inline_visited.mark(127, virtual_register_0),
            VisitState::ConflictingRegister
        ));

        let mut large_visited = VisitedBlocks::new(160);
        assert!(matches!(large_visited, VisitedBlocks::Large(_)));
        assert!(matches!(
            large_visited.mark(0, virtual_register_0),
            VisitState::FirstVisit
        ));
        assert!(matches!(
            large_visited.mark(0, virtual_register_0),
            VisitState::AlreadyVisitedSameRegister
        ));
        assert!(matches!(
            large_visited.mark(0, virtual_register_1),
            VisitState::ConflictingRegister
        ));
        assert!(matches!(
            large_visited.mark(159, virtual_register_1),
            VisitState::FirstVisit
        ));
        assert!(matches!(
            large_visited.mark(159, virtual_register_1),
            VisitState::AlreadyVisitedSameRegister
        ));

        let fp = dummy_footprint(0, 0, 0);
        let mut pending = PendingBlocks::new();
        for index in 0..16 {
            pending.push(index, &fp);
        }
        assert!(matches!(pending, PendingBlocks::Inline { len: 16, .. }));
        pending.push(16, &fp);
        assert!(matches!(pending, PendingBlocks::Heap(_)));
        pending.push(17, &fp);
        for expected in (0..=17).rev() {
            assert_eq!(pending.pop().map(|(b, _)| b), Some(expected));
        }
        assert!(pending.pop().is_none());
    }

    #[test]
    fn sibling_branch_in_place_copy_does_not_mask_edge_escape_and_write_access_checks_slot() {
        use selected_instructions::{
            MachineEffectDeclaration, MachineSizeKnowledge, SelectedStructuralCaseEdge,
        };
        use semantic_vocabulary::StructuralCaseId;

        let machine = MachineId::new(1).unwrap();
        let op1 = OperationId::new(1).unwrap();
        let place_x = PlaceId::new(1).unwrap();
        let place_y = PlaceId::new(2).unwrap();
        let slot_x = LocalStorageSlotId::Structural {
            operation: op1,
            place: place_x,
        };
        let slot_y = LocalStorageSlotId::Structural {
            operation: op1,
            place: place_y,
        };
        let ptr_r0 = VirtualRegisterId(0);
        let ptr_r1 = VirtualRegisterId(1);
        let cond_r3 = VirtualRegisterId(3);

        let mk_sel_inst =
            |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
                SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind,
                    constraint: RegisterConstraintKey::instruction(0),
                    operands: operands.into(),
                    implicit_uses: Vec::new().into(),
                    implicit_defs: Vec::new().into(),
                    clobbers: Vec::new().into(),
                    provenance: SelectedInstructionProvenance::default(),
                }
            };
        let sel_op = |operand: u16, vreg: VirtualRegisterId, access: RegisterOperandAccess| {
            SelectedOperand {
                operand,
                virtual_register: vreg,
                class: RegisterClassId(0),
                access,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }
        };
        let mk_succ =
            |block: u32, structural_case: Option<SelectedStructuralCaseEdge>| SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(u64::from(block) + 1).unwrap()),
                source_target: BlockId::new(u64::from(block) + 1).unwrap(),
                block: SelectedBlockId(block),
                work: Vec::new(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case,
            };

        // B0: ptr_r0 = FrameAddress(slot_x); branch to B1 / B2.
        // B1 (popped second): jumps to B3 passing `ptr_r0` via borrowed `structural_case` -> ESCAPE!
        // B2 (popped first): in-place copy `ptr_r1 = CopyI64(ptr_r0)` in same phys reg -> returns.
        // B3: returns.
        let escaping_case = SelectedStructuralCaseEdge {
            source: SelectedCaseDispatchSource::Borrowed {
                place: place_x,
                pointer: ptr_r0,
                byte_size: 32,
            },
            case: StructuralCaseId::new(1).unwrap(),
            case_tag: 0,
            payloads: Vec::new(),
            cleanup_actions: Vec::new(),
        };
        let selected = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: vec![
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(99),
                        origin: SelectedMemoryAccessOrigin::Operation(op1),
                        place: place_y,
                        byte_offset: 0,
                        byte_count: 32,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(98),
                        origin: SelectedMemoryAccessOrigin::Operation(op1),
                        place: place_y,
                        byte_offset: 0,
                        byte_count: 32,
                        role: SelectedMemoryAccessRole::WritePlace,
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(99),
                        origin: SelectedMemoryAccessOrigin::Operation(op1),
                        place: place_x,
                        byte_offset: 0,
                        byte_count: 32,
                        role: SelectedMemoryAccessRole::WritePlace,
                    },
                ],
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_sel_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: selected_instructions::FrameStorageSlotId::Local(slot_x),
                            byte_offset: 0,
                        },
                        vec![sel_op(0, ptr_r0, RegisterOperandAccess::Def)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: mk_sel_inst(
                            1,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![sel_op(0, cond_r3, RegisterOperandAccess::Use)],
                        ),
                        when_nonzero: mk_succ(1, None),
                        when_zero: mk_succ(2, None),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_sel_inst(2, SelectedInstructionKind::Jump, Vec::new()),
                        successor: mk_succ(3, Some(escaping_case)),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_sel_inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            sel_op(0, ptr_r0, RegisterOperandAccess::Use),
                            sel_op(1, ptr_r1, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_sel_inst(
                            4,
                            SelectedInstructionKind::ReturnUnit,
                            Vec::new(),
                        ),
                        psi_return_edge: EdgeId::new(10).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_sel_inst(
                            5,
                            SelectedInstructionKind::ReturnUnit,
                            Vec::new(),
                        ),
                        psi_return_edge: EdgeId::new(11).unwrap(),
                    },
                },
            ]),
        };

        // Both rows for instruction 99 matter. The intervening write is unrelated.
        let mut index = InstructionIndex::default();
        let mut facts = index.bind(&selected).unwrap();
        assert!(has_slot_read_access(
            &mut facts,
            SelectedInstructionId(99),
            slot_y
        ));
        assert!(!has_slot_read_access(
            &mut facts,
            SelectedInstructionId(99),
            slot_x
        ));
        assert!(has_full_slot_write_access(
            &mut facts,
            SelectedInstructionId(99),
            slot_x,
            32
        ));
        assert!(!has_full_slot_write_access(
            &mut facts,
            SelectedInstructionId(99),
            slot_y,
            32
        ));

        // 2. Sibling branch B2's in-place copy (`ptr_r1 = CopyI64(ptr_r0)`) must NOT hide
        //    B1's escaping `structural_case` transport for `ptr_r0`.
        let unit0 = RegisterUnitList::from_slice(&[RegisterUnitId(0)]);
        let unit1 = RegisterUnitList::from_slice(&[RegisterUnitId(1)]);
        let dummy_alt = MachineEffectDeclaration::prefetch_read(
            RegisterConstraintKey::instruction(0),
            MachineSizeKnowledge::ExactBytes(4),
        )
        .alternatives[0]
            .clone();
        let mk_phys = |id: u32,
                       operands: Vec<PhysicalOperandFootprint>,
                       unit_uses: RegisterUnitList,
                       unit_defs: RegisterUnitList| {
            post_allocation_machine::editable::EditableInstruction {
                instruction: SelectedInstructionId(id),
                alternative: dummy_alt.clone(),
                operands,
                address: None,
                implicit_unit_uses: RegisterUnitList::default(),
                implicit_unit_defs: RegisterUnitList::default(),
                implicit_unit_clobbers: RegisterUnitList::default(),
                unit_uses,
                unit_defs,
                unit_clobbers: RegisterUnitList::default(),
            }
        };
        let copy_src = PhysicalOperandFootprint {
            operand: 0,
            virtual_register: ptr_r0,
            class: RegisterClassId(0),
            view: RegisterViewId(0),
            access: RegisterOperandAccess::Use,
            storage_units: unit0,
            read_units: unit0,
            write_units: RegisterUnitList::default(),
            write_semantics: None,
        };
        let copy_dst = PhysicalOperandFootprint {
            operand: 1,
            virtual_register: ptr_r1,
            class: RegisterClassId(0),
            view: RegisterViewId(0),
            access: RegisterOperandAccess::Def,
            storage_units: unit0,
            read_units: RegisterUnitList::default(),
            write_units: unit0,
            write_semantics: Some(RegisterWriteSemantics::ExactView),
        };
        let cond_use = PhysicalOperandFootprint {
            operand: 0,
            virtual_register: cond_r3,
            class: RegisterClassId(0),
            view: RegisterViewId(1),
            access: RegisterOperandAccess::Use,
            storage_units: unit1,
            read_units: unit1,
            write_units: RegisterUnitList::default(),
            write_semantics: None,
        };
        let post_rows = post_allocation_machine::MachineRows::from_editable(&[
            post_allocation_machine::editable::EditableFunction {
                machine,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                blocks: vec![
                    post_allocation_machine::editable::EditableBlock {
                        block: SelectedBlockId(0),
                        instructions: vec![
                            mk_phys(
                                0,
                                vec![dummy_footprint(0, 0, 0)],
                                RegisterUnitList::default(),
                                unit0,
                            ),
                            mk_phys(1, vec![cond_use], unit1, RegisterUnitList::default()),
                        ],
                    },
                    post_allocation_machine::editable::EditableBlock {
                        block: SelectedBlockId(1),
                        instructions: vec![mk_phys(
                            2,
                            Vec::new(),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        )],
                    },
                    post_allocation_machine::editable::EditableBlock {
                        block: SelectedBlockId(2),
                        instructions: vec![
                            mk_phys(3, vec![copy_src, copy_dst], unit0, unit0),
                            mk_phys(
                                4,
                                Vec::new(),
                                RegisterUnitList::default(),
                                RegisterUnitList::default(),
                            ),
                        ],
                    },
                    post_allocation_machine::editable::EditableBlock {
                        block: SelectedBlockId(3),
                        instructions: vec![mk_phys(
                            5,
                            Vec::new(),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        )],
                    },
                ],
            },
        ]);
        let post = post_rows.functions().at(0);
        assert!(
            confined_accesses(
                &post,
                &mut facts,
                0,
                0,
                LocalAddress {
                    slot: slot_x,
                    byte_offset: 0,
                    size: 32
                },
                |_| {}
            )
            .is_none(),
            "escaping edge transport in sibling branch B1 must not be masked by B2's in-place copy"
        );
    }

    #[test]
    fn direct_internal_call_clobbers_do_not_hide_post_call_pointer_uses_or_alias_slots() {
        use selected_instructions::{
            MachineEffectDeclaration, MachineSizeKnowledge, SelectedLocalStorageSlot,
            StackSlotReason,
        };
        use semantic_vocabulary::BoundaryMachineId;

        let caller_machine = MachineId::new(1).unwrap();
        let callee_machine = MachineId::new(2).unwrap();
        let operation_id = OperationId::new(1).unwrap();
        let place_alpha = PlaceId::new(1).unwrap();
        let place_beta = PlaceId::new(2).unwrap();
        let slot_alpha = LocalStorageSlotId::Structural {
            operation: operation_id,
            place: place_alpha,
        };
        let slot_beta = LocalStorageSlotId::Structural {
            operation: operation_id,
            place: place_beta,
        };

        let pointer_alpha_vreg = VirtualRegisterId(0);
        let pointer_beta_vreg = VirtualRegisterId(1);
        let value_vreg = VirtualRegisterId(2);
        let unit_alpha = RegisterUnitList::from_slice(&[RegisterUnitId(13)]);
        let unit_beta = RegisterUnitList::from_slice(&[RegisterUnitId(8)]);
        let unit_value = RegisterUnitList::from_slice(&[RegisterUnitId(0)]);
        let call_clobber_units = RegisterUnitList::from_slice(&[
            RegisterUnitId(0),
            RegisterUnitId(8),
            RegisterUnitId(13),
        ]);

        let make_selected_inst =
            |instruction_id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
                SelectedInstruction {
                    id: SelectedInstructionId(instruction_id),
                    kind,
                    constraint: RegisterConstraintKey::instruction(0),
                    operands: operands.into(),
                    implicit_uses: Vec::new().into(),
                    implicit_defs: Vec::new().into(),
                    clobbers: Vec::new().into(),
                    provenance: SelectedInstructionProvenance::default(),
                }
            };
        let make_selected_operand =
            |operand: u16, virtual_register: VirtualRegisterId, access: RegisterOperandAccess| {
                SelectedOperand {
                    operand,
                    virtual_register,
                    class: RegisterClassId(0),
                    access,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }
            };
        let make_use_footprint =
            |operand: u16, virtual_register: VirtualRegisterId, view: u16, unit: u16| {
                let units = RegisterUnitList::from_slice(&[RegisterUnitId(unit)]);
                PhysicalOperandFootprint {
                    operand,
                    virtual_register,
                    class: RegisterClassId(0),
                    view: RegisterViewId(view),
                    access: RegisterOperandAccess::Use,
                    storage_units: units,
                    read_units: units,
                    write_units: RegisterUnitList::default(),
                    write_semantics: None,
                }
            };

        let dummy_alternative = MachineEffectDeclaration::prefetch_read(
            RegisterConstraintKey::instruction(0),
            MachineSizeKnowledge::ExactBytes(4),
        )
        .alternatives[0]
            .clone();

        let make_phys = |instruction_id: u32,
                         operands: Vec<PhysicalOperandFootprint>,
                         address: Option<Op>,
                         unit_uses: RegisterUnitList,
                         unit_defs: RegisterUnitList,
                         unit_clobbers: RegisterUnitList| {
            post_allocation_machine::editable::EditableInstruction {
                instruction: SelectedInstructionId(instruction_id),
                alternative: dummy_alternative.clone(),
                operands,
                address,
                implicit_unit_uses: RegisterUnitList::default(),
                implicit_unit_defs: RegisterUnitList::default(),
                implicit_unit_clobbers: RegisterUnitList::default(),
                unit_uses,
                unit_defs,
                unit_clobbers,
            }
        };

        let slot_descriptors = vec![
            SelectedLocalStorageSlot {
                id: slot_alpha,
                byte_size: 16,
                alignment: 8,
                reason: StackSlotReason::NonRegisterAggregate(place_alpha),
            },
            SelectedLocalStorageSlot {
                id: slot_beta,
                byte_size: 16,
                alignment: 8,
                reason: StackSlotReason::NonRegisterAggregate(place_beta),
            },
        ];

        // Case 1 (IPRA regression): `pointer_alpha` (unit 13) holds `&slot_alpha`,
        // survives a direct internal call whose conservative ABI `unit_clobbers`
        // includes unit 13, then is read after `slot_beta` is initialized and used.
        // `confined_accesses` must track both post-call accesses through `pointer_alpha`
        // (and disallow killing writes after the call), and `local_storage_overlays`
        // must keep `slot_alpha` and `slot_beta` disjoint.
        let selected_ipra = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: caller_machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: slot_descriptors.clone(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    make_selected_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: selected_instructions::FrameStorageSlotId::Local(slot_alpha),
                            byte_offset: 0,
                        },
                        vec![make_selected_operand(
                            0,
                            pointer_alpha_vreg,
                            RegisterOperandAccess::Def,
                        )],
                    ),
                    make_selected_inst(
                        1,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            make_selected_operand(
                                0,
                                pointer_alpha_vreg,
                                RegisterOperandAccess::Use,
                            ),
                            make_selected_operand(1, value_vreg, RegisterOperandAccess::Use),
                        ],
                    ),
                    make_selected_inst(
                        2,
                        SelectedInstructionKind::CallUnit {
                            target: SelectedCallTarget::Machine(callee_machine),
                        },
                        Vec::new(),
                    ),
                    make_selected_inst(
                        3,
                        SelectedInstructionKind::FrameAddress {
                            slot: selected_instructions::FrameStorageSlotId::Local(slot_beta),
                            byte_offset: 0,
                        },
                        vec![make_selected_operand(
                            0,
                            pointer_beta_vreg,
                            RegisterOperandAccess::Def,
                        )],
                    ),
                    make_selected_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            make_selected_operand(0, pointer_beta_vreg, RegisterOperandAccess::Use),
                            make_selected_operand(1, value_vreg, RegisterOperandAccess::Use),
                        ],
                    ),
                    make_selected_inst(
                        5,
                        SelectedInstructionKind::Store {
                            byte_offset: 8,
                            byte_size: 8,
                        },
                        vec![
                            make_selected_operand(
                                0,
                                pointer_alpha_vreg,
                                RegisterOperandAccess::Use,
                            ),
                            make_selected_operand(1, value_vreg, RegisterOperandAccess::Use),
                        ],
                    ),
                    make_selected_inst(
                        6,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            make_selected_operand(0, value_vreg, RegisterOperandAccess::Def),
                            make_selected_operand(
                                1,
                                pointer_alpha_vreg,
                                RegisterOperandAccess::Use,
                            ),
                        ],
                    ),
                    make_selected_inst(
                        7,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            make_selected_operand(0, value_vreg, RegisterOperandAccess::Def),
                            make_selected_operand(1, pointer_beta_vreg, RegisterOperandAccess::Use),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: make_selected_inst(
                        8,
                        SelectedInstructionKind::ReturnUnit,
                        Vec::new(),
                    ),
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]),
        };

        let post_rows_ipra = post_allocation_machine::MachineRows::from_editable(&[
            post_allocation_machine::editable::EditableFunction {
                machine: caller_machine,
                local_storage_slots: slot_descriptors.clone(),
                outgoing_arguments: Vec::new(),
                blocks: vec![post_allocation_machine::editable::EditableBlock {
                    block: SelectedBlockId(0),
                    instructions: vec![
                        make_phys(
                            0,
                            vec![dummy_footprint(0, 13, 13)],
                            None,
                            RegisterUnitList::default(),
                            unit_alpha,
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            1,
                            vec![
                                make_use_footprint(0, pointer_alpha_vreg, 13, 13),
                                make_use_footprint(1, value_vreg, 0, 0),
                            ],
                            Some(Op::Store {
                                base_operand: 0,
                                byte_offset: 0,
                                byte_size: 8,
                            }),
                            RegisterUnitList::from_slice(&[RegisterUnitId(0), RegisterUnitId(13)]),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            2,
                            Vec::new(),
                            None,
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                            call_clobber_units,
                        ),
                        make_phys(
                            3,
                            vec![dummy_footprint(1, 8, 8)],
                            None,
                            RegisterUnitList::default(),
                            unit_beta,
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            4,
                            vec![
                                make_use_footprint(0, pointer_beta_vreg, 8, 8),
                                make_use_footprint(1, value_vreg, 0, 0),
                            ],
                            Some(Op::Store {
                                base_operand: 0,
                                byte_offset: 0,
                                byte_size: 8,
                            }),
                            RegisterUnitList::from_slice(&[RegisterUnitId(0), RegisterUnitId(8)]),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            5,
                            vec![
                                make_use_footprint(0, pointer_alpha_vreg, 13, 13),
                                make_use_footprint(1, value_vreg, 0, 0),
                            ],
                            Some(Op::Store {
                                base_operand: 0,
                                byte_offset: 8,
                                byte_size: 8,
                            }),
                            RegisterUnitList::from_slice(&[RegisterUnitId(0), RegisterUnitId(13)]),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            6,
                            vec![
                                dummy_footprint(2, 0, 0),
                                make_use_footprint(1, pointer_alpha_vreg, 13, 13),
                            ],
                            Some(Op::Load {
                                base_operand: 1,
                                byte_offset: 0,
                                byte_size: 8,
                            }),
                            unit_alpha,
                            unit_value,
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            7,
                            vec![
                                dummy_footprint(2, 0, 0),
                                make_use_footprint(1, pointer_beta_vreg, 8, 8),
                            ],
                            Some(Op::Load {
                                base_operand: 1,
                                byte_offset: 0,
                                byte_size: 8,
                            }),
                            unit_beta,
                            unit_value,
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            8,
                            Vec::new(),
                            None,
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                    ],
                }],
            },
        ]);
        let post_ipra = post_rows_ipra.functions().at(0);
        let mut alpha_accesses = Vec::new();
        let mut index = InstructionIndex::default();
        let mut facts = index.bind(&selected_ipra).unwrap();
        confined_accesses(
            &post_ipra,
            &mut facts,
            0,
            0,
            LocalAddress {
                slot: slot_alpha,
                byte_offset: 0,
                size: 16,
            },
            |access| alpha_accesses.push(access),
        )
        .expect("post-call accesses through IPRA-preserved pointer remain confined");
        assert!(
            alpha_accesses
                .iter()
                .any(|access| access.point == 6 && !access.write),
            "post-call load at instruction 6 must remain tracked across direct internal call clobber"
        );
        assert!(
            alpha_accesses
                .iter()
                .any(|access| access.point == 5 && !access.write),
            "post-call store after direct internal call clobber must not act as a killing write"
        );
        let overlays_ipra = super::super::local_storage_overlays(&post_ipra, Some(&selected_ipra));
        assert!(
            overlays_ipra.is_empty(),
            "overlapping slot_alpha (live across direct call) and slot_beta must not alias: {overlays_ipra:?}"
        );

        // Case 2 (Positive control): an opaque `NormalizedForeignCall` (never IPRA-narrowed)
        // genuinely kills `pointer_alpha` when `unit_clobbers` covers it, allowing a subsequent
        // disjoint `slot_beta` to overlay `slot_alpha`.
        let selected_opaque = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: caller_machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: slot_descriptors.clone(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    make_selected_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: selected_instructions::FrameStorageSlotId::Local(slot_alpha),
                            byte_offset: 0,
                        },
                        vec![make_selected_operand(
                            0,
                            pointer_alpha_vreg,
                            RegisterOperandAccess::Def,
                        )],
                    ),
                    make_selected_inst(
                        1,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            make_selected_operand(
                                0,
                                pointer_alpha_vreg,
                                RegisterOperandAccess::Use,
                            ),
                            make_selected_operand(1, value_vreg, RegisterOperandAccess::Use),
                        ],
                    ),
                    make_selected_inst(
                        2,
                        SelectedInstructionKind::NormalizedForeignCall {
                            boundary: BoundaryMachineId::new(1).unwrap(),
                            ordinal: 0,
                        },
                        Vec::new(),
                    ),
                    make_selected_inst(
                        3,
                        SelectedInstructionKind::FrameAddress {
                            slot: selected_instructions::FrameStorageSlotId::Local(slot_beta),
                            byte_offset: 0,
                        },
                        vec![make_selected_operand(
                            0,
                            pointer_beta_vreg,
                            RegisterOperandAccess::Def,
                        )],
                    ),
                    make_selected_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            make_selected_operand(0, pointer_beta_vreg, RegisterOperandAccess::Use),
                            make_selected_operand(1, value_vreg, RegisterOperandAccess::Use),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: make_selected_inst(
                        5,
                        SelectedInstructionKind::ReturnUnit,
                        Vec::new(),
                    ),
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]),
        };
        let post_rows_opaque = post_allocation_machine::MachineRows::from_editable(&[
            post_allocation_machine::editable::EditableFunction {
                machine: caller_machine,
                local_storage_slots: slot_descriptors,
                outgoing_arguments: Vec::new(),
                blocks: vec![post_allocation_machine::editable::EditableBlock {
                    block: SelectedBlockId(0),
                    instructions: vec![
                        make_phys(
                            0,
                            vec![dummy_footprint(0, 13, 13)],
                            None,
                            RegisterUnitList::default(),
                            unit_alpha,
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            1,
                            vec![
                                make_use_footprint(0, pointer_alpha_vreg, 13, 13),
                                make_use_footprint(1, value_vreg, 0, 0),
                            ],
                            Some(Op::Store {
                                base_operand: 0,
                                byte_offset: 0,
                                byte_size: 8,
                            }),
                            RegisterUnitList::from_slice(&[RegisterUnitId(0), RegisterUnitId(13)]),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            2,
                            Vec::new(),
                            None,
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                            call_clobber_units,
                        ),
                        make_phys(
                            3,
                            vec![dummy_footprint(1, 8, 8)],
                            None,
                            RegisterUnitList::default(),
                            unit_beta,
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            4,
                            vec![
                                make_use_footprint(0, pointer_beta_vreg, 8, 8),
                                make_use_footprint(1, value_vreg, 0, 0),
                            ],
                            Some(Op::Store {
                                base_operand: 0,
                                byte_offset: 0,
                                byte_size: 8,
                            }),
                            RegisterUnitList::from_slice(&[RegisterUnitId(0), RegisterUnitId(8)]),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                        make_phys(
                            5,
                            Vec::new(),
                            None,
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                            RegisterUnitList::default(),
                        ),
                    ],
                }],
            },
        ]);
        let post_opaque = post_rows_opaque.functions().at(0);
        let overlays_opaque =
            super::super::local_storage_overlays(&post_opaque, Some(&selected_opaque));
        assert_eq!(
            overlays_opaque,
            vec![super::super::NO_LOCAL_OVERLAY, 0],
            "disjoint slot_beta after an opaque foreign call should still overlay slot_alpha"
        );
    }
}
