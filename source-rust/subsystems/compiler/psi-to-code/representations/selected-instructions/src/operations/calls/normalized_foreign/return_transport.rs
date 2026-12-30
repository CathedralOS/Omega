// Block-level resolution and verification of normalized foreign-call return transport and floating-control envelopes.

use crate::FrameStorageSlotId::Local;
#[cfg(test)]
use crate::SelectedFunction;
use crate::{
    LocalStorageSlotId, SelectedBlock, SelectedInstruction, SelectedInstructionKind,
    SelectedNormalizedForeignCall, VirtualRegisterId, VirtualRegisterOrigin,
};
use calling_conventions::ValueLocation::Indirect;
use register_model::RegisterOperandAccess;
use target_vocabulary::TargetBoundaryResult::Unit;

const INLINE_RESULT_REGISTER_CAPACITY: usize = 4;

#[derive(Clone, Debug)]
enum ReturnResultRegistersStorage {
    Inline {
        slots: [VirtualRegisterId; INLINE_RESULT_REGISTER_CAPACITY],
        len: u8,
    },
    Heap(Vec<VirtualRegisterId>),
}

/// Small-buffer sequence of foreign-call return transport registers.
///
/// Stores up to four return registers inline with zero heap allocation
/// (covering unit, scalar, indirect, and standard multi-register structural
/// returns) and promotes seamlessly to a heap `Vec` for wider returns.
#[derive(Clone, Debug)]
pub struct ReturnResultRegisters {
    storage: ReturnResultRegistersStorage,
}

impl ReturnResultRegisters {
    #[inline]
    pub const fn new() -> Self {
        Self {
            storage: ReturnResultRegistersStorage::Inline {
                slots: [VirtualRegisterId(0); INLINE_RESULT_REGISTER_CAPACITY],
                len: 0,
            },
        }
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        if capacity <= INLINE_RESULT_REGISTER_CAPACITY {
            Self::new()
        } else {
            Self {
                storage: ReturnResultRegistersStorage::Heap(Vec::with_capacity(capacity)),
            }
        }
    }

    #[inline]
    pub const fn from_single(register: VirtualRegisterId) -> Self {
        let mut slots = [VirtualRegisterId(0); INLINE_RESULT_REGISTER_CAPACITY];
        slots[0] = register;
        Self {
            storage: ReturnResultRegistersStorage::Inline { slots, len: 1 },
        }
    }

    #[inline]
    pub fn push(&mut self, register: VirtualRegisterId) {
        match &mut self.storage {
            ReturnResultRegistersStorage::Inline { slots, len } => {
                let count = *len as usize;
                if count < INLINE_RESULT_REGISTER_CAPACITY {
                    slots[count] = register;
                    *len += 1;
                } else {
                    let mut vec = Vec::with_capacity(INLINE_RESULT_REGISTER_CAPACITY * 2);
                    vec.extend_from_slice(slots);
                    vec.push(register);
                    self.storage = ReturnResultRegistersStorage::Heap(vec);
                }
            }
            ReturnResultRegistersStorage::Heap(vec) => vec.push(register),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[VirtualRegisterId] {
        match &self.storage {
            ReturnResultRegistersStorage::Inline { slots, len } => &slots[..*len as usize],
            ReturnResultRegistersStorage::Heap(vec) => vec.as_slice(),
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [VirtualRegisterId] {
        match &mut self.storage {
            ReturnResultRegistersStorage::Inline { slots, len } => &mut slots[..*len as usize],
            ReturnResultRegistersStorage::Heap(vec) => vec.as_mut_slice(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, VirtualRegisterId> {
        self.as_slice().iter()
    }
}

impl Default for ReturnResultRegisters {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl std::ops::Deref for ReturnResultRegisters {
    type Target = [VirtualRegisterId];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl std::ops::DerefMut for ReturnResultRegisters {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
    }
}

impl PartialEq for ReturnResultRegisters {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for ReturnResultRegisters {}

impl PartialEq<[VirtualRegisterId]> for ReturnResultRegisters {
    #[inline]
    fn eq(&self, other: &[VirtualRegisterId]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[VirtualRegisterId]> for ReturnResultRegisters {
    #[inline]
    fn eq(&self, other: &&[VirtualRegisterId]) -> bool {
        self.as_slice() == *other
    }
}

impl PartialEq<Vec<VirtualRegisterId>> for ReturnResultRegisters {
    #[inline]
    fn eq(&self, other: &Vec<VirtualRegisterId>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl From<Vec<VirtualRegisterId>> for ReturnResultRegisters {
    fn from(values: Vec<VirtualRegisterId>) -> Self {
        if values.len() <= INLINE_RESULT_REGISTER_CAPACITY {
            let mut out = Self::new();
            for value in values {
                out.push(value);
            }
            out
        } else {
            Self {
                storage: ReturnResultRegistersStorage::Heap(values),
            }
        }
    }
}

pub enum ReturnResultRegistersIntoIter {
    Inline {
        slots: [VirtualRegisterId; INLINE_RESULT_REGISTER_CAPACITY],
        index: u8,
        len: u8,
    },
    Heap(std::vec::IntoIter<VirtualRegisterId>),
}

impl Iterator for ReturnResultRegistersIntoIter {
    type Item = VirtualRegisterId;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline { slots, index, len } => {
                if *index < *len {
                    let value = slots[*index as usize];
                    *index += 1;
                    Some(value)
                } else {
                    None
                }
            }
            Self::Heap(iter) => iter.next(),
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.len();
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for ReturnResultRegistersIntoIter {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Inline { index, len, .. } => (*len - *index) as usize,
            Self::Heap(iter) => iter.len(),
        }
    }
}

impl IntoIterator for ReturnResultRegisters {
    type Item = VirtualRegisterId;
    type IntoIter = ReturnResultRegistersIntoIter;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        match self.storage {
            ReturnResultRegistersStorage::Inline { slots, len } => {
                ReturnResultRegistersIntoIter::Inline {
                    slots,
                    index: 0,
                    len,
                }
            }
            ReturnResultRegistersStorage::Heap(vec) => {
                ReturnResultRegistersIntoIter::Heap(vec.into_iter())
            }
        }
    }
}

impl<'a> IntoIterator for &'a ReturnResultRegisters {
    type Item = &'a VirtualRegisterId;
    type IntoIter = std::slice::Iter<'a, VirtualRegisterId>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub struct ReturnTransport {
    pub call_position: usize, // Index of the `NormalizedForeignCall` instruction in the block.
    pub restore_position: Option<usize>, // Present iff the binding requires floating-control preservation.
    pub normalization_position: usize, // First instruction index after return transport and copies settle.
    pub result_registers: ReturnResultRegisters, // Final virtual registers carrying the call result after copies.
}

pub fn resolve(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
) -> Option<ReturnTransport> {
    let mut calls = block
        .instructions
        .iter()
        .enumerate()
        .filter(|(_, instruction)| instruction.id == record.instruction);
    let (call_position, call) = calls.next()?;
    if calls.next().is_some() {
        return None;
    }
    // An external completion exits the process and never returns to user code,
    // so the call must sit last before a `HostedExitProcess` / `Crash` terminator
    // with no floating-control restore or result registers.
    if let semantic_vocabulary::InvocationSite::ExternalCompletion(edge) = record.invocation_site {
        if !matches!(record.call.result, Unit)
            || record.result_placement().is_some()
            || !record.call.callbacks.is_empty()
            || !matches!(&block.terminator,
                crate::SelectedTerminator::HostedExitProcess { instruction, completion_edge }
                    if *completion_edge == edge
                    && instruction.kind == SelectedInstructionKind::Crash
                    && instruction.provenance.edges_slice() == [edge]
                    && instruction.provenance.operations_slice().is_empty()
                    && instruction.provenance.values_slice().is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && instruction.provenance.work_slice().is_empty()
                    && instruction.operands.is_empty())
            || call_position.checked_add(1)? != block.instructions.len()
        {
            return None;
        }
        return Some(ReturnTransport {
            call_position,
            restore_position: None,
            normalization_position: call_position.checked_add(1)?,
            result_registers: ReturnResultRegisters::new(),
        });
    }
    let operation = record.invocation_site.operation()?;
    let indirect_scalar = record.call.result.scalar_home().is_some()
        && record
            .result_placement()
            .is_some_and(|placement| matches!(placement.locations.as_slice(), [Indirect { .. }]));
    let mut result_registers = if indirect_scalar {
        validate_indirect_destination(function, block, record, call_position)?;
        ReturnResultRegisters::new()
    } else if let Some(home) = record.call.result.scalar_home() {
        let output = call.operands.last()?;
        let value = function
            .virtual_registers
            .get(output.virtual_register.0 as usize)?;
        if output.access != RegisterOperandAccess::Def
            || value.scalar_type != home.scalar_type
            || value.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: call.id,
                    source_value: home.source_value,
                })
        {
            return None;
        }
        ReturnResultRegisters::from_single(output.virtual_register)
    } else if let Some(home) = record.call.result.structural_home() {
        use calling_conventions::ValueLocation;
        let placement = record.result_placement()?;
        match placement.locations.as_slice() {
            [ValueLocation::Indirect { .. }] => ReturnResultRegisters::new(),
            locations if !locations.is_empty() => {
                let outputs = call
                    .operands
                    .get(call.operands.len().checked_sub(locations.len())?..)?;
                let mut registers = ReturnResultRegisters::with_capacity(locations.len());
                for (location, output) in locations.iter().zip(outputs) {
                    let ValueLocation::Register {
                        value_byte_offset, ..
                    } = location
                    else {
                        return None;
                    };
                    let value = function
                        .virtual_registers
                        .get(output.virtual_register.0 as usize)?;
                    if output.access != RegisterOperandAccess::Def
                        || value.origin
                            != (VirtualRegisterOrigin::AbiTransport {
                                instruction: call.id,
                                place: home.place(),
                                byte_offset: *value_byte_offset,
                            })
                        || registers.contains(&output.virtual_register)
                    {
                        return None;
                    }
                    registers.push(output.virtual_register);
                }
                registers
            }
            _ => return None,
        }
    } else {
        ReturnResultRegisters::new()
    };
    let mut cursor = call_position.checked_add(1)?;
    follow_copies(
        function,
        &block.instructions,
        &mut cursor,
        &mut result_registers,
    )?;
    let restore_position = if record.call.binding.requires_floating_control_preservation() {
        let restore = block.instructions.get(cursor)?;
        if restore.kind
            != (SelectedInstructionKind::RestoreFloatingControl {
                slot: LocalStorageSlotId::Boundary { operation }.into(),
            })
            || restore.provenance.operations_slice() != [operation]
        {
            return None;
        }
        let position = cursor;
        cursor = cursor.checked_add(1)?;
        follow_copies(
            function,
            &block.instructions,
            &mut cursor,
            &mut result_registers,
        )?;
        Some(position)
    } else {
        None
    };
    if indirect_scalar {
        let home = record.call.result.scalar_home()?;
        let address = block.instructions.get(cursor)?;
        let pointer = result_buffer_address(function, address, operation, home.source_value)?;
        cursor = cursor.checked_add(1)?;
        let load = block.instructions.get(cursor)?;
        let expected = match home.shape.byte_size {
            1 => SelectedInstructionKind::Load8 { byte_offset: 0 },
            2 => SelectedInstructionKind::Load16 { byte_offset: 0 },
            4 => SelectedInstructionKind::Load32 { byte_offset: 0 },
            8 => SelectedInstructionKind::Load64 { byte_offset: 0 },
            _ => return None,
        };
        let [input, output] = load.operands.as_slice() else {
            return None;
        };
        let value = function.virtual_register(output.virtual_register)?;
        if load.kind != expected
            || input.virtual_register != pointer
            || input.access != RegisterOperandAccess::Use
            || output.access != RegisterOperandAccess::Def
            || load.provenance.operations_slice() != [operation]
            || load.provenance.values_slice() != [home.source_value]
            || value.scalar_type != home.scalar_type
            || value.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: load.id,
                    source_value: home.source_value,
                })
        {
            return None;
        }
        result_registers.push(output.virtual_register);
        cursor = cursor.checked_add(1)?;
        follow_copies(
            function,
            &block.instructions,
            &mut cursor,
            &mut result_registers,
        )?;
    }
    Some(ReturnTransport {
        call_position,
        restore_position,
        normalization_position: cursor,
        result_registers,
    })
}

fn validate_indirect_destination(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
    call_position: usize,
) -> Option<()> {
    let home = record.call.result.scalar_home()?;
    let operation = record.invocation_site.operation()?;
    let placement = record.result_placement()?;
    if placement.shape != home.shape || !placement.is_complete_scalar_result() {
        return None;
    }
    let mut slots = function
        .local_storage_slots
        .iter()
        .filter(|slot| slot.id == LocalStorageSlotId::BoundaryResult { operation });
    let slot = slots.next()?;
    if slots.next().is_some()
        || slot.byte_size != home.shape.byte_size
        || slot.alignment != home.shape.alignment
    {
        return None;
    }
    let operand = block.instructions.get(call_position)?.operands.last()?;
    if operand.access != RegisterOperandAccess::Use {
        return None;
    }
    let mut pointer = operand.virtual_register;
    let mut before = call_position;
    loop {
        let (position, definition) =
            block.instructions[..before]
                .iter()
                .enumerate()
                .rev()
                .find(|(_, instruction)| {
                    instruction.operands.iter().any(|operand| {
                        operand.virtual_register == pointer
                            && operand.access == RegisterOperandAccess::Def
                    })
                })?;
        if result_buffer_address(function, definition, operation, home.source_value)
            == Some(pointer)
        {
            return Some(());
        }
        let [input, output] = definition.operands.as_slice() else {
            return None;
        };
        if definition.kind != SelectedInstructionKind::CopyI64
            || input.access != RegisterOperandAccess::Use
            || output.virtual_register != pointer
            || function
                .virtual_register(input.virtual_register)?
                .scalar_type
                != function.virtual_register(pointer)?.scalar_type
        {
            return None;
        }
        pointer = input.virtual_register;
        before = position;
    }
}

fn result_buffer_address(
    function: &crate::SelectedFunctionContracts,
    instruction: &SelectedInstruction,
    operation: semantic_vocabulary::OperationId,
    source_value: semantic_vocabulary::ValueId,
) -> Option<VirtualRegisterId> {
    let [output] = instruction.operands.as_slice() else {
        return None;
    };
    if instruction.kind
        != (SelectedInstructionKind::FrameAddress {
            slot: Local(LocalStorageSlotId::BoundaryResult { operation }).into(),
            byte_offset: 0,
        })
        || output.access != RegisterOperandAccess::Def
        || instruction.provenance.operations_slice() != [operation]
        || instruction.provenance.values_slice() != [source_value]
        || function.virtual_register(output.virtual_register)?.origin
            != (VirtualRegisterOrigin::ScalarAbiAddress {
                instruction: instruction.id,
                source_value,
            })
    {
        return None;
    }
    Some(output.virtual_register)
}

fn follow_copies(
    function: &crate::SelectedFunctionContracts,
    instructions: &[SelectedInstruction],
    cursor: &mut usize,
    result_registers: &mut [VirtualRegisterId],
) -> Option<()> {
    if result_registers.is_empty() {
        return Some(());
    }
    while let Some(instruction) = instructions.get(*cursor) {
        let Some(input) = instruction.operands.first() else {
            break;
        };
        let Some(fragment) = result_registers
            .iter()
            .position(|register| *register == input.virtual_register)
        else {
            break;
        };
        let Some(next) = copy_result(function, instruction, result_registers[fragment]) else {
            break;
        };
        if result_registers.contains(&next) {
            return None;
        }
        result_registers[fragment] = next;
        *cursor = cursor.checked_add(1)?;
    }
    Some(())
}

fn copy_result(
    function: &crate::SelectedFunctionContracts,
    instruction: &SelectedInstruction,
    source: VirtualRegisterId,
) -> Option<VirtualRegisterId> {
    let [input, output] = instruction.operands.as_slice() else {
        return None;
    };
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64
    ) || input.virtual_register != source
        || input.access != RegisterOperandAccess::Use
        || output.access != RegisterOperandAccess::Def
        || !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || !instruction.clobbers.is_empty()
        || !instruction.provenance.operations_slice().is_empty()
        || !instruction.provenance.edges_slice().is_empty()
        || instruction.provenance.has_any_obligations()
        || !instruction.provenance.work_slice().is_empty()
        || instruction.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
    {
        return None;
    }
    let input_value = function
        .virtual_registers
        .get(input.virtual_register.0 as usize)?;
    if instruction.kind == SelectedInstructionKind::CopyFloat64
        && !matches!(
            input_value.scalar_type,
            semantic_vocabulary::ScalarType::IeeeFloat(_)
        )
    {
        return None;
    }
    let output_value = function
        .virtual_registers
        .get(output.virtual_register.0 as usize)?;
    let expected_origin = match input_value.origin {
        VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
            if instruction.provenance.values_slice() != [source_value] {
                return None;
            }
            VirtualRegisterOrigin::InstructionResult {
                instruction: instruction.id,
                source_value,
            }
        }
        VirtualRegisterOrigin::AbiTransport {
            place, byte_offset, ..
        } => {
            if !instruction.provenance.values_slice().is_empty() {
                return None;
            }
            VirtualRegisterOrigin::AbiTransport {
                instruction: instruction.id,
                place,
                byte_offset,
            }
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => return None,
    };
    if input_value.scalar_type != output_value.scalar_type
        || input_value.class != output_value.class
        || input_value.definition_site != output_value.definition_site
        || output_value.origin != expected_origin
    {
        return None;
    }
    Some(output.virtual_register)
}

// Target constraint rows authorizing private spill/reload instructions between
// a floating-control save and its foreign call.
#[derive(Clone, Copy, Default)]
pub struct SpillRows<'a> {
    pub word: Option<&'a register_model::RegisterInstructionConstraint>,
    pub float_load: Option<&'a register_model::RegisterInstructionConstraint>,
    pub float_store: Option<&'a register_model::RegisterInstructionConstraint>,
}

pub fn save_position(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
    call_position: usize,
    rows: SpillRows<'_>,
) -> Option<usize> {
    let operation = record.invocation_site.operation()?;
    let slot = LocalStorageSlotId::Boundary { operation };
    let mut saves = block
        .instructions
        .get(..call_position)?
        .iter()
        .enumerate()
        .filter(|(_, instruction)| {
            instruction.kind == SelectedInstructionKind::SaveFloatingControl { slot: slot.into() }
        });
    let (position, save) = saves.next()?;
    if saves.next().is_some()
        || block.instructions[call_position..]
            .iter()
            .any(|instruction| {
                instruction.kind
                    == SelectedInstructionKind::SaveFloatingControl { slot: slot.into() }
            })
        || save.provenance.operations_slice() != [operation]
        || !save.provenance.edges_slice().is_empty()
        || !save.provenance.values_slice().is_empty()
        || save.provenance.has_any_obligations()
        || !save.provenance.work_slice().is_empty()
    {
        return None;
    }
    let positions = std::cell::OnceCell::new();
    for (index, instruction) in block.instructions[position + 1..call_position]
        .iter()
        .enumerate()
    {
        if !instruction
            .provenance
            .operations_slice()
            .contains(&operation)
            && !private_transport(
                function,
                block,
                position + 1 + index,
                instruction,
                rows,
                &positions,
            )
        {
            return None;
        }
    }
    Some(position)
}

/// A stack argument may be reloaded between computing its address and
/// storing the value. Only a direct reload of that exact source can intervene.
pub fn reloads_argument(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    position: usize,
    rows: SpillRows<'_>,
    source: semantic_vocabulary::ValueId,
    scalar_type: semantic_vocabulary::ScalarType,
) -> bool {
    let Some(instruction) = block.instructions.get(position) else {
        return false;
    };
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::Load64Frame { .. }
    ) || !private_transport(
        function,
        block,
        position,
        instruction,
        rows,
        &std::cell::OnceCell::new(),
    ) {
        return false;
    }
    function
        .virtual_register(instruction.operands[0].virtual_register)
        .is_some_and(|value| {
            value.entry_fixed_view.is_none()
                && value.scalar_type == scalar_type
                && value.origin
                    == VirtualRegisterOrigin::InstructionResult {
                        instruction: instruction.id,
                        source_value: source,
                    }
        })
}

fn private_transport(
    function: &crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    position: usize,
    instruction: &SelectedInstruction,
    rows: SpillRows<'_>,
    positions: &std::cell::OnceCell<crate::InstructionPositions>,
) -> bool {
    let provenance = &instruction.provenance;
    if !provenance.operations_slice().is_empty()
        || !provenance.edges_slice().is_empty()
        || provenance.has_any_obligations()
        || !provenance.work_slice().is_empty()
    {
        return false;
    }
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for private spill/copy transport.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        SelectedInstructionKind::CopyI64 => {
            let [input, output] = instruction.operands.as_slice() else {
                return false;
            };
            let (Some(input_value), Some(output_value)) = (
                function.virtual_register(input.virtual_register),
                function.virtual_register(output.virtual_register),
            ) else {
                return false;
            };
            input.access == RegisterOperandAccess::Use
                && output.access == RegisterOperandAccess::Def
                && input_value.scalar_type == output_value.scalar_type
                && input_value.class == output_value.class
                && instruction.implicit_uses.is_empty()
                && instruction.implicit_defs.is_empty()
                && instruction.clobbers.is_empty()
                && instruction.operands.iter().all(|operand| {
                    operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && !operand.early_clobber
                })
        }
        SelectedInstructionKind::Store64 {
            slot: packed,
            byte_offset: 0,
        } => {
            let Local(slot @ LocalStorageSlotId::Spill { .. }) = packed.expand() else {
                return false;
            };
            let [input, scratch] = instruction.operands.as_slice() else {
                return false;
            };
            provenance.values_slice().is_empty()
                && input.access == RegisterOperandAccess::Use
                && scratch.access == RegisterOperandAccess::Def
                && instruction.implicit_defs.is_empty()
                && word_spill(function, slot)
        }
        SelectedInstructionKind::FrameAddress {
            slot: packed,
            byte_offset: 0,
        } => {
            let Local(slot @ LocalStorageSlotId::Spill { .. }) = packed.expand() else {
                return false;
            };
            let [output] = instruction.operands.as_slice() else {
                return false;
            };
            provenance.values_slice().is_empty()
                && output.access == RegisterOperandAccess::Def
                && function
                    .virtual_register(output.virtual_register)
                    .is_some_and(|value| {
                        matches!(value.origin, VirtualRegisterOrigin::SpillAddress {
                            instruction: address_instruction, ..
                        } if address_instruction == instruction.id)
                    })
                && word_spill(function, slot)
        }
        SelectedInstructionKind::StoreFloat64Frame {
            slot: packed,
            byte_offset: 0,
        } => {
            let Local(slot @ LocalStorageSlotId::Spill { .. }) = packed.expand() else {
                return false;
            };
            float_transfer(
                function,
                instruction,
                rows.float_store,
                RegisterOperandAccess::Use,
            ) && word_spill(function, slot)
        }
        SelectedInstructionKind::LoadFloat64Frame {
            slot: packed,
            byte_offset: 0,
        }
        | SelectedInstructionKind::Load64Frame {
            slot: packed,
            byte_offset: 0,
        } => {
            let Local(slot @ LocalStorageSlotId::Spill { register }) = packed.expand() else {
                return false;
            };
            let float = matches!(
                instruction.kind,
                SelectedInstructionKind::LoadFloat64Frame { .. }
            );
            let valid = if float {
                float_transfer(
                    function,
                    instruction,
                    rows.float_load,
                    RegisterOperandAccess::Def,
                )
            } else {
                matches!(instruction.operands.as_slice(), [_])
                    && rows.word.is_some_and(|row| {
                        matches_row(instruction, row, RegisterOperandAccess::Def)
                    })
            };
            if !valid {
                return false;
            }
            let output = &instruction.operands[0];
            let (Some(victim), Some(reloaded)) = (
                spill_source(function, block, position, register, rows, float),
                function.virtual_register(output.virtual_register),
            ) else {
                return false;
            };
            provenance.values_slice().is_empty()
                && output.class == reloaded.class
                && register != reloaded.id
                && victim.id != reloaded.id
                && victim.class == reloaded.class
                && victim.scalar_type == reloaded.scalar_type
                && victim.definition_site == reloaded.definition_site
                && reloaded.origin.origin_instruction() == Some(instruction.id)
                && restates_spill(victim.origin, reloaded.origin)
                && !function
                    .memory_accesses
                    .iter()
                    .any(|access| access.instruction == instruction.id)
                && word_spill(function, slot)
        }
        SelectedInstructionKind::Load64 { byte_offset: 0 } => {
            let [address, output] = instruction.operands.as_slice() else {
                return false;
            };
            let Some(value) = function.virtual_register(address.virtual_register) else {
                return false;
            };
            let VirtualRegisterOrigin::SpillAddress {
                instruction: address_instruction,
                ..
            } = value.origin
            else {
                return false;
            };
            let Some(address_position) = positions
                .get_or_init(|| crate::InstructionPositions::build(std::iter::once(block)))
                .in_block(0, address_instruction)
            else {
                return false;
            };
            provenance.values_slice().is_empty()
                && address.access == RegisterOperandAccess::Use
                && output.access == RegisterOperandAccess::Def
                && instruction.implicit_uses.is_empty()
                && instruction.implicit_defs.is_empty()
                && instruction.clobbers.is_empty()
                && address_position < position
                && block.instructions[address_position]
                    .operands
                    .first()
                    .is_some_and(|output| output.virtual_register == address.virtual_register)
                && private_transport(
                    function,
                    block,
                    address_position,
                    &block.instructions[address_position],
                    rows,
                    positions,
                )
        }
        _ => false,
    }
}

// A spill slot keeps the identity of its first owner even when allocation
// reuses the storage. Only the last write before the load can supply its
// value. A different or malformed write must not expose an older store.
fn spill_source<'function>(
    function: &'function crate::SelectedFunctionContracts,
    block: &SelectedBlock,
    position: usize,
    register: VirtualRegisterId,
    rows: SpillRows<'_>,
    float: bool,
) -> Option<&'function crate::VirtualRegister> {
    let original = function.virtual_register(register)?;
    let slot = Local(LocalStorageSlotId::Spill { register });
    let Some((index, store)) = block.instructions[..position]
        .iter()
        .enumerate()
        .rev()
        .find(|(_, instruction)| instruction.kind.writes_frame_slot() == Some(slot))
    else {
        return Some(original);
    };
    if !matches!(
        (float, &store.kind),
        (false, SelectedInstructionKind::Store64 { .. })
            | (true, SelectedInstructionKind::StoreFloat64Frame { .. })
    ) || !private_transport(
        function,
        block,
        index,
        store,
        rows,
        &std::cell::OnceCell::new(),
    ) || function
        .memory_accesses
        .iter()
        .any(|access| access.instruction == store.id)
    {
        return None;
    }
    let input = store.operands.first()?;
    let source = function.virtual_register(input.virtual_register)?;
    (input.class == source.class).then_some(source)
}

// Only the target row authorizes stack pointer reads and flag clobbers.
fn matches_row(
    instruction: &SelectedInstruction,
    row: &register_model::RegisterInstructionConstraint,
    data_access: RegisterOperandAccess,
) -> bool {
    instruction.constraint == row.key
        && instruction.implicit_uses == row.implicit_uses
        && instruction.implicit_defs.is_empty()
        && row.implicit_defs.is_empty()
        && instruction.clobbers == row.clobbers
        && instruction.operands.len() == row.operands.len()
        && instruction
            .operands
            .iter()
            .zip(&row.operands)
            .enumerate()
            .all(|(index, (actual, expected))| {
                actual.operand as usize == index
                    && expected.operand == actual.operand
                    && actual.access
                        == if index == 0 {
                            data_access
                        } else {
                            RegisterOperandAccess::Def
                        }
                    && expected.access == actual.access
                    && expected.class == actual.class
                    && actual.fixed_view.is_none()
                    && expected.fixed_view.is_none()
                    && actual.tied_to.is_none()
                    && expected.tied_to.is_none()
                    && !actual.early_clobber
                    && !expected.early_clobber
            })
}

fn float_transfer(
    function: &crate::SelectedFunctionContracts,
    instruction: &SelectedInstruction,
    row: Option<&register_model::RegisterInstructionConstraint>,
    access: RegisterOperandAccess,
) -> bool {
    let [data, scratch] = instruction.operands.as_slice() else {
        return false;
    };
    let (Some(data_value), Some(temp)) = (
        function.virtual_register(data.virtual_register),
        function.virtual_register(scratch.virtual_register),
    ) else {
        return false;
    };
    instruction.provenance.values_slice().is_empty()
        && row.is_some_and(|row| matches_row(instruction, row, access))
        && data_value.class == data.class
        && temp.class == scratch.class
        && matches!(
            data_value.scalar_type,
            semantic_vocabulary::ScalarType::IeeeFloat(_)
        )
        && data_value.id != temp.id
        && matches!(temp.origin, VirtualRegisterOrigin::InstructionScratch { instruction: owner, operand: 1 } if owner == instruction.id)
        && !function
            .memory_accesses
            .iter()
            .any(|access| access.instruction == instruction.id)
}

fn word_spill(function: &crate::SelectedFunctionContracts, slot: LocalStorageSlotId) -> bool {
    function
        .local_storage_slots
        .iter()
        .any(|home| home.id == slot && home.byte_size == 8 && home.alignment == 8)
}

// Direct reloads have no separate SpillAddress instruction. The selected
// result must restate the value, place or scratch stored in this spill.
fn restates_spill(victim: VirtualRegisterOrigin, reload: VirtualRegisterOrigin) -> bool {
    use VirtualRegisterOrigin as Origin;
    match (victim, reload) {
        (
            Origin::EntryParameter { source_value, .. }
            | Origin::BlockParameter { source_value, .. }
            | Origin::InstructionResult { source_value, .. },
            Origin::InstructionResult {
                source_value: value,
                ..
            },
        ) => source_value == value,
        (
            Origin::StructuralObservation {
                place, byte_offset, ..
            }
            | Origin::AbiTransport {
                place, byte_offset, ..
            },
            Origin::StructuralObservation {
                place: observed,
                byte_offset: offset,
                ..
            },
        ) => place == observed && byte_offset == offset,
        (
            Origin::StructuralParameter { place, .. },
            Origin::StructuralObservation {
                place: observed,
                byte_offset: 0,
                ..
            },
        ) => place == observed,
        (Origin::InstructionScratch { .. }, Origin::InstructionScratch { operand: 0, .. }) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests;
