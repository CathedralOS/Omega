// Bit-level scalar fragment reads and read-modify-write stores (`AuthoredBitFragments`),
// plus shared 64-bit immediate shift, low-bit mask, and byte-by-byte container I/O helpers.

use super::super::{
    Builder, LegalizedScalarInstruction, PlaceId, SelectedInstructionKind, VirtualRegisterId,
    invalid, provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::LegalizedRuntimeIndexOperand;
use selected_instructions::{LocalStorageSlotId, SelectedMemoryAccessRole};
use semantic_vocabulary::{AuthoredBitFragment, AuthoredBitFragments, IntegerValue, ValueId};

#[derive(Clone, Copy)]
pub(crate) enum StorageAccess<'indices> {
    Place {
        indices: &'indices [LegalizedRuntimeIndexOperand],
        byte_offset: u32,
    },
    Local(LocalStorageSlotId),
    Backing,
}

impl StorageAccess<'_> {
    pub(crate) fn footprint(
        self,
        builder: &mut Builder<'_>,
        row: &LegalizedScalarInstruction,
        place: PlaceId,
        offset: u32,
        width: u32,
        written: super::super::runtime_address::Written,
    ) -> Result<(), SelectedInstructionError> {
        match self {
            Self::Place {
                indices,
                byte_offset,
            } => super::super::runtime_address::footprint(
                builder,
                row,
                place,
                byte_offset.checked_add(offset).ok_or_else(invalid)?,
                width,
                indices,
                written,
            ),
            Self::Local(slot) => super::super::memory(
                builder,
                row,
                place,
                offset,
                width,
                match written {
                    super::super::runtime_address::Written::None => {
                        SelectedMemoryAccessRole::ReadLocal { slot }
                    }
                    super::super::runtime_address::Written::Scalar(_)
                    | super::super::runtime_address::Written::Structural => {
                        SelectedMemoryAccessRole::WriteLocal { slot }
                    }
                },
            ),
            Self::Backing => super::super::memory(
                builder,
                row,
                place,
                offset,
                width,
                match written {
                    super::super::runtime_address::Written::None => {
                        SelectedMemoryAccessRole::ReadBacking
                    }
                    super::super::runtime_address::Written::Scalar(_)
                    | super::super::runtime_address::Written::Structural => {
                        SelectedMemoryAccessRole::WriteBacking
                    }
                },
            ),
        }
    }
}

pub(crate) fn constant(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    value: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let output = transport_register(builder, place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(value)),
        output,
        provenance(row),
    )?;
    Ok(output)
}

pub(crate) fn binary(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    kind: SelectedInstructionKind,
    left: VirtualRegisterId,
    right: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let output = transport_register(builder, place, 0)?;
    let constraint = builder.word_binary_constraint(kind)?;
    builder.emit(kind, constraint, &[left, right, output], provenance(row))?;
    Ok(output)
}

pub(crate) fn shift(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    input: VirtualRegisterId,
    count: u64,
    left: bool,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    shift_into(builder, row, place, input, count, left, None)
}

pub(crate) fn shift_into(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    input: VirtualRegisterId,
    count: u64,
    left: bool,
    destination: Option<legalized_operations::LegalizedValueDefinition>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if count == 0 {
        return Ok(input);
    }
    if count >= 64 {
        return Err(invalid());
    }
    let (output, instruction_provenance) = match destination {
        Some(definition) => (
            builder.register(
                definition.value,
                definition.definition_site,
                definition.scalar_type,
            )?,
            super::super::operation_provenance(row, vec![definition.value]),
        ),
        None => (transport_register(builder, place, 0)?, provenance(row)),
    };
    let kind = if left {
        SelectedInstructionKind::ShiftLeftI64Immediate { shift: count as u8 }
    } else {
        SelectedInstructionKind::ShiftRightU64Immediate { shift: count as u8 }
    };
    builder.emit(
        kind,
        builder.constraints.extend_integer_word,
        &[input, output],
        instruction_provenance,
    )?;
    Ok(output)
}

pub(crate) fn mask_low_bits(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    input: VirtualRegisterId,
    width: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    mask_low_bits_into(builder, row, place, input, width, None)
}

pub(crate) fn mask_low_bits_into(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    input: VirtualRegisterId,
    width: u64,
    destination: Option<legalized_operations::LegalizedValueDefinition>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if width == 64 {
        return Ok(input);
    }
    // AArch64 logical immediates encode any contiguous 1..=63-bit low mask; x86-64 `and r64, imm32`
    // sign-extends its 32-bit immediate so only 1..=31-bit masks stay non-negative; other targets
    // materialize the mask constant in a register instead.
    let max_mask_width = match builder.environment.target().architecture {
        target::Architecture::Aarch64 => 63,
        target::Architecture::X86_64 => 31,
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => 0,
    };
    let unary_kind = match width {
        8 => Some(SelectedInstructionKind::ZeroExtendU8),
        16 => Some(SelectedInstructionKind::ZeroExtendU16),
        32 => Some(SelectedInstructionKind::ZeroExtendU32),
        width if (1..=max_mask_width).contains(&width) => {
            Some(SelectedInstructionKind::BitwiseAndI64Mask { width: width as u8 })
        }
        _ => None,
    };
    if let Some(kind) = unary_kind {
        let (output, instruction_provenance) = match destination {
            Some(definition) => (
                builder.register(
                    definition.value,
                    definition.definition_site,
                    definition.scalar_type,
                )?,
                super::super::operation_provenance(row, vec![definition.value]),
            ),
            None => (transport_register(builder, place, 0)?, provenance(row)),
        };
        let key = if matches!(kind, SelectedInstructionKind::BitwiseAndI64Mask { .. }) {
            builder.constraints.extend_integer_word
        } else {
            builder.constraints.copy_i64
        };
        builder.emit(kind, key, &[input, output], instruction_provenance)?;
        return Ok(output);
    }
    let mask_bits = mask(width)?;
    let mask_register = constant(builder, row, place, mask_bits)?;
    if let Some(definition) = destination {
        let output = builder.register(
            definition.value,
            definition.definition_site,
            definition.scalar_type,
        )?;
        let constraint = builder.word_binary_constraint(SelectedInstructionKind::BitwiseAndI64)?;
        builder.emit(
            SelectedInstructionKind::BitwiseAndI64,
            constraint,
            &[input, mask_register, output],
            super::super::operation_provenance(row, vec![definition.value]),
        )?;
        return Ok(output);
    }
    binary(
        builder,
        row,
        place,
        SelectedInstructionKind::BitwiseAndI64,
        input,
        mask_register,
    )
}

pub(crate) fn mask(width: u64) -> Result<u64, SelectedInstructionError> {
    match width {
        1..=63 => Ok((1_u64 << width) - 1),
        64 => Ok(u64::MAX),
        _ => Err(invalid()),
    }
}

fn container_width(fragment: &AuthoredBitFragment) -> Result<u32, SelectedInstructionError> {
    if !(8..=64).contains(&fragment.container_width_bits)
        || !fragment.container_width_bits.is_multiple_of(8)
        || fragment
            .destination_lsb
            .checked_add(fragment.width)
            .is_none_or(|end| end > fragment.container_width_bits)
        || fragment
            .source_lsb
            .checked_add(fragment.width)
            .is_none_or(|end| end > 64)
    {
        return Err(invalid());
    }
    u32::try_from(fragment.container_width_bits / 8).map_err(|_| invalid())
}

fn prefix_offset(
    envelope_offset: u32,
    fragments: &AuthoredBitFragments,
) -> Result<u32, SelectedInstructionError> {
    let (first, _) = fragments.byte_envelope().ok_or_else(invalid)?;
    envelope_offset
        .checked_sub(u32::try_from(first).map_err(|_| invalid())?)
        .ok_or_else(invalid)
}

fn container_offset(
    prefix: u32,
    fragment: &AuthoredBitFragment,
) -> Result<u32, SelectedInstructionError> {
    prefix
        .checked_add(u32::try_from(fragment.container_byte_offset).map_err(|_| invalid())?)
        .ok_or_else(invalid)
}

#[derive(Clone, Copy)]
pub(crate) struct StorageTarget<'indices> {
    pub(crate) place: PlaceId, // Structural place owning the container bytes for footprint accounting.
    pub(crate) pointer: VirtualRegisterId, // Base pointer from which container byte offsets are displaced.
    pub(crate) storage: StorageAccess<'indices>, // Selects place-indexed, local-slot, or raw-backing memory roles.
}

impl<'indices> StorageTarget<'indices> {
    pub(crate) fn place(
        place: PlaceId,
        pointer: VirtualRegisterId,
        indices: &'indices [LegalizedRuntimeIndexOperand],
    ) -> Self {
        Self {
            place,
            pointer,
            storage: StorageAccess::Place {
                indices,
                byte_offset: 0,
            },
        }
    }
}

pub(crate) fn load_container(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    target: StorageTarget<'_>,
    offset: u32,
    width: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if width > 8 {
        return Err(SelectedInstructionError::custody_because(
            "scalar container exceeds its register carrier",
        ));
    }
    let mut container: Option<VirtualRegisterId> = None;
    for position in 0..width {
        let byte_offset = offset.checked_add(position).ok_or_else(invalid)?;
        let (address, displacement) = super::super::memory_pointer(
            builder,
            row,
            target.place,
            target.pointer,
            byte_offset,
            1,
        )?;
        let byte = transport_register(builder, target.place, byte_offset)?;
        target.storage.footprint(
            builder,
            row,
            target.place,
            byte_offset,
            1,
            super::super::runtime_address::Written::None,
        )?;
        builder.emit(
            SelectedInstructionKind::Load8 {
                byte_offset: displacement,
            },
            builder.constraints.load8.ok_or_else(invalid)?,
            &[address, byte],
            provenance(row),
        )?;
        let byte = shift(
            builder,
            row,
            target.place,
            byte,
            u64::from(position) * 8,
            true,
        )?;
        container = Some(match container {
            None => byte,
            Some(existing) => binary(
                builder,
                row,
                target.place,
                SelectedInstructionKind::BitwiseOrI64,
                existing,
                byte,
            )?,
        });
    }
    match container {
        Some(container) => Ok(container),
        None => constant(builder, row, target.place, 0),
    }
}

pub(crate) fn read(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    target: StorageTarget<'_>,
    envelope_offset: u32,
    fragments: &AuthoredBitFragments,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let definition = row.result.ok_or_else(invalid)?;
    if !matches!(
        definition.scalar_type,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
            | semantic_vocabulary::ClosedScalarType::Integer(_)
    ) {
        return Err(invalid());
    }
    let value = read_register(builder, row, target, envelope_offset, fragments)?;
    if matches!(
        definition.scalar_type,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
    ) {
        return builder.emit_nonzero_boolean(value, definition, provenance(row));
    }
    let output = builder.register(
        definition.value,
        definition.definition_site,
        definition.scalar_type,
    )?;
    let (kind, key) =
        crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(
            definition.scalar_type,
            builder.constraints,
        );
    builder.emit(kind, key, &[value, output], provenance(row))?;
    Ok(output)
}

pub(crate) fn read_register(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    target: StorageTarget<'_>,
    envelope_offset: u32,
    fragments: &AuthoredBitFragments,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let prefix = prefix_offset(envelope_offset, fragments)?;
    let mut value: Option<VirtualRegisterId> = None;
    for fragment in fragments.fragments() {
        let width = container_width(fragment)?;
        let offset = container_offset(prefix, fragment)?;
        let container = load_container(builder, row, target, offset, width)?;
        let payload = shift(
            builder,
            row,
            target.place,
            container,
            fragment.destination_lsb,
            false,
        )?;
        let payload = mask_low_bits(builder, row, target.place, payload, fragment.width)?;
        let payload = shift(
            builder,
            row,
            target.place,
            payload,
            fragment.source_lsb,
            true,
        )?;
        value = Some(match value {
            None => payload,
            Some(existing) => binary(
                builder,
                row,
                target.place,
                SelectedInstructionKind::BitwiseOrI64,
                existing,
                payload,
            )?,
        });
    }
    match value {
        Some(value) => Ok(value),
        None => constant(builder, row, target.place, 0),
    }
}

pub(crate) fn write(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    target: StorageTarget<'_>,
    envelope_offset: u32,
    fragments: &AuthoredBitFragments,
    value: ValueId,
) -> Result<(), SelectedInstructionError> {
    let (_, value_register, _, scalar) = builder.resolve(value).ok_or_else(invalid)?;
    if !matches!(
        scalar,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
            | semantic_vocabulary::ClosedScalarType::Integer(_)
    ) {
        return Err(invalid());
    }
    write_register(
        builder,
        row,
        target,
        envelope_offset,
        fragments,
        value_register,
        Some(value),
    )
}

pub(crate) fn write_register(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    target: StorageTarget<'_>,
    envelope_offset: u32,
    fragments: &AuthoredBitFragments,
    value_register: VirtualRegisterId,
    value: Option<ValueId>,
) -> Result<(), SelectedInstructionError> {
    let prefix = prefix_offset(envelope_offset, fragments)?;
    for fragment in fragments.fragments() {
        let width = container_width(fragment)?;
        let offset = container_offset(prefix, fragment)?;
        let container = load_container(builder, row, target, offset, width)?;
        let source_mask_bits = mask(fragment.width)?;
        let destination_mask = source_mask_bits
            .checked_shl(u32::try_from(fragment.destination_lsb).map_err(|_| invalid())?)
            .ok_or_else(invalid)?;
        let keep = constant(builder, row, target.place, !destination_mask)?;
        let preserved = binary(
            builder,
            row,
            target.place,
            SelectedInstructionKind::BitwiseAndI64,
            container,
            keep,
        )?;
        let payload = shift(
            builder,
            row,
            target.place,
            value_register,
            fragment.source_lsb,
            false,
        )?;
        let payload = mask_low_bits(builder, row, target.place, payload, fragment.width)?;
        let payload = shift(
            builder,
            row,
            target.place,
            payload,
            fragment.destination_lsb,
            true,
        )?;
        let merged = binary(
            builder,
            row,
            target.place,
            SelectedInstructionKind::BitwiseOrI64,
            preserved,
            payload,
        )?;
        store_container(builder, row, target, offset, width, merged, value)?;
    }
    Ok(())
}

pub(crate) fn store_container(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    target: StorageTarget<'_>,
    offset: u32,
    width: u32,
    bits: VirtualRegisterId,
    value: Option<ValueId>,
) -> Result<(), SelectedInstructionError> {
    if width > 8 {
        return Err(SelectedInstructionError::custody_because(
            "scalar container exceeds its register carrier",
        ));
    }
    for position in 0..width {
        let byte_offset = offset.checked_add(position).ok_or_else(invalid)?;
        let payload = shift(
            builder,
            row,
            target.place,
            bits,
            u64::from(position) * 8,
            false,
        )?;
        let (address, displacement) = super::super::memory_pointer(
            builder,
            row,
            target.place,
            target.pointer,
            byte_offset,
            1,
        )?;
        target.storage.footprint(
            builder,
            row,
            target.place,
            byte_offset,
            1,
            value.map_or(
                super::super::runtime_address::Written::Structural,
                super::super::runtime_address::Written::Scalar,
            ),
        )?;
        let mut operation_provenance = provenance(row);
        if let Some(value) = value
            && !operation_provenance.values.contains(&value)
        {
            operation_provenance.values.push(value);
        }
        builder.emit_store(displacement, 1, address, payload, operation_provenance)?;
    }
    Ok(())
}
