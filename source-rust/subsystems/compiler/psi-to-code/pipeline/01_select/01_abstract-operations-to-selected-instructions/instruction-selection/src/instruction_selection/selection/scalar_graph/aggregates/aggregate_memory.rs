// Emits selected aggregate loads and stores across 16-byte packed vectors,
// 1/2/4/8-byte scalar transfers, and sub-word `LoadPacked`/`StorePacked` forms.

use super::super::integer_arithmetic::instruction_scratch;
use super::super::{Builder, IntegerSign, SelectedInstructionKind, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;

pub(crate) fn load(
    builder: &mut Builder<'_>,
    pointer: VirtualRegisterId,
    output: VirtualRegisterId,
    byte_offset: u32,
    byte_size: u32,
    provenance: selected_instructions::SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    let mut operands = vec![pointer, output];
    let (kind, key) = if byte_size == 16 {
        (
            SelectedInstructionKind::PackedLoad128 { byte_offset },
            builder.constraints.keys.packed_load_128,
        )
    } else {
        match load_transfer(&builder.constraints.keys, byte_size, byte_offset) {
            Some(pair) => pair,
            None => {
                let width = selected_instructions::PackedByteWidth::from_byte_size(
                    byte_size
                        .try_into()
                        .map_err(|_| SelectedInstructionError::custody())?,
                )
                .ok_or_else(|| SelectedInstructionError::custody())?;
                operands.push(scratch(builder)?);
                (
                    SelectedInstructionKind::LoadPacked { byte_offset, width },
                    builder.constraints.keys.load_packed,
                )
            }
        }
    };
    builder.emit(
        kind,
        key.ok_or_else(|| SelectedInstructionError::custody())?,
        &operands,
        provenance,
    )
}

pub(crate) fn store(
    builder: &mut Builder<'_>,
    pointer: VirtualRegisterId,
    value: VirtualRegisterId,
    byte_offset: u32,
    byte_size: u32,
    provenance: selected_instructions::SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    let byte_size = u8::try_from(byte_size).map_err(|_| SelectedInstructionError::custody())?;
    let mut operands = vec![pointer, value];
    let (kind, key) = if byte_size == 16 {
        (
            SelectedInstructionKind::PackedStore128 { byte_offset },
            builder.constraints.keys.packed_store_128,
        )
    } else if let Some(width) = selected_instructions::PackedByteWidth::from_byte_size(byte_size) {
        operands.push(scratch(builder)?);
        (
            SelectedInstructionKind::StorePacked { byte_offset, width },
            builder.constraints.keys.store_packed,
        )
    } else if matches!(byte_size, 1 | 2 | 4 | 8) {
        (
            SelectedInstructionKind::Store {
                byte_offset,
                byte_size,
            },
            builder.constraints.keys.store,
        )
    } else {
        return Err(SelectedInstructionError::custody());
    };
    builder.emit(
        kind,
        key.ok_or_else(|| SelectedInstructionError::custody())?,
        &operands,
        provenance,
    )
}

// `LoadPacked` and `StorePacked` require a 2-byte unsigned scratch register to
// assemble or split non-power-of-two byte widths (3, 5, 6, 7).
fn scratch(builder: &mut Builder<'_>) -> Result<VirtualRegisterId, SelectedInstructionError> {
    instruction_scratch(builder, 2, IntegerSign::Unsigned)
}
