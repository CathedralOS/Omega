use super::super::{
    Builder, LegalizedScalarInstruction, SelectedInstructionKind, SelectedMemoryAccessRole, memory,
    transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use selected_instructions::VirtualRegisterId;
use semantic_vocabulary::{IntegerValue, PlaceId};

pub(crate) use crate::instruction_selection::selection::extent_copy::INLINE_MAX_BYTES as INLINE_HOME_MAX_BYTES;

pub(crate) fn whole_home(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    pointer: VirtualRegisterId,
    byte_size: u32,
    role: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    let count = transport_register(builder, place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(byte_size)),
        count,
        provenance(row),
    )?;
    let cursor = super::super::byte_field_store::scratch(builder, 2)?;
    memory(builder, row, place, 0, byte_size, role)?;
    builder.emit(
        SelectedInstructionKind::ZeroBytes,
        builder
            .constraints
            .keys
            .zero_bytes
            .ok_or(SelectedInstructionError::custody())?,
        &[pointer, count, cursor],
        provenance(row),
    )
}
