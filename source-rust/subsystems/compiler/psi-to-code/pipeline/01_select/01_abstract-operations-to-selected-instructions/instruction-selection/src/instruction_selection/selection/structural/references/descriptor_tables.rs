// Lowers x86-64 descriptor-table and segment/task register operations (`ActivateTaskRegister`,
// `ReloadSegmentDescriptors`, `ReadSegmentSelector`, `ReadTaskRegister`) into `RegisterAccess`.

use super::super::primitive_locals::borrowed_storage_address;
use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, SelectedInstructionKind,
    SelectedMemoryAccessRole, VirtualRegisterId, invalid, memory, provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<bool, SelectedInstructionError> {
    let placeholder = VirtualRegisterId(0);
    let mut operands = [placeholder; 6];
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (operation, key, operand_count) = match &row.kind {
        LegalizedScalarInstructionKind::ActivateTaskRegister {
            entries,
            gdt,
            task_state,
            selector,
            scratch,
            indices,
            ..
        } => {
            let key = builder
                .constraints
                .keys
                .task_register_activate
                .ok_or_else(|| {
                    SelectedInstructionError::custody_because(
                        "task-register activation requires an x86-64 target",
                    )
                })?;
            let (table, table_offset) =
                borrowed_storage_address(source, builder, row, gdt, &indices[0])?;
            let (task, task_offset) =
                borrowed_storage_address(source, builder, row, task_state, &indices[1])?;
            let (snapshot, snapshot_offset) =
                borrowed_storage_address(source, builder, row, scratch, &indices[2])?;
            let (_, selector, _, _) = builder.resolve(*selector).ok_or_else(invalid)?;
            let extent = transport_register(builder, gdt.place, table_offset)?;
            let byte_count = u32::from(*entries) * 8;
            builder.emit_materialize_i64(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte_count)),
                extent,
                provenance(row),
            )?;
            memory(
                builder,
                row,
                gdt.place,
                table_offset,
                byte_count,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            memory(
                builder,
                row,
                gdt.place,
                table_offset,
                byte_count,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            memory(
                builder,
                row,
                task_state.place,
                task_offset,
                104,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            memory(
                builder,
                row,
                scratch.place,
                snapshot_offset,
                10,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            operands[0] = table;
            operands[1] = task;
            operands[2] = selector;
            operands[3] = snapshot;
            operands[4] = extent;
            (
                terminal_psi::RegisterOperation::TaskRegisterActivate,
                key,
                5usize,
            )
        }
        LegalizedScalarInstructionKind::ReloadSegmentDescriptors {
            entries,
            kind,
            gdt,
            selector,
            scratch,
            indices,
            ..
        } => {
            let key = match kind {
                terminal_psi::SegmentReload::Code => builder.constraints.keys.code_segment_reload,
                terminal_psi::SegmentReload::Data => builder.constraints.keys.data_segment_reload,
            }
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "selector reload requires an x86-64 target",
                )
            })?;
            let (table, table_offset) =
                borrowed_storage_address(source, builder, row, gdt, &indices[0])?;
            let (snapshot, snapshot_offset) =
                borrowed_storage_address(source, builder, row, scratch, &indices[1])?;
            let (_, selector, _, _) = builder.resolve(*selector).ok_or_else(invalid)?;
            let extent = transport_register(builder, gdt.place, table_offset)?;
            let byte_count = u32::from(*entries) * 8;
            builder.emit_materialize_i64(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte_count)),
                extent,
                provenance(row),
            )?;
            memory(
                builder,
                row,
                gdt.place,
                table_offset,
                byte_count,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            memory(
                builder,
                row,
                gdt.place,
                table_offset,
                byte_count,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            memory(
                builder,
                row,
                scratch.place,
                snapshot_offset,
                10,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            operands[0] = table;
            operands[1] = selector;
            operands[2] = snapshot;
            operands[3] = extent;
            (
                terminal_psi::RegisterOperation::SegmentReload(*kind),
                key,
                4usize,
            )
        }
        LegalizedScalarInstructionKind::ReadSegmentSelector { register, .. } => {
            let key = builder
                .constraints
                .keys
                .segment_selector_read
                .ok_or_else(|| {
                    SelectedInstructionError::custody_because(
                        "selector read requires an x86-64 target",
                    )
                })?;
            (
                terminal_psi::RegisterOperation::SegmentRead(*register),
                key,
                0usize,
            )
        }
        LegalizedScalarInstructionKind::ReadTaskRegister { .. } => {
            let key = builder.constraints.keys.task_register_read.ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "task-register read requires an x86-64 target",
                )
            })?;
            (
                terminal_psi::RegisterOperation::TaskRegisterRead,
                key,
                0usize,
            )
        }
        _ => return Ok(false),
    };
    let result = row.result.ok_or_else(invalid)?;
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    operands[operand_count] = output;
    builder.emit(
        SelectedInstructionKind::RegisterAccess { operation },
        key,
        &operands[..operand_count + 1],
        provenance(row),
    )?;
    builder.definitions.push((
        result.value,
        output,
        result.definition_site,
        result.scalar_type,
    ));
    Ok(true)
}
