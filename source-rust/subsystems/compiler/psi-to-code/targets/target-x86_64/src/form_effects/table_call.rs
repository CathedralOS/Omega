// Checks whether a normalized foreign call qualifies for the 10-byte `mov r11, [reg + disp32]; call r11` table-dispatch form.

use selected_instructions::SelectedNormalizedForeignCall;

pub fn table_address(record: &SelectedNormalizedForeignCall) -> Option<(u8, u32)> {
    let (byte_offset, _) = record.call.binding.table_dispatch()?;
    if !record.call.callbacks.is_empty() || byte_offset > i32::MAX as u32 {
        return None;
    }
    let plan = &record.call.binding.boundary_entry_plan.call;
    // The emitted dispatch loads the target pointer into `r11` (encoding 11), so
    // any parameter or indirect result already placed in `r11` would be clobbered.
    let is_scratch = |location: &calling_conventions::ValueLocation| {
        location
            .direct_register()
            .and_then(super::normalized_foreign_call::x86_64_machine_register_encoding)
            == Some(11)
    };
    if plan
        .parameters
        .iter()
        .flat_map(|parameter| &parameter.locations)
        .any(is_scratch)
        || plan
            .result
            .iter()
            .flat_map(|result| &result.locations)
            .any(|location| {
                matches!(
                    location,
                    calling_conventions::ValueLocation::Indirect { .. }
                ) && is_scratch(location)
            })
    {
        return None;
    }
    let operands = record.call.binding.operand_placements();
    let parameter = operands.get(record.call.binding.table_operand_index()?)?;
    let [
        calling_conventions::ValueLocation::Register {
            register,
            byte_size: 8,
            value_byte_offset: 0,
        },
    ] = parameter.locations.as_slice()
    else {
        return None;
    };
    let register = super::normalized_foreign_call::x86_64_machine_register_encoding(*register)?;
    // Reject `rsp` (4) and `r12` (12): ModRM `rm == 4` requires a SIB byte,
    // which would break the fixed 10-byte encoding checked by `inspection::selected_table_call_effects`.
    (register & 7 != 4).then_some((register, byte_offset))
}
