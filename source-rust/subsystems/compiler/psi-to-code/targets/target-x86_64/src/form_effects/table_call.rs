// Checks whether a normalized foreign call qualifies for the 10-byte `mov r11, [reg + disp32]; call r11` table-dispatch form.

use selected_instructions::{
    SelectedNormalizedForeignCall, calls::constraints::table_call_base_register,
};

pub fn table_address(record: &SelectedNormalizedForeignCall) -> Option<(u8, u32)> {
    // The emitted dispatch loads the target pointer into `r11` (encoding 11), so
    // any parameter or indirect result already placed in `r11` would be clobbered.
    let (register, byte_offset) =
        table_call_base_register(record, Some(i32::MAX as u32), |location, _| {
            location
                .direct_register()
                .and_then(super::normalized_foreign_call::x86_64_machine_register_encoding)
                == Some(11)
        })?;
    let register = super::normalized_foreign_call::x86_64_machine_register_encoding(register)?;
    // Reject `rsp` (4) and `r12` (12): ModRM `rm == 4` requires a SIB byte,
    // which would break the fixed 10-byte encoding checked by `inspection::selected_table_call_effects`.
    (register & 7 != 4).then_some((register, byte_offset))
}
