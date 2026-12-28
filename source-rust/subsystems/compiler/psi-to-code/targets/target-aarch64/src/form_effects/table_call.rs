// Extracts and validates the base register and byte offset for AArch64 table-dispatched foreign calls.

use calling_conventions::MachineRegister;
use selected_instructions::{
    SelectedNormalizedForeignCall, calls::constraints::table_call_base_register,
};

pub fn table_address(record: &SelectedNormalizedForeignCall) -> Option<(u8, u32)> {
    // Table dispatch materializes the callee address in x17 (and also uses x16
    // for dispatch-only calls), so any signature binding those registers cannot
    // use this direct table-call sequence.
    let (MachineRegister::Aarch64X(register), byte_offset) =
        table_call_base_register(record, None, |location, dispatch_only| {
            location.direct_register() == Some(MachineRegister::Aarch64X(17))
                || dispatch_only
                    && location.direct_register() == Some(MachineRegister::Aarch64X(16))
        })?
    else {
        return None;
    };
    // Base must be a GPR x0..=x30 (not SP/XZR=31) and must not alias the x17 scratch register.
    (register <= 30 && register != 17).then_some((register, byte_offset))
}
