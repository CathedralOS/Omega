// Support module for `runtime_scalar_custody`: verifies shape and decoded
// register custody for `HostedExitProcessI32` boundary settlements.

use super::{
    Architecture, BoundaryExecutionRecord, BoundarySettlementRecord, CompilerBuiltinExecution,
    IntegerSign, InternalUnitScalarArgumentSourceRecord, MachineRegister, NativeTarget, ScalarType,
    ValueLocation,
};
pub(crate) fn decode(target: NativeTarget, bytes: &[u8]) -> Option<MachineRegister> {
    match target.architecture {
        Architecture::X86_64 => {
            target_x86_64::inspection::decode_x86_64_selected_hosted_exit_process_i32(target, bytes)
        }
        Architecture::Aarch64 => {
            target_aarch64::inspection::decode_aarch64_selected_hosted_exit_process_i32(
                target, bytes,
            )
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

pub(crate) fn shape_is_exact(target: NativeTarget, settlement: &BoundarySettlementRecord) -> bool {
    let Some(argument) = super::single_i32_register_argument(settlement, None) else {
        return false;
    };
    let InternalUnitScalarArgumentSourceRecord::SelectedProcessExit { scalar_type, .. } =
        argument.source
    else {
        return false;
    };
    // On x86-64, the exit syscall expects the status in `rdi`: if the argument
    // is already in `rdi`, the 3-byte `mov rdi, reg` is omitted (9 bytes vs 12).
    // AArch64 always emits a 4-instruction (16-byte) exit sequence.
    let byte_count = if target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64() {
        if matches!(
            argument.placement.locations.as_slice(),
            [ValueLocation::Register {
                register: MachineRegister::X86Rdi,
                ..
            }]
        ) {
            9
        } else {
            12
        }
    } else if target == NativeTarget::linux_arm64() || target == NativeTarget::macos_arm64() {
        16
    } else {
        return false;
    };
    matches!(scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed && integer.bits() == Some(32))
        && settlement.execution
            == BoundaryExecutionRecord::CompilerBuiltin(
                CompilerBuiltinExecution::HostedExitProcessI32,
            )
        && matches!(
            settlement.realization,
            target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
        )
        && settlement.byte_count == byte_count
        && super::settlement_carries_only_runtime_scalars(settlement)
}

pub(crate) fn bytes_are_exact(
    target: NativeTarget,
    settlement: &BoundarySettlementRecord,
    function_bytes: &[u8],
) -> bool {
    if !shape_is_exact(target, settlement) {
        return false;
    }
    let Some(end) = settlement.code_offset.checked_add(settlement.byte_count) else {
        return false;
    };
    let Some(bytes) = function_bytes.get(settlement.code_offset..end) else {
        return false;
    };
    let Some(register) = decode(target, bytes) else {
        return false;
    };
    settlement.runtime_scalar_arguments[0]
        .placement
        .locations
        .as_slice()
        == [ValueLocation::Register {
            register,
            value_byte_offset: 0,
            byte_size: 4,
        }]
}
