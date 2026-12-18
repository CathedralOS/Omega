// We verify runtime scalar-argument custody for compiler-builtin and admitted
// hosted boundary settlements (`HostedWriteByteI32` here, `HostedExitProcessI32`
// in `process_exit`). Each checker confirms that the settlement carries only a
// single 32-bit signed integer in one machine register, that its byte length
// matches the target's exact syscall stub, and that decoding the emitted machine
// bytes recovers the recorded register and scratch-slot offset.

use calling_conventions::{MachineRegister, ValueLocation, ValueShape};
use machine_code::{
    BoundaryExecutionRecord, BoundarySettlementRecord, InternalUnitScalarArgumentSourceRecord,
};
use semantic_vocabulary::{IntegerSign, ScalarType};
use target::{Architecture, NativeTarget};
use target_vocabulary::CompilerBuiltinExecution;

pub(crate) mod process_exit;

pub(crate) fn decode_selected_byte_output(
    target: NativeTarget,
    bytes: &[u8],
) -> Option<(MachineRegister, u32)> {
    if target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64() {
        target_x86_64::inspection::decode_x86_64_selected_hosted_write_byte_i32(target, bytes)
    } else if target == NativeTarget::linux_arm64() || target == NativeTarget::macos_arm64() {
        target_aarch64::inspection::decode_aarch64_selected_hosted_write_byte_i32(target, bytes)
    } else {
        None
    }
}

pub(crate) fn selected_byte_output_bytes_are_exact(
    target: NativeTarget,
    settlement: &BoundarySettlementRecord,
    function_bytes: &[u8],
) -> bool {
    if !selected_byte_output_shape_is_exact(target, settlement) {
        return false;
    }
    let [argument] = settlement.runtime_scalar_arguments.as_slice() else {
        return false;
    };
    let InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
        scratch_byte_offset,
        ..
    } = argument.source
    else {
        return false;
    };
    let Some(end) = settlement.code_offset.checked_add(settlement.byte_count) else {
        return false;
    };
    let Some(bytes) = function_bytes.get(settlement.code_offset..end) else {
        return false;
    };
    let Some((register, offset)) = decode_selected_byte_output(target, bytes) else {
        return false;
    };
    scratch_byte_offset == u64::from(offset)
        && argument.placement.locations.as_slice()
            == [ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size: 4,
            }]
}

pub(crate) fn single_i32_register_argument(
    settlement: &BoundarySettlementRecord,
    expected_register: Option<MachineRegister>,
) -> Option<&machine_code::ForeignCallScalarArgumentRecord> {
    let [argument] = settlement.runtime_scalar_arguments.as_slice() else {
        return None;
    };
    (argument.parameter_index == 0
        && argument.code_offset == settlement.code_offset
        && argument.byte_count == settlement.byte_count
        && argument.placement.shape == ValueShape::integer(4, 4)
        && matches!(
            argument.placement.locations.as_slice(),
            [ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size: 4,
            }] if expected_register.is_none_or(|expected| *register == expected)
        ))
    .then_some(argument)
}

pub(crate) fn hosted_i32_argument(
    source: InternalUnitScalarArgumentSourceRecord,
    register: MachineRegister,
    code_offset: usize,
    byte_count: usize,
) -> machine_code::ForeignCallScalarArgumentRecord {
    machine_code::ForeignCallScalarArgumentRecord {
        parameter_index: 0,
        source,
        placement: calling_conventions::ValuePlacement {
            shape: ValueShape::integer(4, 4),
            locations: vec![ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size: 4,
            }],
        },
        code_offset,
        byte_count,
    }
}

pub(crate) fn settlement_carries_only_runtime_scalars(
    settlement: &BoundarySettlementRecord,
) -> bool {
    settlement.native_result.is_unit()
        && settlement.scalar_arguments.is_empty()
        && settlement.arguments.is_empty()
        && settlement.byte_sequence_arguments.is_empty()
        && settlement.completion_claim_sources.is_empty()
        && settlement.completion_receipts.is_empty()
        && settlement.completion_provider_custody.is_empty()
}

pub(crate) fn selected_byte_output_shape_is_exact(
    target: NativeTarget,
    settlement: &BoundarySettlementRecord,
) -> bool {
    let Some(argument) = single_i32_register_argument(settlement, None) else {
        return false;
    };
    let InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
        scalar_type,
        scratch_byte_offset,
        ..
    } = argument.source
    else {
        return false;
    };
    // Fixed byte lengths of the x86-64 `write(1, &scratch, 1)` syscall stubs
    // (macOS adds 2 bytes for the BSD syscall class prefix + carry-flag check);
    // AArch64 length depends on whether `scratch_byte_offset` fits in `strb`'s
    // immediate range.
    let byte_count = if target == NativeTarget::linux_x64() {
        40
    } else if target == NativeTarget::macos_x64() {
        42
    } else if target == NativeTarget::linux_arm64() || target == NativeTarget::macos_arm64() {
        let Some(byte_count) = u32::try_from(scratch_byte_offset).ok().and_then(|home| {
            target_aarch64::inspection::aarch64_hosted_write_byte_i32_byte_count(target, home)
        }) else {
            return false;
        };
        byte_count
    } else {
        return false;
    };
    matches!(scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed && integer.bits() == Some(32))
        && settlement.byte_count == byte_count
        && matches!(
            settlement.execution,
            BoundaryExecutionRecord::AdmittedProvider(_)
                | BoundaryExecutionRecord::CompilerBuiltin(
                    CompilerBuiltinExecution::HostedWriteByteI32
                )
        )
        && matches!(
            settlement.realization,
            target_vocabulary::BoundaryRealization::HostedWriteByteI32(_)
        )
        && settlement_carries_only_runtime_scalars(settlement)
}

#[cfg(test)]
mod tests;
