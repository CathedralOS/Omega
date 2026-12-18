// Support module for `replay::boundary`: verifies that a `LinuxWriteLine`
// boundary settlement carries one borrowed byte-sequence argument whose inline
// code+literal layout and decoded bytes match the target's `write_line` recipe.

use machine_code::BoundarySettlementRecord;
use target::{Architecture, NativeTarget, ObjectFormat};
use target_vocabulary::BoundaryRealization;

pub fn linux_write_line_custody_is_exact(
    target: NativeTarget,
    settlement: &BoundarySettlementRecord,
    function_bytes: Option<&[u8]>,
) -> bool {
    let BoundaryRealization::LinuxWriteLine(_) = settlement.realization else {
        return false;
    };
    let [custody] = settlement.byte_sequence_arguments.as_slice() else {
        return false;
    };
    if target.object_format != ObjectFormat::Elf
        || !matches!(
            target.architecture,
            Architecture::X86_64 | Architecture::Aarch64
        )
        || !settlement.native_result.is_unit()
        || !settlement.scalar_arguments.is_empty()
        || !settlement.runtime_scalar_arguments.is_empty()
        || !custody.argument.path.is_empty()
        || !custody
            .structural_type
            .shape
            .is_borrowed_view_byte_sequence()
        || settlement.arguments.as_slice() != std::slice::from_ref(&custody.argument)
    {
        return false;
    }
    let layout = match target.architecture {
        Architecture::X86_64 => target_x86_64::write_line::layout(custody.bytes.len()),
        Architecture::Aarch64 => target_aarch64::write_line::layout(custody.bytes.len()),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    };
    let Some((data, total)) = layout else {
        return false;
    };
    // `write_line` emits its syscall stub followed immediately by the inline
    // literal bytes at `code_offset + data.start`; check exact span alignment
    // before optionally decoding the emitted machine bytes.
    if settlement.byte_count != total
        || custody.code_offset != settlement.code_offset
        || custody.code_byte_count != data.start
        || settlement.code_offset.checked_add(data.start) != Some(custody.data_offset)
        || custody.data_byte_count != data.len()
    {
        return false;
    }
    function_bytes.is_none_or(|function| {
        let Some(bytes) = settlement
            .code_offset
            .checked_add(total)
            .and_then(|end| function.get(settlement.code_offset..end))
        else {
            return false;
        };
        let literal = match target.architecture {
            Architecture::X86_64 => target_x86_64::write_line::decode(bytes),
            Architecture::Aarch64 => target_aarch64::write_line::decode(bytes),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => None,
        };
        literal == Some(custody.bytes.as_slice())
    })
}
