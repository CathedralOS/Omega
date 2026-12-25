// We validate that an encoded native entry bridge or foreign bridge contains its
// expected unresolved direct-call placeholder at `call_field_offset` before
// object relocation: on x86-64, the 5-byte `call rel32` (`0xe8 00 00 00 00`)
// starting one byte before `field`; on AArch64, the 4-byte aligned `bl #0`
// (`0x9400_0000`) at `field`.

// Unit tests live in `mod tests` at the bottom of this file.

use machine_code::layout::AdapterCallField;
use physical_recipes::{
    native_entry_bridge::NativeEntryBridgeCode, native_foreign_bridge::NativeForeignBridgeCode,
};
use target::Architecture;

fn unresolved_call_field(
    architecture: Architecture,
    bytes: &[u8],
    field: usize,
) -> Option<AdapterCallField> {
    match architecture {
        Architecture::X86_64 => {
            let opcode = field.checked_sub(1)?;
            let end = field.checked_add(4)?;
            (bytes.get(opcode..end)? == target_x86_64::ORDINARY_DIRECT_CALL_BYTES).then_some(
                AdapterCallField::X86Relative32 {
                    field_offset: field,
                },
            )
        }
        Architecture::Aarch64 => {
            let end = field.checked_add(4)?;
            (field.is_multiple_of(4)
                && bytes.get(field..end)? == target_aarch64::ORDINARY_DIRECT_CALL_BYTES)
                .then_some(AdapterCallField::Aarch64Branch26 {
                    instruction_offset: field,
                })
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BridgePlacementError;
impl std::fmt::Display for BridgePlacementError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(
            "native bridge does not contain its unresolved body call at the declared field",
        )
    }
}
impl std::error::Error for BridgePlacementError {}

pub(crate) fn resolve_native_entry_bridge(
    encoded: NativeEntryBridgeCode,
) -> Result<(NativeEntryBridgeCode, AdapterCallField), BridgePlacementError> {
    let call = unresolved_call_field(
        encoded.request().target.architecture,
        encoded.bytes(),
        encoded.call_field_offset(),
    )
    .ok_or(BridgePlacementError)?;
    Ok((encoded, call))
}

pub(crate) fn resolve_native_foreign_bridge(
    encoded: NativeForeignBridgeCode,
) -> Result<(NativeForeignBridgeCode, AdapterCallField), BridgePlacementError> {
    let call = unresolved_call_field(
        encoded.request().target.architecture,
        encoded.bytes(),
        encoded.call_field_offset(),
    )
    .ok_or(BridgePlacementError)?;
    Ok((encoded, call))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closed_call_fields_check_offsets_alignment_and_unresolved_operands() {
        for (arch, code, field, expected) in [
            (
                Architecture::X86_64,
                &[0x90, 0xe8, 0, 0, 0, 0, 0xc3][..],
                2,
                AdapterCallField::X86Relative32 { field_offset: 2 },
            ),
            (
                Architecture::Aarch64,
                &[0, 0, 0, 0, 0, 0, 0, 0x94][..],
                4,
                AdapterCallField::Aarch64Branch26 {
                    instruction_offset: 4,
                },
            ),
        ] {
            assert_eq!(unresolved_call_field(arch, code, field), Some(expected));
            for wrong in [0, field - 1, field + 1, usize::MAX] {
                assert!(unresolved_call_field(arch, code, wrong).is_none());
            }
            let start = field - usize::from(arch == Architecture::X86_64);
            for index in start..field + 4 {
                let mut changed = code.to_vec();
                changed[index] ^= 1;
                assert!(unresolved_call_field(arch, &changed, field).is_none());
            }
        }
    }
}
