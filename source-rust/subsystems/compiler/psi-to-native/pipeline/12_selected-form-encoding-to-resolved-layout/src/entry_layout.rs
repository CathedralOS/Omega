//! Lay out an encoded adapter's body-call instruction before object relocation.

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
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BridgePlacementError;
impl std::fmt::Display for BridgePlacementError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("native bridge does not contain its unresolved body call at the declared field")
    }
}
impl std::error::Error for BridgePlacementError {}

use physical_recipes::native_foreign_bridge::ForeignAdapterParts;
pub use resolved_layout::entries::{
    ResolvedBridge, ResolvedCallableEntry, ResolvedForeignAdapter, ResolvedNativeEntryBridge,
    ResolvedNativeForeignBridge, ResolvedPrivateEntry,
};
use resolved_layout_issuer::RESOLVER;

pub(crate) fn resolve_native_entry_bridge(
    encoded: NativeEntryBridgeCode,
) -> Result<ResolvedNativeEntryBridge, BridgePlacementError> {
    let call = unresolved_call_field(
        encoded.request().target.architecture,
        encoded.bytes(),
        encoded.call_field_offset(),
    )
    .ok_or(BridgePlacementError)?;
    Ok(ResolvedBridge::from_resolution(RESOLVER, encoded, call))
}

pub(crate) fn resolve_native_foreign_bridge(
    encoded: NativeForeignBridgeCode,
) -> Result<ResolvedNativeForeignBridge, BridgePlacementError> {
    let call = unresolved_call_field(
        encoded.request().target.architecture,
        encoded.bytes(),
        encoded.call_field_offset(),
    )
    .ok_or(BridgePlacementError)?;
    Ok(ResolvedBridge::from_resolution(RESOLVER, encoded, call))
}

pub fn resolve_foreign_adapter(
    adapter: encoded_body::entries::EncodedForeignAdapter,
) -> Result<ResolvedForeignAdapter, BridgePlacementError> {
    let ForeignAdapterParts {
        bridge,
        imports,
        locator,
        application,
    } = adapter.into_parts();
    Ok(ResolvedForeignAdapter::from_resolution(
        RESOLVER,
        ForeignAdapterParts {
            bridge: resolve_native_foreign_bridge(bridge)?,
            imports,
            locator,
            application,
        },
    ))
}

pub fn resolve_callable_entry(
    encoded: encoded_body::entries::CallableEntryTransport,
) -> Result<ResolvedCallableEntry, BridgePlacementError> {
    let (context, bridge) = encoded.into_parts();
    let bridge = bridge.map(resolve_native_entry_bridge).transpose()?;
    Ok(ResolvedCallableEntry::from_resolution(
        RESOLVER, context, bridge,
    ))
}

pub fn resolve_private_entry(
    encoded: encoded_body::entries::EncodedPrivateEntry,
) -> Result<ResolvedPrivateEntry, BridgePlacementError> {
    let (identity, transport) = encoded.into_parts();
    Ok(ResolvedPrivateEntry::from_resolution(
        RESOLVER,
        identity,
        resolve_callable_entry(transport)?,
    ))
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
