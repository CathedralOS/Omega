// Resolves and publishes foreign-adapter, callable-entry-transport, and
// private-entry bridge objects from encoded entries via `published-object-issuer`.

use crate::entry_layout::{
    BridgePlacementError, resolve_native_entry_bridge, resolve_native_foreign_bridge,
};
use crate::{EncodedForm, RelocationKind, sealed::EncodedFormSealed};
use encoded_body::entries::{
    CallableEntryTransport as EncodedCallableEntryTransport, EncodedForeignAdapter,
    EncodedPrivateEntry,
};
use machine_code::layout::AdapterCallField;
use physical_recipes::native_foreign_bridge::ForeignAdapterParts;
use published_object::issuer::OBJECT_PUBLISHER;
use published_object::{
    BridgeCallRelocation, CallableEntryTransport, ForeignAdapterObject, ForeignAdapterObjectParts,
    NativeBridgeObject, PrivateEntryObject,
};

pub(crate) fn bridge_from_call_field<Code>(
    code: Code,
    call: AdapterCallField,
) -> NativeBridgeObject<Code> {
    let relocation = match call {
        AdapterCallField::X86Relative32 { field_offset } => BridgeCallRelocation {
            offset: field_offset,
            kind: RelocationKind::X86_64Relative32,
        },
        AdapterCallField::Aarch64Branch26 { instruction_offset } => BridgeCallRelocation {
            offset: instruction_offset,
            kind: RelocationKind::Aarch64Branch26,
        },
    };
    NativeBridgeObject::issue(OBJECT_PUBLISHER, code, relocation)
}

impl EncodedFormSealed for EncodedForeignAdapter {
    type Published = ForeignAdapterObject;
    type Error = String;

    fn publish_encoded(self) -> Result<Self::Published, Self::Error> {
        build_foreign_adapter_object(self)
    }
}
impl EncodedForm for EncodedForeignAdapter {}

impl EncodedFormSealed for EncodedCallableEntryTransport {
    type Published = CallableEntryTransport;
    type Error = BridgePlacementError;

    fn publish_encoded(self) -> Result<Self::Published, Self::Error> {
        build_callable_entry_transport(self)
    }
}
impl EncodedForm for EncodedCallableEntryTransport {}

impl EncodedFormSealed for EncodedPrivateEntry {
    type Published = PrivateEntryObject;
    type Error = BridgePlacementError;

    fn publish_encoded(self) -> Result<Self::Published, Self::Error> {
        build_private_entry_object(self)
    }
}
impl EncodedForm for EncodedPrivateEntry {}

fn build_foreign_adapter_object(
    encoded: EncodedForeignAdapter,
) -> Result<ForeignAdapterObject, String> {
    let ForeignAdapterParts {
        bridge,
        imports,
        locator,
        application,
    } = encoded.into_parts();
    let (bridge_code, call) =
        resolve_native_foreign_bridge(bridge).map_err(|error| error.to_string())?;
    let bridge = bridge_from_call_field(bridge_code, call);
    let target = bridge.request().target;
    let policy = crate::object_target_policy(target);
    let mut identity =
        ::wire::digest_encoder::DomainDigestEncoder::new(b"omega.native-foreign-frame-export.v1");
    identity.raw(&application);
    identity.raw(&locator.identity_digest().as_bytes());
    identity.bytes(bridge.bytes());
    let export_commitment = identity.finish();
    const EXPORT_PREFIX: &str = "__omega_foreign_frame_";
    const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut hex_buffer = [0u8; 64];
    for (byte_index, &byte) in export_commitment.iter().enumerate() {
        hex_buffer[byte_index * 2] = HEX_DIGITS[(byte >> 4) as usize];
        hex_buffer[byte_index * 2 + 1] = HEX_DIGITS[(byte & 0x0f) as usize];
    }
    let hex_text = std::str::from_utf8(&hex_buffer).expect("lowercase ASCII hex is valid UTF-8");
    let mut export = String::with_capacity(EXPORT_PREFIX.len() + hex_buffer.len());
    export.push_str(EXPORT_PREFIX);
    export.push_str(hex_text);

    let mut object = crate::ObjectPlan::with_capacity(target, 1, 2);
    object.layout.sections.insert(crate::SectionPlan {
        kind: crate::SectionKind::Text,
        size: bridge.bytes().len(),
        alignment: usize::try_from(policy.text_section_alignment)
            .map_err(|_| "foreign adapter text alignment exceeds the host size")?,
    });
    // Mach-O C symbols carry a leading underscore in the symbol table while the
    // logical export name stays unprefixed.
    let symbol_name = if target.object_format == target::ObjectFormat::MachO {
        let mut prefixed = String::with_capacity(1 + export.len());
        prefixed.push('_');
        prefixed.push_str(&export);
        prefixed
    } else {
        export.clone()
    };
    let entry = object.layout.symbols.insert(crate::SymbolPlan {
        name: symbol_name.into(),
        section: crate::SymbolSection::Section(crate::SectionKind::Text),
        offset: 0,
        size: bridge.bytes().len(),
        kind: crate::SymbolKind::Function,
    });
    object.layout.entry_symbol = entry;
    let imported = object
        .layout
        .insert_import("foreign-adapter-import", &locator);
    let call = bridge.call_relocation();
    let mut relocations = crate::RelocationPlan::with_record_capacity(target, 1);
    relocations.push_record(crate::RelocationRecord {
        origin: crate::RelocationOrigin::Materialization {
            object_symbol_handle: entry,
        },
        section: crate::SectionKind::Text,
        offset: call.offset,
        byte_width: 4,
        symbol_handle: imported,
        addend: 0,
        kind: call.kind,
    });
    Ok(ForeignAdapterObject::issue(
        OBJECT_PUBLISHER,
        ForeignAdapterObjectParts {
            bridge,
            imports,
            locator,
            application,
            object,
            relocations,
            export: export.into(),
            export_commitment,
        },
    ))
}

fn build_callable_entry_transport(
    encoded: EncodedCallableEntryTransport,
) -> Result<CallableEntryTransport, BridgePlacementError> {
    let (context, bridge) = encoded.into_parts();
    let bridge = bridge
        .map(|code| {
            let (code, call) = resolve_native_entry_bridge(code)?;
            Ok(bridge_from_call_field(code, call))
        })
        .transpose()?;
    Ok(CallableEntryTransport::issue(
        OBJECT_PUBLISHER,
        context,
        bridge,
    ))
}

fn build_private_entry_object(
    encoded: EncodedPrivateEntry,
) -> Result<PrivateEntryObject, BridgePlacementError> {
    let (identity, transport) = encoded.into_parts();
    Ok(PrivateEntryObject::issue(
        OBJECT_PUBLISHER,
        identity,
        build_callable_entry_transport(transport)?,
    ))
}
