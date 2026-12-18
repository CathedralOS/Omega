// Wire codecs for `TargetLayoutApplication`, target layout inputs, and ABI-versioned
// `TargetLayoutRealization` records.

use super::super::super::super::structural_type_wire::{
    decode_authored_field_storage, encode_authored_field_storage,
};
use super::super::super::super::wire_fields::{
    Field, Flag, Id, Index, List, Optional, Text, U16, U32, U64, wire_enum, wire_record,
};
use super::super::super::super::{
    CodecError,
    wire::{Reader, Writer},
};
use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage};
use terminal_psi::{
    LayoutApplicationId, TargetLayoutApplication, TargetLayoutFieldLayoutSource,
    TargetLayoutFieldStorage, TargetLayoutInput, TargetLayoutRealization,
    TargetLayoutSchemaArgument, TargetLayoutSchemaField, TargetLayoutSchemaFieldKind,
    TargetOverlayMember, TargetSumCase, TargetTaggedLayout,
};

wire_record! {
    Application: TargetLayoutApplication {
        id: ApplicationId,
        record: Id,
        schema: Id,
        policy_identity: Index,
        plan_identity: Index,
        target_inputs: List<Input>,
        realizations: List<Realization>,
    }
    Input: TargetLayoutInput {
        target: Text,
        pointer_size: U64,
        pointer_alignment: U64,
        case_tag_size: U64,
        case_tag_alignment: U64,
        little_endian: Flag,
    }
    OverlayMember: TargetOverlayMember { field: Id, group: U64 }
    Tagged: TargetTaggedLayout { tag_byte_offset: U64, tag_byte_size: U64, cases: List<Case> }
    Case: TargetSumCase {
        record_case: Id, schema_case: Id, key: U64, identity: Optional<U64>,
        ordinal: U32, tag: U64, fields: List<SchemaField>, retired_payload_identities: List<U64>,
    }
    RecordStorage: AuthoredRecordStorage { byte_size: U64, byte_alignment: U64 }
    FieldStorage: TargetLayoutFieldStorage { field: Id, storage: RequiredStorage }
    SchemaArgument: TargetLayoutSchemaArgument {
        abi_version: U16,
        fields: List<SchemaField>,
        retired_field_identities: List<U64>,
    }
    SchemaField: TargetLayoutSchemaField {
        record_field: Id,
        schema_field: Id,
        key: U64,
        identity: Optional<U64>,
        byte_size: U64,
        byte_alignment: U64,
        kind: SchemaFieldKind,
        layout_source: FieldLayoutSource,
    }
}

wire_enum! {
    SchemaFieldKind: TargetLayoutSchemaFieldKind, "TargetLayoutSchemaFieldKind" {
        0 => Scalar,
        1 => Nested,
        2 => Repeated,
    }
    FieldLayoutSource: TargetLayoutFieldLayoutSource, "TargetLayoutFieldLayoutSource" {
        0 => Default,
        1 => Scalar,
        2 => Explicit,
    }
}

// @Volatile: schema ABI version selects the trailing payload for a target realization:
// ABI 4 is a plain record schema with no suffix, ABI 5 appends `TargetTaggedLayout` for tagged
// sums, and ABI 6 appends non-empty `overlay_members`. Any mismatch between `abi_version` and
// those optional fields fails closed on write and unknown ABI versions reject on read.
pub struct Realization;
impl Field<TargetLayoutRealization> for Realization {
    fn write(writer: &mut Writer, value: &TargetLayoutRealization) -> Result<(), CodecError> {
        SchemaArgument::write(writer, &value.schema_argument)?;
        Text::write(writer, &value.target)?;
        for word in [
            value.pointer_size,
            value.pointer_alignment,
            value.case_tag_size,
            value.case_tag_alignment,
        ] {
            writer.u64(word);
        }
        Flag::write(writer, &value.little_endian)?;
        RecordStorage::write(writer, &value.storage)?;
        List::<FieldStorage>::write(writer, &value.fields)?;
        match (
            value.schema_argument.abi_version,
            &value.tagged,
            value.overlay_members.is_empty(),
        ) {
            (4, None, true) => Ok(()),
            (5, Some(layout), true) => Tagged::write(writer, layout),
            (6, None, false) => List::<OverlayMember>::write(writer, &value.overlay_members),
            _ => Err(CodecError::MalformedStructuralFoundation(
                "fixed layout schema ABI and case table disagree",
            )),
        }
    }

    fn read(reader: &mut Reader<'_>) -> Result<TargetLayoutRealization, CodecError> {
        let schema_argument = SchemaArgument::read(reader)?;
        let target = Text::read(reader)?;
        let pointer_size = reader.u64()?;
        let pointer_alignment = reader.u64()?;
        let case_tag_size = reader.u64()?;
        let case_tag_alignment = reader.u64()?;
        let little_endian = Flag::read(reader)?;
        let storage = RecordStorage::read(reader)?;
        let fields = List::<FieldStorage>::read(reader)?;
        let (tagged, overlay_members) = match schema_argument.abi_version {
            4 => (None, Vec::new()),
            5 => (Some(Tagged::read(reader)?), Vec::new()),
            6 => (None, List::<OverlayMember>::read(reader)?),
            _ => {
                return Err(CodecError::MalformedStructuralFoundation(
                    "unknown fixed layout schema ABI",
                ));
            }
        };
        Ok(TargetLayoutRealization {
            schema_argument,
            target,
            pointer_size,
            pointer_alignment,
            case_tag_size,
            case_tag_alignment,
            little_endian,
            storage,
            fields,
            tagged,
            overlay_members,
        })
    }
}

struct ApplicationId;
impl Field<LayoutApplicationId> for ApplicationId {
    fn write(writer: &mut Writer, value: &LayoutApplicationId) -> Result<(), CodecError> {
        writer.u32(value.0);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<LayoutApplicationId, CodecError> {
        Ok(LayoutApplicationId(reader.u32()?))
    }
}

struct RequiredStorage;
impl Field<AuthoredFieldStorage> for RequiredStorage {
    fn write(writer: &mut Writer, value: &AuthoredFieldStorage) -> Result<(), CodecError> {
        encode_authored_field_storage(writer, Some(value))
    }
    fn read(reader: &mut Reader<'_>) -> Result<AuthoredFieldStorage, CodecError> {
        decode_authored_field_storage(reader)?.ok_or(CodecError::MalformedStructuralFoundation(
            "layout alternative has absent field storage",
        ))
    }
}
