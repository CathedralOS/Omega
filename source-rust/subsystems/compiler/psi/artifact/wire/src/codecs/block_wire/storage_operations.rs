// Hand-written wire encoders and decoders for reference-establishment, element-view, and
// structural/primitive store operations.

use super::super::super::CodecError;
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{Argument, Field, OptionalField, Scalar};
use crate::sections::semantic_module::structural_place_wire::{
    decode_structural_path, encode_structural_path,
};
use semantic_vocabulary::{ObligationId, PlaceId, StructuralFieldId, ValueId};
use terminal_psi::{
    OperationKind, ReferenceStorageView, StructuralAccess, StructuralArgument,
    StructuralPathSegment, StructuralStoreDisposition,
};

// @Volatile: opcode tag 69 carries the source argument followed by a boolean presence flag
// for the optional storage view (retired tag 111 fails closed). A storage view can describe
// either a scalar overlay or a byte window, never both, so we reject the invalid combination
// before writing.
pub(crate) fn encode_establish_reference(
    writer: &mut Writer,
    source: &StructuralArgument,
    storage: Option<ReferenceStorageView>,
) -> Result<(), CodecError> {
    if let Some(storage) = storage
        && storage.stored_scalar.is_some()
        && storage.window_end.is_some()
    {
        return crate::codec_error::malformed("byte window carries a scalar storage codec");
    }
    writer.u8(69);
    Argument::write(writer, source)?;
    writer.boolean(storage.is_some());
    if let Some(storage) = storage {
        writer.id(storage.byte_offset);
        match (storage.stored_scalar, storage.window_end) {
            (None, None) => writer.u8(0),
            (Some(scalar), None) => {
                writer.u8(1);
                Scalar::write(writer, &scalar)?;
            }
            (None, Some((end, obligation))) => {
                writer.u8(2);
                writer.id(end);
                writer.id(obligation);
            }
            (Some(_), Some(_)) => unreachable!(),
        }
    }
    Ok(())
}

pub(crate) fn decode_establish_reference(
    reader: &mut Reader<'_>,
) -> Result<OperationKind, CodecError> {
    let source = Argument::read(reader)?;
    let storage = if reader.boolean()? {
        let byte_offset = reader.id("ValueId")?;
        let (stored_scalar, window_end) = match reader.u8()? {
            0 => (None, None),
            1 => (Some(Scalar::read(reader)?), None),
            2 => (
                None,
                Some((reader.id("ValueId")?, reader.id("ObligationId")?)),
            ),
            _ => return crate::codec_error::malformed("invalid reference storage view"),
        };
        Some(ReferenceStorageView {
            byte_offset,
            window_end,
            stored_scalar,
        })
    } else {
        None
    };
    Ok(OperationKind::EstablishReference { source, storage })
}

pub(crate) fn encode_element_view_read(
    writer: &mut Writer,
    source: &StructuralArgument,
    index: ValueId,
    length: ValueId,
    obligation: ObligationId,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    if source.access != StructuralAccess::SharedBorrow {
        return crate::codec_error::malformed(
            "element-view read requires shared observation access",
        );
    }
    writer.u8(160);
    Argument::write(writer, source)?;
    writer.id(index);
    writer.id(length);
    writer.id(obligation);
    encode_structural_path(writer, "element view read path", path)
}

pub(crate) fn decode_element_view_read(
    reader: &mut Reader<'_>,
) -> Result<OperationKind, CodecError> {
    let source = Argument::read(reader)?;
    if source.access != StructuralAccess::SharedBorrow {
        return crate::codec_error::malformed(
            "element-view read requires shared observation access",
        );
    }
    let index = reader.id("ValueId")?;
    let length = reader.id("ValueId")?;
    let obligation = reader.id("ObligationId")?;
    let path = decode_structural_path(reader)?;
    Ok(OperationKind::ElementViewRead {
        source,
        index,
        length,
        obligation,
        path,
    })
}

// @Volatile: opcode tag 78 carries a 1-byte `StructuralStoreMode` discriminant
// (0 Vacant, 1 ReplaceDiscardable, 2 streaming ReplaceDiscardable; retired tags 118 and 157
// fail closed). Streaming into vacant storage is forbidden and fails closed before emitting bytes.
pub(crate) fn encode_store_structural_field(
    writer: &mut Writer,
    destination: PlaceId,
    disposition: StructuralStoreDisposition,
    streaming: bool,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    value: &StructuralArgument,
) -> Result<(), CodecError> {
    let mode = match (disposition, streaming) {
        (StructuralStoreDisposition::Vacant, false) => 0,
        (StructuralStoreDisposition::ReplaceDiscardable, false) => 1,
        (StructuralStoreDisposition::ReplaceDiscardable, true) => 2,
        (StructuralStoreDisposition::Vacant, true) => {
            return crate::codec_error::malformed(
                "streaming store must replace discardable storage",
            );
        }
    };
    writer.u8(78);
    writer.u8(mode);
    writer.id(destination);
    encode_structural_path(writer, "structural path", path)?;
    OptionalField::write(writer, &field)?;
    Argument::write(writer, value)
}

pub(crate) fn decode_store_structural_field(
    reader: &mut Reader<'_>,
) -> Result<OperationKind, CodecError> {
    let (disposition, streaming) = match reader.u8()? {
        0 => (StructuralStoreDisposition::Vacant, false),
        1 => (StructuralStoreDisposition::ReplaceDiscardable, false),
        2 => (StructuralStoreDisposition::ReplaceDiscardable, true),
        tag => return Err(CodecError::InvalidTag("StructuralStoreMode", tag)),
    };
    Ok(OperationKind::StoreStructuralField {
        disposition,
        streaming,
        destination: reader.id("PlaceId")?,
        path: decode_structural_path(reader)?,
        field: OptionalField::read(reader)?,
        value: Argument::read(reader)?,
    })
}
