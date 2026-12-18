// Hand-written wire encoders and decoders for reference-establishment, element-view, and
// structural/primitive store operations whose opcode tag depends on optional paths or views.

use super::super::super::CodecError;
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{Argument, Field, OptionalField, Scalar};
use crate::sections::semantic_module::structural_place_wire::{
    decode_structural_path, encode_structural_arguments, encode_structural_path,
};
use semantic_vocabulary::{ObligationId, PlaceId, StructuralFieldId, ValueId};
use terminal_psi::{
    OperationKind, ReferenceStorageView, StructuralAccess, StructuralArgument,
    StructuralPathSegment, StructuralStoreDisposition,
};

// @Volatile: opcode tags 69 (plain reference) and 111 (reference with storage view) must match
// `decode_establish_reference` and `encoding.md`. A storage view can describe either a scalar
// overlay or a byte window, never both, so we reject the invalid combination before writing.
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
    writer.u8(if storage.is_some() { 111 } else { 69 });
    Argument::write(writer, source)?;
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
    has_storage_view: bool,
) -> Result<OperationKind, CodecError> {
    let source = Argument::read(reader)?;
    let storage = if has_storage_view {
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

pub(crate) fn encode_optional_path_op(
    writer: &mut Writer,
    unprojected_tag: u8,
    projected_tag: u8,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<(), CodecError> {
    writer.u8(if path.is_empty() {
        unprojected_tag
    } else {
        projected_tag
    });
    writer.id(place);
    if !path.is_empty() {
        encode_structural_path(writer, "operation path", path)?;
    }
    Ok(())
}

pub(crate) fn decode_nonempty_path(
    reader: &mut Reader<'_>,
    empty_reason: &'static str,
) -> Result<Vec<StructuralPathSegment>, CodecError> {
    let path = decode_structural_path(reader)?;
    if path.is_empty() {
        return crate::codec_error::malformed(empty_reason);
    }
    Ok(path)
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
    writer.u8(if path.is_empty() { 81 } else { 92 });
    // Nonzero place IDs keep the existing whole-descriptor encodings; a zero sentinel
    // introduces a single-entry projected argument list, and decode rejects a non-projected
    // descriptor behind that sentinel to keep the wire form canonical.
    if source.path.is_empty() {
        writer.id(source.place);
    } else {
        writer.u64(0);
        encode_structural_arguments(writer, std::slice::from_ref(source))?;
    }
    writer.id(index);
    writer.id(length);
    writer.id(obligation);
    if !path.is_empty() {
        encode_structural_path(writer, "element view read path", path)?;
    }
    Ok(())
}

pub(crate) fn decode_element_view_read(
    reader: &mut Reader<'_>,
    projected_element: bool,
) -> Result<OperationKind, CodecError> {
    let source = if let Some(place) = PlaceId::new(reader.u64()?) {
        StructuralArgument::whole(place, StructuralAccess::SharedBorrow)
    } else {
        if reader.count()? != 1 {
            return crate::codec_error::malformed("element-view read needs one descriptor");
        }
        let source = Argument::read(reader)?;
        if source.path.is_empty() || source.access != StructuralAccess::SharedBorrow {
            return crate::codec_error::malformed("noncanonical projected element-view descriptor");
        }
        source
    };
    let index = reader.id("ValueId")?;
    let length = reader.id("ValueId")?;
    let obligation = reader.id("ObligationId")?;
    let path = if projected_element {
        decode_nonempty_path(reader, "empty projected element view read path")?
    } else {
        Vec::new()
    };
    Ok(OperationKind::ElementViewRead {
        source,
        index,
        length,
        obligation,
        path,
    })
}

pub(crate) fn encode_write_only_primitive_store(
    writer: &mut Writer,
    destination: PlaceId,
    value: ValueId,
    path: &[StructuralPathSegment],
    range_obligation: Option<ObligationId>,
) -> Result<(), CodecError> {
    if let Some(obligation) = range_obligation {
        writer.u8(116);
        writer.id(destination);
        encode_structural_path(writer, "restricted primitive destination path", path)?;
        writer.id(value);
        writer.id(obligation);
        return Ok(());
    }
    encode_optional_path_op(writer, 43, 90, destination, path)?;
    writer.id(value);
    Ok(())
}

// @Volatile: tags 78, 118, and 157 encode the valid `(disposition, streaming)` pairs; streaming
// into vacant storage is forbidden and fails closed before emitting any bytes.
pub(crate) fn encode_store_structural_field(
    writer: &mut Writer,
    destination: PlaceId,
    disposition: StructuralStoreDisposition,
    streaming: bool,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    value: &StructuralArgument,
) -> Result<(), CodecError> {
    writer.u8(match (disposition, streaming) {
        (StructuralStoreDisposition::Vacant, false) => 78,
        (StructuralStoreDisposition::ReplaceDiscardable, false) => 118,
        (StructuralStoreDisposition::ReplaceDiscardable, true) => 157,
        (StructuralStoreDisposition::Vacant, true) => {
            return crate::codec_error::malformed(
                "streaming store must replace discardable storage",
            );
        }
    });
    writer.id(destination);
    encode_structural_path(writer, "structural path", path)?;
    OptionalField::write(writer, &field)?;
    Argument::write(writer, value)
}

pub(crate) fn decode_store_structural_field(
    reader: &mut Reader<'_>,
    disposition: StructuralStoreDisposition,
    streaming: bool,
) -> Result<OperationKind, CodecError> {
    Ok(OperationKind::StoreStructuralField {
        disposition,
        streaming,
        destination: reader.id("PlaceId")?,
        path: decode_structural_path(reader)?,
        field: OptionalField::read(reader)?,
        value: Argument::read(reader)?,
    })
}
