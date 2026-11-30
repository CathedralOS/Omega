use super::super::super::CodecError;
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{
    Argument, Field, Id, Optional, OptionalField, Path, Scalar, wire_record,
};
use crate::sections::semantic_module::structural_place_wire::{
    decode_structural_arguments, decode_structural_path, encode_structural_arguments,
    encode_structural_path,
};
use semantic_vocabulary::{ObligationId, PlaceId, StructuralFieldId, ValueId};
use terminal_psi::{
    OperationKind, ReferenceStorageView, StructuralAccess, StructuralArgument,
    StructuralPathSegment, StructuralStoreDisposition,
};

wire_record! {
    ReferenceStorage: ReferenceStorageView { byte_offset: Id, stored_scalar: Optional<Scalar> }
}

pub(crate) fn encode_establish_reference(
    writer: &mut Writer,
    source: StructuralArgument,
    storage: Option<ReferenceStorageView>,
) -> Result<(), CodecError> {
    writer.u8(if storage.is_some() { 111 } else { 69 });
    Argument::write(writer, &source)?;
    if let Some(storage) = storage {
        ReferenceStorage::write(writer, &storage)?;
    }
    Ok(())
}

pub(crate) fn decode_establish_reference(
    reader: &mut Reader<'_>,
    has_storage_view: bool,
) -> Result<OperationKind, CodecError> {
    Ok(OperationKind::EstablishReference {
        source: Argument::read(reader)?,
        storage: has_storage_view
            .then(|| ReferenceStorage::read(reader))
            .transpose()?,
    })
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
    source: StructuralArgument,
    index: ValueId,
    length: ValueId,
    obligation: ObligationId,
    path: Vec<StructuralPathSegment>,
) -> Result<(), CodecError> {
    if source.access != StructuralAccess::SharedBorrow {
        return crate::codec_error::malformed(
            "element-view read requires shared observation access",
        );
    }
    writer.u8(if path.is_empty() { 81 } else { 92 });
    // Nonzero place IDs keep the existing whole-descriptor encodings.
    if source.path.is_empty() {
        writer.id(source.place);
    } else {
        writer.u64(0);
        encode_structural_arguments(writer, &[source])?;
    }
    writer.id(index);
    writer.id(length);
    writer.id(obligation);
    if !path.is_empty() {
        encode_structural_path(writer, "element view read path", &path)?;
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
        let [source]: [StructuralArgument; 1] = decode_structural_arguments(reader)?
            .try_into()
            .map_err(|_| {
                CodecError::MalformedStructuralFoundation("element-view read needs one descriptor")
            })?;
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
    path: Vec<StructuralPathSegment>,
    range_obligation: Option<ObligationId>,
) -> Result<(), CodecError> {
    if let Some(obligation) = range_obligation {
        writer.u8(116);
        writer.id(destination);
        encode_structural_path(writer, "restricted primitive destination path", &path)?;
        writer.id(value);
        writer.id(obligation);
        return Ok(());
    }
    encode_optional_path_op(writer, 43, 90, destination, &path)?;
    writer.id(value);
    Ok(())
}

pub(crate) fn encode_store_structural_field(
    writer: &mut Writer,
    destination: PlaceId,
    disposition: StructuralStoreDisposition,
    path: Vec<StructuralPathSegment>,
    field: Option<StructuralFieldId>,
    value: StructuralArgument,
) -> Result<(), CodecError> {
    writer.u8(match disposition {
        StructuralStoreDisposition::Vacant => 78,
        StructuralStoreDisposition::ReplaceDiscardable => 118,
    });
    writer.id(destination);
    Path::<false>::write(writer, &path)?;
    OptionalField::write(writer, &field)?;
    Argument::write(writer, &value)
}

pub(crate) fn decode_store_structural_field(
    reader: &mut Reader<'_>,
    disposition: StructuralStoreDisposition,
) -> Result<OperationKind, CodecError> {
    Ok(OperationKind::StoreStructuralField {
        disposition,
        destination: reader.id("PlaceId")?,
        path: decode_structural_path(reader)?,
        field: OptionalField::read(reader)?,
        value: Argument::read(reader)?,
    })
}
