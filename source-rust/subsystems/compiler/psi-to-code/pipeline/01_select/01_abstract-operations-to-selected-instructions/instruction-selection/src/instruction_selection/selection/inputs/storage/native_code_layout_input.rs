// Validates that `EstablishNativeCodeLayout` targets the fixed 24-byte packed
// layout (`u64` address followed by a 16-byte shared `ElementView<(address, u64)>`).

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input as geometry;
use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind;
use terminal_psi::{StructuralFieldType, StructuralRecordStorage, StructuralTypeShape};

pub(crate) fn valid(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
) -> bool {
    let LegalizedScalarInstructionKind::EstablishNativeCodeLayout { result, shape, .. } =
        row.payload()
    else {
        return false;
    };
    let Some(_) = &source.structural else {
        return false;
    };
    let types = source.geometry();
    let Ok(descriptor) = types.declaration(result.structural_type) else {
        return false;
    };
    let StructuralTypeShape::Record {
        fields,
        storage: StructuralRecordStorage::Packed,
    } = &descriptor.shape
    else {
        return false;
    };
    // Confirm the descriptor record is exactly 24 bytes (8-byte entry address
    // at offset 0 plus 16-byte view descriptor at offset 8) with no erased or
    // authored-storage fields so emission can write fixed offsets.
    if fields.len() != 2
        || fields
            .iter()
            .any(|field| field.relevance.is_erased() || field.storage.is_some())
        || *shape != ValueShape::integer(24, 8)
        || geometry::shape(result.structural_type, types) != Some(*shape)
    {
        return false;
    }
    let StructuralFieldType::Scalar(address) = fields[0].field_type else {
        return false;
    };
    if address
        != semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::address(64).expect("64-bit address type"),
        )
        || geometry::field_read(result.structural_type, &[], fields[0].id, address, types)
            != Some((0, 8))
    {
        return false;
    }
    let StructuralFieldType::Structural(view) = fields[1].field_type else {
        return false;
    };
    let Ok(view_type) = types.declaration(view) else {
        return false;
    };
    let StructuralTypeShape::ElementView { element, access } = view_type.shape else {
        return false;
    };
    if access.is_some_and(|access| access != terminal_psi::StructuralAccess::SharedBorrow)
        || geometry::shape(view, types) != Some(ValueShape::integer(16, 8))
    {
        return false;
    }
    let Some(view_shape) = geometry::field_storage_shape(&fields[1], types, result.structural_type)
    else {
        return false;
    };
    let view_offset = (8u32 + u32::from(view_shape.alignment) - 1)
        / u32::from(view_shape.alignment)
        * u32::from(view_shape.alignment);
    if view_offset != 8 || view_shape != ValueShape::integer(16, 8) {
        return false;
    }
    let Ok(region_type) = types.declaration(element) else {
        return false;
    };
    let StructuralTypeShape::Record {
        fields: region,
        storage: StructuralRecordStorage::Packed,
    } = &region_type.shape
    else {
        return false;
    };
    if region.len() != 2
        || region
            .iter()
            .any(|field| field.relevance.is_erased() || field.storage.is_some())
        || geometry::shape(element, types) != Some(ValueShape::integer(16, 8))
    {
        return false;
    }
    let StructuralFieldType::Scalar(base) = region[0].field_type else {
        return false;
    };
    let StructuralFieldType::Scalar(length) = region[1].field_type else {
        return false;
    };
    base == address
        && length
            == semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 type"),
            )
        && geometry::field_read(element, &[], region[0].id, base, types) == Some((0, 8))
        && geometry::field_read(element, &[], region[1].id, length, types) == Some((8, 8))
}
