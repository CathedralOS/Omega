// Resolves flat scalar-leaf layouts for records whose fields are plain
// byte-multiple scalars, used to validate byte-window record reads and writes.

use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType};

pub struct ByteCarrierScalarLeaf {
    pub field: StructuralFieldId, // Live record field id.
    pub offset: u64,              // Byte offset from the start of the record.
    pub scalar_type: ScalarType, // Plain byte-multiple scalar type (matches both logical and stored codec).
}

pub struct ByteCarrierLayout {
    pub leaves: Vec<ByteCarrierScalarLeaf>, // All fields of the record in declaration order; fails closed if any field is erased or non-scalar.
    pub size: u64, // Complete record storage size in bytes, including trailing padding.
}

impl ByteCarrierLayout {
    /// A record occupies its complete layout, including padding after its last field.
    pub fn fits_at(&self, offset: u64, byte_extent: u64) -> bool {
        offset
            .checked_add(self.size)
            .is_some_and(|end| end <= byte_extent)
    }
}

fn leaf_scalar_carriers(field: &StructuralFieldDeclaration) -> Option<(u64, ScalarType)> {
    match &field.field_type {
        StructuralFieldType::Scalar(ScalarType::Integer(integer)) => {
            let bits = integer.bits()?;
            (bits % 8 == 0).then(|| (u64::from(bits / 8), ScalarType::Integer(*integer)))
        }
        StructuralFieldType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )) => Some((
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )),
        StructuralFieldType::BoundedInteger(bounds) => {
            let integer = bounds.integer_type();
            let bits = integer.bits()?;
            (bits % 8 == 0).then(|| (u64::from(bits / 8), ScalarType::Integer(integer)))
        }
        _ => None,
    }
}

pub fn byte_carrier_scalar_layout<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
) -> Option<ByteCarrierLayout> {
    let declaration = types.unique(root)?;
    let fields = declaration.shape.record_fields()?;
    let size = crate::reference_storage_size(types.clone(), root)?;
    let mut leaves = Vec::with_capacity(fields.len());
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let (_, scalar_type) = leaf_scalar_carriers(field)?;
        let projection = crate::reference_storage_projection(
            types.clone(),
            root,
            &[terminal_psi::StructuralPathSegment::Field(field.identity)],
        )?;
        if projection.logical_scalar != scalar_type || projection.stored_scalar != scalar_type {
            return None;
        }
        leaves.push(ByteCarrierScalarLeaf {
            field: field.id,
            offset: projection.byte_offset,
            scalar_type,
        });
    }
    Some(ByteCarrierLayout { leaves, size })
}
