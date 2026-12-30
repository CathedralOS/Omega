// Computes element shapes, strided byte offsets, and live lengths for
// `EstablishStructuralArray` rows.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind;
use terminal_psi::{StructuralAccess, StructuralTypeShape};

pub(crate) struct Elements {
    pub element_shape: ValueShape, // ABI shape of each element; stride rounds `byte_size` up to `alignment`.
    pub offsets: Vec<u32>,         // Byte offset of each element from the aggregate home base.
    pub live_length: Option<u64>, // `Some(count)` for owned `ElementView` sequences; `None` for fixed arrays.
}

pub(crate) fn elements(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
) -> Option<Elements> {
    let LegalizedScalarInstructionKind::EstablishStructuralArray {
        result,
        elements,
        shape,
    } = row.payload()
    else {
        return None;
    };
    source.structural.as_ref()?;
    let types = source.geometry();
    let declaration = types.declaration(result.structural_type).ok()?;
    let count = u64::try_from(elements.len()).ok()?;
    let (element, length, base, live_length) = match declaration.shape {
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => (element, length, 0, None),
        StructuralTypeShape::ElementView {
            element,
            access: None,
        } => {
            let layout = types.owned_sequence(result.structural_type).ok()?;
            if count > layout.capacity {
                return None;
            }
            (element, count, layout.elements_offset, Some(count))
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return None,
    };
    let geometry =
        crate::instruction_selection::structural_inputs::structural_reference_input::shape;
    if row.result.is_some() || count != length || geometry(result.structural_type, types)? != *shape
    {
        return None;
    }
    let element_shape = geometry(element, types)?;
    let alignment = u32::from(element_shape.alignment);
    let stride = element_shape
        .byte_size
        .checked_add(alignment.checked_sub(1)?)?
        / alignment
        * alignment;
    let mut offsets = Vec::with_capacity(elements.len());
    for (ordinal, argument) in elements.iter().enumerate() {
        // Reject borrowed arguments and self-referential writes into the
        // destination place before computing the element offset.
        if argument.access != StructuralAccess::Owned || argument.place == result.place {
            return None;
        }
        if crate::instruction_selection::selection::record_input::structural_operand_shape(
            source,
            result,
            argument,
            &terminal_psi::StructuralFieldType::Structural(element),
        )? != element_shape
        {
            return None;
        }
        offsets.push(base.checked_add(u32::try_from(ordinal).ok()?.checked_mul(stride)?)?);
    }
    Some(Elements {
        element_shape,
        offsets,
        live_length,
    })
}
