use crate::instruction_selection::structural_inputs::structural_reference_input::{
    case_layout, primitive_geometry, projected_byte_field, runtime_projection, scalar_shape,
};
use calling_conventions::ValueShape;
use legalized_operations::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use semantic_vocabulary::{
    IntegerSign, IntegerType, ScalarType, StructuralCaseId, StructuralFieldId,
};
use terminal_psi::{
    StructuralOperationResult, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, find_structural_type,
};

pub(crate) fn home<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &'a LegalizedScalarInstruction,
) -> Option<(&'a StructuralOperationResult, ValueShape)> {
    let LegalizedScalarInstructionKind::EstablishZeroedStructural { result, shape } = &row.kind
    else {
        return None;
    };
    let declarations = source.geometry();
    if row.result.is_some()
        || !matches!(
            result.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        || !result.claims.is_empty()
        || crate::instruction_selection::structural_inputs::shape(
            result.structural_type,
            declarations,
        )? != *shape
        || !terminal_semantics::zeroed_structural_shape(declarations.iter(), result.structural_type)
    {
        return None;
    }
    Some((result, *shape))
}

pub(crate) fn storage(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    result: &StructuralOperationResult,
) -> Option<Vec<(u32, u8)>> {
    let declarations = source.geometry();
    let leaves =
        terminal_semantics::zeroed_structural_leaves(declarations.iter(), result.structural_type)?;
    let mut stores = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let (offset, width, elements) = match &leaf {
            terminal_semantics::ZeroedStructuralLeaf::RecordField {
                path,
                field,
                scalar_type,
            } => {
                crate::instruction_selection::structural_inputs::structural_reference_input::store(
                    result.structural_type,
                    path,
                    *field,
                    *scalar_type,
                    declarations,
                )?
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyView {
                path,
                field: Some(field),
                carrier,
            } if carrier.byte_sequence_carrier().is_some() => {
                let geometry =
                    projected_byte_field(result.structural_type, path, *field, declarations)?;
                if !geometry.pointer_slots.is_empty() || !geometry.elements.is_empty() {
                    return None;
                }
                if let Some(pointer) = geometry.descriptor_offset {
                    stores.push((pointer, 8));
                }
                (geometry.length_offset, 8, geometry.elements)
            }
            // Typed immutable sequences retain real backing in Psi. Native
            // descriptor initialization still needs its ordinary layout owner.
            terminal_semantics::ZeroedStructuralLeaf::EmptyView { .. } => return None,
            terminal_semantics::ZeroedStructuralLeaf::CaseField {
                path,
                case,
                field,
                scalar_type,
            } => {
                let (carrier, base, elements) =
                    runtime_projection(result.structural_type, path, declarations)?;
                let carrier_declaration = find_structural_type(declarations, carrier)?;
                let (field_offset, field_width) = case_payload_geometry(
                    carrier_declaration,
                    *case,
                    *field,
                    *scalar_type,
                    declarations,
                )?;
                (
                    base.checked_add(field_offset)?,
                    u32::from(field_width),
                    elements,
                )
            }
            terminal_semantics::ZeroedStructuralLeaf::ArrayScalar { path, scalar_type } => {
                primitive_geometry(result.structural_type, path, *scalar_type, declarations)?
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyScalarArray { .. } => {
                continue;
            }
            terminal_semantics::ZeroedStructuralLeaf::ByteArray { path, length } => {
                let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).ok()?);
                let mut first = path.clone();
                first.push(StructuralPathSegment::FixedIndex(0));
                let (base, width, elements) =
                    primitive_geometry(result.structural_type, &first, byte, declarations)?;
                if width != 1 || !elements.is_empty() {
                    return None;
                }
                let length = u32::try_from(*length).ok()?;
                for (offset, width) in
                    crate::instruction_selection::selection::extent_copy::packed_chunks(length)
                {
                    stores.push((base.checked_add(offset)?, width));
                }
                continue;
            }
            terminal_semantics::ZeroedStructuralLeaf::SumSelection {
                path,
                structural_type,
                case,
                scalar_type,
            } => {
                let (carrier, base, elements) =
                    runtime_projection(result.structural_type, path, declarations)?;
                if carrier != *structural_type {
                    return None;
                }
                let carrier_declaration = find_structural_type(declarations, carrier)?;
                let (StructuralTypeShape::Sum { cases } | StructuralTypeShape::Mixed { cases, .. }) =
                    &carrier_declaration.shape
                else {
                    return None;
                };
                if cases.first().map(|first| first.id) != Some(*case) {
                    return None;
                }
                let layout = case_layout(carrier, declarations)?;
                if layout.discriminant == calling_conventions::SumDiscriminantEncoding::Tagged
                    && scalar_shape(*scalar_type)? != layout.tag_shape
                {
                    return None;
                }
                (
                    base.checked_add(layout.tag_byte_offset)?,
                    layout.tag_shape.byte_size,
                    elements,
                )
            }
        };
        if !elements.is_empty() {
            return None;
        }
        stores.push((offset, u8::try_from(width).ok()?));
    }
    Some(stores)
}

fn case_payload_geometry(
    carrier: &StructuralTypeDeclaration,
    case: StructuralCaseId,
    field: StructuralFieldId,
    scalar_type: ScalarType,
    declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
) -> Option<(u32, u8)> {
    let (StructuralTypeShape::Sum { cases } | StructuralTypeShape::Mixed { cases, .. }) =
        &carrier.shape
    else {
        return None;
    };
    let first = cases.first()?;
    if first.id != case {
        return None;
    }
    let (position, declaration) = first
        .fields
        .iter()
        .filter(|candidate| !candidate.relevance.is_erased())
        .enumerate()
        .find(|(_, candidate)| candidate.id == field)?;
    if declaration.field_type.scalar_type() != Some(scalar_type) {
        return None;
    }
    let packed = *case_layout(carrier.id, declarations)?
        .cases
        .first()?
        .fields
        .get(position)?;
    let shape = scalar_shape(scalar_type)?;
    if packed.shape != shape {
        return None;
    }
    Some((packed.byte_offset, u8::try_from(shape.byte_size).ok()?))
}
