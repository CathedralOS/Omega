// Validates `EstablishZeroedStructural` rows and flattens their zeroed leaves
// into concrete `(byte_offset, byte_width)` store pairs.

use crate::instruction_selection::structural_inputs::structural_reference_input::{
    case_layout, primitive_geometry, projected_byte_field, runtime_projection, scalar_shape,
};
use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{
    IntegerSign, IntegerType, ScalarType, StructuralCaseId, StructuralFieldId,
};
use terminal_psi::{StructuralOperationResult, StructuralPathSegment, StructuralTypeDeclaration};

pub(crate) fn home<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: Option<&'a legalized_operations::LegalizedScalarInstructionKind>,
    scalar_result: Option<legalized_operations::LegalizedValueDefinition>,
) -> Option<(&'a StructuralOperationResult, ValueShape)> {
    let LegalizedScalarInstructionKind::EstablishZeroedStructural { result, shape } = kind? else {
        return None;
    };
    let declarations = source.geometry();
    if scalar_result.is_some()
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
            // @Incomplete: Typed immutable sequences retain real backing in
            // Psi; native descriptor initialization still needs its ordinary
            // layout owner, so we fail closed here.
            terminal_semantics::ZeroedStructuralLeaf::EmptyView { .. } => return None,
            terminal_semantics::ZeroedStructuralLeaf::CaseField {
                path,
                case,
                field,
                scalar_type,
            } => {
                let (carrier, base, elements) =
                    runtime_projection(result.structural_type, path, declarations)?;
                let carrier_declaration = declarations.declaration(carrier).ok()?;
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
                if *length == 0 {
                    continue;
                }
                let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).ok()?);
                stores.reserve(usize::try_from(*length).ok()?);
                let mut element = Vec::with_capacity(path.len() + 1);
                element.extend_from_slice(path);
                element.push(StructuralPathSegment::FixedIndex(0));
                let last_slot = element.len() - 1;
                for index in (0..*length).rev() {
                    element[last_slot] = StructuralPathSegment::FixedIndex(index);
                    let (offset, width, elements) =
                        primitive_geometry(result.structural_type, &element, byte, declarations)?;
                    if !elements.is_empty() {
                        return None;
                    }
                    stores.push((offset, u8::try_from(width).ok()?));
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
                let carrier_declaration = declarations.declaration(carrier).ok()?;
                let (zero, tag_type) = carrier_declaration.shape.zero_case()?;
                if zero.id != *case || tag_type != *scalar_type || !elements.is_empty() {
                    return None;
                }
                let layout = case_layout(carrier, declarations)?;
                let offset = base.checked_add(layout.tag_byte_offset)?;
                for (start, width) in crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::tag_storage::chunks(layout.tag_shape.byte_size).ok()? {
                    stores.push((offset.checked_add(start)?, u8::try_from(width).ok()?));
                }
                continue;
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
    let cases = carrier.shape.sum_cases()?;
    let ordinal = terminal_psi::structural_case_position(cases, case)?;
    let layout = case_layout(carrier.id, declarations)?;
    // Zero-filling a sum only selects this case when its physical tag selector
    // is zero.
    if layout.case_selector(ordinal)? != 0 {
        return None;
    }
    let (position, declaration) = cases
        .get(ordinal)?
        .fields
        .iter()
        .filter(|candidate| !candidate.relevance.is_erased())
        .enumerate()
        .find(|(_, candidate)| candidate.id == field)?;
    if declaration.field_type.scalar_type() != Some(scalar_type) {
        return None;
    }
    let packed = *layout.cases.get(ordinal)?.fields.get(position)?;
    let shape = scalar_shape(scalar_type)?;
    if packed.shape != shape {
        return None;
    }
    Some((packed.byte_offset, u8::try_from(shape.byte_size).ok()?))
}
