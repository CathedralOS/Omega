// Resolve byte offsets and sizes for static atomic cells, sum-case scalar fields, and direct record/mixed scalar fields.

use super::LoweringError;
use super::structural_sum_layout;
use crate::target_lowering::structural_type_lookup::StructuralLayoutsDeclarations;
use calling_conventions::terminal_layout::StructuralLayouts;
use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::{StructuralFieldType, StructuralTypeShape};

pub(crate) fn static_atomic_geometry(
    root: StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
    expected: ScalarType,
    declarations: &StructuralLayouts<'_>,
) -> Result<(u32, u32, Vec<super::RuntimeIndex>), LoweringError> {
    let invalid = || LoweringError::UnknownStructuralType(root);
    let cell = terminal_semantics::atomic_cell_type(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
    )
    .filter(|cell| cell.scalar_type() == expected)
    .ok_or_else(invalid)?;
    if cell.is_compare_exchange_only()
        && declarations.shape(root).map_err(|_| invalid())?.alignment < 16
    {
        return Err(invalid());
    }
    if let Some((terminal_psi::StructuralPathSegment::Field(_), prefix)) = path.split_last() {
        let field = terminal_semantics::runtime_structural_field(
            StructuralLayoutsDeclarations::new(declarations),
            root,
            path,
        )
        .ok_or_else(invalid)?;
        if field.field_type.scalar_type() != Some(expected)
            || matches!(
                field.storage.as_ref(),
                Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
            )
        {
            return Err(invalid());
        }
        let (carrier_prefix, selected_case) = match prefix.split_last() {
            Some((terminal_psi::StructuralPathSegment::Case(case), rest)) => (rest, Some(*case)),
            _ => (prefix, None),
        };
        let (carrier, _, offset, indices) =
            super::runtime_projection(root, carrier_prefix, declarations)?;
        let (displacement, bytes) = if let Some(case) = selected_case {
            let Some(cases) = declarations
                .get(carrier)
                .ok_or_else(invalid)?
                .shape
                .sum_cases()
            else {
                return Err(invalid());
            };
            let case_position = cases
                .iter()
                .position(|candidate| candidate.id == case)
                .ok_or_else(invalid)?;
            let field_position = cases[case_position]
                .fields
                .iter()
                .filter(|candidate| !candidate.relevance.is_erased())
                .position(|candidate| candidate.id == field.id)
                .ok_or_else(invalid)?;
            let layout = super::structural_sum_layout(carrier, declarations)?;
            let placed = layout.cases[case_position].fields[field_position];
            (placed.byte_offset, placed.shape.byte_size)
        } else {
            direct_scalar_field_geometry(carrier, field.id, expected, declarations)?
        };
        return Ok((
            offset.checked_add(displacement).ok_or_else(invalid)?,
            bytes,
            indices,
        ));
    }
    let (selected, shape, offset, indexes) = super::runtime_projection(root, path, declarations)?;
    if !matches!(declarations.get(selected).map(|row| &row.shape),
        Some(StructuralTypeShape::AtomicCell(cell)) if cell.scalar_type() == expected)
    {
        return Err(invalid());
    }
    Ok((offset, shape.byte_size, indexes))
}

pub(crate) fn static_field_geometry(
    root: StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
    field: StructuralFieldId,
    expected: ScalarType,
    declarations: &StructuralLayouts<'_>,
) -> Result<(u32, u32), LoweringError> {
    let invalid = || LoweringError::UnknownStructuralType(root);
    let (_, declaration) = terminal_semantics::static_field_projection(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
        field,
    )
    .ok_or_else(invalid)?;
    if declaration.field_type.scalar_type() != Some(expected)
        || matches!(
            declaration.storage.as_ref(),
            Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
        )
    {
        return Err(invalid());
    }
    let (prefix, selected_case) = match path.split_last() {
        Some((terminal_psi::StructuralPathSegment::Case(case), prefix)) => (prefix, Some(*case)),
        _ => (path, None),
    };
    let (carrier, _, offset, indices) = super::runtime_projection(root, prefix, declarations)?;
    if !indices.is_empty() {
        return Err(invalid());
    }
    let (displacement, bytes) = if let Some(case) = selected_case {
        let Some(cases) = declarations
            .get(carrier)
            .ok_or_else(invalid)?
            .shape
            .sum_cases()
        else {
            return Err(invalid());
        };
        let case_position = cases
            .iter()
            .position(|candidate| candidate.id == case)
            .ok_or_else(invalid)?;
        let field_position = cases[case_position]
            .fields
            .iter()
            .filter(|candidate| !candidate.relevance.is_erased())
            .position(|candidate| candidate.id == field)
            .ok_or_else(invalid)?;
        let layout = super::structural_sum_layout(carrier, declarations)?;
        let placed = layout.cases[case_position].fields[field_position];
        (placed.byte_offset, placed.shape.byte_size)
    } else {
        direct_scalar_field_geometry(carrier, field, expected, declarations)?
    };
    Ok((offset.checked_add(displacement).ok_or_else(invalid)?, bytes))
}
pub(crate) fn direct_scalar_field_offset(
    structural_type: StructuralTypeId,
    field: StructuralFieldId,
    expected_type: ScalarType,
    declarations: &StructuralLayouts<'_>,
) -> Result<u32, LoweringError> {
    direct_scalar_field_geometry_with_policy(
        structural_type,
        field,
        expected_type,
        declarations,
        false,
    )
    .map(|(offset, _)| offset)
}

pub(crate) fn direct_scalar_field_geometry(
    structural_type: StructuralTypeId,
    field: StructuralFieldId,
    expected_type: ScalarType,
    declarations: &StructuralLayouts<'_>,
) -> Result<(u32, u32), LoweringError> {
    direct_scalar_field_geometry_with_policy(
        structural_type,
        field,
        expected_type,
        declarations,
        true,
    )
}

fn direct_scalar_field_geometry_with_policy(
    structural_type: StructuralTypeId,
    field: StructuralFieldId,
    expected_type: ScalarType,
    declarations: &StructuralLayouts<'_>,
    allow_fragmented: bool,
) -> Result<(u32, u32), LoweringError> {
    let declaration = declarations
        .get(structural_type)
        .copied()
        .ok_or(LoweringError::UnknownStructuralType(structural_type))?;
    if let StructuralTypeShape::Mixed { fields, .. }
    | StructuralTypeShape::TargetSum { fields, .. } = &declaration.shape
    {
        let (position, candidate) = fields
            .iter()
            .filter(|candidate| !candidate.relevance.is_erased())
            .enumerate()
            .find(|(_, candidate)| candidate.id == field)
            .ok_or(LoweringError::UnknownStructuralType(structural_type))?;
        if (!allow_fragmented
            && matches!(declaration.shape, StructuralTypeShape::Mixed { .. })
            && matches!(
                candidate.storage.as_ref(),
                Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
            ))
            || candidate.field_type.scalar_type() != Some(expected_type)
        {
            return Err(LoweringError::UnknownStructuralType(structural_type));
        }
        return structural_sum_layout(structural_type, declarations)?
            .common_fields
            .get(position)
            .map(|common| (common.byte_offset, common.shape.byte_size))
            .ok_or(LoweringError::UnknownStructuralType(structural_type));
    }
    let Some(fields) = declaration.shape.record_fields() else {
        return Err(LoweringError::UnknownStructuralType(structural_type));
    };
    let mut offset = 0_u32;
    for candidate in fields
        .iter()
        .filter(|candidate| !candidate.relevance.is_erased())
    {
        if matches!(candidate.field_type, StructuralFieldType::Erased { .. }) {
            continue;
        }
        if candidate.storage.is_some() && candidate.id != field {
            continue;
        }
        if candidate.id == field
            && let Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(fragments)) =
                candidate.storage.as_ref()
        {
            if !allow_fragmented
                || matches!(
                    candidate.field_type,
                    StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
                )
                || candidate.field_type.scalar_type() != Some(expected_type)
            {
                return Err(LoweringError::UnknownStructuralType(structural_type));
            }
            let (start, width) = fragments
                .byte_envelope()
                .ok_or(LoweringError::UnknownStructuralType(structural_type))?;
            return Ok((
                u32::try_from(start)
                    .map_err(|_| LoweringError::StructuralTypeTooLarge(structural_type))?,
                u32::try_from(width)
                    .map_err(|_| LoweringError::StructuralTypeTooLarge(structural_type))?,
            ));
        }
        let shape =
            super::structural_field_storage_shape(candidate, structural_type, declarations)?;
        offset =
            super::structural_field_offset(candidate, offset, shape.alignment, structural_type)?;
        if candidate.id == field {
            return (candidate.field_type.scalar_type() == Some(expected_type))
                .then_some((offset, shape.byte_size))
                .ok_or(LoweringError::UnknownStructuralType(structural_type));
        }
        offset = offset
            .checked_add(shape.byte_size)
            .ok_or(LoweringError::StructuralTypeTooLarge(structural_type))?;
    }
    Err(LoweringError::UnknownStructuralType(structural_type))
}
