// Resolves region leaf projections and builds `AccessorScalarBoundaryDemand` records (offset, width, observation, value) for sealed accessor boundaries.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{BoundaryMachineId, StructuralTypeId};
use terminal_psi::{
    AccessorValue, BoundaryMachineDeclaration, StructuralAccess, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalAccessViewPlan, TerminalAccessorKind, TerminalIdentityTable,
};

pub use terminal_psi::AccessorScalarBoundaryDemand;

fn unique_structural_type(
    declarations: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    exactly_one(declarations.iter(), |declaration| declaration.id == id)
}

fn leaf_fits(offset: u64, width: u64, extent: u64) -> bool {
    offset.checked_add(width).is_some_and(|end| end <= extent)
}

pub fn access_region_projection(
    declarations: &[StructuralTypeDeclaration],
    plan: &TerminalAccessViewPlan,
    field: &terminal_psi::TerminalAccessFieldPlan,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<crate::ReferenceStorageProjection, String> {
    let entry = plan
        .placement
        .access()
        .plan()
        .entries()
        .get(field.access_slot as usize)
        .ok_or_else(|| "placed region has no exact parent field".to_owned())?;
    let region = plan
        .placement
        .access()
        .field_region(entry.key())
        .ok_or_else(|| "placed projection requires a repeated parent region".to_owned())?;
    let type_index =
        crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(declarations);
    let schema = type_index
        .find(plan.schema)
        .ok_or_else(|| "placed projection lost its schema".to_owned())?;
    let StructuralTypeShape::Record { fields, .. } = &schema.shape else {
        return Err("placed projection schema is not a record".to_owned());
    };
    let source = exactly_one(fields.iter(), |row| {
        row.identity == field.schema_field && !row.relevance.is_erased()
    })
    .and_then(|row| row.field_type.as_structural())
    .ok_or_else(|| "placed region has no unique structural source field".to_owned())?;
    let mut projection = crate::reference_storage_projection(&type_index, source, path)
        .ok_or_else(|| "placed region path does not select one bounded scalar leaf".to_owned())?;
    let width = u64::from(
        crate::reference_storage_byte_width(projection.stored_scalar)
            .ok_or_else(|| "placed region leaf has no fixed storage width".to_owned())?,
    );
    if projection.logical_scalar != projection.stored_scalar
        || width * 8 != u64::from(region.transfer_width_bits())
        || !leaf_fits(projection.byte_offset, width, region.byte_length())
    {
        return Err(
            "placed region leaf exceeds its admitted parent or changes its codec".to_owned(),
        );
    }
    projection.byte_offset = region
        .byte_offset()
        .checked_add(projection.byte_offset)
        .ok_or_else(|| "placed region leaf displacement overflows".to_owned())?;
    if let Some(extent) = plan.placement.layout().size
        && !leaf_fits(projection.byte_offset, width, extent)
    {
        return Err("placed region leaf exceeds its placement extent".to_owned());
    }
    Ok(projection)
}

pub fn accessor_scalar_boundary_demand(
    declarations: &[StructuralTypeDeclaration],
    identities: &TerminalIdentityTable,
    plans: &[TerminalAccessViewPlan],
    boundaries: &[BoundaryMachineDeclaration],
    boundary: BoundaryMachineId,
) -> Result<AccessorScalarBoundaryDemand, String> {
    crate::validate_access_view_catalog(declarations, identities, plans, boundaries)
        .map_err(|reason| format!("placed scalar catalog is malformed: {reason:?}"))?;
    let mut matches = plans.iter().flat_map(|plan| {
        plan.fields.iter().flat_map(move |field| {
            field.operations.iter().filter_map(move |operation| {
                (operation.boundary == boundary).then_some((plan, field, operation.kind))
            })
        })
    });
    let (Some((plan, field, operation)), None) = (matches.next(), matches.next()) else {
        return Err("placed scalar boundary has no unique sealed operation".to_owned());
    };
    let schema = unique_structural_type(declarations, plan.schema)
        .ok_or_else(|| "placed scalar schema is missing".to_owned())?;
    let StructuralTypeShape::Record { fields, .. } = &schema.shape else {
        return Err("placed scalar source schema is not a record".to_owned());
    };
    let source_field = exactly_one(fields.iter(), |row| {
        row.identity == field.schema_field && !row.relevance.is_erased()
    })
    .ok_or_else(|| "placed scalar field is missing".to_owned())?;
    let (value_leaf, accessor_leaf) = crate::access::access_view_plans::access_field_leaf(
        declarations,
        &source_field.field_type,
        field.accessor,
    )
    .map_err(|reason| format!("placed scalar projection is malformed: {reason:?}"))?;
    let value = if let Some(scalar) = value_leaf.scalar_type() {
        AccessorValue::Scalar(scalar)
    } else {
        let id = value_leaf
            .as_structural()
            .ok_or_else(|| "placed field has no exact value carrier".to_owned())?;
        let value_type = unique_structural_type(declarations, id)
            .ok_or_else(|| "placed field lost its structural value".to_owned())?;
        if operation == TerminalAccessorKind::Read && !value_type.is_copyable() {
            return Err("placed read cannot copy a non-copyable resident".to_owned());
        }
        AccessorValue::Structural(id)
    };
    let access = if operation == TerminalAccessorKind::Read {
        StructuralAccess::SharedBorrow
    } else {
        StructuralAccess::MutableBorrow
    };
    let entry = plan
        .placement
        .access()
        .plan()
        .entries()
        .get(field.access_slot as usize)
        .ok_or_else(|| "placed scalar access slot is missing".to_owned())?;
    let (byte_offset, transfer_width_bits, observation) = match (
        plan.placement.access().field_descriptor(entry.key()),
        plan.placement.access().field_region(entry.key()),
    ) {
        (Some(descriptor), None) => (
            descriptor.container_byte_offset(),
            descriptor.transfer_width_bits(),
            descriptor.observation(),
        ),
        (None, Some(region)) => (
            region.byte_offset(),
            region.transfer_width_bits(),
            region.observation(),
        ),
        _ => return Err("placed scalar field is inaccessible".to_owned()),
    };
    let extent = plan
        .placement
        .layout()
        .size
        .ok_or_else(|| "placed scalar placement has no complete extent".to_owned())?;
    Ok(AccessorScalarBoundaryDemand {
        boundary,
        carrier: plan.carrier,
        schema: plan.schema,
        accessor: accessor_leaf,
        view_field: field.view_field,
        access_slot: field.access_slot,
        placement_commitment: plan.placement.content_interpretation().commitment(),
        operation,
        access,
        value,
        byte_offset,
        transfer_width_bits,
        placement_byte_extent: extent,
        observation,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{StructuralMultiplicity, StructuralRecordStorage, TerminalIdentityIndex};

    #[test]
    fn leaf_must_fit_in_full_without_wrapping() {
        assert!(leaf_fits(4, 4, 8));
        assert!(!leaf_fits(5, 4, 8));
        assert!(!leaf_fits(u64::MAX, 1, u64::MAX));
    }

    fn record_decl(id: u64) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn unique_structural_type_rejects_duplicate_ids() {
        let id = StructuralTypeId::new(1).unwrap();
        let declaration = record_decl(1);
        assert!(unique_structural_type(std::slice::from_ref(&declaration), id).is_some());
        assert!(unique_structural_type(&[declaration.clone(), declaration], id).is_none());
    }
}
