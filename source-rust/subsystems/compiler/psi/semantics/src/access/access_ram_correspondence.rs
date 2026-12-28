// Checks that a placed access view's fields, regions, scalar encodings, and resource profile correspond to its ordinary RAM record schema.

use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use access_admission::validate_access_resources;
use access_admission::validate_resource_profile;
use access_vocabulary::AtomicCapability;
use access_vocabulary::BoundaryReach;
use access_vocabulary::ExternalCapability;
use access_vocabulary::ObservationModel;
use access_vocabulary::PeerWritability;
use access_vocabulary::ResourceProfile;
use access_vocabulary::ResourceRegion;
use access_vocabulary::StableCapability;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralAccess, StructuralPathSegment, StructuralTypeShape, TerminalModule};

pub fn access_reference_correspondence(
    module: &TerminalModule,
    source_schema: StructuralTypeId,
    result_reference: StructuralTypeId,
    source_access: StructuralAccess,
) -> Result<AccessRamCorrespondence, String> {
    let Some(StructuralTypeShape::Reference { referent, access }) = module
        .structural_type(result_reference)
        .map(|row| &row.shape)
    else {
        return Err("placed establishment requires an ordinary reference descriptor".to_owned());
    };
    if !matches!(
        source_access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) || !matches!(
        access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) || !access.admits(source_access)
    {
        return Err("placed establishment cannot acquire access from its result type".to_owned());
    }
    access_ram_correspondence(module, *referent, source_schema)
}

pub use terminal_psi::{AccessRamCorrespondence, AccessRamFieldCorrespondence};

pub(crate) fn access_ram_correspondence(
    module: &TerminalModule,
    carrier: StructuralTypeId,
    source_schema: StructuralTypeId,
) -> Result<AccessRamCorrespondence, String> {
    crate::validate_access_view_plans(module).map_err(|reason| {
        format!("RAM interpretation has an invalid placement catalog: {reason:?}")
    })?;
    let mut plans = module
        .access
        .access_view_plans
        .iter()
        .filter(|plan| plan.carrier == carrier);
    let (Some(plan), None) = (plans.next(), plans.next()) else {
        return Err("RAM interpretation requires one exact retained placement".to_owned());
    };
    access_ram_plan_correspondence(
        &module.types.structural_types,
        &module.access.access_view_plans,
        plan,
        source_schema,
    )
}

#[derive(Debug, PartialEq, Eq)]
enum RegionResident {
    Scalar,
    Structural(StructuralTypeId),
}

// Each nonempty array contributes one first-element projection. Visiting
// more declarations than the catalog contains would repeat an array.
fn resolve_region_resident(
    types: &StructuralTypeIndex<'_>,
    mut current: StructuralTypeId,
    observation: ObservationModel,
) -> Option<(usize, RegionResident)> {
    for depth in 0..types.len() {
        match &types.find(current)?.shape {
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } if *length != 0 => current = *element,
            StructuralTypeShape::PrimitiveScalar(_) => {
                return Some((depth, RegionResident::Scalar));
            }
            StructuralTypeShape::Record { .. } | StructuralTypeShape::Sum { .. }
                if observation == ObservationModel::Stable =>
            {
                return Some((depth, RegionResident::Structural(current)));
            }
            _ => return None,
        }
    }
    None
}

pub fn access_ram_plan_correspondence(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    plans: &[terminal_psi::TerminalAccessViewPlan],
    plan: &terminal_psi::TerminalAccessViewPlan,
    source_schema: StructuralTypeId,
) -> Result<AccessRamCorrespondence, String> {
    validate_ram_source(declarations, plans, plan, source_schema)?;
    let type_index = StructuralTypeIndex::new(declarations);
    let mut fields = Vec::with_capacity(plan.fields.len());
    let (source_byte_length, required_base) =
        check_ram_placement(&type_index, plan, |field| fields.push(field))?;
    Ok(AccessRamCorrespondence {
        schema: source_schema,
        carrier: plan.carrier,
        source_byte_length,
        required_base,
        fields,
    })
}

pub(crate) fn validate_access_ram_plan_correspondence(
    type_index: &StructuralTypeIndex<'_>,
    plans: &[terminal_psi::TerminalAccessViewPlan],
    plan: &terminal_psi::TerminalAccessViewPlan,
    source_schema: StructuralTypeId,
) -> Result<(), String> {
    validate_ram_source(type_index.types(), plans, plan, source_schema)?;
    check_ram_placement(type_index, plan, |_| ())?;
    Ok(())
}

fn validate_ram_source(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    plans: &[terminal_psi::TerminalAccessViewPlan],
    plan: &terminal_psi::TerminalAccessViewPlan,
    source_schema: StructuralTypeId,
) -> Result<(), String> {
    if plan.schema != source_schema
        || crate::contains_access_carrier_in_catalog(declarations, plans, source_schema)
    {
        return Err("RAM interpretation must retain its ordinary source schema".to_owned());
    }
    Ok(())
}

fn check_ram_placement(
    type_index: &StructuralTypeIndex<'_>,
    plan: &terminal_psi::TerminalAccessViewPlan,
    mut emit_field: impl FnMut(AccessRamFieldCorrespondence),
) -> Result<(u64, access_admission::BaseCongruence), String> {
    let source_schema = plan.schema;
    let mut geometry = crate::ReferenceStorageGeometry::new(type_index, |application| {
        Err(crate::StorageGeometryError::UnresolvedExtent(application))
    });
    let (source_byte_length, _) = geometry
        .layout(source_schema)
        .ok()
        .ok_or_else(|| "RAM source has no complete contiguous declared storage".to_owned())?;
    let StructuralTypeShape::Record {
        fields: schema_fields,
        ..
    } = &type_index
        .find(source_schema)
        .ok_or_else(|| "RAM source schema is missing".to_owned())?
        .shape
    else {
        return Err("RAM interpretation requires its exact record schema".to_owned());
    };
    for field in &plan.fields {
        let access = plan
            .placement
            .access()
            .plan()
            .entries()
            .get(field.access_slot as usize)
            .filter(|entry| entry.key().slot() == field.access_slot)
            .ok_or_else(|| "RAM interpretation lost its exact access slot".to_owned())?;
        if access.access() == &access_vocabulary::FieldAccess::Inaccessible {
            continue;
        }
        let mut selected = schema_fields.iter().filter(|candidate| {
            candidate.identity == field.schema_field && !candidate.relevance.is_erased()
        });
        let (Some(source_field), None) = (selected.next(), selected.next()) else {
            return Err("RAM interpretation lost its unique source field".to_owned());
        };
        let field_path = [StructuralPathSegment::Field(source_field.identity)];
        let source_region = geometry.region(source_schema, &field_path);
        let source = if let Some(region) = plan.placement.access().field_region(access.key()) {
            let source_region = source_region
                .ok_or_else(|| "RAM array source has no complete storage region".to_owned())?;
            if source_region.byte_offset != region.byte_offset()
                || source_region.byte_length != region.byte_length()
            {
                return Err(
                    "RAM placement region differs from its initialized source array".to_owned(),
                );
            }
            let child = source_field
                .field_type
                .as_structural()
                .ok_or_else(|| "RAM region source is not structural".to_owned())?;
            let (depth, resident) =
                resolve_region_resident(type_index, child, region.observation())
                    .ok_or_else(|| "RAM region has no supported resident value".to_owned())?;
            let leaf = if depth == 0 {
                Some(source_region)
            } else {
                let first_elements =
                    std::iter::repeat_n(&StructuralPathSegment::FixedIndex(0), depth);
                geometry.region_from_steps(source_schema, field_path.iter().chain(first_elements))
            };
            if let RegionResident::Structural(resident_type) = resident {
                let leaf = leaf.ok_or_else(|| {
                    "RAM resident has no contiguous structural storage".to_owned()
                })?;
                let (size, _) = geometry
                    .layout(resident_type)
                    .map_err(|_| "RAM resident has no complete structural value".to_owned())?;
                if leaf.byte_length != size {
                    return Err("RAM placement changes the resident's representation".to_owned());
                }
                emit_field(AccessRamFieldCorrespondence {
                    access_slot: field.access_slot,
                    source_field: source_field.id,
                    byte_offset: leaf.byte_offset,
                    transfer_width_bits: region.transfer_width_bits(),
                    codec: terminal_psi::AccessRamFieldCodec::Structural(resident_type),
                });
                continue;
            }
            leaf
        } else {
            source_region
        };
        let source = source.and_then(|region| region.scalar).ok_or_else(|| {
            "RAM source field has no complete scalar storage projection".to_owned()
        })?;
        let source_width = u16::from(
            crate::reference_storage_byte_width(source.stored_scalar)
                .ok_or_else(|| "RAM source scalar has no fixed byte width".to_owned())?,
        )
        .checked_mul(8)
        .ok_or_else(|| "RAM source scalar width overflows".to_owned())?;
        if let Some(descriptor) = plan.placement.access().field_descriptor(access.key()) {
            let [fragment] = descriptor.logical_extent().fragments() else {
                return Err(
                    "RAM interpretation must preserve one complete source scalar encoding"
                        .to_owned(),
                );
            };
            if descriptor.container_byte_offset() != source.byte_offset
                || descriptor.transfer_width_bits() != source_width
                || fragment.layout_bit_offset()
                    != source
                        .byte_offset
                        .checked_mul(8)
                        .ok_or_else(|| "RAM source field bit offset overflows".to_owned())?
                || fragment.source_bit_offset() != 0
                || fragment.width_bits() != u64::from(source_width)
            {
                return Err(
                    "RAM placement transfer differs from the initialized source field encoding"
                        .to_owned(),
                );
            }
        }
        emit_field(AccessRamFieldCorrespondence {
            access_slot: field.access_slot,
            source_field: source_field.id,
            byte_offset: source.byte_offset,
            transfer_width_bits: source_width,
            codec: terminal_psi::AccessRamFieldCodec::Scalar {
                logical: source.logical_scalar,
                stored: source.stored_scalar,
            },
        });
    }
    let profile = validate_resource_profile(
        ResourceProfile {
            regions: vec![ResourceRegion {
                offset: 0,
                length: source_byte_length,
                peer: PeerWritability::Exclusive,
                stable: StableCapability::ReadWrite,
                external: ExternalCapability::None,
                atomic: AtomicCapability::None,
                reach: BoundaryReach::default(),
            }],
        },
        source_byte_length,
    )
    .map_err(|reason| reason.to_string())?;
    let resources = validate_access_resources(&plan.placement, &profile)
        .map_err(|reason| reason.to_string())?;
    Ok((source_byte_length, resources.base_congruence()))
}

#[cfg(test)]
fn ram_type(
    id: StructuralTypeId,
    shape: StructuralTypeShape,
) -> terminal_psi::StructuralTypeDeclaration {
    terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        no_code_affine_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    }
}

#[test]
fn access_ram_validation_matches_collected_fields_and_failures() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        TerminalAccessFieldPlan, TerminalAccessViewPlan, TerminalIdentityIndex,
    };

    let schema = StructuralTypeId::new(1).unwrap();
    let identity = TerminalIdentityIndex(1);
    let field_id = StructuralFieldId::new(1).unwrap();
    let declarations = [ram_type(
        schema,
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: field_id,
                identity,
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                )),
                storage: None,
            }],
        },
    )];
    let layout = layout_plans::LayoutPlanReport {
        schema_report_fingerprint: 1,
        entries: vec![layout_plans::LayoutFieldEntryReport {
            field: "word".into(),
            member_identity: None,
            placement: layout_plans::LayoutPlacementReport::At { offset: 0 },
        }],
        offsets: None,
        size: Some(4),
        align: 4,
    };
    let mut access = access_admission::AccessFields::inaccessible(&layout).unwrap();
    access
        .set(
            access.key_at(0).unwrap(),
            access_vocabulary::FieldAccess::Stable {
                transfer_width_bits: 32,
                operations: access_vocabulary::StablePermissions {
                    read: true,
                    ..Default::default()
                },
                exposure: access_vocabulary::AccessExposure::Exported,
            },
        )
        .unwrap();
    let mut plan = TerminalAccessViewPlan {
        carrier: StructuralTypeId::new(2).unwrap(),
        schema,
        view_identity: identity,
        policy_identity: identity,
        policy_plan_machine_identity: identity,
        schema_identity: identity,
        placement: access_admission::validate_placement(layout, access, BoundaryReach::default())
            .unwrap(),
        fields: vec![TerminalAccessFieldPlan {
            access_slot: 0,
            view_field: identity,
            schema_field: identity,
            accessor: StructuralTypeId::new(3).unwrap(),
            operations: Vec::new(),
        }],
    };
    let types = StructuralTypeIndex::new(&declarations);
    let compare = |plan: &TerminalAccessViewPlan, source| {
        let plans = std::slice::from_ref(plan);
        let collected = access_ram_plan_correspondence(&declarations, plans, plan, source);
        assert_eq!(
            validate_access_ram_plan_correspondence(&types, plans, plan, source),
            collected.as_ref().map(|_| ()).map_err(Clone::clone)
        );
        collected
    };
    let result = compare(&plan, schema).unwrap();
    assert_eq!(result.fields.len(), 1);
    assert_eq!(result.fields[0].source_field, field_id);
    assert_eq!(result.fields[0].transfer_width_bits, 32);
    assert!(compare(&plan, plan.carrier).is_err());
    plan.fields[0].schema_field = TerminalIdentityIndex(2);
    assert!(compare(&plan, schema).is_err());
    plan.fields[0].access_slot = 1;
    assert!(compare(&plan, schema).is_err());
}

#[test]
fn ram_resident_descent_uses_the_catalog_and_preserves_full_ids() {
    use terminal_psi::{ArrayExtent, StructuralTypeDeclaration};
    let id = |raw| StructuralTypeId::new(raw).unwrap();
    let array = |element, length| StructuralTypeShape::FixedArray {
        element,
        length: ArrayExtent::Literal(length),
    };
    let depth = 32;
    let high = (1_u64 << 32) + 1;
    let mut types: Vec<_> = (1..=depth + 1)
        .map(|number| {
            ram_type(
                id(if number > depth { high } else { number }),
                array(id(if number == depth { high } else { number + 1 }), 1),
            )
        })
        .collect();
    let resolve = |rows: &[StructuralTypeDeclaration], observation| {
        resolve_region_resident(&StructuralTypeIndex::new(rows), id(1), observation)
    };
    let last = depth as usize;
    assert_eq!(resolve(&types[..last], ObservationModel::Stable), None);
    types[last].shape = StructuralTypeShape::Sum { cases: Vec::new() };
    assert_eq!(
        resolve(&types, ObservationModel::Stable),
        Some((last, RegionResident::Structural(id(high))))
    );
    assert_eq!(resolve(&types, ObservationModel::External), None);
    types[last].shape = StructuralTypeShape::PrimitiveScalar(
        semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    assert_eq!(
        resolve(&types, ObservationModel::External),
        Some((last, RegionResident::Scalar))
    );
    let mut geometry = crate::ReferenceStorageGeometry::new(types.iter(), |application| {
        Err(crate::StorageGeometryError::UnresolvedExtent(application))
    });
    let steps = std::iter::repeat_n(&StructuralPathSegment::FixedIndex(0), last);
    let leaf = geometry.region_from_steps(id(1), steps).unwrap();
    assert_eq!(leaf.byte_offset, 0);
    assert!(leaf.scalar.is_some());
    assert_eq!(
        geometry.region(id(1), &vec![StructuralPathSegment::FixedIndex(0); last]),
        Some(leaf)
    );

    types[last].shape = array(id(1), 1);
    assert_eq!(resolve(&types, ObservationModel::Stable), None);
    types[last].shape = StructuralTypeShape::Sum { cases: Vec::new() };
    types[0].shape = array(id(high), 0);
    assert_eq!(resolve(&types, ObservationModel::Stable), None);
}
