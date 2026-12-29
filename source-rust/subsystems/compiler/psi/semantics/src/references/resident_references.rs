// Validates resident reference formations and the linear owner record
// geometry (`base` address + `u64` `length`) backing retained access-view plans.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    ResidentReferenceSource, StructuralAccess, StructuralTypeShape, TerminalAccessViewPlan,
    TerminalModule,
};

pub fn resident_reference_plan(
    module: &TerminalModule,
    source_type: StructuralTypeId,
    result_type: StructuralTypeId,
    access: StructuralAccess,
    resident: ResidentReferenceSource,
) -> Result<&TerminalAccessViewPlan, &'static str> {
    validate_resident_owner_geometry(module, source_type, resident.base, resident.length)?;
    let Some(StructuralTypeShape::Reference {
        referent,
        access: requested,
    }) = module.structural_type(result_type).map(|row| &row.shape)
    else {
        return Err("resident interpretation requires an ordinary reference result");
    };
    if !matches!(access, terminal_psi::reading_borrow_pair_pattern!())
        || !matches!(requested, terminal_psi::reading_borrow_pair_pattern!())
        || !requested.admits(access)
    {
        return Err("resident interpretation cannot increase source borrow access");
    }
    if resident.granted == resident.resident
        || !module
            .structural_domain(resident.granted)
            .is_some_and(|domain| !(domain.carrier != source_type))
        || !module
            .structural_domain(resident.resident)
            .is_some_and(|domain| !(domain.carrier != source_type))
    {
        return Err("resident interpretation lost distinct source-owner qualification roles");
    }
    crate::exactly_one::exactly_one(module.access.access_view_plans.iter(), |plan| {
        plan.carrier == *referent
    })
    .ok_or("resident interpretation requires one exact retained placement")
}

/// Returns `Some((region_field_identity, region_structural_type))` when `carrier`
/// is a linear backing-range record (`BackedRange`) whose linear custody is held
/// by a single zero-byte structural linear field (such as
/// `region [erased]: Region in Backed`).
pub fn backing_range_region_field(
    module: &TerminalModule,
    carrier: StructuralTypeId,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    backing_range_region_field_in_types(&module.types.structural_types, carrier)
}

/// Catalog-slice variant of [`backing_range_region_field`] for stages that hold
/// only `&[StructuralTypeDeclaration]`.
pub fn backing_range_region_field_in_types(
    types: &[terminal_psi::StructuralTypeDeclaration],
    carrier: StructuralTypeId,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    let declaration = terminal_psi::find_structural_type(types, carrier)?;
    region_field_for_owner(types, declaration)
}

fn region_field_for_owner(
    types: &[terminal_psi::StructuralTypeDeclaration],
    declaration: &terminal_psi::StructuralTypeDeclaration,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    if declaration.owns_linear_claim
        || declaration.multiplicity != terminal_psi::StructuralMultiplicity::Linear
    {
        return None;
    }
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    let mut region_field = None;
    for field in fields {
        if field.field_type.scalar_type().is_some() {
            continue;
        }
        let child_type = field.field_type.as_structural()?;
        let child_declaration = terminal_psi::find_structural_type(types, child_type)?;
        let is_zero_byte_record = matches!(
            &child_declaration.shape,
            StructuralTypeShape::Record {
                fields: child_fields,
                ..
            } if child_fields
                .iter()
                .all(|child_field| child_field.relevance.is_erased())
        );
        if !child_declaration.owns_linear_claim || !is_zero_byte_record || region_field.is_some() {
            return None;
        }
        region_field = Some((field.identity, child_type));
    }
    region_field
}

/// Checks whether a backing storage value of type `carrier` carries `granted`
/// on its zero-byte linear `region` field (`BackedRange`).
pub fn backing_has_granted_domain(
    module: &TerminalModule,
    carrier: StructuralTypeId,
    granted: semantic_vocabulary::StructuralDomainId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    projected_qualifications: &[terminal_psi::StructuralPathQualification],
) -> bool {
    let Some((region_identity, _)) = backing_range_region_field(module, carrier) else {
        return false;
    };
    let (region_domains, _) = terminal_psi::StructuralPathQualification::select(
        qualifications,
        projected_qualifications,
        &[terminal_psi::StructuralPathSegment::Field(region_identity)],
    );
    region_domains.contains(&granted)
}

pub(crate) fn validate_resident_owner_geometry(
    module: &TerminalModule,
    carrier: StructuralTypeId,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    validate_resident_owner_geometry_in_types(&module.types.structural_types, carrier, base, length)
}

pub fn validate_resident_owner_geometry_in_types(
    types: &[terminal_psi::StructuralTypeDeclaration],
    carrier: StructuralTypeId,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    let declaration = terminal_psi::find_structural_type(types, carrier)
        .ok_or("placement extent carrier is absent")?;
    let has_linear_custody = region_field_for_owner(types, declaration).is_some();
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("placement extent carrier is not a record");
    };
    if !has_linear_custody || base == length {
        return Err("placement extent lost linear custody or distinct geometry fields");
    }
    const INVALID_ROLES: &str = "placement extent geometry roles have incorrect scalar types";
    // Walk live fields once; if a matching field id carries the wrong scalar
    // type we fail immediately rather than letting a duplicate id later mask it.
    let mut found_base = false;
    let mut found_length = false;
    for field in fields {
        if field.relevance.is_erased() {
            continue;
        }
        let is_base = !found_base && field.id == base;
        let is_length = !found_length && field.id == length;
        if !is_base && !is_length {
            continue;
        }
        let integer = field
            .field_type
            .scalar_type()
            .and_then(|scalar| scalar.as_integer())
            .ok_or(INVALID_ROLES)?;
        let valid = if is_base {
            integer.is_address()
        } else {
            !integer.is_address()
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && integer.bits() == Some(64)
        };
        if !valid {
            return Err(INVALID_ROLES);
        }
        found_base |= is_base;
        found_length |= is_length;
        if found_base && found_length {
            return Ok(());
        }
    }
    Err(INVALID_ROLES)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        DomainSemanticId, IntegerSign, IntegerType, ScalarType, StructuralDomainId,
        StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralDomainDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
        StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn scalar_field(
        number: u32,
        relevance: BindingRelevance,
        scalar_type: ScalarType,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(number)).unwrap(),
            identity: TerminalIdentityIndex(number),
            relevance,
            field_type: StructuralFieldType::Scalar(scalar_type),
            storage: None,
        }
    }

    fn record_declaration(
        owns_linear_claim: bool,
        fields: Vec<StructuralFieldDeclaration>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            owns_linear_claim,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields,
            },
        }
    }

    fn domain(id: StructuralDomainId, carrier: StructuralTypeId) -> StructuralDomainDeclaration {
        StructuralDomainDeclaration {
            id,
            carrier,
            semantic_domain: DomainSemanticId::new(id.get()).unwrap(),
            identity: TerminalIdentityIndex(1),
            subject_identity: TerminalIdentityIndex(1),
            required_memberships: None,
            complete_predicate_theory: true,
            predicate: None,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: None,
            access_policy: None,
        }
    }

    fn plan(carrier: StructuralTypeId) -> TerminalAccessViewPlan {
        let layout = layout_plans::LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries: vec![layout_plans::LayoutFieldEntryReport {
                field: "word".into(),
                member_identity: None,
                placement: layout_plans::LayoutPlacementReport::At { offset: 0 },
            }],
            offsets: None,
            size: Some(8),
            align: 8,
        };
        let access = access_admission::AccessFields::inaccessible(&layout).unwrap();
        TerminalAccessViewPlan {
            carrier,
            schema: carrier,
            view_identity: TerminalIdentityIndex(1),
            policy_identity: TerminalIdentityIndex(1),
            policy_plan_machine_identity: TerminalIdentityIndex(1),
            schema_identity: TerminalIdentityIndex(1),
            placement: access_admission::validate_placement(
                layout,
                access,
                access_vocabulary::BoundaryReach::from_services([]),
            )
            .unwrap(),
            fields: Vec::new(),
        }
    }

    #[test]
    fn resident_plan_preserves_full_identities_and_requires_one_placement() {
        use StructuralAccess::{MutableBorrow, SharedBorrow, WriteOnlyBorrow};
        let high_bit = 1_u64 << 32;
        let source = ResidentReferenceSource {
            base: StructuralFieldId::new(high_bit + 1).unwrap(),
            length: StructuralFieldId::new(1).unwrap(),
            granted: StructuralDomainId::new(high_bit + 2).unwrap(),
            resident: StructuralDomainId::new(2).unwrap(),
        };
        let length = scalar_field(
            1,
            BindingRelevance::Relevant,
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        );
        let mut base = scalar_field(
            2,
            BindingRelevance::Relevant,
            ScalarType::Integer(IntegerType::address(64).unwrap()),
        );
        base.id = source.base;
        let region_id = StructuralTypeId::new(3).unwrap();
        let mut region = record_declaration(true, Vec::new());
        region.id = region_id;
        region.multiplicity = StructuralMultiplicity::Linear;
        let region_field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(3).unwrap(),
            identity: TerminalIdentityIndex(3),
            relevance: BindingRelevance::Erased,
            field_type: StructuralFieldType::Structural(region_id),
            storage: None,
        };
        let mut owner = record_declaration(false, vec![length.clone(), base.clone(), region_field]);
        owner.multiplicity = StructuralMultiplicity::Linear;
        let carrier = owner.id;
        let referent = StructuralTypeId::new(high_bit + 1).unwrap();
        let result_type = StructuralTypeId::new(2).unwrap();
        let mut result = record_declaration(false, Vec::new());
        result.id = result_type;
        result.shape = StructuralTypeShape::Reference {
            referent,
            access: SharedBorrow,
        };
        let legacy_extent_id = StructuralTypeId::new(4).unwrap();
        let mut legacy_extent = record_declaration(true, vec![length, base]);
        legacy_extent.id = legacy_extent_id;
        legacy_extent.multiplicity = StructuralMultiplicity::Linear;
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![owner, result, region, legacy_extent];
        module.types.structural_domains = vec![
            domain(source.resident, carrier),
            domain(source.granted, carrier),
        ];
        module.access.access_view_plans.push(plan(carrier));
        let select = |module: &TerminalModule, access, roles| {
            resident_reference_plan(module, carrier, result_type, access, roles)
                .map(|plan| plan.carrier)
        };
        assert!(select(&module, MutableBorrow, source).is_err());
        module.access.access_view_plans.push(plan(referent));
        assert_eq!(select(&module, MutableBorrow, source), Ok(referent));
        assert!(select(&module, WriteOnlyBorrow, source).is_err());
        // Negative twin: legacy direct `owns_linear_claim` Extent without a region field fails closed.
        assert!(
            resident_reference_plan(&module, legacy_extent_id, result_type, SharedBorrow, source)
                .is_err()
        );
        // Granted-domain checks accept projected region domain on BackedRange and fail closed on root/legacy Extent.
        let projected_granted = [terminal_psi::StructuralPathQualification {
            path: [terminal_psi::StructuralPathSegment::Field(
                TerminalIdentityIndex(3),
            )]
            .into(),
            domain: source.granted,
        }];
        assert!(backing_has_granted_domain(
            &module,
            carrier,
            source.granted,
            &[],
            &projected_granted,
        ));
        assert!(!backing_has_granted_domain(
            &module,
            carrier,
            source.granted,
            &[source.granted],
            &[],
        ));
        assert!(!backing_has_granted_domain(
            &module,
            legacy_extent_id,
            source.granted,
            &[source.granted],
            &[],
        ));
        assert!(
            select(
                &module,
                SharedBorrow,
                ResidentReferenceSource {
                    granted: source.resident,
                    ..source
                }
            )
            .is_err()
        );
        module.types.structural_domains[0].carrier = referent;
        assert!(select(&module, SharedBorrow, source).is_err());
        module.types.structural_domains[0].carrier = carrier;
        module.access.access_view_plans.push(plan(referent));
        assert!(select(&module, SharedBorrow, source).is_err());
    }

    #[test]
    fn resident_owner_fields_require_backed_range_with_address_base_and_u64_length() {
        let base = StructuralFieldId::new(1).unwrap();
        let length = StructuralFieldId::new(2).unwrap();
        let address_scalar = ScalarType::Integer(IntegerType::address(64).unwrap());
        let length_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let invalid_signed_length =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let carrier = StructuralTypeId::new(1).unwrap();
        let region_id = StructuralTypeId::new(2).unwrap();
        let mut region = record_declaration(true, Vec::new());
        region.id = region_id;
        region.multiplicity = StructuralMultiplicity::Linear;
        let region_field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(3).unwrap(),
            identity: TerminalIdentityIndex(3),
            relevance: BindingRelevance::Erased,
            field_type: StructuralFieldType::Structural(region_id),
            storage: None,
        };
        let make_backed = |fields: Vec<StructuralFieldDeclaration>| {
            let mut record = record_declaration(false, fields);
            record.multiplicity = StructuralMultiplicity::Linear;
            vec![record, region.clone()]
        };

        let valid = make_backed(vec![
            scalar_field(1, BindingRelevance::Erased, invalid_signed_length),
            scalar_field(1, BindingRelevance::Relevant, address_scalar),
            scalar_field(2, BindingRelevance::Relevant, length_scalar),
            region_field.clone(),
        ]);
        assert!(validate_resident_owner_geometry_in_types(&valid, carrier, base, length).is_ok());

        let missing_region = make_backed(vec![
            scalar_field(1, BindingRelevance::Erased, invalid_signed_length),
            scalar_field(1, BindingRelevance::Relevant, address_scalar),
            scalar_field(2, BindingRelevance::Relevant, length_scalar),
        ]);
        assert!(
            validate_resident_owner_geometry_in_types(&missing_region, carrier, base, length)
                .is_err()
        );

        // Legacy direct `owns_linear_claim` Extent without a `Region` field fails closed.
        let mut legacy_extent = record_declaration(
            true,
            vec![
                scalar_field(1, BindingRelevance::Relevant, address_scalar),
                scalar_field(2, BindingRelevance::Relevant, length_scalar),
            ],
        );
        legacy_extent.multiplicity = StructuralMultiplicity::Linear;
        assert!(
            validate_resident_owner_geometry_in_types(&[legacy_extent], carrier, base, length)
                .is_err()
        );

        // Non-linear owner and duplicate field IDs fail closed.
        let non_linear = vec![
            record_declaration(
                false,
                vec![
                    scalar_field(1, BindingRelevance::Relevant, address_scalar),
                    scalar_field(2, BindingRelevance::Relevant, length_scalar),
                    region_field.clone(),
                ],
            ),
            region.clone(),
        ];
        assert!(
            validate_resident_owner_geometry_in_types(&non_linear, carrier, base, length).is_err()
        );
        assert!(validate_resident_owner_geometry_in_types(&valid, carrier, base, base).is_err());

        // Signed length or non-address base fails closed immediately.
        let wrong_length = make_backed(vec![
            scalar_field(1, BindingRelevance::Relevant, address_scalar),
            scalar_field(2, BindingRelevance::Relevant, invalid_signed_length),
            scalar_field(2, BindingRelevance::Relevant, length_scalar),
            region_field.clone(),
        ]);
        assert!(
            validate_resident_owner_geometry_in_types(&wrong_length, carrier, base, length)
                .is_err()
        );

        let wrong_base = make_backed(vec![
            scalar_field(1, BindingRelevance::Relevant, length_scalar),
            scalar_field(2, BindingRelevance::Relevant, length_scalar),
            region_field,
        ]);
        assert!(
            validate_resident_owner_geometry_in_types(&wrong_base, carrier, base, length).is_err()
        );
    }
}
