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
/// `region [erased]: Region in Backed`), or `None` when `carrier` owns its
/// linear claim directly (legacy `Extent`).
pub fn backing_range_region_field(
    module: &TerminalModule,
    carrier: StructuralTypeId,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    let declaration = module.structural_type(carrier)?;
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
        let child_declaration = module.structural_type(child_type)?;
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
/// either at root (direct linear `Extent`) or on its zero-byte linear `region`
/// field (`BackedRange`).
pub fn backing_has_granted_domain(
    module: &TerminalModule,
    carrier: StructuralTypeId,
    granted: semantic_vocabulary::StructuralDomainId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    projected_qualifications: &[terminal_psi::StructuralPathQualification],
) -> bool {
    if let Some((region_identity, _)) = backing_range_region_field(module, carrier) {
        let (region_domains, _) = terminal_psi::StructuralPathQualification::select(
            qualifications,
            projected_qualifications,
            &[terminal_psi::StructuralPathSegment::Field(region_identity)],
        );
        region_domains.contains(&granted)
    } else {
        qualifications.contains(&granted)
    }
}

pub(crate) fn validate_resident_owner_geometry(
    module: &TerminalModule,
    carrier: StructuralTypeId,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    let declaration = module
        .structural_type(carrier)
        .ok_or("placement extent carrier is absent")?;
    let has_linear_custody =
        declaration.owns_linear_claim || backing_range_region_field(module, carrier).is_some();
    validate_resident_owner_fields_with_custody(declaration, has_linear_custody, base, length)
}

pub fn validate_resident_owner_fields(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    validate_resident_owner_fields_with_custody(
        declaration,
        declaration.owns_linear_claim,
        base,
        length,
    )
}

fn validate_resident_owner_fields_with_custody(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    has_linear_custody: bool,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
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
        let owner = record_declaration(true, vec![length, base]);
        let carrier = owner.id;
        let referent = StructuralTypeId::new(high_bit + 1).unwrap();
        let result_type = StructuralTypeId::new(2).unwrap();
        let mut result = record_declaration(false, Vec::new());
        result.id = result_type;
        result.shape = StructuralTypeShape::Reference {
            referent,
            access: SharedBorrow,
        };
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![owner, result];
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
    fn resident_owner_fields_require_linear_record_with_address_base_and_u64_length() {
        let base = StructuralFieldId::new(1).unwrap();
        let length = StructuralFieldId::new(2).unwrap();
        let address_scalar = ScalarType::Integer(IntegerType::address(64).unwrap());
        let length_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let invalid_signed_length =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let valid = record_declaration(
            true,
            vec![
                scalar_field(1, BindingRelevance::Erased, invalid_signed_length),
                scalar_field(1, BindingRelevance::Relevant, address_scalar),
                scalar_field(2, BindingRelevance::Relevant, length_scalar),
            ],
        );
        assert!(validate_resident_owner_fields(&valid, base, length).is_ok());

        // Non-linear owner and duplicate field IDs fail closed.
        let non_linear = record_declaration(
            false,
            vec![
                scalar_field(1, BindingRelevance::Relevant, address_scalar),
                scalar_field(2, BindingRelevance::Relevant, length_scalar),
            ],
        );
        assert!(validate_resident_owner_fields(&non_linear, base, length).is_err());
        assert!(validate_resident_owner_fields(&valid, base, base).is_err());

        // Signed length or non-address base fails closed immediately.
        let wrong_length = record_declaration(
            true,
            vec![
                scalar_field(1, BindingRelevance::Relevant, address_scalar),
                scalar_field(2, BindingRelevance::Relevant, invalid_signed_length),
                scalar_field(2, BindingRelevance::Relevant, length_scalar),
            ],
        );
        assert!(validate_resident_owner_fields(&wrong_length, base, length).is_err());

        let wrong_base = record_declaration(
            true,
            vec![
                scalar_field(1, BindingRelevance::Relevant, length_scalar),
                scalar_field(2, BindingRelevance::Relevant, length_scalar),
            ],
        );
        assert!(validate_resident_owner_fields(&wrong_base, base, length).is_err());
    }
}
