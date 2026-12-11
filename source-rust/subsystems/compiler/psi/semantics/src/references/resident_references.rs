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
    if !matches!(
        access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) || !matches!(
        requested,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) || !requested.admits(access)
    {
        return Err("resident interpretation cannot increase source borrow access");
    }
    if resident.granted == resident.resident
        || module
            .structural_domain(resident.granted)
            .is_none_or(|domain| domain.carrier != source_type)
        || module
            .structural_domain(resident.resident)
            .is_none_or(|domain| domain.carrier != source_type)
    {
        return Err("resident interpretation lost distinct source-owner qualification roles");
    }
    let mut plans = module
        .access
        .access_view_plans
        .iter()
        .filter(|plan| plan.carrier == *referent);
    let (Some(plan), None) = (plans.next(), plans.next()) else {
        return Err("resident interpretation requires one exact retained placement");
    };
    Ok(plan)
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
    validate_resident_owner_fields(declaration, base, length)
}

pub fn validate_resident_owner_fields(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    base: semantic_vocabulary::StructuralFieldId,
    length: semantic_vocabulary::StructuralFieldId,
) -> Result<(), &'static str> {
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("placement extent carrier is not a record");
    };
    if !declaration.owns_linear_claim || base == length {
        return Err("placement extent lost linear custody or distinct geometry fields");
    }
    let mut found_base = false;
    let mut found_length = false;
    for field in fields {
        if field.relevance.is_erased() {
            continue;
        }
        if field.id == base && !found_base {
            let valid_base = field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| integer.is_address());
            if !valid_base {
                return Err("placement extent geometry roles have incorrect scalar types");
            }
            found_base = true;
            if found_length {
                return Ok(());
            }
        } else if field.id == length && !found_length {
            let valid_length = field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                });
            if !valid_length {
                return Err("placement extent geometry roles have incorrect scalar types");
            }
            found_length = true;
            if found_base {
                return Ok(());
            }
        }
    }
    Err("placement extent geometry roles have incorrect scalar types")
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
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
