// Support module for `structural`: resolves and validates inline carrier
// declarations for non-structural fields (primitive scalars, atomic cells, and
// byte sequences) so projections can address inline storage with exact type
// and restriction contracts.

use semantic_vocabulary::StructuralFieldId;
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineCarrierError {
    pub field: StructuralFieldId,
    pub reason: &'static str,
}

pub fn inline_carrier_declaration<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration>,
    field: &StructuralFieldDeclaration,
) -> Option<&'a StructuralTypeDeclaration> {
    if field.relevance.is_erased() {
        return None;
    }
    let identity = field.inline_carrier?;
    let carrier = crate::exactly_one::exactly_one(types, |candidate| candidate.id == identity)?;
    match (&field.field_type, &carrier.shape) {
        (
            StructuralFieldType::Scalar(_)
            | StructuralFieldType::IeeeFloat(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_),
            StructuralTypeShape::PrimitiveScalar(scalar),
        ) if field.field_type.scalar_type() == Some(*scalar) => Some(carrier),
        (_, StructuralTypeShape::AtomicCell(cell))
            if field.field_type.atomic_cell_type() == Some(*cell)
                && carrier.scalar_restriction.is_none() =>
        {
            Some(carrier)
        }
        (_, StructuralTypeShape::ByteSequence(declared))
            if field
                .field_type
                .byte_sequence_carrier()
                .is_some_and(|field| crate::byte_carrier_geometry_matches(field, *declared)) =>
        {
            Some(carrier)
        }
        _ => None,
    }
}

pub fn validate_inline_carriers(
    types: &[StructuralTypeDeclaration],
    declaration: &StructuralTypeDeclaration,
) -> Result<(), InlineCarrierError> {
    let (fields, cases): (&[StructuralFieldDeclaration], &[StructuralCaseDeclaration]) =
        match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => (fields, &[]),
            StructuralTypeShape::Sum { cases } => (&[], cases),
            StructuralTypeShape::Mixed { fields, cases, .. }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => (fields, cases),
            _ => (&[], &[]),
        };
    for field in fields
        .iter()
        .chain(cases.iter().flat_map(|case| &case.fields))
    {
        let Some(identity) = field.inline_carrier else {
            continue;
        };
        let fail = |reason| InlineCarrierError {
            field: field.id,
            reason,
        };
        let carrier =
            crate::exactly_one::exactly_one(types.iter(), |candidate| candidate.id == identity)
                .ok_or_else(|| fail("inline field carrier has no exact declaration"))?;
        if field.relevance.is_erased() || field.field_type.as_structural().is_some() {
            return Err(fail(
                "inline carrier cannot belong to an erased or structural field",
            ));
        }
        let compatible = match (&field.field_type, &carrier.shape) {
            (
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_),
                StructuralTypeShape::PrimitiveScalar(scalar),
            ) => {
                let plain = StructuralFieldType::Scalar(*scalar);
                crate::scalar_field_entails(
                    &field.field_type,
                    carrier.scalar_restriction.as_ref().unwrap_or(&plain),
                )
            }
            (_, StructuralTypeShape::AtomicCell(cell)) => {
                field.field_type.atomic_cell_type() == Some(*cell)
                    && carrier.scalar_restriction.is_none()
            }
            (_, StructuralTypeShape::ByteSequence(declared)) => field
                .field_type
                .byte_sequence_carrier()
                .is_some_and(|field| crate::byte_carrier_geometry_matches(field, *declared)),
            _ => false,
        };
        if !compatible {
            return Err(fail(
                "inline field does not establish its declared carrier contract",
            ));
        }
    }
    Ok(())
}

pub fn inline_field_presentation<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    field: &StructuralFieldDeclaration,
    expected: Option<semantic_vocabulary::StructuralTypeId>,
    contract: Option<StructuralFieldType>,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    let declared = inline_carrier_declaration(types.clone(), field)?;
    let Some(expected) = expected else {
        return Some(declared.id);
    };
    let expected = crate::exactly_one::exactly_one(types.clone(), |row| row.id == expected)?;
    let compatible = match contract {
        Some(contract) => contract.declares_leaf(expected),
        None if field.field_type.byte_sequence_carrier().is_some() => {
            crate::borrowed_referent_presentation(types, declared.id, expected.id).is_some()
        }
        None => false,
    };
    compatible.then_some(expected.id)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod target_sum_tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ScalarType, StructuralCaseId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralMultiplicity, StructuralSumStorage,
        TerminalIdentityIndex,
    };

    #[test]
    fn validate_inline_carriers_checks_target_sum_direct_and_case_fields() {
        let decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let u8_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let u16_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap());
        let u8_carrier = decl(1, StructuralTypeShape::PrimitiveScalar(u8_ty));
        let u16_carrier = decl(2, StructuralTypeShape::PrimitiveScalar(u16_ty));
        let field = |id, carrier| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: Some(carrier),
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(u8_ty),
            storage: None,
        };
        let make_target_sum = |direct_carrier, case_carrier| {
            decl(
                3,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: vec![field(1, direct_carrier)],
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(10),
                        fields: vec![field(2, case_carrier)],
                    }],
                },
            )
        };
        let types = [u8_carrier.clone(), u16_carrier.clone()];
        assert_eq!(
            validate_inline_carriers(&types, &make_target_sum(u8_carrier.id, u8_carrier.id)),
            Ok(())
        );
        assert_eq!(
            validate_inline_carriers(&types, &make_target_sum(u16_carrier.id, u8_carrier.id)),
            Err(InlineCarrierError {
                field: StructuralFieldId::new(1).unwrap(),
                reason: "inline field does not establish its declared carrier contract",
            })
        );
        assert_eq!(
            validate_inline_carriers(&types, &make_target_sum(u8_carrier.id, u16_carrier.id)),
            Err(InlineCarrierError {
                field: StructuralFieldId::new(2).unwrap(),
                reason: "inline field does not establish its declared carrier contract",
            })
        );
    }
}
