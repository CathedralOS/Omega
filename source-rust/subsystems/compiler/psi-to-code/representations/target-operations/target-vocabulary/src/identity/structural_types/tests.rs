// Tests verifying structural type, place, parameter, path, and field identity encodings across access ceilings, multiplicity, and refinements.

use super::{
    BindingRelevance, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralPlaceDeclaration, StructuralPlaceKind, StructuralTypeDeclaration,
    StructuralTypeShape, encode_structural_fields, encode_structural_parameter,
    encode_structural_place, encode_structural_type, encode_target_structural_parameter,
};
use calling_conventions::{ValuePlacement, ValueShape};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarRefinement, ScalarTerm, ScalarType,
    StructuralFieldId,
};

#[test]
fn runtime_path_uses_the_canonical_segment_tag() {
    let mut bytes = Vec::new();
    super::encode_structural_path(
        &mut bytes,
        &[terminal_psi::StructuralPathSegment::RuntimeIndex {
            index: semantic_vocabulary::ValueId::new(2).unwrap(),
            obligation: semantic_vocabulary::ObligationId::new(7).unwrap(),
        }],
    );
    let mut expected = 1_u64.to_le_bytes().to_vec();
    expected.push(6);
    expected.extend_from_slice(&2_u64.to_le_bytes());
    expected.extend_from_slice(&7_u64.to_le_bytes());
    assert_eq!(bytes, expected);
}

fn assert_distinct_encodings(declarations: impl IntoIterator<Item = StructuralTypeDeclaration>) {
    let mut encodings = Vec::new();
    for declaration in declarations {
        let mut bytes = Vec::new();
        encode_structural_type(&mut bytes, &declaration);
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
}

#[test]
fn element_view_encoding_distinguishes_access_ceilings() {
    assert_distinct_encodings(
        [
            None,
            Some(StructuralAccess::SharedBorrow),
            Some(StructuralAccess::MutableBorrow),
            Some(StructuralAccess::WriteOnlyBorrow),
        ]
        .map(|access| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            id: semantic_vocabulary::StructuralTypeId::new(2).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            shape: StructuralTypeShape::ElementView {
                element: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                access,
            },
        }),
    );
}

#[test]
fn declared_multiplicity_changes_encoded_identity() {
    assert_distinct_encodings(
        [
            StructuralMultiplicity::Unrestricted,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Linear,
        ]
        .map(|multiplicity| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            id: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        }),
    );
}

#[test]
fn declaration_owned_linearity_changes_encoded_identity() {
    assert_distinct_encodings([false, true].map(|flag| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: flag,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        id: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(1),
        shape: StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    }));
}

#[test]
fn retained_block_place_identity_binds_block_and_position() {
    let encode = |block, position| {
        let mut bytes = Vec::new();
        encode_structural_place(
            &mut bytes,
            StructuralPlaceDeclaration {
                id: semantic_vocabulary::PlaceId::new(1).unwrap(),
                kind: StructuralPlaceKind::BlockParameter {
                    block: semantic_vocabulary::BlockId::new(block).unwrap(),
                    position,
                },
            },
        );
        bytes
    };
    assert_ne!(encode(2, 0), encode(3, 0));
    assert_ne!(encode(2, 0), encode(2, 1));
    assert_eq!(
        encode(2, 0),
        [
            &1_u64.to_le_bytes()[..],
            &[8],
            &2_u64.to_le_bytes(),
            &0_u32.to_le_bytes()
        ]
        .concat()
    );
}

#[test]
fn semantic_and_target_parameters_bind_ordered_projected_qualifications() {
    let rows = [1, 2]
        .map(|index| terminal_psi::StructuralPathQualification {
            path: [StructuralPathSegment::FixedIndex(index)].into(),
            domain: semantic_vocabulary::StructuralDomainId::new(index + 10).unwrap(),
        })
        .to_vec();
    let semantic = StructuralParameterDeclaration {
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: semantic_vocabulary::StructuralTypeId::new(2).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::WriteOnlyBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: rows.clone().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let shape = ValueShape::integer(8, 8);
    let target = crate::TargetStructuralParameter {
        place: semantic.place,
        structural_type: semantic.structural_type,
        multiplicity: semantic.multiplicity,
        access: semantic.access,
        projected_qualifications: rows.clone().into(),
        shape,
        placement: ValuePlacement {
            shape,
            locations: Vec::new(),
        },
    };
    let encode_semantic = |parameter: &StructuralParameterDeclaration| {
        let mut bytes = Vec::new();
        encode_structural_parameter(&mut bytes, parameter);
        bytes
    };
    let encode_target = |parameter: &crate::TargetStructuralParameter| {
        let mut bytes = Vec::new();
        encode_target_structural_parameter(&mut bytes, parameter);
        bytes
    };
    for mutation in 0..5 {
        let mut changed = rows.clone();
        match mutation {
            0 => changed[0].domain = semantic_vocabulary::StructuralDomainId::new(99).unwrap(),
            1 => {
                std::sync::Arc::make_mut(&mut changed[0].path)[0] =
                    StructuralPathSegment::FixedIndex(99)
            }
            2 => changed.swap(0, 1),
            3 => {
                changed.pop();
            }
            _ => changed.clear(),
        }
        let mut changed_semantic = semantic.clone();
        changed_semantic.projected_qualifications = changed.clone().into();
        let mut changed_target = target.clone();
        changed_target.projected_qualifications = changed.into();
        assert_ne!(
            encode_semantic(&semantic),
            encode_semantic(&changed_semantic)
        );
        assert_ne!(encode_target(&target), encode_target(&changed_target));
    }
}

#[test]
fn exact_inline_carrier_changes_field_identity() {
    let encodings = [None, Some(2), Some(3)].map(|identity| {
        let field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            relevance: BindingRelevance::Relevant,
            storage: None,
            field_type: StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            inline_carrier: identity
                .map(|identity| semantic_vocabulary::StructuralTypeId::new(identity).unwrap()),
        };
        let mut bytes = Vec::new();
        encode_structural_fields(&mut bytes, &[field]);
        bytes
    });
    for (position, encoding) in encodings.iter().enumerate() {
        assert!(!encodings[..position].contains(encoding));
    }
}

#[test]
fn refined_field_identity_retains_carrier_predicate_operator_and_literal() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let carrier = ScalarType::Integer(integer);
    let subject = ScalarTerm::value(ScalarRefinement::SUBJECT, carrier);
    let zero = ScalarTerm::integer(integer, IntegerValue::Signed(0)).unwrap();
    let one = ScalarTerm::integer(integer, IntegerValue::Signed(1)).unwrap();
    let fields = [
        (
            carrier,
            Proposition::LessThan(zero.clone(), subject.clone()),
        ),
        (carrier, Proposition::LessOrEqual(zero, subject.clone())),
        (carrier, Proposition::LessThan(one, subject)),
        (carrier, Proposition::Truth),
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            Proposition::Truth,
        ),
    ];
    let identities = fields.map(|(carrier, predicate)| {
        let field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            storage: None,
            id: StructuralFieldId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::RefinedScalar(std::sync::Arc::new(
                ScalarRefinement::new(carrier, predicate).unwrap(),
            )),
        };
        let mut bytes = Vec::new();
        encode_structural_fields(&mut bytes, &[field]);
        bytes
    });
    for (position, identity) in identities.iter().enumerate() {
        assert!(!identities[..position].contains(identity));
    }
}
