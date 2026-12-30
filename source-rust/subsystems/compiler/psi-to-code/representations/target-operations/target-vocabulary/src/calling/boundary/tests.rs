// Unit tests for `conventional_float_class_layout` derivation and malformed-declaration rejection.

use super::conventional_float_class_layout;
use calling_conventions::ValueShape;
use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape,
};

fn declaration() -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        id: StructuralTypeId::new(1).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(1),
        shape: StructuralTypeShape::Sum {
            cases: (0..5)
                .map(|index| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(index + 1).unwrap(),
                    identity: terminal_psi::TerminalIdentityIndex(10 + index as u32),
                    fields: if index == 0 {
                        vec![]
                    } else {
                        vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: StructuralFieldId::new(index).unwrap(),
                            identity: terminal_psi::TerminalIdentityIndex(2),
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            )),
                            storage: None,
                        }]
                    },
                })
                .collect(),
        },
    }
}

#[test]
fn conventional_float_class_geometry_is_derived_without_identity_selection() {
    let layout = conventional_float_class_layout(&declaration()).unwrap();
    assert_eq!(layout.shape, ValueShape::integer(8, 4));
    assert_eq!(layout.tag_byte_offset, 0);
    assert_eq!(layout.tag_shape, ValueShape::integer(4, 4));
    assert!(layout.cases[0].fields.is_empty());
    for case in &layout.cases[1..] {
        assert_eq!(case.fields[0].byte_offset, 4);
        assert_eq!(case.fields[0].shape, ValueShape::integer(1, 1));
    }
}

#[test]
fn conventional_float_class_geometry_refuses_malformed_payloads() {
    for mutation in 0..7 {
        let mut declaration = declaration();
        let StructuralTypeShape::Sum { cases } = &mut declaration.shape else {
            unreachable!();
        };
        match mutation {
            0 => {
                cases.pop();
            }
            1 => {
                cases.push(cases[4].clone());
            }
            2 => {
                cases[0].fields = cases[1].fields.clone();
            }
            3 => {
                cases[1].fields.clear();
            }
            4 => {
                cases[1].fields[0].field_type = StructuralFieldType::Scalar(ScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary32,
                ));
            }
            5 => {
                cases[1].fields[0].relevance = BindingRelevance::Erased;
            }
            6 => {
                let second = cases[2].fields[0].clone();
                cases[1].fields.push(second);
            }
            _ => unreachable!(),
        }
        assert!(
            conventional_float_class_layout(&declaration).is_none(),
            "mutation {mutation}"
        );
    }
    let mut declaration = declaration();
    declaration.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    assert!(conventional_float_class_layout(&declaration).is_none());
}
