use super::{hosted_read_byte_declaration_is_valid, test_byte_read_declaration};
use semantic_vocabulary::StructuralTypeId;

#[test]
fn read_byte_declaration_requires_a_known_signed_32_field() {
    use semantic_vocabulary::{
        IntegerSign, IntegerType, MachineId, ScalarType, ValueId, WidthParameter,
    };
    let mut declaration = test_byte_read_declaration(StructuralTypeId::new(3).unwrap());
    assert!(hosted_read_byte_declaration_is_valid(&declaration));
    let terminal_psi::StructuralTypeShape::Sum { cases } = &mut declaration.shape else {
        unreachable!()
    };
    cases[1].fields[0].field_type =
        terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Signed,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        )));
    assert!(!hosted_read_byte_declaration_is_valid(&declaration));
}

#[test]
fn read_byte_declaration_replay_rejects_noncanonical_case_and_field_custody() {
    let original = test_byte_read_declaration(StructuralTypeId::new(3).unwrap());
    for mutation in 0..8 {
        let mut changed = original.clone();
        let terminal_psi::StructuralTypeShape::Sum { cases } = &mut changed.shape else {
            unreachable!()
        };
        match mutation {
            0 => changed.identity = terminal_psi::TerminalIdentityIndex(0),
            1 => cases[0].identity = terminal_psi::TerminalIdentityIndex(0),
            2 => cases[1].identity = terminal_psi::TerminalIdentityIndex(0),
            3 => cases[1].fields[0].identity = terminal_psi::TerminalIdentityIndex(0),
            4 => cases[1].id = cases[0].id,
            5 => cases[0].id = semantic_vocabulary::StructuralCaseId::new(3).unwrap(),
            6 => cases[1].identity = cases[0].identity,
            7 => cases[1].fields[0].relevance = terminal_psi::BindingRelevance::Erased,
            _ => unreachable!(),
        }
        assert!(
            !hosted_read_byte_declaration_is_valid(&changed),
            "mutation {mutation}"
        );
    }
}
