// Unit test verifying that `accepted_types` admits only the exact origin-admitted `ClosedTerminalModule` instance and rejects foreign or symbolic types.

use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
use terminal_psi::{StructuralTypeDeclaration, StructuralTypeShape};

#[test]
fn only_the_exact_accepted_module_supplies_types() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 13).unwrap();
    let mut module = terminal_psi::TerminalModule::declarations();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let identity = identities.intern("native_closed_input");
    module.identities = identities.build();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(1).unwrap(),
            identity,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        });
    let published = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let accepted = |closed: &terminal_codec::ClosedTerminalModule, psi| {
        super::accepted_types(closed, psi, published.module())
    };
    let types = accepted(&published, published.identity()).unwrap();
    assert_eq!(types.integer(integer).unwrap().bits(), 13);
    let closed = types.scalar(ScalarType::Integer(integer)).unwrap();
    assert!(types.retains(closed));
    let foreign = IntegerType::new(IntegerSign::Unsigned, 17).unwrap();
    assert!(types.integer(foreign).is_none());
    let foreign = semantic_vocabulary::ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 17).unwrap(),
    );
    assert!(!types.retains(foreign));
    let symbolic = IntegerType::parameterized(
        IntegerSign::Unsigned,
        semantic_vocabulary::WidthParameter {
            owner: semantic_vocabulary::MachineId::new(1).unwrap(),
            value: semantic_vocabulary::ValueId::new(1).unwrap(),
        },
    );
    assert!(types.integer(symbolic).is_none());
    // Another program's identity, or an owner with equal bytes that
    // origin admission never saw, supplies nothing.
    let other =
        terminal_codec::ClosedTerminalModule::new(terminal_psi::TerminalModule::declarations())
            .unwrap();
    assert!(accepted(&published, other.identity()).is_none());
    assert!(accepted(&published.clone(), published.identity()).is_some());
    let foreign_owner =
        terminal_codec::ClosedTerminalModule::new(published.module().clone()).unwrap();
    assert_eq!(foreign_owner.identity(), published.identity());
    assert!(accepted(&foreign_owner, published.identity()).is_none());
}
