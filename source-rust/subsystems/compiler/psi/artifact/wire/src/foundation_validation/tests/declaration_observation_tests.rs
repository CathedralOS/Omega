// Unit tests verifying that bodyless declaration contract observations resolve against input
// and result declarations and refuse write-only roots.

use super::super::*;
use crate::semantic_module::entry_tests::{
    identity_table, plain_structural_parameter, plain_structural_type, unit_machine,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue, MachineId,
    ObligationId, PlaceId, Proposition, ScalarReadProjection, ScalarTerm, StructuralFieldId,
};
use terminal_psi::{
    BoundaryParameterKind, ContractClause, StructuralResultDeclaration, StructuralTypeShape,
    TerminalCallableEnvelope, TerminalCallableTermination, TerminalDeclarationEnvelope,
    TerminalMachineResult,
};

fn receive(module: &TerminalModule) -> Result<TerminalModule, CodecError> {
    crate::decode_module(&crate::module_wire::encode_raw(module).unwrap())
}

fn alignment_predicate(root: PlaceId, path: Vec<ScalarReadProjection>) -> Proposition {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    crate::contract_forms::equal(
        ScalarTerm::StructuralRead {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root,
            path,
            scalar_type: ScalarType::Integer(integer),
        },
        ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(8),
        },
    )
    .unwrap()
}

fn bodyless_contract_module() -> (TerminalModule, StructuralTypeId, PlaceId, PlaceId) {
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(3);
    let structural_type_id = StructuralTypeId::new(1).unwrap();
    let carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let identity = TerminalIdentityIndex(3);
    module.types.structural_types.push(plain_structural_type(
        1,
        identity.0,
        StructuralTypeShape::PrimitiveScalar(carrier),
    ));
    let input = PlaceId::new(1).unwrap();
    let result = PlaceId::new(2).unwrap();
    let mut contract = unit_machine(MachineId::new(1).unwrap()).contract;
    let declaration = contract.declaration.as_mut().unwrap();
    declaration.semantic_declaration = TerminalIdentityIndex(1);
    declaration.callable = TerminalIdentityIndex(2);
    declaration.parameter_types = vec![identity];
    declaration.result_type = identity;
    contract
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    contract
        .structural_parameters
        .push(plain_structural_parameter(
            input,
            0,
            structural_type_id,
            StructuralAccess::SharedBorrow,
        ));
    contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
        place: result,
        structural_type: structural_type_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        reference_sources: vec![].into(),
    });
    module
        .execution
        .callables
        .declaration_envelopes
        .push(TerminalDeclarationEnvelope {
            contract: contract.id,
            envelope: TerminalCallableEnvelope {
                service_reach: vec![],
                invocations: vec![],
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        });
    module.execution.declaration_contracts.push(contract);
    (module, structural_type_id, input, result)
}

fn nonexistent_field_path() -> Vec<ScalarReadProjection> {
    vec![
        ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        )),
        ScalarReadProjection::Alignment,
    ]
}

#[test]
fn bodyless_contract_observations_resolve_against_the_input_and_result_declarations() {
    let (mut module, _, input, result) = bodyless_contract_module();
    let observed = vec![ScalarReadProjection::Alignment];
    let contract = &mut module.execution.declaration_contracts[0];
    contract.requires = vec![alignment_predicate(input, observed.clone())];
    contract.ensures = vec![ContractClause {
        obligation: ObligationId::new(1).unwrap(),
        proposition: alignment_predicate(result, observed),
    }];
    assert_eq!(receive(&module).unwrap(), module);
    let nonexistent_field = nonexistent_field_path();
    for root in [input, result] {
        let mut changed = module.clone();
        let contract = &mut changed.execution.declaration_contracts[0];
        if root == input {
            contract.requires[0] = alignment_predicate(root, nonexistent_field.clone());
        } else {
            contract.ensures[0].proposition = alignment_predicate(root, nonexistent_field.clone());
        }
        assert_eq!(
            receive(&changed),
            malformed(
                "structural read predicate disagrees with its declaration path or scalar carrier"
            )
        );
    }
    module.execution.declaration_contracts[0].structural_parameters[0].access =
        StructuralAccess::WriteOnlyBorrow;
    assert_eq!(
        receive(&module),
        malformed("structural read predicate has no readable declared root")
    );
}

#[test]
fn modal_and_universal_propositions_validate_nested_scalar_observations() {
    let (module, structural_type_id, input, _) = bodyless_contract_module();
    let binder = PlaceId::new(99).unwrap();
    let valid_path = vec![ScalarReadProjection::Alignment];

    // A valid Universal proposition referencing its own bound place is accepted.
    let mut valid_universal = module.clone();
    valid_universal.execution.declaration_contracts[0].requires = vec![Proposition::Universal {
        carrier: structural_type_id,
        binder,
        body: Box::new(alignment_predicate(binder, valid_path.clone())),
    }];
    assert_eq!(receive(&valid_universal).unwrap(), valid_universal);

    // Invalid scalar observations nested inside IsMere, Squash, Boxed, or Universal must be rejected.
    let bad_inner = alignment_predicate(input, nonexistent_field_path());
    for wrapped in [
        Proposition::IsMere(Box::new(bad_inner.clone())),
        Proposition::Squash(Box::new(bad_inner.clone())),
        Proposition::Boxed(Box::new(bad_inner.clone())),
        Proposition::Universal {
            carrier: structural_type_id,
            binder,
            body: Box::new(bad_inner),
        },
    ] {
        let mut changed = module.clone();
        changed.execution.declaration_contracts[0].requires = vec![wrapped];
        assert_eq!(
            receive(&changed),
            malformed(
                "structural read predicate disagrees with its declaration path or scalar carrier"
            )
        );
    }

    // A Universal proposition naming an undeclared carrier type must be rejected.
    let mut unknown_carrier = module;
    unknown_carrier.execution.declaration_contracts[0].requires = vec![Proposition::Universal {
        carrier: StructuralTypeId::new(42).unwrap(),
        binder,
        body: Box::new(alignment_predicate(binder, valid_path)),
    }];
    assert_eq!(
        receive(&unknown_carrier),
        malformed("universal proposition names an unknown carrier type")
    );
}
