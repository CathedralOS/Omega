// Wire round-trip and negative-mutation tests for routed scalar qualifications, declaration contracts, and closed-reach callback telescopes.

use super::entry_tests::{identity_table, unit_machine};
use super::module_wire::encode_raw;
use crate::{decode_module, encode_module, semantic_fingerprint};
use semantic_vocabulary::{
    DomainSemanticId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId,
    Proposition, ScalarDomainId, ScalarQualificationSetId, ScalarTerm, ScalarType, ValueId,
};
use terminal_psi::{
    BoundaryCompletion, BoundaryDeclarationRole, BoundaryParameterKind, BoundaryRequirementKind,
    CheckedMachineSpecialization, ClosedReachApplication, ContractClause,
    NominalDeclarationIdentity, ScalarDomainDeclaration, ScalarDomainEstablishmentRoute,
    ScalarDomainPredicate, ScalarQualificationSet, ScalarReturnOrigin, ScalarReturnQualification,
    ScalarReturnSite, TerminalIdentityIndex, TerminalMachineResult, TerminalModule, Terminator,
    ValueDeclaration,
};

fn module() -> TerminalModule {
    let machine_id = MachineId::new(1).unwrap();
    let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let subject = ValueId::new(1).unwrap();
    let result = ValueId::new(2).unwrap();
    let domain = ScalarDomainId::new(1).unwrap();
    let qualifications = ScalarQualificationSetId::new(1);
    let predicate = Proposition::LessOrEqual(
        ScalarTerm::Integer {
            scalar_type: scalar_type.as_integer().unwrap(),
            value: IntegerValue::Signed(0),
        },
        ScalarTerm::Value {
            id: subject,
            scalar_type,
        },
    );
    let guarantee = predicate.clone();
    let guarantee = guarantee.remapped_value_ids(|_| result).unwrap();
    let mut machine = unit_machine(machine_id);
    machine.declaration.as_mut().unwrap().callable = TerminalIdentityIndex(3);
    machine.declaration.as_mut().unwrap().semantic_declaration = TerminalIdentityIndex(1);
    machine.parameter_order.push(BoundaryParameterKind::Scalar);
    machine.parameters.push(ValueDeclaration {
        id: subject,
        scalar_type,
        qualifications: ScalarQualificationSetId::ZERO,
    });
    machine.result = TerminalMachineResult::Scalar(ValueDeclaration {
        id: result,
        scalar_type,
        qualifications,
    });
    machine.blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(1).unwrap(),
        value: subject,
        cleanup_actions: Vec::new(),
    };
    machine.contract.ensures.push(ContractClause {
        obligation: ObligationId::new(1).unwrap(),
        proposition: guarantee,
    });
    let mut module = TerminalModule::for_entry(machine_id);
    module.identities = identity_table(4);
    module.machines.push(machine);
    module
        .types
        .scalar_qualifications
        .domains
        .push(ScalarDomainDeclaration {
            required_memberships: Some(Vec::new()),
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(4),
            carrier: scalar_type,
            predicate: Some(ScalarDomainPredicate {
                subject,
                proposition: predicate,
            }),
            establishment_routes: Some(vec![ScalarDomainEstablishmentRoute::ExactMachine {
                declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
                machine_identity: TerminalIdentityIndex(3),
            }]),
            access_policy: None,
        });
    module
        .types
        .scalar_qualifications
        .sets
        .push(ScalarQualificationSet {
            id: qualifications,
            domains: vec![domain],
        });
    module
        .types
        .scalar_qualifications
        .returns
        .push(ScalarReturnQualification {
            site: ScalarReturnSite::NormalExit,
            machine: machine_id,
            edge: EdgeId::new(1).unwrap(),
            source: subject,
            result,
            domain,
            origins: vec![ScalarReturnOrigin::Established { route: 0 }],
        });
    module
}

// A qualified input carries its domain predicate in the ordinary entry
// contract, independently of whether this machine may establish membership.
fn qualify_input(module: &mut TerminalModule) {
    let qualifications = module.types.scalar_qualifications.sets[0].id;
    let predicate = module.types.scalar_qualifications.domains[0]
        .predicate
        .as_ref()
        .unwrap()
        .proposition
        .clone();
    let machine = &mut module.machines[0];
    let input = &mut machine.parameters[0];
    input.qualifications = qualifications;
    let predicate = predicate.remapped_value_ids(|_| input.id).unwrap();
    machine.requires.push(predicate);
}

#[test]
fn routed_scalar_result_round_trips_and_commits_predicate_and_origin() {
    let module = module();
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);
    let original = semantic_fingerprint(&module).unwrap();
    let mut changed = module.clone();
    changed.types.scalar_qualifications.domains[0]
        .predicate
        .as_mut()
        .unwrap()
        .proposition = Proposition::Truth;
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
    let mut changed = module.clone();
    changed.types.scalar_qualifications.returns[0].origins = vec![ScalarReturnOrigin::Forwarded];
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
}

#[test]
fn scalar_boundary_result_retains_membership_and_rejects_detached_types() {
    use terminal_psi::{
        BoundaryMachineDeclaration, BoundaryMachineResult, Operation, OperationKind,
        OperationResult,
    };
    let mut module = module();
    let result = module.machines[0].result.scalar().unwrap().value_type();
    let boundary = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
    module
        .interfaces
        .boundary_machines
        .push(BoundaryMachineDeclaration {
            numeric_intrinsic: None,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            declaration: None,
            role: BoundaryDeclarationRole::Callable,
            id: boundary,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity: TerminalIdentityIndex(1),
            attachment: None,
            owner: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Scalar(result),
            requires: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            reference_outputs: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
        });
    module.machines[0].blocks[0].operations.push(Operation {
        id: semantic_vocabulary::OperationId::new(1).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        result: OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(3).unwrap(),
            scalar_type: result.scalar_type,
            qualifications: result.qualifications,
        }),
        kind: OperationKind::BoundaryCall {
            boundary,
            arguments: Vec::new(),
            structural_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            requirement_obligations: Vec::new(),
        },
    });
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    for mutation in 0..4 {
        let mut malformed = module.clone();
        let BoundaryMachineResult::Scalar(declared) =
            &mut malformed.interfaces.boundary_machines[0].result
        else {
            panic!("scalar declaration");
        };
        match mutation {
            0 => declared.qualifications = ScalarQualificationSetId::new(99),
            1 => declared.scalar_type = ScalarType::Boolean,
            2 => declared.qualifications = ScalarQualificationSetId::ZERO,
            _ => {
                let OperationResult::Scalar(actual) =
                    &mut malformed.machines[0].blocks[0].operations[0].result
                else {
                    panic!("scalar operation");
                };
                actual.qualifications = ScalarQualificationSetId::ZERO;
            }
        }
        assert!(
            decode_module(&encode_raw(&malformed).unwrap()).is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn routed_scalar_completion_retains_the_exact_formation_edge() {
    use terminal_psi::ScalarReturnSite;
    let mut module = module();
    let machine = &mut module.machines[0];
    let mut completion = machine.blocks[0].clone();
    completion.id = semantic_vocabulary::BlockId::new(2).unwrap();
    let destination = ValueId::new(3).unwrap();
    completion.parameters.push(ValueDeclaration {
        id: destination,
        ..machine.result.scalar().unwrap()
    });
    completion.terminator = Terminator::Return {
        edge: EdgeId::new(2).unwrap(),
        value: destination,
        cleanup_actions: Vec::new(),
    };
    machine.blocks[0].terminator = Terminator::Jump {
        edge: EdgeId::new(1).unwrap(),
        target: completion.id,
        arguments: vec![machine.parameters[0].id],
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    machine.blocks.push(completion);
    let formation = &mut module.types.scalar_qualifications.returns[0];
    formation.site = ScalarReturnSite::Completion {
        argument_ordinal: 0,
    };
    formation.result = destination;
    let mut returned = formation.clone();
    returned.site = ScalarReturnSite::NormalExit;
    returned.edge = EdgeId::new(2).unwrap();
    returned.source = destination;
    returned.result = machine.result.scalar().unwrap().id;
    returned.origins = vec![ScalarReturnOrigin::Forwarded];
    module.types.scalar_qualifications.returns.push(returned);
    let predicate = module.types.scalar_qualifications.domains[0]
        .predicate
        .as_ref()
        .unwrap()
        .proposition
        .clone();
    let predicate = predicate.remapped_value_ids(|_| destination).unwrap();
    module
        .proofs
        .scalar_block_invariants
        .push(terminal_psi::ScalarBlockInvariant {
            machine: module.machines[0].id,
            header: semantic_vocabulary::BlockId::new(2).unwrap(),
            predicate,
            arrivals: vec![terminal_psi::ScalarBlockInvariantArrival {
                edge: EdgeId::new(1).unwrap(),
                obligation: ObligationId::new(2).unwrap(),
            }],
        });
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    let mut missing_predicate = module.clone();
    missing_predicate.proofs.scalar_block_invariants.clear();
    assert_eq!(
        decode_module(&encode_raw(&missing_predicate).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "scalar establishment completion lost its declared predicate obligation",
        ))
    );
    for mutation in 0..5 {
        let mut malformed = module.clone();
        match mutation {
            0 => {
                malformed.types.scalar_qualifications.returns.remove(0);
            }
            1 => {
                malformed.types.scalar_qualifications.returns[0].edge = EdgeId::new(2).unwrap();
            }
            2 => {
                malformed.types.scalar_qualifications.returns[0].site =
                    ScalarReturnSite::Completion {
                        argument_ordinal: 1,
                    };
            }
            3 => {
                malformed.types.scalar_qualifications.returns[0].origins =
                    vec![ScalarReturnOrigin::Forwarded];
            }
            _ => {
                malformed.types.scalar_qualifications.returns[0].origins =
                    vec![ScalarReturnOrigin::Vacuous];
            }
        }
        assert!(
            decode_module(&encode_raw(&malformed).unwrap()).is_err(),
            "mutation {mutation}"
        );
    }
    module.types.scalar_qualifications.domains[0].establishment_routes = None;
    module.types.scalar_qualifications.domains[0].predicate = None;
    module.types.scalar_qualifications.returns[0].origins = vec![ScalarReturnOrigin::Vacuous];
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
}

#[test]
fn routed_scalar_result_rejects_detached_or_forged_transport() {
    type Mutation = fn(&mut TerminalModule);
    for (label, mutate) in [
        (
            "missing return row",
            (|module| module.types.scalar_qualifications.returns.clear()) as Mutation,
        ),
        ("wrong edge", |module| {
            module.types.scalar_qualifications.returns[0].edge = EdgeId::new(9).unwrap()
        }),
        ("wrong source", |module| {
            module.types.scalar_qualifications.returns[0].source = ValueId::new(9).unwrap()
        }),
        ("wrong result", |module| {
            module.types.scalar_qualifications.returns[0].result = ValueId::new(9).unwrap()
        }),
        ("wrong issuer", |module| {
            module.types.scalar_qualifications.domains[0]
                .establishment_routes
                .as_mut()
                .unwrap()[0] = ScalarDomainEstablishmentRoute::ExactMachine {
                declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
                machine_identity: TerminalIdentityIndex(2),
            }
        }),
        ("missing predicate", |module| {
            module.types.scalar_qualifications.domains[0].predicate = None
        }),
        ("missing result predicate", |module| {
            module.machines[0].contract.ensures.clear()
        }),
        ("substituted predicate", |module| {
            module.machines[0].contract.ensures[0].proposition = Proposition::Truth
        }),
        ("wrong subject carrier", |module| {
            module.types.scalar_qualifications.domains[0]
                .predicate
                .as_mut()
                .unwrap()
                .proposition = Proposition::Equal(
                ScalarTerm::Value {
                    id: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::Boolean,
                },
                ScalarTerm::Boolean(true),
            );
        }),
        ("false forwarding", |module| {
            module.types.scalar_qualifications.returns[0].origins =
                vec![ScalarReturnOrigin::Forwarded]
        }),
        ("missing origin", |module| {
            module.types.scalar_qualifications.returns[0]
                .origins
                .clear()
        }),
        ("wrong route", |module| {
            module.types.scalar_qualifications.returns[0].origins =
                vec![ScalarReturnOrigin::Established { route: 1 }]
        }),
    ] {
        let mut candidate = module();
        mutate(&mut candidate);
        assert!(
            decode_module(&encode_raw(&candidate).unwrap()).is_err(),
            "{label}"
        );
    }
}

#[test]
fn routed_scalar_forwarding_preserves_membership_without_issuer_status() {
    let mut module = module();
    qualify_input(&mut module);
    module.machines[0].declaration.as_mut().unwrap().callable = TerminalIdentityIndex(2);
    module.types.scalar_qualifications.returns[0].origins = vec![ScalarReturnOrigin::Forwarded];
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    module.machines[0].requires.clear();
    assert_eq!(
        decode_module(&encode_raw(&module).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "scalar signature lost its declared domain predicate",
        ))
    );
}

// An explicit empty issuer set can transport an existing qualification,
// but it cannot make a fresh result. The wire and semantic identity must
// retain that distinction even when both choices contain zero routes.
#[test]
fn empty_issuer_set_round_trips_without_authorizing_fresh_membership() {
    let mut denied = module();
    denied.types.scalar_qualifications.domains[0].establishment_routes = Some(Vec::new());
    // Encoding trusts its stage producer. Receiving formation validation,
    // rather than serialization, must refuse this unchanged fresh result.
    let encoded = encode_module(&denied).unwrap();
    let error =
        decode_module(&encoded).expect_err("an empty issuer set cannot establish fresh membership");
    assert!(
        matches!(error, crate::CodecError::MalformedScalarReturnFoundation { ref reason, .. }
        if reason.contains("origin authorized=false") && reason.contains("issuer=None")),
        "{error:?}"
    );

    qualify_input(&mut denied);
    denied.machines[0].declaration.as_mut().unwrap().callable = TerminalIdentityIndex(2);
    denied.types.scalar_qualifications.returns[0].origins = vec![ScalarReturnOrigin::Forwarded];
    assert_eq!(
        decode_module(&encode_module(&denied).unwrap()).unwrap(),
        denied
    );

    let mut unrestricted = denied.clone();
    unrestricted.types.scalar_qualifications.domains[0].establishment_routes = None;
    assert_eq!(
        decode_module(&encode_module(&unrestricted).unwrap()).unwrap(),
        unrestricted
    );
    assert_ne!(
        semantic_fingerprint(&denied).unwrap(),
        semantic_fingerprint(&unrestricted).unwrap()
    );

    let mut detached = denied;
    detached.machines[0].parameters[0].qualifications = ScalarQualificationSetId::ZERO;
    let error = decode_module(&encode_raw(&detached).unwrap())
        .expect_err("forwarding needs actual existing membership on its unchanged source");
    assert!(
        matches!(error, crate::CodecError::MalformedScalarReturnFoundation { ref reason, .. }
        if reason.contains("origin authorized=false")),
        "{error:?}"
    );
}

#[test]
fn declaration_contract_roundtrip_keeps_public_promises_separate_from_body() {
    let mut module = module();
    let required = semantic_vocabulary::ContractId::new(2).unwrap();
    let mut public = module.machines[0].contract.clone();
    // The body returns its input, but callers of the public contract know
    // only its qualified result, not this stronger private relationship.
    let input = module.machines[0].parameters[0];
    let result = module.machines[0].result.scalar().unwrap();
    module.machines[0].ensures.push(ContractClause {
        obligation: ObligationId::new(2).unwrap(),
        proposition: Proposition::Equal(
            ScalarTerm::Value {
                id: input.id,
                scalar_type: input.scalar_type,
            },
            ScalarTerm::Value {
                id: result.id,
                scalar_type: result.scalar_type,
            },
        ),
    });
    public.id = required;
    public.declaration.as_mut().unwrap().parameter_types = vec![TerminalIdentityIndex(3)];
    public.declaration.as_mut().unwrap().result_type = TerminalIdentityIndex(3);
    public.requires = vec![Proposition::Truth];
    public.termination = semantic_vocabulary::Termination::Terminates;
    // Receiving validation refuses a public declaration without its own
    // operational envelope, so publish one that repeats what the contract
    // already promises: no services, no suspension, guaranteed termination.
    module.execution.callables.declaration_envelopes.push(
        terminal_psi::TerminalDeclarationEnvelope {
            contract: required,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: public.published_service_ceiling.clone(),
                invocations: public
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect(),
                suspends: public.published_may_suspend,
                blocks: public.published_may_block,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        },
    );
    module.execution.declaration_contracts.push(public);
    let decoded = decode_module(&encode_module(&module).unwrap()).unwrap();
    assert_eq!(decoded, module);
    assert_eq!(
        decoded.declaration_contract(required).unwrap().requires,
        [Proposition::Truth]
    );
    assert_eq!(
        decoded.declaration_contract(required).unwrap().ensures,
        [decoded.machines[0].contract.ensures[0].clone()],
    );
    assert_eq!(decoded.machines[0].contract.ensures.len(), 2);
    assert_eq!(
        decoded.declaration_contract(required).unwrap().termination,
        semantic_vocabulary::Termination::Terminates
    );

    let mut missing_predicate = module.clone();
    missing_predicate.execution.declaration_contracts[0]
        .ensures
        .clear();
    assert_eq!(
        decode_module(&encode_raw(&missing_predicate).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "scalar signature lost its declared domain predicate",
        ))
    );

    let mut executable_requirement = module.clone();
    let body = &mut executable_requirement.machines[0];
    let operation = body
        .operations()
        .map(|operation| operation.id.get())
        .max()
        .unwrap_or(0)
        + 1;
    body.blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(operation).unwrap(),
            terminal_psi::OperationResult::Unit,
            terminal_psi::OperationKind::CallUnit {
                callee: semantic_vocabulary::MachineId::new(required.get()).unwrap(),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
    assert!(
        decode_module(&encode_raw(&executable_requirement).unwrap()).is_err(),
        "a declaration-only contract cannot supply an executable machine"
    );

    // Fixed model commitments isolate artifact reference integrity. They
    // establish no source application, selection or refinement proof.
    let mut captured = module.clone();
    captured.execution.declaration_contracts[0]
        .declaration
        .as_mut()
        .unwrap()
        .specialization = Some(CheckedMachineSpecialization {
        template_entry: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        template: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        template_callable: TerminalIdentityIndex(3),
        template_semantic_declaration: TerminalIdentityIndex(1),
        commitment: [9; 32],
        capture: Some(terminal_psi::CheckedMachineCapture {
            template_identity: TerminalIdentityIndex(1),
            template_commitment: [7; 32],
            specialization_commitment: [8; 32],
        }),
    });
    assert_eq!(
        decode_module(&encode_raw(&captured).unwrap()).unwrap(),
        captured
    );
    captured.execution.declaration_contracts[0]
        .declaration
        .as_mut()
        .unwrap()
        .specialization
        .as_mut()
        .unwrap()
        .capture
        .as_mut()
        .unwrap()
        .template_identity = TerminalIdentityIndex(99);
    assert!(
        decode_module(&encode_raw(&captured).unwrap()).is_err(),
        "a nonempty capture identity still needs its actual declaration reference"
    );

    for mutation in 0..4 {
        let mut malformed = module.clone();
        let contract = &mut malformed.execution.declaration_contracts[0];
        match mutation {
            0 => contract.id = malformed.machines[0].contract.id,
            1 => contract
                .declaration
                .as_mut()
                .unwrap()
                .parameter_types
                .clear(),
            2 => contract.parameter_order.clear(),
            _ => {
                contract.requires = vec![Proposition::Equal(
                    ScalarTerm::Value {
                        id: ValueId::new(99).unwrap(),
                        scalar_type: contract.parameters[0].scalar_type,
                    },
                    ScalarTerm::Value {
                        id: ValueId::new(99).unwrap(),
                        scalar_type: contract.parameters[0].scalar_type,
                    },
                )]
            }
        }
        assert!(
            decode_module(&encode_raw(&malformed).unwrap()).is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn previous_issuer_choice_format_refuses_before_decoding() {
    let mut bytes = b"PSITERM\0".to_vec();
    bytes.extend_from_slice(&257_u16.to_le_bytes());
    assert_eq!(
        decode_module(&bytes),
        Err(crate::CodecError::UnsupportedFormatMarker(257))
    );
}

#[test]
fn previous_body_owned_signature_format_refuses_before_decoding() {
    let mut bytes = b"PSITERM\0".to_vec();
    bytes.extend_from_slice(&256_u16.to_le_bytes());
    assert_eq!(
        decode_module(&bytes),
        Err(crate::CodecError::UnsupportedFormatMarker(256))
    );
}

#[test]
fn previous_callback_contract_format_refuses_before_decoding() {
    let mut bytes = b"PSITERM\0".to_vec();
    bytes.extend_from_slice(&253_u16.to_le_bytes());
    assert!(matches!(
        decode_module(&bytes),
        Err(crate::CodecError::UnsupportedFormatMarker(253))
    ));
}

#[test]
fn const_telescope_wire_round_trips_static_callable_records_and_refuses_bad_profiles() {
    use application_identity::conformance_identity::MachineApplicationCommitment;
    use application_identity::const_value::CanonicalConstValue;
    use application_identity::const_value::DecodedCanonicalConstValue;
    use terminal_psi::ClosedReachParameter;

    let mut module = module();
    let template = module.identities.text(TerminalIdentityIndex(3)).unwrap();
    let argument = CanonicalConstValue::from_decoded(
        &DecodedCanonicalConstValue::Record {
            type_name: "Operations".into(),
            fields: vec![
                (
                    "write".into(),
                    DecodedCanonicalConstValue::StaticCallable {
                        declaration: template.into(),
                        application: None,
                        requirement: None,
                    },
                ),
                ("enabled".into(), DecodedCanonicalConstValue::Boolean(true)),
            ],
        },
        "Operations { write, enabled: true }",
    )
    .unwrap();
    let mut commitment = MachineApplicationCommitment::new(template).unwrap();
    commitment.const_argument(&argument).unwrap();
    let commitment = commitment.finish();
    let declaration = module.machines[0].declaration.as_mut().unwrap();
    declaration.callable = TerminalIdentityIndex(2);
    declaration.specialization = Some(CheckedMachineSpecialization {
        capture: None,
        template_entry: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        template: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        template_callable: TerminalIdentityIndex(3),
        template_semantic_declaration: TerminalIdentityIndex(1),
        commitment,
    });
    let mut application = ClosedReachApplication {
        template_identity: TerminalIdentityIndex(1),
        template_base_commitment: [7; 32],
        template_commitment: [0; 32],
        suspension_dependency: false.into(),
        blocking_dependency: false.into(),
        crash_dependencies: [false.into(), false.into()],
        termination_dependency: true.into(),
        write_frame_dependency: None,
        specialization_commitment: commitment,
        parameter_kinds: vec![1],
        telescope: vec![ClosedReachParameter::Const {
            argument: argument.clone(),
        }],
        capture: None,
        reach_dependency: Default::default(),
        calls: Vec::new(),
        forwarded_calls: Vec::new(),
        forwarded_boundary_calls: Vec::new(),
    };
    application.template_commitment = terminal_psi::closed_reach_template_commitment(
        application.template_base_commitment,
        application.parameters(),
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies,
        &application.termination_dependency,
        &application.write_frame_dependency,
        |_| None,
        |_, _| Err("unused"),
    )
    .unwrap();
    module.machines[0].closed_reach_application = Some(application);
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(decoded, module);
    assert_eq!(encode_module(&decoded).unwrap(), bytes);
    let ClosedReachParameter::Const {
        argument: transported,
    } = &decoded.machines[0]
        .closed_reach_application
        .as_ref()
        .unwrap()
        .telescope[0]
    else {
        unreachable!()
    };
    assert_eq!(transported, &argument);
    assert_eq!(transported.decode_encoding(), argument.decode_encoding());

    for encoding in [
        "unknown-static-atom0:".to_owned(),
        format!("{}junk", argument.encoding),
        argument.encoding.replacen("record", "record0", 1),
    ] {
        let mut malformed = module.clone();
        let ClosedReachParameter::Const { argument } = &mut malformed.machines[0]
            .closed_reach_application
            .as_mut()
            .unwrap()
            .telescope[0]
        else {
            unreachable!()
        };
        argument.encoding = encoding.into();
        let error = decode_module(&encode_raw(&malformed).unwrap()).unwrap_err();
        assert_eq!(
            error,
            crate::CodecError::MalformedStructuralFoundation(
                "closed reach telescope has no canonical static carrier and value",
            )
        );
    }
    for mutation in 0..5 {
        let mut changed = argument.decode_encoding().unwrap();
        let DecodedCanonicalConstValue::Record { type_name, fields } = &mut changed else {
            unreachable!()
        };
        if mutation == 0 {
            fields[1].1 = DecodedCanonicalConstValue::Boolean(false);
        } else if mutation == 4 {
            *type_name = format!("{type_name}Other").into();
        } else {
            let DecodedCanonicalConstValue::StaticCallable {
                declaration,
                application,
                requirement,
            } = &mut fields[0].1
            else {
                unreachable!()
            };
            match mutation {
                1 => *declaration = format!("{declaration}::another-selected-declaration").into(),
                2 => *application = Some("another-selected-application".into()),
                _ => *requirement = Some("another-required-callable".into()),
            }
        }
        let changed =
            CanonicalConstValue::from_decoded(&changed, argument.display.clone()).unwrap();
        assert!(
            changed.is_canonical_static_value(),
            "the replay forgery is well formed"
        );
        let mut stale = module.clone();
        let ClosedReachParameter::Const { argument } = &mut stale.machines[0]
            .closed_reach_application
            .as_mut()
            .unwrap()
            .telescope[0]
        else {
            unreachable!()
        };
        *argument = changed;
        let error = decode_module(&encode_raw(&stale).unwrap()).unwrap_err();
        assert_eq!(
            error,
            crate::CodecError::MalformedStructuralFoundation(
                "machine application arguments differ from their retained commitment",
            ),
            "mutation {mutation}"
        );
    }
}

#[test]
fn routed_specialization_retains_its_callback_contract_and_exact_issuer() {
    let mut module = module();
    // Even an empty application commits to its original callable. A
    // placeholder hash would fail before the acquisition and issuer checks.
    let commitment = application_identity::conformance_identity::MachineApplicationCommitment::new(
        module.identities.text(TerminalIdentityIndex(3)).unwrap(),
    )
    .unwrap()
    .finish();
    let declaration = module.machines[0].declaration.as_mut().unwrap();
    declaration.callable = TerminalIdentityIndex(2);
    declaration.specialization = Some(CheckedMachineSpecialization {
        capture: None,
        template_entry: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        template: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        template_callable: TerminalIdentityIndex(3),
        template_semantic_declaration: TerminalIdentityIndex(1),
        commitment,
    });
    module.machines[0].closed_reach_application = Some(ClosedReachApplication {
        template_identity: TerminalIdentityIndex(1),
        template_base_commitment: [7; 32],
        template_commitment: terminal_psi::closed_reach_template_commitment(
            [7; 32],
            [],
            &false.into(),
            &false.into(),
            &[false.into(), false.into()],
            &true.into(),
            &None,
            |_| None,
            |_, _| Err("unused"),
        )
        .unwrap(),
        suspension_dependency: false.into(),
        blocking_dependency: false.into(),
        crash_dependencies: [false.into(), false.into()],
        termination_dependency: true.into(),
        write_frame_dependency: None,
        specialization_commitment: commitment,
        parameter_kinds: Vec::new(),
        telescope: Vec::new(),
        capture: None,
        reach_dependency: Default::default(),
        calls: Vec::new(),
        forwarded_calls: Vec::new(),
        forwarded_boundary_calls: Vec::new(),
    });
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    let mut stale_commitment = module.clone();
    stale_commitment.machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .specialization
        .as_mut()
        .unwrap()
        .commitment = [9; 32];
    stale_commitment.machines[0]
        .closed_reach_application
        .as_mut()
        .unwrap()
        .specialization_commitment = [9; 32];
    assert_eq!(
        decode_module(&encode_raw(&stale_commitment).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "machine application arguments differ from their retained commitment",
        ))
    );
    let mut missing = module.clone();
    missing.machines[0].closed_reach_application = None;
    assert_eq!(
        decode_module(&encode_raw(&missing).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "checked specialization has no retained application",
        ))
    );
    let mut another_template = module.clone();
    another_template.machines[0]
        .closed_reach_application
        .as_mut()
        .unwrap()
        .template_identity = TerminalIdentityIndex(2);
    assert_eq!(
        decode_module(&encode_raw(&another_template).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "closed reach application differs from its checked template identity",
        ))
    );
    let mut another_specialization = module.clone();
    another_specialization.machines[0]
        .closed_reach_application
        .as_mut()
        .unwrap()
        .specialization_commitment = [8; 32];
    assert_eq!(
        decode_module(&encode_raw(&another_specialization).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "closed reach application differs from its checked declaration commitment",
        ))
    );
    {
        let application = module.machines[0]
            .closed_reach_application
            .as_mut()
            .unwrap();
        application.parameter_kinds = vec![3];
        application.telescope = vec![terminal_psi::ClosedReachParameter::Machine(
            terminal_psi::ClosedReachMachineBinding {
                nominal_requirement: None,
                requirement_parameter_kinds: Vec::new(),
                requirement_arguments: Vec::new(),
                upper_bound: Some(Vec::new()),
                upper_bound_may_suspend: true,
                upper_bound_may_block: false,
                upper_bound_crashes: [true, true],
                upper_bound_terminates: false,
                selected_may_suspend: false,
                selected_may_block: false,
                selected_crashes: [false, false],
                selected_terminates: false,
                selected_identity: TerminalIdentityIndex(2),
                selected_contract_commitment: [3; 32],
                selected_reach: Vec::new(),
                selected_writes: None,
                callee: None,
                schema: None,
            },
        )];
        application.suspension_dependency = terminal_psi::ContractDependency {
            concrete: false,
            parameters: vec![0],
        };
        application.template_commitment = terminal_psi::closed_reach_template_commitment(
            application.template_base_commitment,
            application.parameters(),
            &application.suspension_dependency,
            &application.blocking_dependency,
            &application.crash_dependencies,
            &application.termination_dependency,
            &application.write_frame_dependency,
            |_| None,
            |_, _| Err("unused"),
        )
        .unwrap();
    }
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    // effects.md: a binder's crash bounds admit only selections within
    // each allowed cause (`[false, false]` is `crashes none`), and the
    // bounds are committed so dropping one changes the template commitment.
    {
        let crash_bound = |bounds: [bool; 2], crashes: [bool; 2], recommit: bool| {
            let mut changed = module.clone();
            let application = changed.machines[0]
                .closed_reach_application
                .as_mut()
                .unwrap();
            let terminal_psi::ClosedReachParameter::Machine(binding) =
                &mut application.telescope[0]
            else {
                panic!("the telescope holds one machine binder");
            };
            binding.upper_bound_crashes = bounds;
            binding.selected_crashes = crashes;
            if recommit {
                application.template_commitment = terminal_psi::closed_reach_template_commitment(
                    application.template_base_commitment,
                    application.parameters(),
                    &application.suspension_dependency,
                    &application.blocking_dependency,
                    &application.crash_dependencies,
                    &application.termination_dependency,
                    &application.write_frame_dependency,
                    |_| None,
                    |_, _| Err("unused"),
                )
                .unwrap();
            }
            changed
        };
        let crash_free = crash_bound([false, false], [false, false], true);
        assert_eq!(
            decode_module(&encode_module(&crash_free).unwrap()).unwrap(),
            crash_free
        );
        assert_eq!(
            decode_module(&encode_raw(&crash_bound([false, false], [true, false], true)).unwrap()),
            Err(crate::CodecError::MalformedStructuralFoundation(
                "selected callback crash routes exceed its requirement bound",
            ))
        );
        assert_eq!(
            decode_module(&encode_raw(&crash_bound([true, false], [false, true], true)).unwrap()),
            Err(crate::CodecError::MalformedStructuralFoundation(
                "selected callback crash routes exceed its requirement bound",
            ))
        );
        assert_eq!(
            decode_module(
                &encode_raw(&crash_bound([false, false], [false, false], false)).unwrap()
            ),
            Err(crate::CodecError::MalformedStructuralFoundation(
                "closed callback contract differs from its committed bounds or dependencies",
            ))
        );
    }
    // A captured helper still uses the callback supplied to its method.
    // The guard names that method slot after the capture's type slot.
    let capture_commitment = {
        let application = module.machines[0]
            .closed_reach_application
            .as_mut()
            .unwrap();
        application.suspension_dependency.parameters = vec![1];
        let capture_telescope = vec![terminal_psi::ClosedReachParameter::Type {
            argument: "u32".into(),
        }];
        let capture_commitment = terminal_psi::closed_reach_template_commitment(
            [8; 32],
            capture_telescope.iter().chain(&application.telescope),
            &application.suspension_dependency,
            &application.blocking_dependency,
            &application.crash_dependencies,
            &application.termination_dependency,
            &application.write_frame_dependency,
            |_| None,
            |_, _| Err("unused"),
        )
        .unwrap();
        application.capture = Some(terminal_psi::ClosedReachCapture {
            template_identity: TerminalIdentityIndex(1),
            template_base_commitment: [8; 32],
            template_commitment: capture_commitment,
            suspension_dependency: application.suspension_dependency.clone(),
            blocking_dependency: application.blocking_dependency.clone(),
            crash_dependencies: application.crash_dependencies.clone(),
            termination_dependency: application.termination_dependency.clone(),
            write_frame_dependency: application.write_frame_dependency.clone(),
            specialization_commitment: [6; 32],
            parameter_kinds: vec![0],
            telescope: capture_telescope,
        });
        application.template_commitment = terminal_psi::closed_reach_template_commitment(
            application.template_base_commitment,
            application.parameters(),
            &application.suspension_dependency,
            &application.blocking_dependency,
            &application.crash_dependencies,
            &application.termination_dependency,
            &application.write_frame_dependency,
            |_| None,
            |_, _| Err("unused"),
        )
        .unwrap();
        capture_commitment
    };
    module.machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .specialization
        .as_mut()
        .unwrap()
        .capture = Some(terminal_psi::CheckedMachineCapture {
        template_identity: TerminalIdentityIndex(1),
        template_commitment: capture_commitment,
        specialization_commitment: [6; 32],
    });
    let preserved = module.clone();
    module.machines[0]
        .closed_reach_application
        .as_mut()
        .unwrap()
        .suspension_dependency
        .parameters = vec![2];
    assert_eq!(
        decode_module(&encode_raw(&module).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "published callback dependency is not a normalized term over its telescope",
        ))
    );
    module = preserved.clone();
    if let terminal_psi::ClosedReachParameter::Machine(binding) = &mut module.machines[0]
        .closed_reach_application
        .as_mut()
        .unwrap()
        .telescope[0]
    {
        binding.selected_may_suspend = true;
    }
    assert_eq!(
        decode_module(&encode_raw(&module).unwrap()),
        Err(crate::CodecError::MalformedStructuralFoundation(
            "closed callback substitution differs from its published operational contract",
        ))
    );
    module = preserved;
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    module.machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .specialization
        .as_mut()
        .unwrap()
        .template_callable = TerminalIdentityIndex(4);
    let error = decode_module(&encode_raw(&module).unwrap())
        .expect_err("another template callable cannot supply exact issuer authority");
    assert!(
        matches!(error, crate::CodecError::MalformedScalarReturnFoundation { ref reason, .. }
        if reason.contains("origin authorized=false")),
        "{error:?}"
    );
}

#[test]
fn boundary_operational_dependencies_and_forwarded_boundary_calls_roundtrip_and_reject_tampering() {
    use semantic_vocabulary::{BoundaryMachineId, CrashCause, MachineId, OperationId, Termination};
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryRequirementKind, CallSite, CheckedBoundaryCallable,
        CheckedBoundaryExecution, ClosedForwardedBoundaryCall, ClosedReachApplication,
        ClosedReachArgument, ClosedReachParameter, ContractDependency, CrashRouteBucket,
        CrashRouteGuard, NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
        TerminalBoundaryEnvelope, TerminalCallableEnvelope, TerminalCallableTermination,
        TerminalIdentityTableBuilder, TerminalModule,
    };

    let mut module = TerminalModule::declarations();
    let mut identities = TerminalIdentityTableBuilder::default();
    let worker_identity = identities.intern("test::worker");
    let worker_callable = identities.intern("worker");
    let boundary_identity = identities.intern("test::Runner::run");
    let boundary_owner = NominalDeclarationIdentity::new(identities.intern("test::Runner"));
    let wrapper_identity = identities.intern("test::wrap");
    let wrapper_callable = identities.intern("wrap");
    let unit_identity = identities.intern("unit");
    module.identities = identities.build();

    let worker_id = MachineId::new(1).unwrap();
    let wrapper_id = MachineId::new(2).unwrap();
    let boundary_id = BoundaryMachineId::new(1).unwrap();
    let call_op = OperationId::new(1).unwrap();

    let mut worker = crate::semantic_module::entry_tests::unit_machine(worker_id);
    worker.contract.termination = Termination::Terminates;
    let worker_declaration = worker.declaration.as_mut().unwrap();
    worker_declaration.semantic_declaration = worker_identity;
    worker_declaration.callable = worker_callable;
    worker_declaration.result_type = unit_identity;
    worker_declaration.contract = [3; 32];
    worker_declaration.published_may_suspend = false;
    worker_declaration.published_may_block = false;
    let worker_contract = worker_declaration.contract;

    let mut boundary_source = worker_declaration.clone();
    boundary_source.semantic_declaration = boundary_identity;
    boundary_source.callable = boundary_identity;
    boundary_source.machine = boundary_owner.clone();
    boundary_source.state = boundary_owner.clone();
    boundary_source.contract = [4; 32];
    boundary_source.specialization = Some(terminal_psi::CheckedMachineSpecialization {
        capture: None,
        template_entry: boundary_owner.clone(),
        template: boundary_owner.clone(),
        template_callable: boundary_identity,
        template_semantic_declaration: boundary_identity,
        commitment: [9; 32],
    });

    let deps: [ContractDependency<bool, Vec<u32>>; 5] = [
        ContractDependency {
            concrete: false,
            parameters: Vec::new(),
        },
        ContractDependency {
            concrete: false,
            parameters: vec![0],
        },
        ContractDependency {
            concrete: true,
            parameters: Vec::new(),
        },
        ContractDependency {
            concrete: false,
            parameters: vec![0],
        },
        ContractDependency {
            concrete: false,
            parameters: Vec::new(),
        },
    ];

    module
        .interfaces
        .boundary_machines
        .push(BoundaryMachineDeclaration {
            id: boundary_id,
            declaration: Some(CheckedBoundaryCallable {
                service_declaration: [5; 32],
                source: boundary_source,
                execution: CheckedBoundaryExecution::Provider,
                method_arguments: vec![ClosedReachArgument::Machine {
                    identity: worker_identity,
                    contract_commitment: worker_contract,
                }],
                operational_dependencies: Some(Box::new(deps.clone())),
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: boundary_identity,
            owner: boundary_owner,
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: vec![CrashRouteBucket {
                cause: CrashCause::Trap,
                alternatives: vec![CrashRouteGuard::Truth],
            }],
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        });
    module
        .execution
        .callables
        .boundary_envelopes
        .push(Some(TerminalBoundaryEnvelope {
            boundary: boundary_id,
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        }));

    let mut wrapper = crate::semantic_module::entry_tests::unit_machine(wrapper_id);
    wrapper.contract.termination = Termination::Terminates;
    wrapper.crash_routes = vec![CrashRouteBucket {
        cause: CrashCause::Trap,
        alternatives: vec![CrashRouteGuard::Truth],
    }];
    wrapper.blocks[0].operations.push(Operation::unsuspended(
        call_op,
        OperationResult::Unit,
        OperationKind::BoundaryCall {
            boundary: boundary_id,
            arguments: Vec::new(),
            structural_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            requirement_obligations: Vec::new(),
        },
    ));
    let wrapper_declaration = wrapper.declaration.as_mut().unwrap();
    wrapper_declaration.semantic_declaration = wrapper_identity;
    wrapper_declaration.callable = wrapper_callable;
    wrapper_declaration.result_type = unit_identity;
    wrapper_declaration.contract = [6; 32];
    wrapper_declaration.published_may_suspend = false;
    wrapper_declaration.published_may_block = false;
    let telescope = vec![ClosedReachParameter::Machine(
        terminal_psi::ClosedReachMachineBinding {
            nominal_requirement: None,
            requirement_parameter_kinds: Vec::new(),
            requirement_arguments: Vec::new(),
            upper_bound: Some(Vec::new()),
            upper_bound_may_suspend: false,
            upper_bound_may_block: true,
            upper_bound_crashes: [true, true],
            upper_bound_terminates: true,
            selected_may_suspend: false,
            selected_may_block: false,
            selected_crashes: [false, false],
            selected_terminates: true,
            selected_identity: worker_identity,
            selected_contract_commitment: worker_contract,
            selected_reach: Vec::new(),
            selected_writes: None,
            callee: Some(worker_id),
            schema: None,
        },
    )];
    let mut commitment_builder =
        application_identity::conformance_identity::MachineApplicationCommitment::new(
            module.identities.text(wrapper_callable).unwrap(),
        )
        .unwrap();
    commitment_builder
        .machine_argument(module.identities.text(worker_identity).unwrap())
        .unwrap();
    let spec_commitment = commitment_builder.finish();
    wrapper_declaration.specialization = Some(terminal_psi::CheckedMachineSpecialization {
        capture: None,
        template_entry: NominalDeclarationIdentity::new(wrapper_identity),
        template: NominalDeclarationIdentity::new(wrapper_identity),
        template_callable: wrapper_callable,
        template_semantic_declaration: wrapper_identity,
        commitment: spec_commitment,
    });
    let blocking_dep = ContractDependency {
        concrete: false,
        parameters: vec![0],
    };
    let trap_dep = ContractDependency {
        concrete: true,
        parameters: Vec::new(),
    };
    let abort_dep = ContractDependency {
        concrete: false,
        parameters: vec![0],
    };
    let template_commitment = terminal_psi::closed_reach_template_commitment(
        [8; 32],
        telescope.iter(),
        &false.into(),
        &blocking_dep,
        &[trap_dep.clone(), abort_dep.clone()],
        &false.into(),
        &None,
        |_| None,
        |_, _| Err("unused"),
    )
    .unwrap();
    wrapper.closed_reach_application = Some(ClosedReachApplication {
        template_identity: wrapper_identity,
        template_base_commitment: [8; 32],
        template_commitment,
        suspension_dependency: false.into(),
        blocking_dependency: blocking_dep,
        crash_dependencies: [trap_dep, abort_dep],
        termination_dependency: false.into(),
        write_frame_dependency: None,
        specialization_commitment: spec_commitment,
        parameter_kinds: vec![3],
        telescope,
        capture: None,
        reach_dependency: Default::default(),
        calls: Vec::new(),
        forwarded_calls: Vec::new(),
        forwarded_boundary_calls: vec![ClosedForwardedBoundaryCall {
            site: CallSite::Operation(call_op),
            boundary: boundary_id,
            bindings: vec![(0, 0)],
        }],
    });
    module.machines.push(worker);
    module.machines.push(wrapper);

    // Positive roundtrip with operational_dependencies and forwarded_boundary_calls.
    let encoded = encode_module(&module).unwrap();
    assert_eq!(decode_module(&encoded).unwrap(), module);

    // Negative 1: concrete=true combined with non-empty parameters.
    let mut both = module.clone();
    both.interfaces.boundary_machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .operational_dependencies
        .as_mut()
        .unwrap()[1] = ContractDependency {
        concrete: true,
        parameters: vec![0],
    };
    assert!(decode_module(&encode_raw(&both).unwrap()).is_err());

    // Negative 2: duplicate / unsorted parameters.
    let mut dup = module.clone();
    dup.interfaces.boundary_machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .operational_dependencies
        .as_mut()
        .unwrap()[1]
        .parameters = vec![0, 0];
    assert!(decode_module(&encode_raw(&dup).unwrap()).is_err());

    // Negative 3: parameter index out of range of method_arguments.
    let mut oob = module.clone();
    oob.interfaces.boundary_machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .operational_dependencies
        .as_mut()
        .unwrap()[1]
        .parameters = vec![1];
    assert!(decode_module(&encode_raw(&oob).unwrap()).is_err());

    // Negative 4: concrete=true for blocking while boundary does not publish blocking.
    let mut mismatch = module.clone();
    mismatch.interfaces.boundary_machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .operational_dependencies
        .as_mut()
        .unwrap()[1] = ContractDependency {
        concrete: true,
        parameters: Vec::new(),
    };
    assert!(decode_module(&encode_raw(&mismatch).unwrap()).is_err());

    // Negative 5: forwarded_boundary_calls references a boundary without operational_dependencies.
    let mut forged = module.clone();
    forged.interfaces.boundary_machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .operational_dependencies = None;
    assert!(decode_module(&encode_raw(&forged).unwrap()).is_err());
}
