// Unit tests for membership-fact dataflow meets, transfers, invalidations, loop back-edges, return capture, and contract refinement.

use super::*;
use semantic_vocabulary::StructuralFieldId;

fn location(place: u64, fields: &[u64]) -> DescriptorLocation {
    DescriptorLocation {
        root: PlaceId::new(place).unwrap(),
        path: fields
            .iter()
            .map(|field| DescriptorPathSegment::Field(StructuralFieldId::new(*field).unwrap()))
            .collect(),
    }
}
fn fact(location: DescriptorLocation) -> Fact {
    Fact {
        subject: Subject::Storage {
            version: ContentPlaceVersion::Current,
            location,
        },
        domain: Domain::Structural(StructuralDomainId::new(1).unwrap()),
    }
}

#[test]
fn a_meet_reports_removed_facts_and_new_or_unknown_dependencies() {
    let shared = fact(location(1, &[]));
    let removed = fact(location(2, &[]));
    let image = Dependency::ValueImage(location(1, &[]));
    let referent = Dependency::Referent(location(3, &[]));
    let mut state = Facts::default();
    state.insert(shared.clone(), Some(DependencySet::from([image.clone()])));
    state.insert(removed, None);
    let mut incoming = Facts::default();
    incoming.insert(shared.clone(), Some(DependencySet::from([image.clone()])));
    assert!(state.intersect(&incoming));
    assert_eq!(state, incoming);
    incoming.insert(
        shared.clone(),
        Some(DependencySet::from([referent.clone()])),
    );
    assert!(state.intersect(&incoming));
    assert_eq!(
        state.get(&shared),
        Some(&Some(DependencySet::from([image, referent])))
    );
    assert!(!state.intersect(&incoming));
    incoming.insert(shared.clone(), None);
    assert!(state.intersect(&incoming));
    assert_eq!(state.get(&shared), Some(&None));
    assert!(!state.intersect(&incoming));
}

#[test]
fn straight_line_length_does_not_change_observations_or_retained_states() {
    use semantic_vocabulary::{DomainSemanticId, OperationId, ScalarQualificationSetId};
    use terminal_psi::{OperationKind, ScalarDomainDeclaration, ScalarQualificationSet};

    let domain = ScalarDomainId::new(1).unwrap();
    let set = ScalarQualificationSetId::new(1);
    let parameter = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        qualifications: set,
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        secrecy: Default::default(),
    };
    for length in [4, 512] {
        let operations = (1..=length)
            .map(|i| {
                Operation::unsuspended(
                    OperationId::new(i).unwrap(),
                    OperationResult::Scalar(ValueDeclaration {
                        id: ValueId::new(i + 1).unwrap(),
                        qualifications: ScalarQualificationSetId::ZERO,
                        ..parameter
                    }),
                    OperationKind::BooleanConstant { value: true },
                )
            })
            .collect();
        let mut body = crate::module_analyses::tests::machine(1, operations);
        let (id, entry) = (body.id, body.entry);
        body.contract.parameters.push(parameter);
        let mut module = TerminalModule::for_entry(id);
        module.machines.push(body);
        let catalog = &mut module.types.scalar_qualifications;
        catalog.domains.push(ScalarDomainDeclaration {
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            carrier: parameter.scalar_type,
            predicate: None,
            establishment_routes: None,
            required_memberships: None,
            access_policy: None,
        });
        catalog.sets.push(ScalarQualificationSet {
            id: set,
            domains: vec![domain],
        });
        let query = |ordinal, value| MembershipTest {
            position: (entry, ordinal),
            subject: TestedMembership::Scalar { value, domain },
        };
        let tests = [
            query(length as u32 / 2, parameter.id),
            query(length as u32, parameter.id),
            query(length as u32, ValueId::new(2).unwrap()),
        ];
        let mut answers = [false; 3];
        let facts = analyze_observations(
            &DescriptorRowSource::new(&module),
            &[id],
            &tests,
            &mut answers,
            true,
            None,
        )
        .unwrap();
        assert_eq!(answers, [true, true, false]);
        let row = facts.machine(id).unwrap();
        assert_eq!(row.peak_incoming_states, 1);
        assert_eq!(row.before.len(), 2);
        assert_eq!(
            facts.scalar_on_edge(&module, id, EdgeId::new(1).unwrap(), parameter.id, domain),
            Some(true)
        );
    }
}

#[test]
fn copying_a_value_keeps_its_actual_referent_dependency() {
    let source = location(1, &[]);
    let destination = location(2, &[]);
    let backing = location(3, &[1]);
    let mut original = Facts::default();
    original.insert(
        fact(source.clone()),
        Some(DependencySet::from([
            Dependency::ValueImage(source.clone()),
            Dependency::Referent(backing.clone()),
        ])),
    );
    let mut copied = Facts::default();
    for (fact, dependencies) in original.transferred(&[(source.clone(), destination.clone())]) {
        copied.insert(fact, dependencies);
    }
    copied.invalidate(&[source]);
    assert!(
        copied.contains_key(&fact(destination.clone())),
        "the new value owns its image independently"
    );
    copied.invalidate(&[location(3, &[2])]);
    assert!(
        copied.contains_key(&fact(destination.clone())),
        "a disjoint sibling is unchanged"
    );
    copied.invalidate(&[backing]);
    assert!(
        copied.0.is_empty(),
        "the reference still depends on the original backing"
    );
}

#[test]
fn a_copy_cannot_restore_a_fact_after_a_simultaneous_referent_write() {
    let source = location(1, &[]);
    let destination = location(2, &[]);
    let backing = location(3, &[]);
    let mut original = Facts::default();
    original.insert(
        fact(source.clone()),
        Some(DependencySet::from([
            Dependency::ValueImage(source.clone()),
            Dependency::Referent(backing.clone()),
        ])),
    );
    let transfers = original.transferred(&[(source, destination.clone())]);
    let mut copied = Facts::default();
    copied.accept_transfers(transfers.clone(), Some(&[destination.clone(), backing]));
    assert!(
        copied.0.is_empty(),
        "the copy cannot revive a changed referent"
    );
    copied.accept_transfers(transfers.clone(), None);
    assert!(
        copied.0.is_empty(),
        "unknown writes can change the referent"
    );
    copied.accept_transfers(transfers, Some(std::slice::from_ref(&destination)));
    assert!(
        copied.contains_key(&fact(destination)),
        "the copy creates its own destination image"
    );
}

#[test]
fn copying_a_field_does_not_qualify_the_enclosing_record() {
    let source = location(1, &[1]);
    let destination = location(2, &[2]);
    let mut original = Facts::default();
    original.insert(
        fact(location(1, &[])),
        Some(DependencySet::from([Dependency::ValueImage(location(
            1,
            &[],
        ))])),
    );
    original.insert(
        fact(source.clone()),
        Some(DependencySet::from([Dependency::ValueImage(
            source.clone(),
        )])),
    );
    let copied = original.transferred(&[(source, destination.clone())]);
    assert_eq!(copied.len(), 1);
    assert_eq!(copied[0].0, fact(destination));
    assert_ne!(copied[0].0, fact(location(2, &[])));
}

#[test]
fn scalar_reads_capture_the_proven_value_and_stores_name_only_the_written_field() {
    let field = location(1, &[1]);
    let scalar = ValueId::new(8).unwrap();
    let domain = Domain::Scalar(ScalarDomainId::new(1).unwrap());
    let mut facts = Facts::default();
    facts.insert(
        Fact {
            subject: Subject::Storage {
                version: ContentPlaceVersion::Current,
                location: field.clone(),
            },
            domain,
        },
        Some(DependencySet::from([Dependency::ValueImage(field.clone())])),
    );
    for (fact, dependencies) in facts.scalar_read(&field, scalar) {
        facts.insert(fact, dependencies);
    }
    facts.invalidate(&[field]);
    assert!(facts.contains_key(&Fact {
        subject: Subject::Value(scalar),
        domain
    }));
    let stored = facts.scalar_store(scalar, &location(2, &[2]));
    assert_eq!(stored.len(), 1);
    assert_eq!(
        stored[0].0.subject,
        Subject::Storage {
            version: ContentPlaceVersion::Current,
            location: location(2, &[2])
        }
    );
    assert!(
        facts
            .scalar_store(ValueId::new(9).unwrap(), &location(2, &[2]))
            .is_empty(),
        "an equal but distinct scalar is not supplied evidence"
    );
}

fn scalar_successor_module() -> TerminalModule {
    use semantic_vocabulary::{BlockId, ContractId, DomainSemanticId, ScalarQualificationSetId};
    use terminal_psi::{
        Block, MachineContract, ScalarDomainDeclaration, ScalarQualificationCoercion,
        ScalarQualificationSet, Terminator,
    };

    let id = MachineId::new(1).unwrap();
    let entry = BlockId::new(1).unwrap();
    let target = BlockId::new(2).unwrap();
    let cast = EdgeId::new(1).unwrap();
    let domain = ScalarDomainId::new(1).unwrap();
    let set = ScalarQualificationSetId::new(1);
    let source = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        qualifications: ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    };
    let destination = ValueDeclaration {
        id: ValueId::new(2).unwrap(),
        qualifications: set,
        ..source
    };
    let mut module = TerminalModule::for_entry(id);
    let catalog = &mut module.types.scalar_qualifications;
    catalog.domains.push(ScalarDomainDeclaration {
        id: domain,
        semantic_domain: DomainSemanticId::new(1).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(1),
        carrier: source.scalar_type,
        predicate: None,
        establishment_routes: None,
        required_memberships: Some(Vec::new()),
        access_policy: None,
    });
    catalog.sets.push(ScalarQualificationSet {
        id: set,
        domains: vec![domain],
    });
    catalog.coercions.push(ScalarQualificationCoercion {
        machine: id,
        edge: cast,
        source: source.id,
        destination: destination.id,
        argument_ordinal: 0,
    });
    catalog
        .returns
        .push(terminal_psi::ScalarReturnQualification {
            machine: id,
            edge: cast,
            source: source.id,
            result: destination.id,
            domain,
            site: terminal_psi::ScalarReturnSite::Completion {
                argument_ordinal: 0,
            },
            origins: vec![terminal_psi::ScalarReturnOrigin::Vacuous],
        });
    let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
    contract.parameters.push(source);
    module.machines.push(TerminalMachine {
        id,
        entry,
        contract,
        attachment: None,
        ranked_scc: None,
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        call_formations: Default::default(),
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        blocks: vec![
            Block::plain(
                entry,
                Vec::new(),
                Terminator::Jump {
                    edge: cast,
                    target,
                    arguments: vec![source.id].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                },
            ),
            Block::plain(
                target,
                vec![destination],
                Terminator::ReturnUnit {
                    edge: EdgeId::new(2).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            ),
        ]
        .into(),
    });
    module
}

#[test]
fn scalar_successors_replay_only_when_they_can_observe_an_incoming_fact() {
    let mut module = scalar_successor_module();
    let id = module.machines[0].id;
    assert!(analyze(&module).unwrap().machine(id).is_none());
    module.types.scalar_qualifications.returns[0].origins =
        vec![terminal_psi::ScalarReturnOrigin::Forwarded];
    assert!(analyze(&module).unwrap().machine(id).is_some());
    module.types.scalar_qualifications.returns.clear();
    module.types.scalar_qualifications.domains[0].required_memberships = None;
    assert!(analyze(&module).unwrap().machine(id).is_some());
}

#[test]
fn loop_observations_meet_the_first_arrival_and_the_back_edge() {
    let mut module = scalar_successor_module();
    let catalog = &mut module.types.scalar_qualifications;
    catalog.coercions.clear();
    catalog.returns.clear();
    let domain = catalog.domains[0].id;
    let body = &mut module.machines[0];
    let id = body.id;
    let initial = body.parameters[0];
    body.parameters[0].qualifications = catalog.sets[0].id;
    let other = ValueDeclaration {
        id: ValueId::new(3).unwrap(),
        ..initial
    };
    body.parameters.push(other);
    let header = &mut body.blocks[1];
    header.parameters[0].qualifications = initial.qualifications;
    let back_edge = EdgeId::new(2).unwrap();
    let carried = header.parameters[0].id;
    header.terminator = terminal_psi::Terminator::Jump {
        edge: back_edge,
        target: header.id,
        arguments: vec![carried].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    let test = MembershipTest {
        position: (header.id, 0),
        subject: TestedMembership::Scalar {
            value: carried,
            domain,
        },
    };
    for (back_value, expected) in [(carried, true), (other.id, false)] {
        let terminal_psi::Terminator::Jump { arguments, .. } =
            &mut module.machines[0].blocks[1].terminator
        else {
            unreachable!()
        };
        arguments[0] = back_value;
        let mut answers = [false];
        let facts = analyze_observations(
            &DescriptorRowSource::new(&module),
            &[id],
            std::slice::from_ref(&test),
            &mut answers,
            true,
            None,
        )
        .unwrap();
        assert_eq!(answers, [expected]);
        assert_eq!(
            facts.scalar_on_edge(&module, id, back_edge, carried, domain),
            Some(expected)
        );
    }
}

#[test]
fn unused_public_headers_require_a_declared_normal_subject() {
    let carrier = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    let result = ValueId::new(2).unwrap();
    let domain = ScalarDomainId::new(1).unwrap();
    let mut module = TerminalModule::declarations();
    module.identities = vec![String::new(), "exact-domain-application".into()].into();
    module
        .types
        .scalar_qualifications
        .domains
        .push(terminal_psi::ScalarDomainDeclaration {
            required_memberships: Some(Vec::new()),
            predicate: None,
            id: domain,
            semantic_domain: semantic_vocabulary::DomainSemanticId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            carrier,
            establishment_routes: Some(Vec::new()),
            access_policy: None,
        });
    let mut header =
        terminal_psi::MachineContract::empty(semantic_vocabulary::ContractId::new(1).unwrap());
    header.parameters.push(ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: carrier,
        qualifications: Default::default(),
        secrecy: Default::default(),
    });
    header
        .parameter_order
        .push(terminal_psi::BoundaryParameterKind::Scalar);
    header.result = terminal_psi::TerminalMachineResult::Scalar(ValueDeclaration {
        id: result,
        scalar_type: carrier,
        qualifications: Default::default(),
        secrecy: Default::default(),
    });
    header
        .membership_ensures
        .push(RuntimeDomainMembership::Scalar {
            subject: ScalarTerm::value(result, carrier),
            domain,
        });
    module.execution.declaration_contracts.push(header);
    assert!(analyze(&module).is_ok());
    assert!(matches!(
        analyze_bodies(&module, &[MachineId::new(1).unwrap()]),
        Err(MembershipError {
            detail: "membership checking names an absent body",
            ..
        })
    ));
    module.execution.declaration_contracts[0].membership_ensures[0] =
        RuntimeDomainMembership::Scalar {
            subject: ScalarTerm::value(ValueId::new(1).unwrap(), carrier),
            domain,
        };
    assert!(
        analyze(&module).is_ok(),
        "a normal promise can name the declared input"
    );
    module.execution.declaration_contracts[0].membership_ensures[0] =
        RuntimeDomainMembership::Scalar {
            subject: ScalarTerm::value(ValueId::new(3).unwrap(), carrier),
            domain,
        };
    let error = match analyze(&module) {
        Ok(_) => panic!("the header has no result or input with this identity"),
        Err(error) => error,
    };
    assert_eq!(
        error.detail,
        "input membership must name its exact supplied formal"
    );
}

#[test]
fn refinement_uses_exact_result_membership_and_its_declared_closure() {
    let carrier = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    let mut module = TerminalModule::declarations();
    for id in 1..=3 {
        module
            .types
            .scalar_qualifications
            .domains
            .push(terminal_psi::ScalarDomainDeclaration {
                required_memberships: Some(if id == 2 {
                    vec![semantic_vocabulary::DomainSemanticId::new(1).unwrap()]
                } else {
                    Vec::new()
                }),
                predicate: None,
                id: ScalarDomainId::new(id).unwrap(),
                semantic_domain: semantic_vocabulary::DomainSemanticId::new(id).unwrap(),
                identity: terminal_psi::TerminalIdentityIndex(id as u32),
                carrier,
                establishment_routes: Some(Vec::new()),
                access_policy: None,
            });
    }
    let set = semantic_vocabulary::ScalarQualificationSetId::new(1);
    module
        .types
        .scalar_qualifications
        .sets
        .push(terminal_psi::ScalarQualificationSet {
            id: set,
            domains: vec![ScalarDomainId::new(2).unwrap()],
        });
    let required = terminal_psi::TerminalMachineResult::Scalar(ValueDeclaration {
        id: ValueId::new(4).unwrap(),
        scalar_type: carrier,
        qualifications: Default::default(),
        secrecy: Default::default(),
    });
    let selected = terminal_psi::TerminalMachineResult::Scalar(ValueDeclaration {
        id: ValueId::new(9).unwrap(),
        scalar_type: carrier,
        qualifications: set,
        secrecy: Default::default(),
    });
    let promise = |domain| RuntimeDomainMembership::Scalar {
        subject: ScalarTerm::value(ValueId::new(4).unwrap(), carrier),
        domain: ScalarDomainId::new(domain).unwrap(),
    };
    normal_result_membership_refinement(&module, &required, &[promise(1)], &selected, &[]).unwrap();
    assert_eq!(
        normal_result_membership_refinement(&module, &required, &[promise(3)], &selected, &[])
            .unwrap_err(),
        "selected callable contract does not provide its required normal-result membership"
    );
    let mut facts = Facts::default();
    facts.insert(
        Fact {
            subject: Subject::Value(ValueId::new(9).unwrap()),
            domain: Domain::Scalar(ScalarDomainId::new(2).unwrap()),
        },
        Some(DependencySet::new()),
    );
    assert!(
        !facts.proves(
            &module,
            &Fact {
                subject: Subject::Value(ValueId::new(8).unwrap()),
                domain: Domain::Scalar(ScalarDomainId::new(1).unwrap())
            }
        ),
        "the domain closure cannot change the value it names"
    );

    let mut left = Facts::default();
    left.insert_with_requirements(
        &module,
        Fact {
            subject: Subject::Value(ValueId::new(9).unwrap()),
            domain: Domain::Scalar(ScalarDomainId::new(2).unwrap()),
        },
        Some(DependencySet::new()),
    );
    let mut right = Facts::default();
    let shared = Fact {
        subject: Subject::Value(ValueId::new(9).unwrap()),
        domain: Domain::Scalar(ScalarDomainId::new(1).unwrap()),
    };
    right.insert_with_requirements(&module, shared.clone(), Some(DependencySet::new()));
    left.intersect(&right);
    assert!(
        left.contains_key(&shared),
        "both predecessors justify the weaker domain on this value"
    );
    assert!(!left.proves(
        &module,
        &Fact {
            domain: Domain::Scalar(ScalarDomainId::new(2).unwrap()),
            ..shared
        }
    ));

    use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralCaseId};
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralResultDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, TerminalMachineResult,
    };
    let structural_type_id = StructuralTypeId::new(1).unwrap();
    let case = StructuralCaseId::new(1).unwrap();
    let field = StructuralFieldId::new(1).unwrap();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            id: structural_type_id,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(2),
                        id: case,
                        identity: TerminalIdentityIndex(2),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: TerminalIdentityIndex(3),
                            inline_carrier: None,
                            id: field,
                            identity: TerminalIdentityIndex(3),
                            relevance: language_core::BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(carrier),
                            storage: None,
                        }],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(6),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(6),
                        fields: Vec::new(),
                    },
                ],
            },
        });
    module
        .types
        .scalar_qualifications
        .fields
        .push(terminal_psi::ScalarFieldQualification {
            field,
            value_type: semantic_vocabulary::QualifiedScalarType {
                scalar_type: carrier,
                qualifications: set,
                secrecy: Default::default(),
            },
        });
    let result = TerminalMachineResult::Structural(StructuralResultDeclaration {
        place: PlaceId::new(11).unwrap(),
        structural_type: structural_type_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    });
    assert_eq!(
        declared_scalar_domains(
            &module,
            &StructuralTypeIndex::new(&module.types.structural_types),
            structural_type_id,
            &DescriptorLocation {
                root: PlaceId::new(11).unwrap(),
                path: vec![
                    DescriptorPathSegment::Case(case),
                    DescriptorPathSegment::Field(field)
                ],
            }
        ),
        Some(&[ScalarDomainId::new(2).unwrap()][..]),
        "the case field really has the stronger declared domain"
    );
    let promise = RuntimeDomainMembership::Scalar {
        subject: ScalarTerm::IntegerField {
            root: PlaceId::new(11).unwrap(),
            path: vec![Path::Case(case), Path::Field(field)],
            version: ContentPlaceVersion::Current,
            scalar_type: carrier.as_integer().unwrap(),
        },
        domain: ScalarDomainId::new(1).unwrap(),
    };
    assert_eq!(
        normal_result_membership_refinement(&module, &result, &[promise], &result, &[])
            .unwrap_err(),
        "selected callable contract does not provide its required normal-result membership",
        "a qualified case field does not prove that the normal result has that case"
    );

    // The same formation rule applies to structural projected defaults.
    let nested = StructuralTypeId::new(2).unwrap();
    let mut nested_type = module.types.structural_types[0].clone();
    nested_type.id = nested;
    nested_type.identity = TerminalIdentityIndex(4);
    nested_type.shape = StructuralTypeShape::Record {
        fields: Vec::new(),
        storage: terminal_psi::StructuralRecordStorage::Packed,
    };
    module.types.structural_types.push(nested_type);
    let StructuralTypeShape::Sum { cases } = &mut module.types.structural_types[0].shape else {
        unreachable!()
    };
    cases[0].fields[0].field_type = StructuralFieldType::Structural(nested);
    let domain = StructuralDomainId::new(1).unwrap();
    module
        .types
        .structural_domains
        .push(terminal_psi::StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: domain,
            semantic_domain: semantic_vocabulary::DomainSemanticId::new(11).unwrap(),
            identity: TerminalIdentityIndex(5),
            carrier: nested,
            subject_identity: TerminalIdentityIndex(4),
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: None,
        });
    let TerminalMachineResult::Structural(mut selected) = result.clone() else {
        unreachable!()
    };
    selected
        .projected_qualifications
        .push(terminal_psi::StructuralPathQualification {
            path: [
                terminal_psi::StructuralPathSegment::Case(case),
                terminal_psi::StructuralPathSegment::Field(TerminalIdentityIndex(3)),
            ]
            .into(),
            domain,
        });
    assert_eq!(
        structural_declaration(
            &StructuralTypeIndex::new(&module.types.structural_types),
            None,
            selected.place,
            structural_type_id,
            &[],
            &selected.projected_qualifications
        )
        .unwrap()
        .len(),
        1
    );
    let promise = RuntimeDomainMembership::Structural {
        root: selected.place,
        path: vec![Path::Case(case), Path::Field(field)],
        version: ContentPlaceVersion::Current,
        domain,
    };
    assert_eq!(
        normal_result_membership_refinement(
            &module,
            &result,
            &[promise],
            &TerminalMachineResult::Structural(selected),
            &[]
        )
        .unwrap_err(),
        "selected callable contract does not provide its required normal-result membership"
    );

    // Required domains contribute their predicates to the same promise.
    module.types.scalar_qualifications.domains[0].predicate =
        Some(terminal_psi::ScalarDomainPredicate {
            subject: ValueId::new(1).unwrap(),
            proposition: semantic_vocabulary::Proposition::Falsehood,
        });
    let subject = ValueId::new(4).unwrap();
    let binding = SubjectBinding::Scalar {
        formal: subject,
        carrier,
        actual: subject,
    };
    let promise = RuntimeDomainMembership::Scalar {
        subject: ScalarTerm::value(subject, carrier),
        domain: ScalarDomainId::new(2).unwrap(),
    };
    assert_eq!(
        validate_predicates(
            &module,
            None,
            &binding,
            std::slice::from_ref(&promise),
            std::iter::empty()
        )
        .unwrap_err()
        .detail,
        "routed membership lost its independent domain predicate"
    );
    validate_predicates(
        &module,
        None,
        &binding,
        &[promise],
        [&semantic_vocabulary::Proposition::Falsehood].into_iter(),
    )
    .unwrap();
}

#[test]
fn routed_predicate_accepts_value_field_equality_substitution_and_fails_closed() {
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerMathLiteral, IntegerMathTerm,
        IntegerSign, IntegerType, IntegerValue, Proposition, StructuralFieldId,
    };
    let address_type = IntegerType::address(64).unwrap();
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let field_base = ScalarTerm::IntegerField {
        version: ContentPlaceVersion::Current,
        root: PlaceId::new(1).unwrap(),
        path: vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(4).unwrap(),
        )],
        scalar_type: address_type,
    };
    let field_len = ScalarTerm::IntegerField {
        version: ContentPlaceVersion::Current,
        root: PlaceId::new(1).unwrap(),
        path: vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(5).unwrap(),
        )],
        scalar_type: u64_type,
    };
    let val_base = ValueId::new(3).unwrap();
    let val_len = ValueId::new(4).unwrap();
    let bound = IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::from_integer_value(
        IntegerValue::Unsigned(1u128 << 64),
    ));
    let expected = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Embed(Box::new(field_base.clone()))),
            Box::new(IntegerMathTerm::Embed(Box::new(field_len.clone()))),
        ),
        bound.clone(),
    );
    let eq_base = Proposition::Equal(
        ScalarTerm::value(
            val_base,
            semantic_vocabulary::ScalarType::Integer(address_type),
        ),
        field_base,
    );
    let eq_len = Proposition::Equal(
        ScalarTerm::value(val_len, semantic_vocabulary::ScalarType::Integer(u64_type)),
        field_len,
    );
    let no_wrap_values = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::MathValue {
                source_type: address_type,
                value: val_base,
            }),
            Box::new(IntegerMathTerm::MathValue {
                source_type: u64_type,
                value: val_len,
            }),
        ),
        bound,
    );
    assert!(validation::retains_predicate_via_clause_equalities(
        &expected,
        [&eq_base, &eq_len, &no_wrap_values].into_iter(),
    ));
    // Dropping either equality conjunct must fail closed.
    assert!(!validation::retains_predicate_via_clause_equalities(
        &expected,
        [&eq_base, &no_wrap_values].into_iter(),
    ));
    assert!(!validation::retains_predicate_via_clause_equalities(
        &expected,
        [&eq_base, &eq_len].into_iter(),
    ));
}

#[test]
fn return_capture_freezes_the_image_but_keeps_live_referent_dependencies() {
    let image = location(1, &[]);
    let backing = location(3, &[]);
    let plain = fact(image.clone());
    let mut borrowed = plain.clone();
    borrowed.domain = Domain::Structural(StructuralDomainId::new(2).unwrap());
    let mut state = Facts::default();
    state.insert(
        plain.clone(),
        Some(DependencySet::from([Dependency::ValueImage(image.clone())])),
    );
    state.insert(
        borrowed.clone(),
        Some(DependencySet::from([
            Dependency::ValueImage(image.clone()),
            Dependency::Referent(backing),
        ])),
    );
    capture_return(
        &mut state,
        &SubjectBinding::Structural {
            formal: image.root,
            carrier: StructuralTypeId::new(1).unwrap(),
            actual: image,
        },
    );
    state.invalidate_unknown_writes(|_| false);
    assert!(state.contains_key(&plain));
    assert!(!state.contains_key(&borrowed));
}

#[test]
fn unknown_writes_invalidate_storage_membership() {
    let mut facts = Facts::default();
    facts.insert(fact(location(1, &[])), None);
    facts.invalidate(&[]);
    assert_eq!(facts.0.len(), 1);
    facts.invalidate_unknown_writes(|_| false);
    assert!(facts.0.is_empty());
}

#[test]
fn an_opaque_call_preserves_only_facts_wholly_owned_by_private_images() {
    let private = location(1, &[]);
    let exposed = location(2, &[]);
    let image = Dependency::ValueImage(private.clone());
    let mut facts = Facts::default();
    let dependencies = [
        Some(DependencySet::from([image.clone()])),
        Some(DependencySet::from([Dependency::ValueImage(exposed)])),
        Some(DependencySet::from([
            image,
            Dependency::Referent(private.clone()),
        ])),
        None,
    ];
    for (index, deps) in dependencies.into_iter().enumerate() {
        facts.insert(fact(location(index as u64 + 1, &[])), deps);
    }
    facts.invalidate_unknown_writes(|location| location == &private);
    assert_eq!(
        facts.0.iter().map(|(fact, _)| fact).collect::<Vec<_>>(),
        [&fact(private.clone())]
    );
    facts.invalidate(&[private]);
    assert!(facts.0.is_empty());
}
