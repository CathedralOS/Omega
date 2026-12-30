// Tests for existential package openings, projections, stores, and opened
// callbacks where structurally distinct subjects share one public declaration.
mod copies;

use super::*;
use crate::packages::check_package_sites;
use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    StructuralArgument, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralRecordStorage, TerminalPackageCatalog, TerminalPackageEvent, TerminalPackageOpening,
    TerminalPackageSchema, TerminalPackageSite,
};

fn ty(id: u64) -> StructuralTypeId {
    StructuralTypeId::new(id).unwrap()
}
fn place(id: u64) -> PlaceId {
    PlaceId::new(id).unwrap()
}
fn field(id: u64) -> StructuralFieldId {
    StructuralFieldId::new(id).unwrap()
}
fn callable(id: u64) -> CallableContractId {
    CallableContractId::new(id).unwrap()
}

fn param(slot: u64, structural_type: StructuralTypeId) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place: place(slot),
        position: (slot - 1) as u32,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::MutableBorrow,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: vec![].into(),
    }
}

fn declaration(id: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: field(id),
        identity: TerminalIdentityIndex(id as u32),
        relevance: language_core::BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

fn readers() -> TerminalModule {
    let mut program = module();
    program.execution.callables.descriptors.clear();
    let contract = program.execution.callables.contracts[0].clone();
    program.execution.callables.contracts.clear();
    // schema witness 1, left/right opened witnesses 2/3, concrete File/Socket 4/5.
    for i in 1..=5 {
        let mut contract = contract.clone();
        contract.id = callable(i);
        contract.identity = TerminalIdentityIndex(i as u32);
        contract.proof.id = ContractId::new(i).unwrap();
        contract.structural_parameters = vec![param(1, ty(i))];
        contract.proof.structural_parameters = contract.structural_parameters.clone();
        program.execution.callables.contracts.push(contract);
        let mut row = byte_view_descriptor(i, None);
        row.shape = if i <= 3 {
            StructuralTypeShape::Opaque
        } else {
            StructuralTypeShape::Record {
                fields: vec![],
                storage: StructuralRecordStorage::Packed,
            }
        };
        program.types.structural_types.push(row);
    }
    let mut reference = byte_view_descriptor(6, Some(StructuralAccess::MutableBorrow));
    reference.shape = StructuralTypeShape::Reference {
        referent: ty(1),
        access: StructuralAccess::MutableBorrow,
    };
    program.types.structural_types.push(reference);
    let mut reader = byte_view_descriptor(7, None);
    reader.shape = StructuralTypeShape::Record {
        fields: vec![
            declaration(1, StructuralFieldType::Structural(ty(6))),
            declaration(
                2,
                StructuralFieldType::Scalar(ScalarType::Callable(callable(1))),
            ),
        ],
        storage: StructuralRecordStorage::Packed,
    };
    program.types.structural_types.push(reader);
    let mut consumer = machine(1);
    consumer.structural_parameters = vec![param(1, ty(7)), param(2, ty(7))];
    let mut selected = value(1);
    selected.scalar_type = ScalarType::Callable(callable(2));
    let project = Operation::unsuspended(
        operation_id(1),
        OperationResult::Scalar(selected),
        O::PrimitiveScalarRead {
            source: place(1),
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(2))],
        },
    );
    let mut call = indirect_call(2, selected.id);
    if let O::CallMachine {
        contract,
        structural_arguments,
        ..
    } = &mut call.kind
    {
        *contract = callable(2);
        structural_arguments.push(StructuralArgument {
            place: place(1),
            access: StructuralAccess::MutableBorrow,
            path: vec![
                StructuralPathSegment::Field(TerminalIdentityIndex(1)),
                StructuralPathSegment::Referent,
            ]
            .into(),
        });
    }
    consumer.blocks[0].operations = vec![project, call].into();
    program.machines = vec![consumer];
    program.execution.packages = TerminalPackageCatalog {
        schemas: vec![TerminalPackageSchema {
            record: ty(7),
            witnesses: vec![ty(1)],
        }],
        openings: (1..=2)
            .map(|i| TerminalPackageOpening {
                machine: machine_id(1),
                record: ty(7),
                subject: StructuralArgument::whole(place(i), StructuralAccess::MutableBorrow),
                witnesses: vec![ty(i + 1)],
            })
            .collect(),
        sites: vec![
            TerminalPackageSite {
                machine: machine_id(1),
                operation: operation_id(1),
                event: TerminalPackageEvent::Project {
                    opening: 0,
                    field: field(2),
                },
            },
            TerminalPackageSite {
                machine: machine_id(1),
                operation: operation_id(2),
                event: TerminalPackageEvent::Invoke { opening: 0 },
            },
        ],
    };
    program
}

#[test]
fn hidden_reference_requires_a_live_unambiguous_tail() {
    use crate::packages::hidden_reference_referent;
    use terminal_psi::StructuralPathSegment::{Field, FixedIndex, Referent};

    fn record_fields(
        program: &mut TerminalModule,
        record: StructuralTypeId,
    ) -> &mut Vec<StructuralFieldDeclaration> {
        let row = program
            .types
            .structural_types
            .iter_mut()
            .find(|row| row.id == record)
            .unwrap();
        let StructuralTypeShape::Record { fields, .. } = &mut row.shape else {
            unreachable!()
        };
        fields
    }

    let mut program = readers();
    record_fields(&mut program, ty(7))[0].field_type = StructuralFieldType::Structural(ty(8));
    let mut payload = byte_view_descriptor(8, None);
    payload.shape = StructuralTypeShape::Record {
        fields: vec![declaration(3, StructuralFieldType::Structural(ty(6)))],
        storage: StructuralRecordStorage::Packed,
    };
    let mut array = byte_view_descriptor(9, None);
    array.shape = StructuralTypeShape::FixedArray {
        element: ty(7),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    program.types.structural_types.extend([payload, array]);
    let path = [
        FixedIndex(1),
        Field(TerminalIdentityIndex(1)),
        Field(TerminalIdentityIndex(3)),
        Referent,
    ];
    let selected = |module: &TerminalModule| hidden_reference_referent(module, ty(9), &path[..3]);
    assert_eq!(selected(&program), Some(ty(1)));
    assert_eq!(hidden_reference_referent(&program, ty(9), &path), None);
    for (identity, field_id) in [(3, 4), (4, 3)] {
        let mut duplicate = declaration(field_id, StructuralFieldType::Structural(ty(6)));
        duplicate.identity = TerminalIdentityIndex(identity);
        record_fields(&mut program, ty(8)).push(duplicate);
        assert_eq!(selected(&program), None);
        record_fields(&mut program, ty(8)).pop();
    }
    record_fields(&mut program, ty(8))[0].relevance = language_core::BindingRelevance::Erased;
    assert_eq!(selected(&program), None);
}

#[test]
fn a_closed_callback_preserves_an_unpassed_exclusive_input() {
    let mut module = readers();
    let machine = &mut module.machines[0];
    for parameter in &machine.contract.structural_parameters {
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: parameter.place,
            kind: StructuralPlaceKind::Parameter {
                position: parameter.position,
            },
        });
    }
    let after_call = (machine.entry, 2);
    let caller = machine.id;
    let field_path = vec![DescriptorPathSegment::Field(field(2))];
    let program = terminal_callable_values(&module).unwrap();
    let right = resolve_callable_value(
        &program,
        CallableValueQuery::Storage {
            machine: caller,
            position: after_call,
            location: DescriptorLocation {
                root: place(2),
                path: field_path.clone(),
            },
            contract: callable(1),
        },
    )
    .unwrap();
    assert_eq!(
        right.inputs,
        vec![CallableFormalInput {
            machine: caller,
            parameter: CallableParameter::Structural {
                position: 1,
                path: field_path
            },
            contract: callable(1)
        }]
    );
    assert!(right.unresolved_ceilings.is_empty());
}

#[test]
fn a_case_edge_exposes_only_the_reader_it_forwards_to_a_mutating_callback() {
    for forwarded in [place(1), place(2)] {
        let mut module = readers();
        module.execution.packages = TerminalPackageCatalog::default();
        let case = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
        let mut tag = byte_view_descriptor(8, None);
        tag.shape = StructuralTypeShape::Sum {
            cases: vec![terminal_psi::StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case,
                identity: TerminalIdentityIndex(8),
                fields: Vec::new(),
            }],
        };
        module.types.structural_types.push(tag);
        // A closed callback may replace any inline field of its mutable Reader.
        let mut mutator = module.execution.callables.contracts[0].clone();
        mutator.id = callable(6);
        mutator.identity = TerminalIdentityIndex(6);
        mutator.proof.id = ContractId::new(6).unwrap();
        mutator.structural_parameters = vec![param(1, ty(7))];
        mutator.proof.structural_parameters = mutator.structural_parameters.clone();
        module.execution.callables.contracts.push(mutator);
        let machine = &mut module.machines[0];
        let mut callback = value(1);
        callback.scalar_type = ScalarType::Callable(callable(6));
        machine.contract.parameters = vec![callback];
        machine.contract.structural_parameters.push(param(3, ty(8)));
        for formal in &machine.contract.structural_parameters {
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: formal.place,
                kind: StructuralPlaceKind::Parameter {
                    position: formal.position,
                },
            });
        }

        let arm = BlockId::new(2).unwrap();
        let alias = place(4);
        let original_return = machine.blocks[0].terminator.clone();
        machine.blocks[0].operations.clear();
        machine.blocks[0].terminator = Terminator::StructuralCase {
            source: place(3),
            path: Vec::new(),
            cases: vec![terminal_psi::StructuralCaseSuccessorEdge {
                edge: EdgeId::new(2).unwrap(),
                target: arm,
                case,
                payload_fields: Vec::new(),
                structural_arguments: vec![StructuralArgument::whole(
                    forwarded,
                    StructuralAccess::MutableBorrow,
                )],
                cleanup_actions: Vec::new().into(),
            }],
        };
        let mut call = indirect_call(1, callback.id);
        let O::CallMachine {
            contract,
            structural_arguments,
            ..
        } = &mut call.kind
        else {
            unreachable!()
        };
        *contract = callable(6);
        structural_arguments.push(StructuralArgument::whole(
            alias,
            StructuralAccess::MutableBorrow,
        ));
        let mut target = Block::plain(arm, Vec::new(), original_return);
        target.operations.push(call);
        let mut parameter = param(1, ty(7));
        parameter.place = alias;
        target.structural_parameters.push(parameter);
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: alias,
            kind: StructuralPlaceKind::BlockParameter {
                block: arm,
                position: 0,
            },
        });
        machine.blocks.push(target);

        let program = terminal_callable_values(&module).unwrap();
        let right = resolve_callable_value(
            &program,
            CallableValueQuery::Storage {
                machine: machine_id(1),
                position: (arm, 1),
                location: DescriptorLocation {
                    root: place(2),
                    path: vec![DescriptorPathSegment::Field(field(2))],
                },
                contract: callable(1),
            },
        )
        .unwrap();
        if forwarded == place(2) {
            assert!(!right.unresolved_ceilings.is_empty(), "{right:?}");
        } else {
            assert!(right.unresolved_ceilings.is_empty(), "{right:?}");
            assert_eq!(right.inputs.len(), 1);
        }
    }
}

#[test]
fn package_value_queries_keep_the_origin_of_each_callback() {
    let mut program = readers();
    add_two_constructions(&mut program);
    let entry = &mut program.machines[0];
    for parameter in &entry.contract.structural_parameters {
        entry.structural_places.push(StructuralPlaceDeclaration {
            id: parameter.place,
            kind: StructuralPlaceKind::Parameter {
                position: parameter.position,
            },
        });
    }
    for (slot, producer) in [(5, 3), (6, 4)] {
        entry.structural_places.push(StructuralPlaceDeclaration {
            id: place(slot),
            kind: StructuralPlaceKind::OperationResult {
                producer: operation_id(producer),
                structural_type: ty(7),
            },
        });
    }
    let boundary = (entry.entry, entry.blocks[0].operations.len() as u32);
    let body = entry.id;
    let projected = terminal_callable_values(&program).unwrap();
    let field_path = vec![DescriptorPathSegment::Field(field(2))];
    let opened = resolve_callable_value(
        &projected,
        CallableValueQuery::Scalar {
            machine: body,
            value: value(1).id,
            contract: callable(2),
        },
    )
    .unwrap();
    assert_eq!(
        opened.inputs,
        vec![CallableFormalInput {
            machine: body,
            parameter: CallableParameter::Structural {
                position: 0,
                path: field_path.clone()
            },
            contract: callable(1),
        }]
    );
    for (index, slot) in [5, 6].into_iter().enumerate() {
        let initialized = resolve_callable_value(
            &projected,
            CallableValueQuery::Storage {
                machine: body,
                position: boundary,
                location: DescriptorLocation {
                    root: place(slot),
                    path: field_path.clone(),
                },
                contract: callable(1),
            },
        )
        .unwrap();
        assert_eq!(
            initialized.inputs,
            vec![CallableFormalInput {
                machine: body,
                parameter: CallableParameter::Scalar(index),
                contract: callable(index as u64 + 4),
            }]
        );
        assert!(initialized.descriptors.is_empty());
        assert!(initialized.unresolved_ceilings.is_empty());
    }
}

#[test]
fn package_sites_retain_descriptors_and_require_the_same_state() {
    let mut program = readers();
    let sites = check_package_sites(&program).unwrap();
    assert_eq!(
        sites.projected_field(machine_id(1), operation_id(1)),
        Some(field(2))
    );
    assert_eq!(
        sites.invocation_contract(machine_id(1), operation_id(2)),
        Some(callable(2))
    );
    assert!(sites.admits_descriptor(&program, machine_id(1), operation_id(2), callable(4)));
    assert!(sites.admits_descriptor(&program, machine_id(1), operation_id(2), callable(5)));
    program.execution.callables.contracts[4].envelope.suspends = true;
    assert!(!sites.admits_descriptor(&program, machine_id(1), operation_id(2), callable(5)));
    if let O::CallMachine {
        structural_arguments,
        ..
    } = &mut program.machines[0].blocks[0].operations[1].kind
    {
        structural_arguments[0].place = place(2);
    }
    assert!(check_package_sites(&program).is_err());
}

#[test]
fn opened_descriptors_preserve_the_named_requirement() {
    let mut program = readers();
    let mut identities = program.identities.into_builder();
    let read = identities.intern("Preview::read");
    let other_read = identities.intern("Other::read");
    program.identities = identities.build();
    for contract in &mut program.execution.callables.contracts {
        contract.requirement = Some(read);
    }
    let sites = check_package_sites(&program).unwrap();
    for (requirement, admitted) in [(Some(read), true), (Some(other_read), false), (None, false)] {
        program.execution.callables.contracts[4].requirement = requirement;
        assert_eq!(
            sites.admits_descriptor(&program, machine_id(1), operation_id(2), callable(5)),
            admitted
        );
    }
}

#[test]
fn package_places_release_the_stored_carrier_and_read_its_declared_descriptor() {
    let mut program = readers();
    let machine = &program.machines[0];
    let read = &machine.blocks[0].operations[0];
    assert!(crate::packages::projects_stored_callable(
        &program,
        machine,
        read,
        ScalarType::Callable(callable(1))
    ));
    assert!(!crate::packages::projects_stored_callable(
        &program,
        machine,
        read,
        ScalarType::Callable(callable(3))
    ));
    let release = Operation::unsuspended(
        operation_id(3),
        OperationResult::Unit,
        O::ReleaseReference {
            source: place(1),
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))],
        },
    );
    let operations = &mut program.machines[0].blocks[0].operations;
    operations.push(release);
    check_package_sites(&program).expect("the stored reference may be ended");
    let O::ReleaseReference { path, .. } = &mut program.machines[0].blocks[0].operations[2].kind
    else {
        unreachable!()
    };
    path.push(StructuralPathSegment::Referent);
    assert!(
        check_package_sites(&program).is_err(),
        "closing a reference grants no access to its pointee"
    );
}

#[test]
fn package_sites_refuse_missing_or_crossed_evidence() {
    for i in 0..2 {
        let mut program = readers();
        program.execution.packages.sites.remove(i);
        assert!(check_package_sites(&program).is_err());
    }
    let mut program = readers();
    program.execution.packages.openings[1].witnesses = vec![ty(2)];
    assert!(check_package_sites(&program).is_err());
    let mut program = readers();
    program.execution.packages.sites[1].event = TerminalPackageEvent::Invoke { opening: 1 };
    assert!(check_package_sites(&program).is_err());
}

fn add_two_constructions(program: &mut TerminalModule) {
    use terminal_psi::{RecordFieldInitializer, RecordFieldValue, StructuralOperationResult};
    for (i, concrete) in [4, 5].into_iter().enumerate() {
        let mut reference = program.types.structural_types[5].clone();
        let actual_ref = ty(8 + i as u64);
        reference.id = actual_ref;
        reference.identity = TerminalIdentityIndex(8 + i as u32);
        reference.shape = StructuralTypeShape::Reference {
            referent: ty(concrete),
            access: StructuralAccess::MutableBorrow,
        };
        program.types.structural_types.push(reference);
        let m = &mut program.machines[0];
        let mut supplied = value(2 + i as u64);
        supplied.scalar_type = ScalarType::Callable(callable(concrete));
        m.parameters.push(supplied);
        let mut state = param(3 + i as u64, actual_ref);
        state.access = StructuralAccess::Owned;
        let borrowed = StructuralArgument::whole(state.place, StructuralAccess::Owned);
        m.structural_parameters.push(state);
        let operation = operation_id(3 + i as u64);
        m.blocks[0].operations.push(Operation::unsuspended(
            operation,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: place(5 + i as u64),
                structural_type: ty(7),
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: vec![].into(),
                projected_qualifications: vec![].into(),
                additional_input_qualifications: vec![].into(),
                qualification_establishments: vec![].into(),
                claims: vec![].into(),
            })),
            O::EstablishRecord {
                fields: vec![
                    RecordFieldInitializer {
                        field: field(1),
                        value: RecordFieldValue::Structural(borrowed),
                    },
                    RecordFieldInitializer {
                        field: field(2),
                        value: RecordFieldValue::Scalar {
                            value: supplied.id,
                            range_obligation: None,
                        },
                    },
                ],
            },
        ));
        program.execution.packages.sites.push(TerminalPackageSite {
            machine: m.id,
            operation,
            event: TerminalPackageEvent::Construct {
                witnesses: vec![ty(concrete)],
            },
        });
    }
}

#[test]
fn package_sites_construct_two_instances_and_reject_crossed_callback() {
    let mut program = readers();
    add_two_constructions(&mut program);
    let sites = check_package_sites(&program).unwrap();
    for i in 0u64..2 {
        assert_eq!(
            sites.field_type(machine_id(1), operation_id(3 + i), field(2)),
            Some(&StructuralFieldType::Scalar(ScalarType::Callable(
                callable(4 + i)
            )))
        );
    }
    if let O::EstablishRecord { fields } = &mut program.machines[0].blocks[0].operations[2].kind {
        fields[1].value = terminal_psi::RecordFieldValue::Scalar {
            value: value(3).id,
            range_obligation: None,
        };
    }
    assert!(check_package_sites(&program).is_err());
}

#[test]
fn package_sites_only_retires_a_saved_descriptor_after_its_subject_changes() {
    let make = |destination| {
        let mut program = readers();
        let m = &mut program.machines[0];
        let mut replacement = param(3, ty(7));
        replacement.access = StructuralAccess::Owned;
        m.structural_parameters.push(replacement);
        for (slot, position) in [(1, 0), (2, 1), (3, 2)] {
            m.parameter_order.push(BoundaryParameterKind::Structural);
            m.structural_places.push(StructuralPlaceDeclaration {
                id: place(slot),
                kind: StructuralPlaceKind::Parameter { position },
            });
        }
        m.blocks[0].operations[1].id = operation_id(3);
        program.execution.packages.sites[1].operation = operation_id(3);
        m.blocks[0].operations.insert(
            1,
            Operation::unsuspended(
                operation_id(2),
                OperationResult::Unit,
                O::StoreStructuralField {
                    streaming: false,
                    destination: place(destination),
                    path: vec![],
                    field: None,
                    disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
                    value: StructuralArgument::whole(place(3), StructuralAccess::Owned),
                },
            ),
        );
        program
    };
    check_package_sites(&make(2))
        .expect("replacing the other package preserves the saved descriptor");
    assert!(check_package_sites(&make(1)).is_err());
}

fn shared_pair_projections() -> TerminalModule {
    let mut program = readers();
    let reference = &mut program.types.structural_types[5];
    reference.shape = StructuralTypeShape::Reference {
        referent: ty(1),
        access: StructuralAccess::SharedBorrow,
    };
    reference.multiplicity = StructuralMultiplicity::Unrestricted;
    for (id, referent) in [(8, 2), (9, 3)] {
        let mut opened = program.types.structural_types[5].clone();
        opened.id = ty(id);
        opened.identity = TerminalIdentityIndex(id as u32);
        opened.shape = StructuralTypeShape::Reference {
            referent: ty(referent),
            access: StructuralAccess::SharedBorrow,
        };
        program.types.structural_types.push(opened);
    }
    program.types.structural_types[6].shape = StructuralTypeShape::Record {
        fields: vec![
            declaration(1, StructuralFieldType::Structural(ty(6))),
            declaration(2, StructuralFieldType::Structural(ty(6))),
        ],
        storage: StructuralRecordStorage::Packed,
    };
    let m = &mut program.machines[0];
    m.blocks[0].operations.clear();
    program.execution.packages.sites.clear();
    // Both references are copied from the same incoming pair.
    for i in [1, 2] {
        m.parameter_order.push(BoundaryParameterKind::Structural);
        m.structural_places.push(StructuralPlaceDeclaration {
            id: place(i),
            kind: StructuralPlaceKind::Parameter {
                position: (i - 1) as u32,
            },
        });
    }
    for i in [1, 2] {
        let op = operation_id(i);
        m.blocks[0].operations.push(Operation::unsuspended(
            op,
            result(i + 2, ty(8)),
            O::StructuralLeafCopy {
                source: place(1),
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(
                    i as u32,
                ))],
            },
        ));
        m.structural_places.push(StructuralPlaceDeclaration {
            id: place(i + 2),
            kind: StructuralPlaceKind::OperationResult {
                producer: op,
                structural_type: ty(8),
            },
        });
        program.execution.packages.sites.push(TerminalPackageSite {
            machine: m.id,
            operation: op,
            event: TerminalPackageEvent::Project {
                opening: 0,
                field: field(i),
            },
        });
    }
    program
}

fn result(slot: u64, type_id: StructuralTypeId) -> OperationResult {
    use terminal_psi::StructuralOperationResult;
    OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
        place: place(slot),
        structural_type: type_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: vec![].into(),
        qualification_establishments: vec![].into(),
        claims: vec![].into(),
    }))
}

#[test]
fn only_a_move_can_use_the_checked_owner_substitution() {
    use crate::descriptor_lifetimes::StructuralTypeIndex;
    use crate::structural_qualifications::Memberships;

    let mut program = shared_pair_projections();
    let mut names = std::mem::take(&mut program.identities).into_builder();
    let owner = names.intern("declaration of Owner");
    for (witness, carrier, name) in [(1, 6, "public"), (2, 8, "opened")] {
        let argument = format!("named(name({name}))");
        program.types.structural_types[witness - 1].identity = names.intern(&argument);
        let row = &mut program.types.structural_types[carrier - 1];
        row.identity = names.intern(&format!("generic(name(Owner),{argument})"));
        row.declaration_identity = owner;
        row.shape = StructuralTypeShape::Record {
            fields: vec![],
            storage: StructuralRecordStorage::Packed,
        };
    }
    program.identities = names.build();
    program.execution.packages.sites.truncate(1);
    let machine = &mut program.machines[0];
    machine.structural_places.truncate(3);
    machine.blocks[0].operations.truncate(1);
    let operation = &mut machine.blocks[0].operations[0];
    let copy = operation.kind.clone();
    operation.kind = O::MoveStructuralValue {
        source: StructuralArgument {
            place: place(1),
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))].into(),
            access: StructuralAccess::Owned,
        },
    };
    let sites = check_package_sites(&program).expect("an owner projected at its opening");
    let machine = &program.machines[0];
    let operation = &machine.blocks[0].operations[0];
    let types = StructuralTypeIndex::new(&program.types.structural_types);
    let carries = |operation, public_type, memberships: &Memberships| {
        let standalone =
            sites.moved_owner_carries(&program, machine, operation, public_type, memberships);
        assert_eq!(
            standalone,
            sites.moved_owner_carries_indexed(
                &program,
                Some(&types),
                machine,
                operation,
                public_type,
                memberships,
            )
        );
        standalone
    };
    let mut public = Memberships::default();
    assert!(carries(operation, ty(6), &public));
    assert!(!carries(operation, ty(8), &public));
    let mut copied = operation.clone();
    copied.kind = copy;
    assert!(!carries(&copied, ty(6), &public));
    let domain = semantic_vocabulary::StructuralDomainId::new(1).unwrap();
    public.whole.push(domain);
    assert!(!carries(operation, ty(6), &public));
    public.whole.clear();
    public
        .projected
        .push(terminal_psi::StructuralPathQualification {
            path: [StructuralPathSegment::Field(TerminalIdentityIndex(1))].into(),
            domain,
        });
    assert!(!carries(operation, ty(6), &public));
}

#[test]
fn a_field_read_through_an_alias_must_reach_its_recorded_package() {
    let mut program = readers();
    program.machines[0].structural_places = vec![
        StructuralPlaceDeclaration {
            id: place(1),
            kind: StructuralPlaceKind::Parameter { position: 0 },
        },
        StructuralPlaceDeclaration {
            id: place(2),
            kind: StructuralPlaceKind::Parameter { position: 1 },
        },
        StructuralPlaceDeclaration {
            id: place(3),
            kind: StructuralPlaceKind::OperationResult {
                producer: operation_id(3),
                structural_type: ty(8),
            },
        },
    ]
    .into();
    let mut descriptor = byte_view_descriptor(8, None);
    descriptor.shape = StructuralTypeShape::Reference {
        referent: ty(7),
        access: StructuralAccess::SharedBorrow,
    };
    program.types.structural_types.push(descriptor);
    let operations = &mut program.machines[0].blocks[0].operations;
    let O::PrimitiveScalarRead { source, path } = &mut operations[0].kind else {
        unreachable!()
    };
    *source = place(3);
    path.insert(0, StructuralPathSegment::Referent);
    operations.insert(
        0,
        Operation::unsuspended(
            operation_id(3),
            result(3, ty(8)),
            O::EstablishReference {
                source: StructuralArgument::whole(place(1), StructuralAccess::SharedBorrow),
                storage: None,
            },
        ),
    );
    check_package_sites(&program).expect("the alias borrows the recorded reader");
    let O::EstablishReference { source, .. } =
        &mut program.machines[0].blocks[0].operations[0].kind
    else {
        unreachable!()
    };
    source.place = place(2);
    let error = check_package_sites(&program).unwrap_err();
    assert_eq!(error, "package projection reads a field of another subject");
}

fn repacked_shared_pair() -> TerminalModule {
    use terminal_psi::{RecordFieldInitializer, RecordFieldValue};
    let mut program = shared_pair_projections();
    let m = &mut program.machines[0];
    let initializers = [1, 2]
        .into_iter()
        .map(|i| RecordFieldInitializer {
            field: field(i),
            value: RecordFieldValue::Structural(StructuralArgument::whole(
                place(i + 2),
                StructuralAccess::Owned,
            )),
        })
        .collect();
    m.blocks[0].operations.push(Operation::unsuspended(
        operation_id(3),
        result(5, ty(7)),
        O::EstablishRecord {
            fields: initializers,
        },
    ));
    m.structural_places.push(StructuralPlaceDeclaration {
        id: place(5),
        kind: StructuralPlaceKind::OperationResult {
            producer: operation_id(3),
            structural_type: ty(7),
        },
    });
    program.execution.packages.sites.push(TerminalPackageSite {
        machine: m.id,
        operation: operation_id(3),
        event: TerminalPackageEvent::Construct {
            witnesses: vec![ty(2)],
        },
    });
    program
}

#[test]
fn package_sites_repack_only_references_from_the_same_live_opening() {
    let mut program = repacked_shared_pair();
    check_package_sites(&program).expect("two shared references from one package may be repacked");
    let op = &mut program.machines[0].blocks[0].operations[1];
    if let O::StructuralLeafCopy { source, .. } = &mut op.kind {
        *source = place(2);
    }
    if let Some(result) = op.result.structural_mut() {
        result.structural_type = ty(9);
    }
    program.machines[0].structural_places[3].kind = StructuralPlaceKind::OperationResult {
        producer: operation_id(2),
        structural_type: ty(9),
    };
    program.execution.packages.sites[1].event = TerminalPackageEvent::Project {
        opening: 1,
        field: field(2),
    };
    assert!(check_package_sites(&program).is_err());
}

#[test]
fn package_sites_reborrow_the_same_state_through_a_saved_callback() {
    let mut program = readers();
    let m = &mut program.machines[0];
    for (i, position) in [(1, 0), (2, 1)] {
        m.parameter_order.push(BoundaryParameterKind::Structural);
        m.structural_places.push(StructuralPlaceDeclaration {
            id: place(i),
            kind: StructuralPlaceKind::Parameter { position },
        });
    }
    let mut again = m.blocks[0].operations[1].clone();
    again.id = operation_id(3);
    m.blocks[0].operations.push(again);
    program.execution.packages.sites.push(TerminalPackageSite {
        machine: m.id,
        operation: operation_id(3),
        event: TerminalPackageEvent::Invoke { opening: 0 },
    });
    check_package_sites(&program)
        .expect("fresh reborrows preserve the stored callback and reference");
}

#[test]
fn dependent_store_requires_a_projected_reference_from_its_destination_opening() {
    let mut module = shared_pair_projections();
    let m = &mut module.machines[0];
    m.blocks[0].operations.push(Operation::unsuspended(
        operation_id(3),
        OperationResult::Unit,
        O::StoreStructuralField {
            streaming: false,
            destination: place(1),
            path: vec![],
            field: Some(field(1)),
            disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
            value: StructuralArgument::whole(place(4), StructuralAccess::Owned),
        },
    ));
    let site = TerminalPackageSite {
        machine: m.id,
        operation: operation_id(3),
        event: TerminalPackageEvent::Store {
            opening: 0,
            field: field(1),
        },
    };
    assert!(
        check_package_sites(&module).is_err(),
        "a missing receipt is refused"
    );
    module.execution.packages.sites.push(site);
    let checked = check_package_sites(&module).unwrap();
    assert_eq!(
        checked.stored_type(machine_id(1), operation_id(3)),
        Some(ty(8))
    );
    // A saved projected value survives a replacement on another subject only.
    for (destination, replacement_type, valid) in [
        (place(2), ty(7), true),
        (place(1), ty(7), false),
        (place(4), ty(8), false),
    ] {
        let mut deferred = module.clone();
        let machine = &mut deferred.machines[0];
        let mut replacement = param(5, replacement_type);
        replacement.position = 2;
        replacement.access = StructuralAccess::Owned;
        machine.structural_parameters.push(replacement);
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place(5),
            kind: StructuralPlaceKind::Parameter { position: 2 },
        });
        machine.blocks[0].operations[2].id = operation_id(4);
        deferred.execution.packages.sites[2].operation = operation_id(4);
        machine.blocks[0].operations.insert(
            2,
            Operation::unsuspended(
                operation_id(3),
                OperationResult::Unit,
                O::StoreStructuralField {
                    streaming: false,
                    destination,
                    path: vec![],
                    field: None,
                    disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
                    value: StructuralArgument::whole(place(5), StructuralAccess::Owned),
                },
            ),
        );
        assert_eq!(
            check_package_sites(&deferred).is_ok(),
            valid,
            "write to {destination:?}"
        );
    }
    let mut wrong = module.clone();
    let O::StoreStructuralField { destination, .. } =
        &mut wrong.machines[0].blocks[0].operations[2].kind
    else {
        unreachable!()
    };
    *destination = place(2);
    assert!(check_package_sites(&wrong).is_err());
    let mut wrong = module;
    let O::StructuralLeafCopy { source, .. } = &mut wrong.machines[0].blocks[0].operations[1].kind
    else {
        unreachable!()
    };
    *source = place(2);
    if let Some(output) = wrong.machines[0].blocks[0].operations[1]
        .result
        .structural_mut()
    {
        output.structural_type = ty(9);
    }
    wrong.machines[0].structural_places[3].kind = StructuralPlaceKind::OperationResult {
        producer: operation_id(2),
        structural_type: ty(9),
    };
    wrong.execution.packages.sites[1].event = TerminalPackageEvent::Project {
        opening: 1,
        field: field(2),
    };
    assert!(check_package_sites(&wrong).is_err());
}

#[test]
fn an_opened_callback_retains_each_guarantee_under_its_own_obligation_id() {
    let mut program = readers();
    for (index, contract) in program.execution.callables.contracts.iter_mut().enumerate() {
        for (offset, proposition) in [
            semantic_vocabulary::Proposition::Truth,
            semantic_vocabulary::Proposition::Falsehood,
        ]
        .into_iter()
        .enumerate()
        {
            contract.proof.ensures.push(terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new(
                    100 + index as u64 * 2 + offset as u64,
                )
                .unwrap(),
                proposition,
            });
        }
    }
    let admit = |module: &TerminalModule| {
        crate::calls::callable_refinement::validate_callable_evidence_contracts_in(
            &module.execution.callables,
            &module.proofs.proposition_declarations,
            &module.proofs.proposition_applications,
            &module.proofs.evidence_terms,
            &module.proofs.evidence_contract_lanes,
        )?;
        check_package_sites(module).map(|_| ())
    };
    assert!(admit(&program).is_ok());
    let public = program.execution.callables.contracts[0]
        .proof
        .ensures
        .clone();
    let opened = &program.execution.callables.contracts[1].proof.ensures;
    let (first, second) = (opened[0].obligation, opened[1].obligation);
    for (left, right) in [(first, first), (second, first)] {
        let mut malformed = program.clone();
        let clauses = &mut malformed.execution.callables.contracts[1].proof.ensures;
        clauses[0].obligation = left;
        clauses[1].obligation = right;
        assert_eq!(
            admit(&malformed),
            Err("runtime callable guarantees are not in strict obligation order")
        );
    }
    // Independent headers may reuse labels. Reusing the public label never
    // establishes a different proposition or a missing guarantee.
    program.execution.callables.contracts[1].proof.ensures = public;
    assert!(admit(&program).is_ok());
    let mut changed = program.clone();
    changed.execution.callables.contracts[1].proof.ensures[0].proposition =
        semantic_vocabulary::Proposition::Falsehood;
    assert!(admit(&changed).is_err());
    program.execution.callables.contracts[1].proof.ensures.pop();
    assert!(admit(&program).is_err());
}

fn repeated_reader_with_output() -> TerminalModule {
    let mut program = readers();
    let output = ty(8);
    program
        .types
        .structural_types
        .push(byte_view_descriptor(8, None));
    for contract in &mut program.execution.callables.contracts {
        let output_formal = param(2, output);
        contract.structural_parameters.push(output_formal.clone());
        contract.proof.structural_parameters.push(output_formal);
    }
    let machine = &mut program.machines[0];
    machine.structural_parameters.push(param(3, output));
    for i in [1, 2, 3] {
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place(i),
            kind: StructuralPlaceKind::Parameter {
                position: (i - 1) as u32,
            },
        });
    }
    let call = &mut machine.blocks[0].operations[1];
    let O::CallMachine {
        structural_arguments,
        ..
    } = &mut call.kind
    else {
        unreachable!()
    };
    structural_arguments.push(StructuralArgument::whole(
        place(3),
        StructuralAccess::MutableBorrow,
    ));
    let mut again = call.clone();
    again.id = operation_id(3);
    machine.blocks[0].operations.push(again);
    program.execution.packages.sites.push(TerminalPackageSite {
        machine: machine.id,
        operation: operation_id(3),
        event: TerminalPackageEvent::Invoke { opening: 0 },
    });
    program
}

// The first call must accept the evaluated field and all its arguments before
// the second call can show that the observation expired.
fn assert_callback_expires(program: TerminalModule) {
    let mut once = program.clone();
    once.machines[0].blocks[0].operations.pop();
    once.execution.packages.sites.pop();
    check_package_sites(&once).expect("the first call uses the freshly checked field");
    assert!(
        check_package_sites(&program).is_err(),
        "the saved callback should expire"
    );
}

#[test]
fn package_sites_reuse_a_saved_callback_with_a_separate_primitive_output() {
    let program = repeated_reader_with_output();
    check_package_sites(&program).expect("the caller lends separate mutable bytes at both calls");
    let unsigned = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    for shape in [
        StructuralTypeShape::PrimitiveScalar(unsigned),
        StructuralTypeShape::FixedArray {
            element: ty(9),
            length: terminal_psi::ArrayExtent::Literal(3),
        },
        StructuralTypeShape::ElementView {
            element: ty(9),
            access: None,
        },
    ] {
        let mut scalars = program.clone();
        scalars.types.structural_types[7].shape = shape;
        let mut element = byte_view_descriptor(9, None);
        element.shape = StructuralTypeShape::PrimitiveScalar(unsigned);
        scalars.types.structural_types.push(element);
        check_package_sites(&scalars)
            .expect("a separate primitive output cannot rewrite package storage");
    }
    for shape in [
        StructuralTypeShape::Opaque,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Callable(callable(1))),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            semantic_vocabulary::IntegerType::address(64).unwrap(),
        )),
        StructuralTypeShape::Reference {
            referent: ty(7),
            access: StructuralAccess::MutableBorrow,
        },
    ] {
        let mut authority = program.clone();
        authority.types.structural_types[7].shape = shape;
        assert_callback_expires(authority);
    }
}

#[test]
fn package_sites_expire_the_saved_callback_if_a_call_lends_the_record_or_foreign_authority() {
    let program = repeated_reader_with_output();
    let mut whole = program.clone();
    for contract in &mut whole.execution.callables.contracts {
        contract.structural_parameters[1].structural_type = ty(7);
        contract.proof.structural_parameters[1].structural_type = ty(7);
    }
    for call in &mut whole.machines[0].blocks[0].operations[1..] {
        let O::CallMachine {
            structural_arguments,
            ..
        } = &mut call.kind
        else {
            unreachable!()
        };
        structural_arguments[1].place = place(1);
    }
    assert_callback_expires(whole);

    let mut slot = program.clone();
    let O::CallMachine {
        structural_arguments,
        ..
    } = &mut slot.machines[0].blocks[0].operations[1].kind
    else {
        unreachable!()
    };
    structural_arguments[0].path.pop();
    assert!(
        check_package_sites(&slot).is_err(),
        "the reference slot cannot substitute for its pointee"
    );

    let mut foreign = program.clone();
    for contract in &mut foreign.execution.callables.contracts {
        contract
            .envelope
            .service_reach
            .push(semantic_vocabulary::ServiceId::new(1).unwrap());
    }
    assert_callback_expires(foreign);
}

#[test]
fn canonical_package_access_checks_each_owner_and_the_observed_field() {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Segment;
    let mut program = repeated_reader_with_output();
    program.execution.packages.sites.clear();
    program.execution.packages.openings.clear();
    program.machines[0].blocks[0].operations.truncate(1);
    let mut readers = byte_view_descriptor(9, None);
    readers.shape = StructuralTypeShape::FixedArray {
        element: ty(7),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let case = semantic_vocabulary::StructuralCaseId::new(1).unwrap();
    let mut choice = byte_view_descriptor(10, None);
    choice.shape = StructuralTypeShape::Sum {
        cases: vec![terminal_psi::StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: case,
            identity: TerminalIdentityIndex(10),
            fields: vec![declaration(5, StructuralFieldType::Structural(ty(7)))],
        }],
    };
    let mut wrapper = byte_view_descriptor(11, None);
    wrapper.shape = StructuralTypeShape::Record {
        fields: vec![
            declaration(3, StructuralFieldType::Structural(ty(9))),
            declaration(4, StructuralFieldType::Structural(ty(10))),
        ],
        storage: StructuralRecordStorage::Packed,
    };
    program
        .types
        .structural_types
        .extend([readers, choice, wrapper]);
    program.machines[0].structural_parameters[0].structural_type = ty(11);
    let mut check = |operation| {
        program.machines[0].blocks[0].operations[0].kind = operation;
        check_package_sites(&program).err()
    };
    let observed = |index| O::ScalarStructuralField {
        source: place(1),
        path: vec![Segment::Field(field(3)), Segment::FixedIndex(index)],
        field: field(2),
    };
    let unopened = Some("canonical operation enters a package field without its opening");
    assert_eq!(check(observed(1)), unopened);
    assert_eq!(check(observed(2)), None);
    assert_eq!(
        check(O::ScalarStructuralField {
            source: place(1),
            path: vec![
                Segment::Field(field(4)),
                Segment::Case(case),
                Segment::Field(field(5))
            ],
            field: field(2),
        }),
        unopened
    );
    // The invalid suffix cannot conceal a protected prefix.
    assert_eq!(
        check(O::StructuralCaseLeafCopy {
            source: place(1),
            path: vec![
                Segment::Field(field(3)),
                Segment::FixedIndex(0),
                Segment::Field(field(2)),
                Segment::Field(field(99)),
            ],
        }),
        unopened
    );
}

#[test]
fn package_witness_search_follows_sparse_cycles_across_words() {
    let mut program = repeated_reader_with_output();
    program.execution.packages.sites.clear();
    program.execution.packages.openings.clear();
    program.machines[0].blocks[0].operations.truncate(1);
    let sparse = ty(1_000_003);
    let types = &mut program.types.structural_types;
    for identity in 9..=128 {
        let mut row = byte_view_descriptor(identity, None);
        row.shape = StructuralTypeShape::Record {
            fields: vec![],
            storage: StructuralRecordStorage::Packed,
        };
        types.push(row);
    }
    let mut cycle = byte_view_descriptor(129, None);
    cycle.id = sparse;
    cycle.shape = StructuralTypeShape::Record {
        fields: vec![
            declaration(
                1,
                StructuralFieldType::Scalar(ScalarType::Callable(callable(1))),
            ),
            declaration(2, StructuralFieldType::Structural(ty(65))),
        ],
        storage: StructuralRecordStorage::Packed,
    };
    types.push(cycle);
    let contract = &mut program.execution.callables.contracts[0];
    contract.structural_parameters = vec![param(1, sparse), param(2, ty(64))];
    contract.proof.structural_parameters = contract.structural_parameters.clone();
    check_package_sites(&program).expect("the cycle does not reach a package witness");

    // The two parameter branches cross the boundary between slots 63 and 64.
    for slot in [63, 64] {
        let shape = &mut program.types.structural_types[slot].shape;
        let saved = std::mem::replace(
            shape,
            StructuralTypeShape::FixedArray {
                element: ty(6),
                length: terminal_psi::ArrayExtent::Literal(2),
            },
        );
        assert_eq!(
            check_package_sites(&program).err(),
            Some("operation enters a package field without its checked opening")
        );
        program.types.structural_types[slot].shape = saved;
    }
}

#[test]
fn package_sites_keep_a_fixed_reader_index_across_a_scalar_output_write() {
    let mut program = repeated_reader_with_output();
    let mut index = value(9);
    index.scalar_type = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    program.machines[0].parameters.push(index);
    program.machines[0]
        .parameter_order
        .push(BoundaryParameterKind::Scalar);
    let mut readers = byte_view_descriptor(9, None);
    readers.shape = StructuralTypeShape::FixedArray {
        element: ty(7),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    program.types.structural_types.push(readers);
    program.machines[0].structural_parameters[0].structural_type = ty(9);
    let indexed = |selector: StructuralPathSegment| {
        let mut indexed = program.clone();
        indexed.execution.packages.openings[0]
            .subject
            .path
            .push(selector.clone());
        for operation in &mut indexed.machines[0].blocks[0].operations {
            match &mut operation.kind {
                O::PrimitiveScalarRead { path, .. } => path.insert(0, selector.clone()),
                O::CallMachine {
                    structural_arguments,
                    ..
                } => {
                    let mut path = structural_arguments[0].path.to_vec();
                    path.insert(0, selector.clone());
                    structural_arguments[0].path = path.into();
                }
                _ => unreachable!(),
            }
        }
        indexed
    };
    let mut fixed = indexed(StructuralPathSegment::FixedIndex(0));
    check_package_sites(&fixed).expect("a literal index is unaffected by an output write");
    fixed.execution.packages.sites.remove(0);
    assert_eq!(
        check_package_sites(&fixed).err(),
        Some("operation enters a package field without its checked opening")
    );
    assert_callback_expires(indexed(StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(9).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    }));
}

#[test]
fn a_saved_callback_survives_a_field_write_that_preserves_its_package_witness() {
    let mut program = callback_field_assignment();
    let final_site = TerminalPackageSite {
        operation: operation_id(4),
        ..program.execution.packages.sites[1].clone()
    };
    program.execution.packages.sites.push(final_site);
    let operations = &mut program.machines[0].blocks[0].operations;
    let mut final_store = operations[1].clone();
    final_store.id = operation_id(4);
    operations.push(final_store);
    check_package_sites(&program).expect("two stores of the same saved callback keep its witness");

    // An evidence-free store may update the independent tag. Reusing that
    // operation to write a dependent callback without a receipt must fail.
    let StructuralTypeShape::Record { fields, .. } =
        &mut program.types.structural_types.last_mut().unwrap().shape
    else {
        unreachable!()
    };
    fields.push(declaration(
        4,
        StructuralFieldType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    ));
    program.execution.packages.sites.remove(1);
    let ops = &mut program.machines[0].blocks[0].operations;
    ops.insert(
        1,
        Operation::unsuspended(
            operation_id(2),
            OperationResult::Scalar(ValueDeclaration {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ..value(2)
            }),
            O::BooleanConstant { value: true },
        ),
    );
    ops[2] = Operation::unsuspended(
        operation_id(3),
        OperationResult::Unit,
        O::StructuralScalarFieldStore {
            destination: place(1),
            path: vec![],
            field: field(4),
            value: value(2).id,
            range_obligation: None,
        },
    );
    check_package_sites(&program).expect("the independent tag cannot replace the package witness");
    let O::StructuralScalarFieldStore {
        field: target,
        value: source,
        ..
    } = &mut program.machines[0].blocks[0].operations[2].kind
    else {
        unreachable!()
    };
    *target = field(2);
    *source = value(1).id;
    assert!(check_package_sites(&program).is_err());
}

#[test]
fn a_saved_callback_at_a_join_requires_both_paths_to_keep_the_same_package() {
    let mut program = callback_field_assignment();
    let machine = &mut program.machines[0];
    let branch = BlockId::new(2).unwrap();
    let join = BlockId::new(3).unwrap();
    let edge = |id, target| terminal_psi::SuccessorEdge {
        edge: EdgeId::new(id).unwrap(),
        target,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    let first_store = machine.blocks[0].operations.pop().unwrap();
    let mut last_store = first_store.clone();
    last_store.id = operation_id(4);
    machine.parameters.push(ValueDeclaration {
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ..value(2)
    });
    machine.parameter_order.push(BoundaryParameterKind::Scalar);
    let returned = std::mem::replace(
        &mut machine.blocks[0].terminator,
        Terminator::Conditional {
            condition: value(2).id,
            when_true: edge(2, branch).into(),
            when_false: edge(3, join).into(),
        },
    );
    // A receiver can serialize the join before its predecessor.
    machine.blocks.push(Block::plain(join, vec![], returned));
    machine.blocks[1].operations.push(last_store);
    machine.blocks.push(Block::plain(
        branch,
        vec![],
        Terminator::Jump {
            edge: EdgeId::new(4).unwrap(),
            target: join,
            arguments: vec![].into(),
            erased_arguments: vec![].into(),
            erased_proof_arguments: vec![].into(),
            structural_arguments: vec![].into(),
            cleanup_actions: vec![].into(),
        },
    ));
    machine.blocks[2].operations.push(first_store);
    program.execution.packages.sites.push(TerminalPackageSite {
        operation: operation_id(4),
        ..program.execution.packages.sites[1].clone()
    });
    check_package_sites(&program)
        .expect("the saved callback survives a checked field update on one path");

    program.machines[0].blocks[2].operations[0].kind = O::StoreStructuralField {
        streaming: false,
        destination: place(1),
        path: vec![],
        field: None,
        value: StructuralArgument::whole(place(2), StructuralAccess::Owned),
        disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
    };
    assert!(
        check_package_sites(&program).is_err(),
        "a whole-package replacement cannot claim the old field Store receipt"
    );
    program.execution.packages.sites.remove(1);
    assert!(
        check_package_sites(&program).is_err(),
        "a whole-package write on either path expires the saved callback"
    );
}

fn callback_field_assignment() -> TerminalModule {
    let mut program = readers();
    let StructuralTypeShape::Record { fields, .. } =
        &mut program.types.structural_types.last_mut().unwrap().shape
    else {
        unreachable!()
    };
    fields.push(declaration(
        3,
        StructuralFieldType::Scalar(ScalarType::Callable(callable(1))),
    ));
    let machine = &mut program.machines[0];
    for position in 0..2 {
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place(u64::from(position) + 1),
            kind: StructuralPlaceKind::Parameter { position },
        });
    }
    let operations = &mut program.machines[0].blocks[0].operations;
    let O::PrimitiveScalarRead { path, .. } = &mut operations[0].kind else {
        unreachable!()
    };
    *path = vec![StructuralPathSegment::Field(TerminalIdentityIndex(3))];
    operations[1] = Operation::unsuspended(
        operation_id(2),
        OperationResult::Unit,
        O::StructuralScalarFieldStore {
            destination: place(1),
            path: vec![],
            field: field(2),
            value: value(1).id,
            range_obligation: None,
        },
    );
    let sites = &mut program.execution.packages.sites;
    sites[0].event = TerminalPackageEvent::Project {
        opening: 0,
        field: field(3),
    };
    sites[1].event = TerminalPackageEvent::Store {
        opening: 0,
        field: field(2),
    };
    program
}

#[test]
fn stored_callback_keeps_the_destination_packages_current_witness() {
    let mut program = callback_field_assignment();
    assert_eq!(
        check_package_sites(&program)
            .unwrap()
            .stored_field_type(machine_id(1), operation_id(2)),
        Some(&StructuralFieldType::Scalar(ScalarType::Callable(
            callable(2)
        )))
    );

    assert!(check_package_sites(&program).unwrap().admits_descriptor(
        &program,
        machine_id(1),
        operation_id(2),
        callable(4)
    ));

    let mut crossed = program.clone();
    let read = &mut crossed.machines[0].blocks[0].operations[0];
    let O::PrimitiveScalarRead { source, .. } = &mut read.kind else {
        unreachable!()
    };
    *source = place(2);
    let OperationResult::Scalar(result) = &mut read.result else {
        unreachable!()
    };
    result.scalar_type = ScalarType::Callable(callable(3));
    crossed.execution.packages.sites[0].event = TerminalPackageEvent::Project {
        opening: 1,
        field: field(3),
    };
    assert!(check_package_sites(&crossed).is_err());

    let mut wrong_target = program.clone();
    let O::StructuralScalarFieldStore { destination, .. } =
        &mut wrong_target.machines[0].blocks[0].operations[1].kind
    else {
        unreachable!()
    };
    *destination = place(2);
    assert!(check_package_sites(&wrong_target).is_err());

    program.execution.packages.sites.pop();
    assert!(check_package_sites(&program).is_err());
}

#[test]
fn a_consuming_descriptor_replays_its_nominal_owner_and_custody() {
    let mut program = readers();
    let mut names = std::mem::take(&mut program.identities).into_builder();
    let hidden = "named(name(hidden))";
    let file = "named(name(File))";
    program.types.structural_types[1].identity = names.intern(hidden);
    program.types.structural_types[3].identity = names.intern(file);
    let extent = names.intern("named(name(Extent))");
    program.types.structural_types[4].identity = extent;
    let owner = names.intern("declaration of Owner");
    let provider = names.intern("declaration of Owner.provider");
    let storage = names.intern("storage");
    let storage_declaration = names.intern("declaration of Owner.storage");
    for (id, argument) in [(8, hidden), (9, file)] {
        let mut row = byte_view_descriptor(id, None);
        row.identity = names.intern(&format!("generic(name(Owner),{argument})"));
        row.declaration_identity = owner;
        row.multiplicity = StructuralMultiplicity::Linear;
        row.owns_linear_claim = true;
        row.no_code_affine_cleanup = false;
        row.descriptor_cleanup = false;
        let mut resident = declaration(id * 2, StructuralFieldType::Structural(ty(5)));
        resident.identity = storage;
        resident.declaration_identity = storage_declaration;
        let mut handle = declaration(
            id * 2 + 1,
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        );
        handle.identity = names.intern("provider");
        handle.declaration_identity = provider;
        row.requires.push(semantic_vocabulary::Proposition::Equal(
            semantic_vocabulary::ScalarTerm::boolean_field(
                place(1),
                handle.id,
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
            semantic_vocabulary::ScalarTerm::Boolean(true),
        ));
        row.shape = StructuralTypeShape::Record {
            fields: vec![resident, handle],
            storage: StructuralRecordStorage::Packed,
        };
        program.types.structural_types.push(row);
    }
    let wrong_application = names.intern(&format!("generic(name(Other),{file})"));
    let wrong_placement = names.intern(&format!(
        "generic(name(Resident),named(name(OtherPlacement)),{file})"
    ));
    let byte = names.intern("named(name(u8))");
    let byte_owner = names.intern("generic(name(Owner),named(name(u8)))");
    let byte_resident = names.intern(
        r"generic(name(Resident),named(name(Placement)),named(name(compiler-type\(atom\(u8\)\))))",
    );
    let domain = |id| semantic_vocabulary::StructuralDomainId::new(id).unwrap();
    for (id, identity) in [
        (
            1,
            format!("generic(name(Resident),named(name(Placement)),{hidden})"),
        ),
        (2, "named(name(Granted))".to_string()),
        (
            3,
            format!("generic(name(Resident),named(name(Placement)),{file})"),
        ),
    ] {
        program
            .types
            .structural_domains
            .push(terminal_psi::StructuralDomainDeclaration {
                id: domain(id),
                identity: names.intern(&identity),
                semantic_domain: semantic_vocabulary::DomainSemanticId::new(id).unwrap(),
                carrier: ty(5),
                subject_identity: extent,
                complete_predicate_theory: false,
                required_memberships: Some(vec![]),
                predicate: None,
                establishment_routes: Some(vec![]),
                access_policy: None,
                content_projection: None,
                byte_predicate: None,
            });
    }
    program.identities = names.build();
    for (contract, carrier, domains) in [(1, 8, [1, 2]), (3, 9, [2, 3])] {
        let info = &mut program.execution.callables.contracts[contract];
        let mut owned = param(1, ty(carrier));
        owned.access = StructuralAccess::Owned;
        owned.multiplicity = StructuralMultiplicity::Linear;
        owned.projected_qualifications = domains
            .map(|id| terminal_psi::StructuralPathQualification {
                path: [StructuralPathSegment::Field(storage)].into(),
                domain: domain(id),
            })
            .to_vec()
            .into();
        info.structural_parameters = vec![owned];
        info.proof.structural_parameters = info.structural_parameters.clone();
    }
    let admitted = |module: &TerminalModule| {
        crate::packages::opened_callable_admits(module, &[ty(2)], callable(2), callable(4))
    };
    assert!(admitted(&program));
    let mut calls = PackageCallableSites::default();
    let mut open = |argument| {
        calls.opened_call(
            &program.execution.callables,
            operation_id(1),
            callable(2),
            vec![callable(4)],
            [(0, argument)],
        )
    };
    // The package argument has the public opened type. A concrete owner's
    // type is valid only inside the selected descriptor's own telescope.
    assert!(open(ty(9)).is_err());
    assert!(open(ty(8)).is_ok());
    // The caller can give the returned owner to another operation of this
    // package. A descriptor with only an output can bind the same witness.
    let mut returning = program.clone();
    for index in [1, 3] {
        let contract = &mut returning.execution.callables.contracts[index];
        let carrier = &contract.structural_parameters[0];
        contract.result =
            BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: carrier.structural_type,
                multiplicity: carrier.multiplicity,
                qualifications: carrier.qualifications.to_vec(),
                projected_qualifications: carrier.projected_qualifications.to_vec(),
            });
        contract.proof_result =
            TerminalMachineResult::Structural(terminal_psi::StructuralResultDeclaration {
                place: place(2),
                structural_type: carrier.structural_type,
                multiplicity: carrier.multiplicity,
                qualifications: carrier.qualifications.clone(),
                projected_qualifications: carrier.projected_qualifications.clone(),
                reference_sources: Vec::new().into(),
            });
        contract.proof.result = contract.proof_result.clone();
    }
    assert!(admitted(&returning));
    for index in [1, 3] {
        let contract = &mut returning.execution.callables.contracts[index];
        contract.structural_parameters.clear();
        contract.proof.structural_parameters.clear();
    }
    assert!(admitted(&returning));
    let mut unqualified = returning.clone();
    let contract = &mut unqualified.execution.callables.contracts[3];
    let BoundaryMachineResult::Structural(result) = &mut contract.result else {
        unreachable!()
    };
    result.projected_qualifications.clear();
    let TerminalMachineResult::Structural(result) = &mut contract.proof_result else {
        unreachable!()
    };
    result.projected_qualifications.clear();
    contract.proof.result = contract.proof_result.clone();
    assert!(!admitted(&unqualified));
    returning.execution.callables.contracts[3].proof.result = TerminalMachineResult::Unit;
    assert!(!admitted(&returning));
    let concrete = program.types.structural_types.len() - 1;
    let mut weaker = program.clone();
    weaker.types.structural_types[concrete].requires.clear();
    assert!(!admitted(&weaker));
    let mut wrong_field = program.clone();
    wrong_field.types.structural_types[concrete].requires[0] =
        semantic_vocabulary::Proposition::Equal(
            semantic_vocabulary::ScalarTerm::boolean_field(
                place(1),
                field(18),
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
            semantic_vocabulary::ScalarTerm::Boolean(true),
        );
    assert!(!admitted(&wrong_field));
    let mut stale_field = program.clone();
    stale_field.types.structural_types[concrete].requires = program.types.structural_types
        [concrete - 1]
        .requires
        .clone();
    assert!(!admitted(&stale_field));
    let mut primitive = program.clone();
    primitive.types.structural_types[3].identity = byte;
    let u8_type = semantic_vocabulary::IntegerType::from_fixed(
        numerics::integer_carrier::FixedInteger::unsigned(8),
    )
    .unwrap();
    primitive.types.structural_types[3].shape =
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u8_type));
    primitive.types.structural_types[concrete].identity = byte_owner;
    primitive.types.structural_domains[2].identity = byte_resident;
    assert!(admitted(&primitive));
    primitive.types.structural_types[3].shape = StructuralTypeShape::PrimitiveScalar(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    assert!(!admitted(&primitive));
    let mut changed = program.clone();
    changed.types.structural_domains[2].identity = wrong_placement;
    assert!(!admitted(&changed));
    let mut changed = program.clone();
    changed.types.structural_domains[2].establishment_routes = None;
    assert!(!admitted(&changed));
    let mut changed = program.clone();
    changed.types.structural_types[concrete].identity = wrong_application;
    assert!(!admitted(&changed));
    let mut changed = program.clone();
    changed.types.structural_types[concrete].declaration_identity = provider;
    assert!(!admitted(&changed));
    let mut changed = program.clone();
    changed.types.structural_types[concrete].owns_linear_claim = false;
    assert!(!admitted(&changed));
    let mut changed = program;
    changed.types.structural_types[concrete].multiplicity = StructuralMultiplicity::Unrestricted;
    assert!(!admitted(&changed));
}

mod uniform_fields;

#[test]
fn a_call_can_change_a_local_readers_lender_without_overwriting_a_neighboring_callback() {
    let mut program = readers();
    add_two_constructions(&mut program);
    let reader = ty(7);
    let mut examine = machine(2);
    examine.structural_parameters = vec![param(1, reader)];
    examine.structural_places.push(StructuralPlaceDeclaration {
        id: place(1),
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    program.machines.push(examine);
    let envelope = program.execution.callables.contracts[0].envelope.clone();
    program
        .execution
        .callables
        .machine_envelopes
        .resize(2, None);
    program.execution.callables.machine_envelopes[1] =
        Some(terminal_psi::TerminalMachineEnvelope {
            machine: machine_id(2),
            envelope,
        });

    let entry = &mut program.machines[0];
    entry.structural_parameters.truncate(2);
    for parameter in &entry.contract.structural_parameters {
        entry.structural_places.push(StructuralPlaceDeclaration {
            id: parameter.place,
            kind: StructuralPlaceKind::Parameter {
                position: parameter.position,
            },
        });
    }
    let mut prepared = Vec::new();
    for i in 0..2 {
        let state = 7 + i;
        let reference = 3 + i;
        for (slot, id, carrier, kind) in [
            (
                state,
                10 + 2 * i,
                ty(4 + i),
                O::EstablishRecord { fields: vec![] },
            ),
            (
                reference,
                11 + 2 * i,
                ty(8 + i),
                O::EstablishReference {
                    source: StructuralArgument::whole(
                        place(state),
                        StructuralAccess::MutableBorrow,
                    ),
                    storage: None,
                },
            ),
        ] {
            prepared.push(Operation::unsuspended(
                operation_id(id),
                result(slot, carrier),
                kind,
            ));
            entry.structural_places.push(StructuralPlaceDeclaration {
                id: place(slot),
                kind: StructuralPlaceKind::OperationResult {
                    producer: operation_id(id),
                    structural_type: carrier,
                },
            });
        }
        entry.structural_places.push(StructuralPlaceDeclaration {
            id: place(5 + i),
            kind: StructuralPlaceKind::OperationResult {
                producer: operation_id(3 + i),
                structural_type: reader,
            },
        });
    }
    entry.blocks[0].operations.edit_vec(|operations| {
        operations.splice(2..2, prepared);
    });
    let mut visit = direct_call(17, 2, vec![]);
    let O::CallUnit {
        structural_arguments,
        ..
    } = &mut visit.kind
    else {
        unreachable!()
    };
    structural_arguments.push(StructuralArgument::whole(
        place(5),
        StructuralAccess::MutableBorrow,
    ));
    entry.blocks[0].operations.push(visit);
    let cut = (entry.entry, entry.blocks[0].operations.len() as u32);
    for broad_callback in [false, true] {
        if broad_callback {
            for contract in &mut program.execution.callables.contracts {
                contract.envelope.service_reach = vec![ServiceId::new(1).unwrap()];
            }
        }
        let projected = terminal_callable_values(&program).unwrap();
        for slot in [5, 6] {
            let found = resolve_callable_value(
                &projected,
                CallableValueQuery::Storage {
                    machine: machine_id(1),
                    position: cut,
                    location: DescriptorLocation {
                        root: place(slot),
                        path: vec![DescriptorPathSegment::Field(field(2))],
                    },
                    contract: callable(1),
                },
            )
            .unwrap();
            if slot == 6 && !broad_callback {
                assert_eq!(
                    found.inputs,
                    vec![CallableFormalInput {
                        machine: machine_id(1),
                        parameter: CallableParameter::Scalar(1),
                        contract: callable(5)
                    }]
                );
                assert!(found.unresolved_ceilings.is_empty());
            } else {
                assert!(found.inputs.is_empty());
                assert_eq!(found.unresolved_ceilings, vec![callable(1)]);
            }
        }
    }
}

#[test]
fn stored_callable_read_through_runtime_element_borrow_resolves_without_invalid_projection() {
    let mut program = readers();
    // `ty(8)` is `@mutable [Reader]` and `ty(9)` is `@mutable Reader`.
    let mut slice = byte_view_descriptor(8, Some(StructuralAccess::MutableBorrow));
    slice.shape = StructuralTypeShape::ElementView {
        element: ty(7),
        access: Some(StructuralAccess::MutableBorrow),
    };
    let mut reader_ref = byte_view_descriptor(9, Some(StructuralAccess::MutableBorrow));
    reader_ref.shape = StructuralTypeShape::Reference {
        referent: ty(7),
        access: StructuralAccess::MutableBorrow,
    };
    program.types.structural_types.push(slice);
    program.types.structural_types.push(reader_ref);

    let mut consumer = machine(1);
    let unsigned = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let mut index = value(10);
    index.scalar_type = unsigned;
    consumer.parameters = vec![index];
    consumer.structural_parameters = vec![param(1, ty(8))];
    consumer.parameter_order = vec![
        BoundaryParameterKind::Structural,
        BoundaryParameterKind::Scalar,
    ];
    consumer.structural_places = vec![
        StructuralPlaceDeclaration {
            id: place(1),
            kind: StructuralPlaceKind::Parameter { position: 0 },
        },
        StructuralPlaceDeclaration {
            id: place(2),
            kind: StructuralPlaceKind::OperationResult {
                producer: operation_id(1),
                structural_type: ty(9),
            },
        },
    ]
    .into();
    let borrow = Operation::unsuspended(
        operation_id(1),
        result(2, ty(9)),
        O::EstablishReference {
            source: StructuralArgument {
                place: place(1),
                access: StructuralAccess::MutableBorrow,
                path: vec![StructuralPathSegment::RuntimeIndex {
                    index: index.id,
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                }]
                .into(),
            },
            storage: None,
        },
    );
    let mut selected = value(1);
    selected.scalar_type = ScalarType::Callable(callable(2));
    let project = Operation::unsuspended(
        operation_id(2),
        OperationResult::Scalar(selected),
        O::PrimitiveScalarRead {
            source: place(2),
            path: vec![
                StructuralPathSegment::Referent,
                StructuralPathSegment::Field(TerminalIdentityIndex(2)),
            ],
        },
    );
    consumer.blocks[0].operations = vec![borrow, project].into();
    program.machines = vec![consumer];
    program.execution.packages.openings = vec![TerminalPackageOpening {
        machine: machine_id(1),
        record: ty(7),
        subject: StructuralArgument {
            place: place(2),
            access: StructuralAccess::MutableBorrow,
            path: vec![StructuralPathSegment::Referent].into(),
        },
        witnesses: vec![ty(2)],
    }];
    program.execution.packages.sites = vec![TerminalPackageSite {
        machine: machine_id(1),
        operation: operation_id(2),
        event: TerminalPackageEvent::Project {
            opening: 0,
            field: field(2),
        },
    }];

    let projected = terminal_callable_values(&program).unwrap();
    let found = resolve_callable_value(
        &projected,
        CallableValueQuery::Scalar {
            machine: machine_id(1),
            value: selected.id,
            contract: callable(2),
        },
    )
    .expect("reference formation must not transport a referent path onto the element view");
    assert_eq!(
        found.inputs,
        vec![CallableFormalInput {
            machine: machine_id(1),
            parameter: CallableParameter::Structural {
                position: 0,
                path: vec![
                    DescriptorPathSegment::AnyElement,
                    DescriptorPathSegment::Field(field(2)),
                ],
            },
            contract: callable(1),
        }]
    );
    assert!(found.unresolved_ceilings.is_empty());
}
