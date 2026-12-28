// Tests wire round-trips, fingerprint sensitivity, and carrier validation for boundary result lifetimes, authored records, issuer sets, and normal/input qualifications.

use super::entry_tests::{
    assert_module_round_trip, assert_raw_decode_err, identity_table, plain_boundary_machine,
    plain_structural_field, plain_structural_parameter, plain_structural_type, unit_machine,
};
use crate::{CodecError, decode_module, encode_module, semantic_fingerprint};
use semantic_vocabulary::{
    DomainSemanticId, MachineId, PlaceId, StructuralDomainId, StructuralTypeId,
};
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryMachineResult, BoundaryParameterKind,
    BoundaryReferenceDestination, BoundaryReferenceOutput, StructuralAccess,
    StructuralDomainDeclaration, StructuralDomainRequirement, StructuralFieldType,
    StructuralMultiplicity, StructuralPathSegment, StructuralRecordStorage, StructuralTypeShape,
    TerminalIdentityIndex, TerminalModule,
};

fn type_id(value: u64) -> StructuralTypeId {
    StructuralTypeId::new(value).unwrap()
}

fn field(value: u32) -> StructuralPathSegment {
    StructuralPathSegment::Field(TerminalIdentityIndex(value))
}

fn module() -> TerminalModule {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.identities = identity_table(12);
    module.machines.push(unit_machine(machine));
    let shapes = [
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: Vec::new(),
        },
        StructuralTypeShape::FixedArray {
            element: type_id(1),
            length: terminal_psi::ArrayExtent::Literal(3),
        },
        StructuralTypeShape::Reference {
            referent: type_id(2),
            access: StructuralAccess::MutableBorrow,
        },
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: [8, 9]
                .into_iter()
                .enumerate()
                .map(|(position, identity)| {
                    plain_structural_field(
                        position as u64 + 1,
                        identity,
                        StructuralFieldType::Structural(type_id(1)),
                    )
                })
                .collect(),
        },
    ];
    for (position, shape) in shapes.into_iter().enumerate() {
        if let StructuralTypeShape::Record { fields, .. } = &shape {
            module.layouts.native_layouts.insert(
                type_id(position as u64 + 1),
                TerminalIdentityIndex(position as u32 + 4),
                TerminalIdentityIndex::ABSENT,
                TerminalIdentityIndex::ABSENT,
                fields
                    .iter()
                    .map(|field| terminal_psi::NativeLayoutFieldIdentity {
                        field: field.id,
                        declaration_identity: field.identity,
                    }),
                [],
            );
        }
        let mut declaration =
            plain_structural_type(position as u64 + 1, position as u32 + 4, shape);
        declaration.multiplicity = StructuralMultiplicity::Affine;
        declaration.no_code_affine_cleanup = position != 2;
        module.types.structural_types.push(declaration);
    }
    let domain = StructuralDomainId::new(1).unwrap();
    module
        .types
        .structural_domains
        .push(StructuralDomainDeclaration {
            subject_identity: Default::default(),
            access_policy: None,
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(10),
            carrier: type_id(1),
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: false,
            predicate: None,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: None,
        });
    let mut boundary = plain_boundary_machine(1, 11);
    boundary.owner = terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(1));
    boundary.parameter_order = vec![BoundaryParameterKind::Structural; 3];
    boundary.structural_parameters = [1, 4, 3]
        .into_iter()
        .enumerate()
        .map(|(position, carrier)| {
            let mut parameter = plain_structural_parameter(
                PlaceId::new(position as u64 + 1).unwrap(),
                position as u32,
                type_id(carrier),
                StructuralAccess::MutableBorrow,
            );
            parameter.multiplicity = StructuralMultiplicity::Affine;
            parameter
        })
        .collect();
    boundary.requires = vec![StructuralDomainRequirement {
        argument_index: 1,
        path: vec![field(8)],
        domain,
    }];
    boundary.normal_qualifications = [
        (0, Vec::new()),
        (1, vec![field(8)]),
        (
            2,
            vec![
                StructuralPathSegment::Referent,
                StructuralPathSegment::AllElements,
            ],
        ),
    ]
    .into_iter()
    .map(|(argument_index, path)| StructuralDomainRequirement {
        argument_index,
        path,
        domain,
    })
    .collect();
    boundary.reference_outputs = vec![BoundaryReferenceOutput {
        destination: BoundaryReferenceDestination::Parameter(2),
        path: Vec::new(),
        access: StructuralAccess::MutableBorrow,
        dependencies: vec![BoundaryLifetimeDependency::Stored {
            argument_index: 2,
            path: Vec::new(),
            access: StructuralAccess::MutableBorrow,
        }],
    }];
    module.interfaces.boundary_machines.push(boundary);
    module
}

#[test]
fn boundary_logical_result_lifetimes_round_trip_and_reject_missing_frontiers() {
    let mut module = module();
    let mut byte_view = plain_structural_type(
        5,
        12,
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
    );
    byte_view.no_code_affine_cleanup = true;
    module.types.structural_types.push(byte_view);
    let boundary = &mut module.interfaces.boundary_machines[0];
    boundary.result =
        BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: type_id(5),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        });
    boundary.result_lifetimes = Some(vec![terminal_psi::DeclaredResultLifetime {
        inputs: vec![BoundaryLifetimeDependency::Referent {
            argument_index: 0,
            access: StructuralAccess::MutableBorrow,
        }],
        results: vec![Vec::new()],
    }]);
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(
        decoded.interfaces.boundary_machines[0].result_lifetimes,
        module.interfaces.boundary_machines[0].result_lifetimes
    );
    assert!(
        decoded.interfaces.boundary_machines[0]
            .result_reference_regions
            .is_empty()
    );
    let mut changed = module.clone();
    changed.interfaces.boundary_machines[0]
        .result_lifetimes
        .as_mut()
        .unwrap()[0]
        .inputs[0] = BoundaryLifetimeDependency::Referent {
        argument_index: 1,
        access: StructuralAccess::MutableBorrow,
    };
    assert_ne!(
        semantic_fingerprint(&module).unwrap(),
        semantic_fingerprint(&changed).unwrap()
    );
    for missing in [None, Some(Vec::new())] {
        let mut changed = module.clone();
        changed.interfaces.boundary_machines[0].result_lifetimes = missing;
        assert!(decode_module(&encode_module(&changed).unwrap()).is_err());
    }
    // A provider can return a reference to its own storage with no input anchor.
    module.types.structural_types.last_mut().unwrap().shape = StructuralTypeShape::Reference {
        referent: type_id(1),
        access: StructuralAccess::SharedBorrow,
    };
    let group = &mut module.interfaces.boundary_machines[0]
        .result_lifetimes
        .as_mut()
        .unwrap()[0];
    group.inputs.clear();
    let decoded = decode_module(&encode_module(&module).unwrap()).unwrap();
    assert_eq!(
        decoded.interfaces.boundary_machines,
        module.interfaces.boundary_machines
    );

    // The declared lifetime must still cover this exact result leaf.
    let group = &mut module.interfaces.boundary_machines[0]
        .result_lifetimes
        .as_mut()
        .unwrap()[0];
    group.results = vec![vec![field(8)]];
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap_err(),
        CodecError::MalformedStructuralFoundation(
            "boundary result leaf has no unique declared lifetime"
        )
    );
}

#[test]
fn an_authored_record_keeps_its_invariant_through_public_module_readback() {
    let mut module = module();
    let record = &mut module.types.structural_types[0];
    let StructuralTypeShape::Record { storage, fields } = &mut record.shape else {
        panic!("the fixture starts with an empty record");
    };
    assert!(fields.is_empty());
    *storage = StructuralRecordStorage::Authored(semantic_vocabulary::AuthoredRecordStorage {
        byte_size: 0,
        byte_alignment: 1,
    });
    record.requires = vec![semantic_vocabulary::Proposition::Truth];
    assert_module_round_trip(&module);
}

// A dormant structural declaration still commits its issuer choice. No
// boundary in this module may establish membership merely to test its wire.
#[test]
fn structural_wire_preserves_an_explicit_empty_issuer_set() {
    let mut unrestricted = module();
    unrestricted.interfaces.boundary_machines.clear();
    let unrestricted_bytes = assert_module_round_trip(&unrestricted);

    let mut denied = unrestricted.clone();
    denied.types.structural_domains[0].establishment_routes = Some(Vec::new());
    let denied_bytes = assert_module_round_trip(&denied);
    assert_eq!(
        decode_module(&denied_bytes)
            .unwrap()
            .types
            .structural_domains[0]
            .establishment_routes,
        Some(Vec::new())
    );
    assert_ne!(denied_bytes, unrestricted_bytes);
    assert_ne!(
        semantic_fingerprint(&denied).unwrap(),
        semantic_fingerprint(&unrestricted).unwrap()
    );
}

#[test]
fn normal_qualification_round_trip_retains_root_field_and_all_referent_elements() {
    assert_module_round_trip(&module());
}

#[test]
fn input_fact_lifetimes_survive_encoding_and_change_the_semantic_identity() {
    let mut module = module();
    let domain = module.types.structural_domains[0].id;
    let parameters = &mut module.interfaces.boundary_machines[0].structural_parameters;
    parameters[0].qualifications.push(domain);
    parameters[0]
        .additional_input_qualifications
        .push(terminal_psi::StructuralPathQualification {
            path: [].into(),
            domain,
        });
    let projected = terminal_psi::StructuralPathQualification {
        path: [field(8)].into(),
        domain,
    };
    parameters[1]
        .projected_qualifications
        .push(projected.clone());
    parameters[1]
        .additional_input_qualifications
        .push(projected);
    assert_module_round_trip(&module);
    let identity = semantic_fingerprint(&module).unwrap();
    for parameter in &mut module.interfaces.boundary_machines[0].structural_parameters {
        parameter.additional_input_qualifications.clear();
    }
    assert_ne!(semantic_fingerprint(&module).unwrap(), identity);
}

#[test]
fn an_input_fact_cannot_replace_missing_membership_evidence() {
    let mut module = module();
    let domain = module.types.structural_domains[0].id;
    module.interfaces.boundary_machines[0].structural_parameters[0]
        .additional_input_qualifications
        .push(terminal_psi::StructuralPathQualification {
            path: [].into(),
            domain,
        });
    assert_raw_decode_err(
        &module,
        CodecError::NonCanonicalOrder("input observations by exact qualification subject"),
    );
}

#[test]
fn normal_qualification_and_required_paths_change_whole_semantic_fingerprint() {
    let module = module();
    let original = semantic_fingerprint(&module).unwrap();
    let mut changed = module.clone();
    changed.interfaces.boundary_machines[0]
        .normal_qualifications
        .clear();
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
    let mut changed = module.clone();
    changed.interfaces.boundary_machines[0].normal_qualifications[2].path[1] =
        StructuralPathSegment::FixedIndex(0);
    assert_module_round_trip(&changed);
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
    let mut changed = module.clone();
    changed.interfaces.boundary_machines[0].requires[0].path = vec![field(9)];
    assert_module_round_trip(&changed);
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
}

#[test]
fn normal_qualification_public_decoder_rejects_wrong_carrier_and_missing_path() {
    let original = module();
    assert_module_round_trip(&original);
    for path in [
        vec![StructuralPathSegment::Referent],
        vec![StructuralPathSegment::FixedIndex(0)],
    ] {
        let mut malformed = original.clone();
        malformed.interfaces.boundary_machines[0].normal_qualifications[2].path = path;
        assert_raw_decode_err(
            &malformed,
            CodecError::MalformedStructuralFoundation(
                "boundary normal guarantee has the wrong mutable path carrier",
            ),
        );
    }
    let mut malformed = original;
    malformed.interfaces.boundary_machines[0].requires[0].path = vec![field(12)];
    assert_raw_decode_err(
        &malformed,
        CodecError::MalformedStructuralFoundation(
            "boundary requirement domain has the wrong path carrier",
        ),
    );
}
