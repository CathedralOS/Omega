// Tests wire round-trips, fingerprint sensitivity, and carrier validation for boundary result lifetimes, authored records, issuer sets, and normal/input qualifications.

use super::entry_tests::{identity_table, unit_machine};
use super::module_wire::encode_raw;
use crate::{CodecError, decode_module, encode_module, semantic_fingerprint};
use semantic_vocabulary::{
    BoundaryMachineId, DomainSemanticId, MachineId, PlaceId, StructuralDomainId, StructuralFieldId,
    StructuralTypeId,
};
use terminal_psi::{
    BindingRelevance, BoundaryCompletion, BoundaryLifetimeDependency, BoundaryMachineDeclaration,
    BoundaryMachineResult, BoundaryParameterKind, BoundaryReferenceDestination,
    BoundaryReferenceOutput, BoundaryRequirementKind, NominalDeclarationIdentity, StructuralAccess,
    StructuralDomainDeclaration, StructuralDomainRequirement, StructuralFieldDeclaration,
    StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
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
                .map(|(position, identity)| StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(position as u64 + 1).unwrap(),
                    identity: TerminalIdentityIndex(identity),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(type_id(1)),
                    storage: None,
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
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: type_id(position as u64 + 1),
                identity: TerminalIdentityIndex(position as u32 + 4),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: position != 2,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape,
            });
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
    module
        .interfaces
        .boundary_machines
        .push(BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            numeric_intrinsic: None,
            unconditional_termination: false,
            identity: TerminalIdentityIndex(11),
            owner: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
            attachment: None,
            scalar_parameters: Vec::new(),
            parameter_order: vec![BoundaryParameterKind::Structural; 3],
            crash_routes: Vec::new(),
            structural_parameters: [1, 4, 3]
                .into_iter()
                .enumerate()
                .map(|(position, carrier)| StructuralParameterDeclaration {
                    place: PlaceId::new(position as u64 + 1).unwrap(),
                    position: position as u32,
                    structural_type: type_id(carrier),
                    multiplicity: StructuralMultiplicity::Affine,
                    access: StructuralAccess::MutableBorrow,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                })
                .collect(),
            result: BoundaryMachineResult::Unit,
            requires: vec![StructuralDomainRequirement {
                argument_index: 1,
                path: vec![field(8)],
                domain,
            }],
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: [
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
            .collect(),
            scalar_domain_requirements: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            reference_outputs: vec![BoundaryReferenceOutput {
                destination: BoundaryReferenceDestination::Parameter(2),
                path: Vec::new(),
                access: StructuralAccess::MutableBorrow,
                dependencies: vec![BoundaryLifetimeDependency::Stored {
                    argument_index: 2,
                    path: Vec::new(),
                    access: StructuralAccess::MutableBorrow,
                }],
            }],
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
        });
    module
}

#[test]
fn boundary_logical_result_lifetimes_round_trip_and_reject_missing_frontiers() {
    let mut module = module();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: type_id(5),
            identity: TerminalIdentityIndex(12),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
        });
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
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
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
    let bytes = encode_module(&module).unwrap();
    assert_eq!(
        decode_module(&bytes).unwrap_err(),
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
    *storage = terminal_psi::StructuralRecordStorage::Authored(
        semantic_vocabulary::AuthoredRecordStorage {
            byte_size: 0,
            byte_alignment: 1,
        },
    );
    record.requires = vec![semantic_vocabulary::Proposition::Truth];
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(decoded, module);
    assert_eq!(encode_module(&decoded).unwrap(), bytes);
}

// A dormant structural declaration still commits its issuer choice. No
// boundary in this module may establish membership merely to test its wire.
#[test]
fn structural_wire_preserves_an_explicit_empty_issuer_set() {
    let mut unrestricted = module();
    unrestricted.interfaces.boundary_machines.clear();
    let unrestricted_bytes = encode_module(&unrestricted).unwrap();
    assert_eq!(decode_module(&unrestricted_bytes).unwrap(), unrestricted);

    let mut denied = unrestricted.clone();
    denied.types.structural_domains[0].establishment_routes = Some(Vec::new());
    let denied_bytes = encode_module(&denied).unwrap();
    let decoded = decode_module(&denied_bytes).unwrap();
    assert_eq!(decoded, denied);
    assert_eq!(
        decoded.types.structural_domains[0].establishment_routes,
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
    let module = module();
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(decoded, module);
    assert_eq!(encode_module(&decoded).unwrap(), bytes);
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
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);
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
    let wire = encode_raw(&module).unwrap();
    assert_eq!(
        decode_module(&wire).unwrap_err(),
        CodecError::NonCanonicalOrder("input observations by exact qualification subject",)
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
    assert_eq!(
        decode_module(&encode_module(&changed).unwrap()).unwrap(),
        changed
    );
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
    let mut changed = module.clone();
    changed.interfaces.boundary_machines[0].requires[0].path = vec![field(9)];
    assert_eq!(
        decode_module(&encode_module(&changed).unwrap()).unwrap(),
        changed
    );
    assert_ne!(semantic_fingerprint(&changed).unwrap(), original);
}

#[test]
fn normal_qualification_public_decoder_rejects_wrong_carrier_and_missing_path() {
    let original = module();
    assert_eq!(
        decode_module(&encode_module(&original).unwrap()).unwrap(),
        original
    );
    for path in [
        vec![StructuralPathSegment::Referent],
        vec![StructuralPathSegment::FixedIndex(0)],
    ] {
        let mut malformed = original.clone();
        malformed.interfaces.boundary_machines[0].normal_qualifications[2].path = path;
        assert_eq!(
            decode_module(&encode_raw(&malformed).unwrap()),
            Err(CodecError::MalformedStructuralFoundation(
                "boundary normal guarantee has the wrong mutable path carrier"
            )),
        );
    }
    let mut malformed = original;
    malformed.interfaces.boundary_machines[0].requires[0].path = vec![field(12)];
    assert_eq!(
        decode_module(&encode_raw(&malformed).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(
            "boundary requirement domain has the wrong path carrier"
        )),
    );
}
