// Tests wire round-trips and structural validation for `FiniteFamily` records, task activation demands, reference transport roles, inline field carriers, and opaque storage representations.

use super::entry_tests::identity_table;
use crate::{CodecError, decode_module, encode_module};
use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    BindingRelevance, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
    StructuralRecordStorage, StructuralReferentIdentity, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
};

#[test]
fn finite_family_rejects_non_callable_fields() {
    let mut module = inline_carrier_module(false);
    let StructuralTypeShape::Record { storage, .. } = &mut module.types.structural_types[2].shape
    else {
        panic!("expected record")
    };
    *storage = StructuralRecordStorage::FiniteFamily;
    assert!(matches!(
        encode_module(&module),
        Err(CodecError::MalformedStructuralFoundation(_))
    ));
}

fn reference_module(foreign_descriptor: bool) -> TerminalModule {
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(4);
    module
        .types
        .structural_referents
        .push(StructuralReferentIdentity {
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            foreign_descriptor,
            abstract_opaque: false,
        });
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: StructuralTypeId::new(2).unwrap(),
            identity: TerminalIdentityIndex(2),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Reference {
                referent: StructuralTypeId::new(1).unwrap(),
                access: StructuralAccess::SharedBorrow,
            },
        });
    module
}

#[test]
fn task_values_use_the_modules_storage_declaration() {
    use super::module_wire::encode_raw;
    use terminal_psi::{
        TerminalTaskActivationDemand, TerminalTaskFrame, TerminalTaskFrameState,
        TerminalTaskResidentValue, TerminalTaskSignatureValue, TerminalTaskStartOperation,
        TerminalTaskValueType,
    };
    let mut module = reference_module(false);
    let callable = TerminalIdentityIndex(3);
    let entry = TerminalIdentityIndex(4);
    let mut frame = wire::fnv1a::Fnv1a::new();
    frame.byte(0x57);
    frame.string_terminated(module.identities.text(callable).unwrap());
    frame.string_terminated(module.identities.text(entry).unwrap());
    let frame = frame.finish_or(1);
    let reference = TerminalTaskValueType::Structural(StructuralTypeId::new(2).unwrap());
    module
        .execution
        .task_activation_demands
        .push(TerminalTaskActivationDemand {
            origin: terminal_psi::TerminalActivationOrigin::TaskRuntime(
                terminal_psi::TerminalTaskRuntimeSelection {
                    operation: TerminalTaskStartOperation::Start,
                    requirement_callable_identity: callable,
                    requirement_owner_path: callable,
                    requirement_owner_package: None,
                    requirement_in_scope: true,
                    authored_requirement_identity: callable,
                    storage: terminal_psi::TerminalActivationStorage::Fixed,
                },
            ),
            report_fingerprint: 1,
            machine_callable_identity: callable,
            entry,
            entry_report_fingerprint: 2,
            contract_report_fingerprint: 3,
            specialization_commitment: [4; 32],
            specialization_report_fingerprint: 4,
            may_suspend: false,
            may_block: false,
            cancellation_required: false,
            signature_arguments: Vec::new(),
            signature_outcome: TerminalTaskSignatureValue {
                value_type: reference,
                normalized_identity: TerminalIdentityIndex(2),
                is_mutable: false,
            },
            root_frame: frame,
            frames: vec![TerminalTaskFrame {
                identity: frame,
                machine_callable_identity: callable,
                entry,
                may_suspend: false,
                states: vec![TerminalTaskFrameState {
                    state: entry,
                    resident: Vec::new(),
                    crossing_arguments: Vec::new(),
                }],
                calls: Vec::new(),
                unresolved_calls: Vec::new(),
            }],
            crossings: Vec::new(),
        });
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);

    // Scheduled task demands also preserve Split storage selections and enforce
    // that non-suspending frames never call suspending frames.
    let mut split_module = module.clone();
    if let terminal_psi::TerminalActivationOrigin::TaskRuntime(selection) =
        &mut split_module.execution.task_activation_demands[0].origin
    {
        selection.storage = terminal_psi::TerminalActivationStorage::Split;
    }
    let split_bytes = encode_module(&split_module).unwrap();
    assert_eq!(decode_module(&split_bytes).unwrap(), split_module);

    let mut invalid_callee = split_module;
    let mut callee_hash = wire::fnv1a::Fnv1a::new();
    callee_hash.byte(0x57);
    callee_hash.string_terminated(invalid_callee.identities.text(entry).unwrap());
    callee_hash.string_terminated(invalid_callee.identities.text(entry).unwrap());
    let callee_frame = callee_hash.finish_or(1);
    invalid_callee.execution.task_activation_demands[0].frames[0]
        .calls
        .push(terminal_psi::TerminalTaskFrameCall {
            callee: callee_frame,
        });
    invalid_callee.execution.task_activation_demands[0]
        .frames
        .push(TerminalTaskFrame {
            identity: callee_frame,
            machine_callable_identity: entry,
            entry,
            may_suspend: true,
            states: vec![TerminalTaskFrameState {
                state: entry,
                resident: Vec::new(),
                crossing_arguments: Vec::new(),
            }],
            calls: Vec::new(),
            unresolved_calls: Vec::new(),
        });
    invalid_callee.execution.task_activation_demands[0]
        .frames
        .sort_unstable_by_key(|frame| frame.identity);
    assert!(matches!(
        decode_module(&encode_raw(&invalid_callee).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(
            "non-suspending task activation frame cannot call a suspending frame"
        ))
    ));

    // A different owner tag cannot turn a scheduled task into a
    // caller-controlled invocation of a body chosen by its local ID.
    let mut unbound = module.clone();
    unbound.execution.task_activation_demands[0].origin =
        terminal_psi::TerminalActivationOrigin::Caller(
            terminal_psi::TerminalPreparedActivationEntry {
                preparation: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                entry_machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                storage: terminal_psi::TerminalActivationStorage::Fixed,
            },
        );
    assert!(matches!(
        decode_module(&encode_raw(&unbound).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(
            "prepare selected a different worker or storage plan"
        ))
    ));

    // ID 1 describes only what a reference points at. Its own storage
    // cannot be used as an activation result or a resident frame value.
    let referent = TerminalTaskValueType::Structural(StructuralTypeId::new(1).unwrap());
    module.execution.task_activation_demands[0]
        .signature_outcome
        .value_type = referent;
    assert!(matches!(
        decode_module(&encode_raw(&module).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(
            "task activation value has no storage declaration"
        ))
    ));
    let demand = &mut module.execution.task_activation_demands[0];
    demand.signature_outcome.value_type = reference;
    demand.frames[0].states[0]
        .resident
        .push(TerminalTaskResidentValue {
            value_type: referent,
            normalized_identity: TerminalIdentityIndex(1),
        });
    assert!(matches!(
        decode_module(&encode_raw(&module).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(
            "task activation value has no storage declaration"
        ))
    ));
}

#[test]
fn reference_transport_round_trip_preserves_both_roles_without_storage() {
    for descriptor in [false, true] {
        let module = reference_module(descriptor);
        let bytes = encode_module(&module).unwrap();
        let decoded = decode_module(&bytes).unwrap();
        assert_eq!(decoded, module);
        assert_eq!(encode_module(&decoded).unwrap(), bytes);
        let referent = StructuralTypeId::new(1).unwrap();
        assert_eq!(
            decoded.foreign_reference_descriptor(referent),
            Some(descriptor)
        );
        assert!(decoded.structural_type(referent).is_none());
    }
}

#[test]
fn reference_transport_cannot_supply_owned_field_storage() {
    for descriptor in [false, true] {
        let mut module = reference_module(descriptor);
        module.layouts.native_layouts.insert(
            StructuralTypeId::new(3).unwrap(),
            TerminalIdentityIndex(3),
            TerminalIdentityIndex::ABSENT,
            TerminalIdentityIndex::ABSENT,
            [terminal_psi::NativeLayoutFieldIdentity {
                field: StructuralFieldId::new(1).unwrap(),
                declaration_identity: TerminalIdentityIndex(4),
            }],
            [],
        );
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: StructuralTypeId::new(3).unwrap(),
                identity: TerminalIdentityIndex(3),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(4),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(
                            StructuralTypeId::new(1).unwrap(),
                        ),
                        storage: None,
                    }],
                },
            });
        let bytes = encode_module(&module).unwrap();
        let error = decode_module(&bytes).expect_err("transport supplied owned storage");
        assert!(
            error.to_string().contains("unknown structural type"),
            "{error}"
        );
    }
}

#[test]
fn reference_transport_rejects_the_pre_role_wire_format() {
    let mut bytes = encode_module(&reference_module(false)).unwrap();
    bytes[8..10].copy_from_slice(&223_u16.to_le_bytes());
    assert!(matches!(
        decode_module(&bytes),
        Err(CodecError::UnsupportedFormatMarker(223))
    ));
}

fn inline_carrier_module(byte_field: bool) -> TerminalModule {
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(4);
    let (shape, field_type) = if byte_field {
        let carrier = terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity: 6 };
        (
            StructuralTypeShape::ByteSequence(carrier),
            StructuralFieldType::ByteSequence(carrier),
        )
    } else {
        (
            StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Boolean),
            StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Boolean),
        )
    };
    let carrier = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    };
    let mut duplicate = carrier.clone();
    duplicate.id = StructuralTypeId::new(2).unwrap();
    duplicate.identity = TerminalIdentityIndex(2);
    let mut record = carrier.clone();
    record.id = StructuralTypeId::new(3).unwrap();
    record.identity = TerminalIdentityIndex(3);
    record.shape = StructuralTypeShape::Record {
        storage: StructuralRecordStorage::Packed,
        fields: vec![StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(1).unwrap(),
            identity: TerminalIdentityIndex(4),
            relevance: BindingRelevance::Relevant,
            storage: None,
            inline_carrier: Some(carrier.id),
            field_type,
        }],
    };
    let StructuralTypeShape::Record { fields, .. } = &record.shape else {
        panic!("record")
    };
    module.layouts.native_layouts.insert(
        record.id,
        record.identity,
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
    module.types.structural_types = vec![carrier, duplicate, record];
    module
}

#[test]
fn inline_carrier_round_trip_retains_exact_scalar_and_byte_identities() {
    for byte_field in [false, true] {
        let module = inline_carrier_module(byte_field);
        let bytes = encode_module(&module).unwrap();
        let decoded = decode_module(&bytes).unwrap();
        assert_eq!(decoded, module);
        assert_eq!(encode_module(&decoded).unwrap(), bytes);
    }
}

#[test]
fn inline_carrier_ingress_rejects_missing_incompatible_and_identity_only_types() {
    for byte_field in [false, true] {
        for identity in [3, 4, 99] {
            let mut module = inline_carrier_module(byte_field);
            let StructuralTypeShape::Record { fields, .. } =
                &mut module.types.structural_types[2].shape
            else {
                panic!("record")
            };
            fields[0].inline_carrier = Some(StructuralTypeId::new(identity).unwrap());
            if identity == 4 {
                module.identities = identity_table(5);
                module
                    .types
                    .structural_referents
                    .push(StructuralReferentIdentity {
                        id: StructuralTypeId::new(4).unwrap(),
                        identity: TerminalIdentityIndex(4),
                        foreign_descriptor: true,
                        abstract_opaque: false,
                    });
                let mut reference = module.types.structural_types[0].clone();
                reference.id = StructuralTypeId::new(5).unwrap();
                reference.identity = TerminalIdentityIndex(5);
                reference.no_code_affine_cleanup = false;
                reference.descriptor_cleanup = true;
                reference.shape = StructuralTypeShape::Reference {
                    referent: StructuralTypeId::new(4).unwrap(),
                    access: StructuralAccess::SharedBorrow,
                };
                module.types.structural_types.push(reference);
            }
            let error =
                decode_module(&super::module_wire::encode_raw(&module).unwrap()).unwrap_err();
            assert!(error.to_string().contains("inline field"), "{error}");
        }
    }
}

#[test]
fn opaque_storage_roles_round_trip_and_reject_redirected_carriers() {
    use application_identity::opaque_representations::OpaqueRepresentationApplicationOrigin;
    use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
    use application_identity::opaque_representations::OpaqueRepresentationLifecycleDisposition;
    use application_identity::opaque_representations::SelectedOpaqueApplication;
    use application_identity::opaque_representations::selected_application_commitment;
    let mut module = inline_carrier_module(false);
    module.identities = identity_table(5);
    let mut carrier = module.types.structural_types[2].clone();
    carrier.id = StructuralTypeId::new(4).unwrap();
    carrier.identity = TerminalIdentityIndex(5);
    let StructuralTypeShape::Record { fields, .. } = &mut carrier.shape else {
        panic!("record")
    };
    fields[0].id = StructuralFieldId::new(2).unwrap();
    module.layouts.native_layouts.insert(
        carrier.id,
        TerminalIdentityIndex(3),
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
    module.types.structural_types.push(carrier);
    let identity_encoding = b"opaque storage correspondence codec control".to_vec();
    let (application_report_fingerprint, conformance_application_commitment) =
        application_identity::conformance_identity::source_identity_commitments(&identity_encoding);
    let lifecycle = OpaqueRepresentationLifecycleDisposition::Inert;
    let copy_disposition = OpaqueRepresentationCopyDisposition::CheckedSemanticCopy;
    let origin = OpaqueRepresentationApplicationOrigin::NamedConformance;
    module
        .types
        .opaque_representations
        .push(terminal_psi::TerminalOpaqueRepresentation {
            opaque: StructuralTypeId::new(3).unwrap(),
            carrier: StructuralTypeId::new(4).unwrap(),
            opaque_storage_identity: TerminalIdentityIndex(3),
            carrier_storage_identity: TerminalIdentityIndex(5),
            application: SelectedOpaqueApplication {
                opaque_identity: "package::Opaque".into(),
                carrier_identity: "package::Carrier".into(),
                conformance_identity: "package::Representation".into(),
                application_report_fingerprint,
                conformance_application_commitment,
                identity_encoding,
                schema_version: 1,
                lifecycle,
                copy_disposition,
                origin,
                selected_application_commitment: selected_application_commitment(
                    conformance_application_commitment,
                    lifecycle,
                    copy_disposition,
                    origin,
                ),
            },
        });
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);
    let mut redirected = module.clone();
    let mut noncopy = module.clone();
    noncopy.types.structural_types[0].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
    let error = decode_module(&super::module_wire::encode_raw(&noncopy).unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("cannot supply its inert lifecycle or copy disposition"),
        "{error}"
    );
    let mut nominal_mismatch = module.clone();
    nominal_mismatch.types.structural_types[2].multiplicity =
        terminal_psi::StructuralMultiplicity::Affine;
    let error =
        decode_module(&super::module_wire::encode_raw(&nominal_mismatch).unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("copy disposition differs from nominal multiplicity"),
        "{error}"
    );
    let saved = redirected.take_opaque_storage_shapes().unwrap();
    let field = [terminal_psi::StructuralPathSegment::Field(
        TerminalIdentityIndex(4),
    )];
    let path = |owner| {
        crate::foundation_validation::validate_structural_path(
            &redirected,
            StructuralTypeId::new(owner).unwrap(),
            &field,
        )
    };
    assert!(path(4).is_ok());
    assert!(
        path(3)
            .unwrap_err()
            .to_string()
            .contains("opaque contents have no guest-visible storage projection")
    );
    saved.restore(&mut redirected).unwrap();
    // Both identities have identical physical bytes. Only the concrete
    // carrier permits the guest to construct those bytes from zero.
    for (identity, guest_can_construct) in [(4, true), (3, false)] {
        use semantic_vocabulary::{MachineId, OperationId, PlaceId, StructuralPlaceKind};
        use terminal_psi::{
            Operation, OperationKind, OperationResult, StructuralMultiplicity,
            StructuralOperationResult, StructuralPlaceDeclaration,
        };
        let mut guest = module.clone();
        let mut machine = super::entry_tests::unit_machine(MachineId::new(1).unwrap());
        let producer = OperationId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(identity).unwrap();
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            },
        });
        machine.blocks[0].operations.push(Operation::unsuspended(
            producer,
            OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            })),
            OperationKind::EstablishZeroedStructural {},
        ));
        guest.machines.push(machine);
        let readback = decode_module(&super::module_wire::encode_raw(&guest).unwrap());
        if guest_can_construct {
            assert_eq!(readback.unwrap(), guest);
        } else {
            let error = readback.unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("zero provisioning cannot establish routed scalar field membership"),
                "{error}"
            );
        }
    }
    redirected.types.opaque_representations[0].carrier = StructuralTypeId::new(2).unwrap();
    let error = decode_module(&super::module_wire::encode_raw(&redirected).unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("substituted its exact storage identity"),
        "{error}"
    );
    redirected.types.opaque_representations[0].carrier_storage_identity = TerminalIdentityIndex(2);
    let error = decode_module(&super::module_wire::encode_raw(&redirected).unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("selected carrier storage contract"),
        "{error}"
    );
    let mut changed_native = module;
    changed_native.layouts.native_layouts = terminal_psi::NativeLayoutCatalog::default();
    for declaration in changed_native
        .types
        .structural_types
        .iter()
        .filter(|row| row.is_record_shape())
    {
        changed_native.layouts.native_layouts.insert(
            declaration.id,
            declaration.identity,
            TerminalIdentityIndex::ABSENT,
            TerminalIdentityIndex::ABSENT,
            declaration
                .shape
                .record_fields()
                .unwrap()
                .iter()
                .map(|field| terminal_psi::NativeLayoutFieldIdentity {
                    field: field.id,
                    declaration_identity: field.identity,
                }),
            [],
        );
    }
    let error =
        decode_module(&super::module_wire::encode_raw(&changed_native).unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("selected native layout provenance"),
        "{error}"
    );
}
