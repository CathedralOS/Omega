// Tests wire round-trips and structural validation for `FiniteFamily` records, task activation demands, reference transport roles, inline field carriers, and opaque storage representations.

use super::entry_tests::{
    assert_module_round_trip, identity_table, plain_structural_field, plain_structural_type,
    unit_machine,
};
use crate::{CodecError, decode_module, encode_module};
use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
    StructuralReferentIdentity, StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
};

fn raw_decode_err_contains(module: &TerminalModule, expected: &str) {
    let error = decode_module(&super::module_wire::encode_raw(module).unwrap()).unwrap_err();
    assert!(error.to_string().contains(expected), "{error}");
}

fn insert_record_native_layout(
    module: &mut TerminalModule,
    type_id: StructuralTypeId,
    identity: TerminalIdentityIndex,
    fields: &[terminal_psi::StructuralFieldDeclaration],
) {
    module.layouts.native_layouts.insert(
        type_id,
        identity,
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
    let mut reference = plain_structural_type(
        2,
        2,
        StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::SharedBorrow,
        },
    );
    reference.descriptor_cleanup = true;
    module.types.structural_types.push(reference);
    module
}

#[test]
fn task_values_use_the_modules_storage_declaration() {
    use super::entry_tests::assert_raw_decode_err;
    use terminal_psi::{
        TerminalTaskActivationDemand, TerminalTaskFrame, TerminalTaskFrameState,
        TerminalTaskResidentValue, TerminalTaskSignatureValue, TerminalTaskStartOperation,
        TerminalTaskValueType,
    };
    let mut module = reference_module(false);
    let callable = TerminalIdentityIndex(3);
    let entry = TerminalIdentityIndex(4);
    let frame_hash = |left, right| {
        let mut hasher = wire::fnv1a::Fnv1a::new();
        hasher.byte(0x57);
        hasher.string_terminated(module.identities.text(left).unwrap());
        hasher.string_terminated(module.identities.text(right).unwrap());
        hasher.finish_or(1)
    };
    let frame = frame_hash(callable, entry);
    let make_frame = |identity, machine_callable_identity, may_suspend| TerminalTaskFrame {
        identity,
        machine_callable_identity,
        entry,
        may_suspend,
        states: vec![TerminalTaskFrameState {
            state: entry,
            resident: Vec::new(),
            crossing_arguments: Vec::new(),
        }],
        calls: Vec::new(),
        unresolved_calls: Vec::new(),
    };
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
            frames: vec![make_frame(frame, callable, false)],
            crossings: Vec::new(),
        });
    assert_module_round_trip(&module);

    // Scheduled task demands also preserve Split storage selections and enforce
    // that non-suspending frames never call suspending frames.
    let mut split_module = module.clone();
    if let terminal_psi::TerminalActivationOrigin::TaskRuntime(selection) =
        &mut split_module.execution.task_activation_demands[0].origin
    {
        selection.storage = terminal_psi::TerminalActivationStorage::Split;
    }
    assert_module_round_trip(&split_module);

    let mut invalid_callee = split_module;
    let callee_frame = frame_hash(entry, entry);
    invalid_callee.execution.task_activation_demands[0].frames[0]
        .calls
        .push(terminal_psi::TerminalTaskFrameCall {
            callee: callee_frame,
        });
    invalid_callee.execution.task_activation_demands[0]
        .frames
        .push(make_frame(callee_frame, entry, true));
    invalid_callee.execution.task_activation_demands[0]
        .frames
        .sort_unstable_by_key(|frame| frame.identity);
    assert_raw_decode_err(
        &invalid_callee,
        CodecError::MalformedStructuralFoundation(
            "non-suspending task activation frame cannot call a suspending frame",
        ),
    );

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
    assert_raw_decode_err(
        &unbound,
        CodecError::MalformedStructuralFoundation(
            "prepare selected a different worker or storage plan",
        ),
    );

    // ID 1 describes only what a reference points at. Its own storage
    // cannot be used as an activation result or a resident frame value.
    let referent = TerminalTaskValueType::Structural(StructuralTypeId::new(1).unwrap());
    module.execution.task_activation_demands[0]
        .signature_outcome
        .value_type = referent;
    assert_raw_decode_err(
        &module,
        CodecError::MalformedStructuralFoundation(
            "task activation value has no storage declaration",
        ),
    );
    let demand = &mut module.execution.task_activation_demands[0];
    demand.signature_outcome.value_type = reference;
    demand.frames[0].states[0]
        .resident
        .push(TerminalTaskResidentValue {
            value_type: referent,
            normalized_identity: TerminalIdentityIndex(1),
        });
    assert_raw_decode_err(
        &module,
        CodecError::MalformedStructuralFoundation(
            "task activation value has no storage declaration",
        ),
    );
}

#[test]
fn reference_transport_round_trip_preserves_both_roles_without_storage() {
    for descriptor in [false, true] {
        let module = reference_module(descriptor);
        let bytes = assert_module_round_trip(&module);
        let decoded = decode_module(&bytes).unwrap();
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
        let field = plain_structural_field(
            1,
            4,
            StructuralFieldType::Structural(StructuralTypeId::new(1).unwrap()),
        );
        let mut record = plain_structural_type(
            3,
            3,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields: vec![field],
            },
        );
        record.multiplicity = StructuralMultiplicity::Affine;
        let StructuralTypeShape::Record { fields, .. } = &record.shape else {
            panic!("record")
        };
        insert_record_native_layout(&mut module, record.id, record.identity, fields);
        module.types.structural_types.push(record);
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
    super::entry_tests::assert_unsupported_format_marker(
        &encode_module(&reference_module(false)).unwrap(),
        223,
    );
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
            StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )
    };
    let mut carrier = plain_structural_type(1, 1, shape);
    carrier.no_code_affine_cleanup = true;
    let mut duplicate = carrier.clone();
    duplicate.id = StructuralTypeId::new(2).unwrap();
    duplicate.identity = TerminalIdentityIndex(2);
    let mut field = plain_structural_field(1, 4, field_type);
    field.inline_carrier = Some(carrier.id);
    let mut record = carrier.clone();
    record.id = StructuralTypeId::new(3).unwrap();
    record.identity = TerminalIdentityIndex(3);
    record.shape = StructuralTypeShape::Record {
        storage: StructuralRecordStorage::Packed,
        fields: vec![field],
    };
    let StructuralTypeShape::Record { fields, .. } = &record.shape else {
        panic!("record")
    };
    insert_record_native_layout(&mut module, record.id, record.identity, fields);
    module.types.structural_types = vec![carrier, duplicate, record];
    module
}

#[test]
fn inline_carrier_round_trip_retains_exact_scalar_and_byte_identities() {
    for byte_field in [false, true] {
        assert_module_round_trip(&inline_carrier_module(byte_field));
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
                let mut reference = plain_structural_type(
                    5,
                    5,
                    StructuralTypeShape::Reference {
                        referent: StructuralTypeId::new(4).unwrap(),
                        access: StructuralAccess::SharedBorrow,
                    },
                );
                reference.descriptor_cleanup = true;
                module.types.structural_types.push(reference);
            }
            raw_decode_err_contains(&module, "inline field");
        }
    }
}

#[test]
fn opaque_storage_roles_round_trip_and_reject_redirected_carriers() {
    use application_identity::opaque_representations::{
        OpaqueRepresentationApplicationOrigin, OpaqueRepresentationCopyDisposition,
        OpaqueRepresentationLifecycleDisposition, SelectedOpaqueApplication,
        selected_application_commitment,
    };
    let mut module = inline_carrier_module(false);
    module.identities = identity_table(5);
    let mut carrier = module.types.structural_types[2].clone();
    carrier.id = StructuralTypeId::new(4).unwrap();
    carrier.identity = TerminalIdentityIndex(5);
    let StructuralTypeShape::Record { fields, .. } = &mut carrier.shape else {
        panic!("record")
    };
    fields[0].id = StructuralFieldId::new(2).unwrap();
    insert_record_native_layout(&mut module, carrier.id, TerminalIdentityIndex(3), fields);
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
    assert_module_round_trip(&module);
    let mut redirected = module.clone();
    let mut noncopy = module.clone();
    noncopy.types.structural_types[0].multiplicity = StructuralMultiplicity::Affine;
    raw_decode_err_contains(
        &noncopy,
        "cannot supply its inert lifecycle or copy disposition",
    );
    let mut nominal_mismatch = module.clone();
    nominal_mismatch.types.structural_types[2].multiplicity = StructuralMultiplicity::Affine;
    raw_decode_err_contains(
        &nominal_mismatch,
        "copy disposition differs from nominal multiplicity",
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
            Operation, OperationKind, OperationResult, StructuralOperationResult,
            StructuralPlaceDeclaration,
        };
        let mut guest = module.clone();
        let mut machine = unit_machine(MachineId::new(1).unwrap());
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
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishZeroedStructural {},
        ));
        guest.machines.push(machine);
        if guest_can_construct {
            assert_eq!(
                decode_module(&super::module_wire::encode_raw(&guest).unwrap()).unwrap(),
                guest
            );
        } else {
            raw_decode_err_contains(
                &guest,
                "zero provisioning cannot establish routed scalar field membership",
            );
        }
    }
    redirected.types.opaque_representations[0].carrier = StructuralTypeId::new(2).unwrap();
    raw_decode_err_contains(&redirected, "substituted its exact storage identity");
    redirected.types.opaque_representations[0].carrier_storage_identity = TerminalIdentityIndex(2);
    raw_decode_err_contains(&redirected, "selected carrier storage contract");
    let mut changed_native = module;
    changed_native.layouts.native_layouts = terminal_psi::NativeLayoutCatalog::default();
    let records: Vec<_> = changed_native
        .types
        .structural_types
        .iter()
        .filter(|row| row.is_record_shape())
        .map(|declaration| {
            (
                declaration.id,
                declaration.identity,
                declaration.shape.record_fields().unwrap().to_vec(),
            )
        })
        .collect();
    for (id, identity, fields) in records {
        insert_record_native_layout(&mut changed_native, id, identity, &fields);
    }
    raw_decode_err_contains(&changed_native, "selected native layout provenance");
}
