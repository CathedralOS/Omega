// Wire round-trip and tag-distinctness tests for owned structural values,
// native borrows, and empty-elimination terminators.

use super::{Reader, Writer, decode_operation, encode_operation};
use semantic_vocabulary::{ClaimId, OperationId, PlaceId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralOperationResult, StructuralPathQualification,
    StructuralPathSegment, StructuralResultClaimBinding, TerminalIdentityIndex,
};

#[test]
fn mutable_omission_wire_round_trips_record_and_case_field_occupancy() {
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, ValueId};
    use terminal_psi::{RecordFieldInitializer, RecordFieldValue};
    let fields = vec![
        RecordFieldInitializer {
            field: StructuralFieldId::new(1).unwrap(),
            value: RecordFieldValue::Scalar {
                value: ValueId::new(1).unwrap(),
                range_obligation: None,
            },
        },
        RecordFieldInitializer {
            field: StructuralFieldId::new(2).unwrap(),
            value: RecordFieldValue::Structural(StructuralArgument::whole(
                PlaceId::new(2).unwrap(),
                StructuralAccess::Owned,
            )),
        },
        RecordFieldInitializer {
            field: StructuralFieldId::new(3).unwrap(),
            value: RecordFieldValue::Uninitialized,
        },
    ];
    for (tag, operation) in [
        (
            68,
            OperationKind::EstablishRecord {
                fields: fields.clone(),
            },
        ),
        (
            83,
            OperationKind::EstablishStructuralCase {
                result_case: StructuralCaseId::new(1).unwrap(),
                fields,
            },
        ),
    ] {
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, operation.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], tag);
        assert_eq!(bytes.last(), Some(&3));
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            super::decode_operation_kind(&mut reader).unwrap(),
            operation
        );
        assert_eq!(reader.remaining(), 0);
    }
}

#[test]
fn native_borrow_wire_preserves_address_or_projected_shared_descriptor() {
    let address = semantic_vocabulary::ValueId::new(8).unwrap();
    let descriptor = StructuralArgument {
        place: PlaceId::new(3).unwrap(),
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(5))],
        access: StructuralAccess::SharedBorrow,
    };
    for (tag, operation) in [
        (
            145,
            OperationKind::BorrowAt {
                address,
                element_count: None,
            },
        ),
        (
            158,
            OperationKind::BorrowAt {
                address,
                element_count: Some(semantic_vocabulary::ValueId::new(4).unwrap()),
            },
        ),
        (146, OperationKind::UpgradeMutability { source: descriptor }),
    ] {
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, operation.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], tag);
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            super::decode_operation_kind(&mut reader).unwrap(),
            operation
        );
        assert_eq!(reader.remaining(), 0);
    }
}

#[test]
fn empty_observation_wire_retains_exact_source_and_payload_namespace() {
    use semantic_vocabulary::{EdgeId, StructuralCaseId};
    use terminal_psi::Terminator;
    let terminal = Terminator::EliminateEmpty {
        edge: EdgeId::new(1).unwrap(),
        source: PlaceId::new(2).unwrap(),
        path: vec![
            StructuralPathSegment::Field(TerminalIdentityIndex(4)),
            StructuralPathSegment::Case(StructuralCaseId::new(3).unwrap()),
        ],
    };
    let mut writer = Writer::default();
    super::terminator_wire::encode_terminator(&mut writer, &terminal).unwrap();
    let bytes = writer.finish();
    assert_eq!(bytes[0], 20);
    let mut reader = Reader::new(&bytes);
    assert_eq!(
        super::terminator_wire::decode_terminator(&mut reader).unwrap(),
        terminal
    );
    assert_eq!(reader.remaining(), 0);
    let mut changed = terminal;
    let Terminator::EliminateEmpty { source, .. } = &mut changed else {
        unreachable!()
    };
    *source = PlaceId::new(5).unwrap();
    let mut writer = Writer::default();
    super::terminator_wire::encode_terminator(&mut writer, &changed).unwrap();
    assert_ne!(
        bytes,
        writer.finish(),
        "source identity participates in the artifact's meaning"
    );
}

#[test]
fn placed_reference_wire_preserves_owner_roles_and_backing_kind() {
    let source = StructuralArgument {
        place: PlaceId::new(2).unwrap(),
        access: StructuralAccess::MutableBorrow,
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
    };
    let resident = terminal_psi::ResidentReferenceSource {
        base: semantic_vocabulary::StructuralFieldId::new(7).unwrap(),
        length: semantic_vocabulary::StructuralFieldId::new(8).unwrap(),
        granted: StructuralDomainId::new(9).unwrap(),
        resident: StructuralDomainId::new(10).unwrap(),
    };
    let mut encodings = Vec::new();
    for roles in [
        None,
        Some(resident),
        Some(terminal_psi::ResidentReferenceSource {
            base: resident.length,
            length: resident.base,
            ..resident
        }),
    ] {
        let kind = OperationKind::EstablishAccessReference {
            source: source.clone(),
            resident: roles,
        };
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, kind.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], 120);
        let mut reader = Reader::new(&bytes);
        assert_eq!(super::decode_operation_kind(&mut reader).unwrap(), kind);
        assert_eq!(reader.remaining(), 0);
        encodings.push(bytes);
    }
    assert_ne!(encodings[0], encodings[1]);
    assert_ne!(encodings[1], encodings[2]);
}

#[test]
fn consuming_decomposition_has_its_own_tag_and_exact_subject() {
    let mut encodings = Vec::new();
    for path in [
        Vec::new(),
        vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
    ] {
        let subject = StructuralArgument {
            place: PlaceId::new(2).unwrap(),
            path,
            access: StructuralAccess::Owned,
        };
        let kind = OperationKind::DecomposeStructuralValue {
            subject: subject.clone(),
        };
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, kind.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], 140);
        let mut reader = Reader::new(&bytes);
        assert_eq!(super::decode_operation_kind(&mut reader).unwrap(), kind);
        assert_eq!(reader.remaining(), 0);
        let mut moved = Writer::default();
        super::encode_operation_kind(
            &mut moved,
            OperationKind::MoveStructuralValue { source: subject },
        )
        .unwrap();
        assert_ne!(bytes, moved.finish());
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
}

#[test]
fn owned_value_wire_preserves_projected_source_and_claim_identity() {
    let path = vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))];
    let operation = Operation {
        id: OperationId::new(9).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        kind: OperationKind::MoveStructuralValue {
            source: StructuralArgument {
                place: PlaceId::new(2).unwrap(),
                path,
                access: StructuralAccess::Owned,
            },
        },
        result: OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
            place: PlaceId::new(3).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: vec![StructuralDomainId::new(5).unwrap()],
            projected_qualifications: vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(TerminalIdentityIndex(6))].into(),
                domain: StructuralDomainId::new(7).unwrap(),
            }],
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: vec![StructuralResultClaimBinding {
                claim: ClaimId::new(8).unwrap(),
                path: Vec::new(),
            }],
        })),
    };
    let mut writer = Writer::default();
    encode_operation(&mut writer, &operation).unwrap();
    let bytes = writer.finish();
    let mut reader = Reader::new(&bytes);
    assert_eq!(decode_operation(&mut reader).unwrap(), operation);
    assert_eq!(reader.remaining(), 0);

    let mut copy = operation.clone();
    copy.kind = OperationKind::StructuralLeafCopy {
        source: PlaceId::new(2).unwrap(),
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
    };
    let mut writer = Writer::default();
    encode_operation(&mut writer, &copy).unwrap();
    assert_ne!(
        bytes,
        writer.finish(),
        "copy and move must have distinct wire meanings"
    );
}
