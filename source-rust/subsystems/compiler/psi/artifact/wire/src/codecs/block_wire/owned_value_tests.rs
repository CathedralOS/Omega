// Wire round-trip and tag-distinctness tests for owned structural values,
// native borrows, and empty-elimination terminators.

use super::{Reader, Writer, decode_operation, encode_operation};
use crate::semantic_module::entry_tests::plain_structural_result;
use semantic_vocabulary::{ClaimId, OperationId, PlaceId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralOperationResult, StructuralPathQualification,
    StructuralPathSegment, StructuralResultClaimBinding, TerminalIdentityIndex,
};

fn round_trip_kind(expected_tag: u8, kind: OperationKind) -> Vec<u8> {
    let mut writer = Writer::default();
    super::encode_operation_kind(&mut writer, kind.clone()).unwrap();
    let bytes = writer.finish();
    assert_eq!(bytes[0], expected_tag);
    let mut reader = Reader::new(&bytes);
    assert_eq!(super::decode_operation_kind(&mut reader).unwrap(), kind);
    assert_eq!(reader.remaining(), 0);
    bytes
}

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
        let bytes = round_trip_kind(tag, operation);
        assert_eq!(bytes.last(), Some(&3));
    }
}

#[test]
fn native_borrow_wire_preserves_address_or_projected_shared_descriptor() {
    let address = semantic_vocabulary::ValueId::new(8).unwrap();
    let descriptor = StructuralArgument {
        place: PlaceId::new(3).unwrap(),
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(5))].into(),
        access: StructuralAccess::SharedBorrow,
    };
    let mut encoded_borrow_forms = Vec::new();
    for (tag, operation) in [
        (
            145,
            OperationKind::BorrowAt {
                address,
                element_count: None,
            },
        ),
        (
            145,
            OperationKind::BorrowAt {
                address,
                element_count: Some(semantic_vocabulary::ValueId::new(4).unwrap()),
            },
        ),
        (146, OperationKind::UpgradeMutability { source: descriptor }),
    ] {
        encoded_borrow_forms.push(round_trip_kind(tag, operation));
    }
    assert_ne!(encoded_borrow_forms[0], encoded_borrow_forms[1]);
    assert_eq!(
        super::decode_operation_kind(&mut Reader::new(&[158])),
        Err(super::CodecError::InvalidTag("OperationKind", 158))
    );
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
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))].into(),
    };
    let resident = terminal_psi::ResidentReferenceSource {
        base: semantic_vocabulary::StructuralFieldId::new(7).unwrap(),
        length: semantic_vocabulary::StructuralFieldId::new(8).unwrap(),
        granted: StructuralDomainId::new(9).unwrap(),
        resident: StructuralDomainId::new(10).unwrap(),
    };
    let encodings: Vec<_> = [
        None,
        Some(resident),
        Some(terminal_psi::ResidentReferenceSource {
            base: resident.length,
            length: resident.base,
            ..resident
        }),
    ]
    .into_iter()
    .map(|roles| {
        round_trip_kind(
            120,
            OperationKind::EstablishAccessReference {
                source: source.clone(),
                resident: roles,
            },
        )
    })
    .collect();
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
            path: path.into(),
            access: StructuralAccess::Owned,
        };
        let bytes = round_trip_kind(
            140,
            OperationKind::DecomposeStructuralValue {
                subject: subject.clone(),
            },
        );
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
    let operation = Operation::unsuspended(
        OperationId::new(9).unwrap(),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: vec![StructuralDomainId::new(5).unwrap()].into(),
            projected_qualifications: vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(TerminalIdentityIndex(6))].into(),
                domain: StructuralDomainId::new(7).unwrap(),
            }]
            .into(),
            claims: vec![StructuralResultClaimBinding {
                claim: ClaimId::new(8).unwrap(),
                path: [].into(),
            }]
            .into(),
            ..plain_structural_result(PlaceId::new(3).unwrap(), StructuralTypeId::new(1).unwrap())
        })),
        OperationKind::MoveStructuralValue {
            source: StructuralArgument {
                place: PlaceId::new(2).unwrap(),
                path: path.into(),
                access: StructuralAccess::Owned,
            },
        },
    );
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
