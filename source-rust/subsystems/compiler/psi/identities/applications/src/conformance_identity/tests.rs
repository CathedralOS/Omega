// Unit tests locking Source-v4 conformance framing, machine-application
// commitments, and `PrivateCallbackSlotSelection` preimage validation.
use super::*;

#[test]
fn machine_const_commitments_preserve_scalars_and_exact_callable_records() {
    use crate::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
    use std::hash::Hash;
    let scalar = CanonicalConstValue::boolean(true);
    let mut current = MachineApplicationCommitment::new("template").unwrap();
    current.const_argument(&scalar).unwrap();
    let mut previous = MachineApplicationCommitment::new("template").unwrap();
    (
        "canonical-value.v2",
        scalar.type_name.as_str(),
        scalar.encoding.as_str(),
    )
        .hash(&mut previous);
    assert_eq!(current.finish(), previous.finish());
    let callable = |declaration: &str, requirement: &str| DecodedCanonicalConstValue::Record {
        type_name: "Operations".into(),
        fields: vec![(
            "write".into(),
            DecodedCanonicalConstValue::StaticCallable {
                declaration: declaration.into(),
                application: Some("selected-application".into()),
                requirement: Some(requirement.into()),
            },
        )],
    };
    let commitment = |value| {
        let value = CanonicalConstValue::from_decoded(&value, "same display").unwrap();
        let mut commitment = MachineApplicationCommitment::new("template").unwrap();
        commitment.const_argument(&value).unwrap();
        commitment.finish()
    };
    let expected = commitment(callable("selected-write", "required-write"));
    assert_ne!(
        expected,
        commitment(callable("another-write", "required-write"))
    );
    assert_ne!(
        expected,
        commitment(callable("selected-write", "another-requirement"))
    );
    for value in [
        CanonicalConstValue::new("bool", "broken", "true"),
        CanonicalConstValue::new("u8", "integer2:u83:256", "256"),
    ] {
        assert!(
            MachineApplicationCommitment::new("template")
                .unwrap()
                .const_argument(&value)
                .is_err()
        );
    }
}

fn description<'identity>(
    lanes: &'identity [Vec<String>; 4],
) -> ConformanceIdentityDescription<'identity> {
    ConformanceIdentityDescription {
        declaration: "Pick",
        trait_name: "Slot",
        lifetime_arguments: &lanes[0],
        type_arguments: &lanes[1],
        trait_lifetime_arguments: &lanes[2],
        trait_arguments: &lanes[3],
        const_arguments: vec![
            ConformanceConstIdentity::Evaluated {
                parameter_carrier: "u64".into(),
                declared_carrier: "u32".into(),
                value_type: "u32",
                value_encoding: "7",
            },
            ConformanceConstIdentity::CallerBinder {
                parameter_carrier: "u64".into(),
                binder_carrier: "u64".into(),
                binder_identity: "Owner::N".into(),
            },
            ConformanceConstIdentity::CallerExpression {
                parameter_carrier: "u64".into(),
                expression_identity: "add(N,1)".into(),
            },
        ],
        machine_arguments: vec!["Handler::call".into(), "Other::entry".into()],
        machine_operands: vec![MachineOperandIdentity {
            selection: MachineOperandSelectionIdentity::Conformance("pkg::Dispatch".into()),
            application: Some(MachineOperandApplicationIdentity {
                lifetime_arguments: vec!["'a".into()],
                arguments: vec![
                    MachineOperandIdentity {
                        selection: MachineOperandSelectionIdentity::Type("u8".into()),
                        application: None,
                    },
                    MachineOperandIdentity {
                        selection: MachineOperandSelectionIdentity::Const("u64:7".into()),
                        application: None,
                    },
                    MachineOperandIdentity {
                        selection: MachineOperandSelectionIdentity::Conformance(
                            "pkg::Inner".into(),
                        ),
                        application: Some(MachineOperandApplicationIdentity {
                            lifetime_arguments: Vec::new(),
                            arguments: Vec::new(),
                        }),
                    },
                ],
            }),
        }],
        rows: vec![
            ConformanceRowIdentity {
                declaring_trait: "Slot",
                requirement: "invoke",
                realization: "handler",
                requirement_signature: Some(vec![0, 255, 254]),
            },
            ConformanceRowIdentity {
                declaring_trait: "Slot",
                requirement: "empty",
                realization: "none",
                requirement_signature: None,
            },
        ],
    }
}

fn lanes() -> [Vec<String>; 4] {
    [
        vec!["'a".into(), "'b".into()],
        vec!["Pair<u8>".into()],
        vec!["'b".into()],
        vec!["Pair<u8>".into(), "Layout".into(), "Callback".into()],
    ]
}

#[test]
fn source_v4_snapshot_keeps_all_lanes_and_historical_framing() {
    let lanes = lanes();
    let description = description(&lanes);
    let encoded = description.encoded_bytes();
    assert_eq!(encoded.len(), 545);
    let expected = (
        0xb83bfa9b72729933,
        [
            0xdf, 0x73, 0x12, 0xfd, 0xd4, 0xf1, 0xe9, 0xf7, 0x07, 0x14, 0x83, 0x15, 0x51, 0xf8,
            0xe5, 0xa9, 0x0f, 0x35, 0x37, 0x10, 0x3a, 0xe6, 0xa1, 0x07, 0xf6, 0xff, 0xfa, 0xe6,
            0x1d, 0x59, 0xcd, 0xf3,
        ],
    );
    assert_eq!(description.fingerprint_and_commitment(), expected);
    assert_eq!(source_identity_commitments(&encoded), expected);
}

#[test]
fn role_carriers_recursive_selection_and_application_presence_are_distinct() {
    let lanes = lanes();
    let original = description(&lanes);
    let expected = original.fingerprint_and_commitment();
    let changed = |candidate: ConformanceIdentityDescription<'_>| {
        let observed = candidate.fingerprint_and_commitment();
        assert_ne!(observed.0, expected.0);
        assert_ne!(observed.1, expected.1);
    };
    let mut candidate = original.clone();
    let ConformanceConstIdentity::Evaluated {
        declared_carrier, ..
    } = &mut candidate.const_arguments[0]
    else {
        panic!("fixture must contain an evaluated const");
    };
    *declared_carrier = "u64".into();
    changed(candidate);
    let mut candidate = original.clone();
    let application = candidate.machine_operands[0].application.as_mut().unwrap();
    application.arguments[0].selection = MachineOperandSelectionIdentity::Const("u8".into());
    changed(candidate);
    let mut candidate = original.clone();
    candidate.machine_operands[0]
        .application
        .as_mut()
        .unwrap()
        .arguments[2]
        .application = None;
    changed(candidate);
    let mut candidate = original.clone();
    candidate.rows[1].requirement_signature = Some(Vec::new());
    changed(candidate);
    let mut candidate = original.clone();
    candidate.machine_arguments.reverse();
    changed(candidate);

    let mut terminal_domain =
        DomainDigestEncoder::new(b"omega.psi.terminal.closed-conformance-application.v7\0");
    terminal_domain.raw(&original.encoded_bytes());
    assert_ne!(expected.1, terminal_domain.finish());
}

#[test]
fn selected_slot_record_preserves_roles_and_source_preimage() {
    use crate::callback_declarations::PrivateCallbackSlotSelection;
    let lanes = lanes();
    let description = description(&lanes);
    let application_encoding: std::sync::Arc<[u8]> = description.encoded_bytes().into();
    let (application_report_fingerprint, application_commitment) =
        source_identity_commitments(&application_encoding);
    let selection = PrivateCallbackSlotSelection {
        declaration_identity: "package::Pick".into(),
        trait_identity: "core::layout::PrivateCallbackSlot".into(),
        semantic_identity: "package::Pair<u8>".into(),
        layout_identity: "package::Layout".into(),
        requirement_identity: "package::Callback::call".into(),
        application_report_fingerprint,
        application_commitment,
        application_encoding: application_encoding.clone(),
    };
    selection.validate_identity_encoding().unwrap();
    let bytes = record_storage::encode(&selection, Default::default()).unwrap();
    let restored: PrivateCallbackSlotSelection =
        record_storage::decode(&bytes, Default::default()).unwrap();
    assert_eq!(restored, selection);
    restored.validate_identity_encoding().unwrap();
    let cloned = selection.clone();
    assert!(std::sync::Arc::ptr_eq(
        &cloned.application_encoding,
        &application_encoding
    ));
    let mut changed = selection.clone();
    std::sync::Arc::make_mut(&mut changed.application_encoding)[0] ^= 1;
    assert!(
        changed
            .validate_identity_encoding()
            .unwrap_err()
            .contains("Source-v4 identity preimage")
    );
    let mut changed = selection;
    changed.requirement_identity.clear();
    assert!(
        changed
            .validate_identity_encoding()
            .unwrap_err()
            .contains("exact selected application identity")
    );
}
