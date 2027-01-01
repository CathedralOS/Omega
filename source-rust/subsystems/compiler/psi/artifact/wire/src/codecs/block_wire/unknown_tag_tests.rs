// Regression tests ensuring every unlisted operation tag and unknown CPU-feature tag rejects on decode.

use super::super::super::entry_tests::unit_machine;
use super::Writer;
use crate::columns::{OPERATIONS, replace_table, unpack};
use crate::{CodecError, decode_module, encode_module};
use semantic_vocabulary::{MachineId, OperationId, ScalarQualificationSetId, ScalarType, ValueId};
use terminal_psi::{Operation, OperationKind, OperationResult, TerminalModule, ValueDeclaration};

fn module_with_one_operation() -> (TerminalModule, Vec<u8>, usize) {
    let machine_id = MachineId::new(1).unwrap();
    let operation = Operation {
        id: OperationId::new(1).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        result: OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        }),
        kind: OperationKind::BooleanConstant { value: true },
    };
    let mut machine = unit_machine(machine_id);
    machine.blocks[0].operations.push(operation.clone());
    let mut module = TerminalModule::for_entry(machine_id);
    module.machines.push(machine);
    let bytes = encode_module(&module).unwrap();

    let rows = unpack(&bytes, OPERATIONS);
    let tag_offset = rows.len() - 2;
    assert_eq!(rows[tag_offset], 2);
    (module, bytes, tag_offset)
}

#[test]
fn compact_operations_round_trip_secret_scalar_results_and_secret_ops() {
    use super::{Reader, decode_operation_kind, encode_operation_kind};
    use semantic_vocabulary::{PlaceId, ScalarSecrecy, ServiceId};
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let (mut module, _, _) = module_with_one_operation();
    let OperationResult::Scalar(value) = &mut module.machines[0].blocks[0].operations[0].result
    else {
        panic!("expected scalar")
    };
    value.secrecy = ScalarSecrecy::Secret;
    let bytes = encode_module(&module).unwrap();
    let rows = unpack(&bytes, OPERATIONS);
    assert_eq!(rows[1] & 32, 32);
    assert_eq!(decode_module(&bytes).unwrap(), module);

    for (expected_tag, kind) in [
        (
            161u8,
            OperationKind::ScalarSelect {
                condition: ValueId::new(1).unwrap(),
                when_true: ValueId::new(2).unwrap(),
                when_false: ValueId::new(3).unwrap(),
            },
        ),
        (
            162u8,
            OperationKind::ScalarClassify {
                value: ValueId::new(1).unwrap(),
            },
        ),
        (
            163u8,
            OperationKind::ScalarDeclassify {
                value: ValueId::new(1).unwrap(),
                service: Some(ServiceId::new(7).unwrap()),
            },
        ),
        (
            163u8,
            OperationKind::ScalarDeclassify {
                value: ValueId::new(1).unwrap(),
                service: None,
            },
        ),
        (
            164u8,
            OperationKind::ReclassifyStorage {
                source: StructuralArgument {
                    place: PlaceId::new(2).unwrap(),
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new().into(),
                },
            },
        ),
    ] {
        let mut writer = Writer::default();
        encode_operation_kind(&mut writer, kind.clone()).unwrap();
        let encoded = writer.finish();
        assert_eq!(encoded[0], expected_tag);
        assert_eq!(
            decode_operation_kind(&mut Reader::new(&encoded)).unwrap(),
            kind
        );
    }
}

#[test]
fn an_operation_tag_without_a_table_row_rejects_the_module() {
    let (module, bytes, tag_offset) = module_with_one_operation();
    assert_eq!(decode_module(&bytes).unwrap(), module);
    let listed = crate::spec_tag_tables::listed_tags("operation-tags");
    for tag in (0..=u8::MAX).filter(|tag| !listed.contains(tag)) {
        let changed = replace_table(&bytes, OPERATIONS, |rows| rows[tag_offset] = tag);
        assert!(
            matches!(
                decode_module(&changed),
                Err(CodecError::InvalidTag("OperationKind", rejected)) if rejected == tag
            ),
            "operation tag {tag} has no table row and must reject as an unknown operation tag"
        );
    }
}

#[test]
fn unassigned_operation_tags_71_and_72_reject() {
    let (_, bytes, tag_offset) = module_with_one_operation();
    for tag in [71, 72] {
        let changed = replace_table(&bytes, OPERATIONS, |rows| rows[tag_offset] = tag);
        assert!(matches!(
            decode_module(&changed),
            Err(CodecError::InvalidTag("OperationKind", rejected)) if rejected == tag
        ));
    }
}

#[test]
fn format_332_retired_operation_tags_and_invalid_subtags_reject() {
    use super::{Reader, decode_operation_kind};

    let (_, bytes, tag_offset) = module_with_one_operation();
    for retired_tag in [
        34, 38, 39, 41, 50, 75, 89, 90, 102, 106, 108, 111, 116, 118, 126, 131, 157, 158,
    ] {
        let changed = replace_table(&bytes, OPERATIONS, |rows| rows[tag_offset] = retired_tag);
        assert!(
            matches!(
                decode_module(&changed),
                Err(CodecError::InvalidTag("OperationKind", rejected)) if rejected == retired_tag
            ),
            "retired Format 332 operation tag {retired_tag} must fail closed"
        );
    }

    for invalid_call_kind in [0, 6, 255] {
        assert_eq!(
            decode_operation_kind(&mut Reader::new(&[33, invalid_call_kind])),
            Err(CodecError::InvalidTag("DirectCallKind", invalid_call_kind))
        );
    }

    for invalid_store_mode in [3, 4, 255] {
        assert_eq!(
            decode_operation_kind(&mut Reader::new(&[78, invalid_store_mode])),
            Err(CodecError::InvalidTag(
                "StructuralStoreMode",
                invalid_store_mode
            ))
        );
    }
}

#[test]
fn cpu_feature_queries_round_trip_every_catalog_case() {
    use language_core::cpu_features::{Aarch64TargetFeature, CpuFeature, X86TargetFeature};
    use psi_declaration_encoding::terms::proposition::{decode_proposition, encode_proposition};
    use semantic_vocabulary::Proposition;

    let (mut module, _, _) = module_with_one_operation();
    for feature in X86TargetFeature::ALL
        .into_iter()
        .map(CpuFeature::X86_64)
        .chain(
            Aarch64TargetFeature::ALL
                .into_iter()
                .map(CpuFeature::Aarch64),
        )
    {
        module.machines[0].blocks[0].operations[0].kind = OperationKind::CpuSupports { feature };
        let bytes = encode_module(&module).unwrap();
        assert_eq!(decode_module(&bytes).unwrap(), module);

        let mut operation = Writer::default();
        super::encode_operation_kind(&mut operation, OperationKind::CpuSupports { feature })
            .unwrap();
        let proposition = Proposition::CpuSupports(feature);
        let mut proof = Writer::default();
        encode_proposition(&mut proof, &proposition).unwrap();
        let proof = proof.finish();
        let (architecture, tag) = feature.tags();
        assert_eq!(operation.finish(), [159, architecture, tag]);
        assert_eq!(proof, [1, 0, 0, 0, 30, architecture, tag]);
        assert_eq!(
            decode_proposition(&mut super::Reader::new(&proof)).unwrap(),
            proposition
        );
    }
}

#[test]
fn cpu_feature_query_rejects_unknown_isa_and_feature_tags() {
    use super::{Reader, decode_operation_kind};
    use psi_declaration_encoding::terms::proposition::decode_proposition;

    assert!(matches!(
        decode_operation_kind(&mut Reader::new(&[159, 2, 1])),
        Err(CodecError::InvalidTag("CpuFeatureArchitecture", 2))
    ));
    assert!(matches!(
        decode_proposition(&mut Reader::new(&[1, 0, 0, 0, 30, 2, 1])),
        Err(CodecError::InvalidTag("CpuFeatureArchitecture", 2))
    ));
    for (architecture, tag) in [(0, 0), (0, 29), (1, 14), (1, 255)] {
        assert!(matches!(
            decode_operation_kind(&mut Reader::new(&[159, architecture, tag])),
            Err(CodecError::InvalidTag("CpuFeature", rejected)) if rejected == tag
        ));
        assert!(matches!(
            decode_proposition(&mut Reader::new(&[1, 0, 0, 0, 30, architecture, tag])),
            Err(CodecError::InvalidTag("CpuFeature", rejected)) if rejected == tag
        ));
    }
    assert!(matches!(
        decode_operation_kind(&mut Reader::new(&[159, 0])),
        Err(CodecError::UnexpectedEnd)
    ));
    assert!(matches!(
        decode_proposition(&mut Reader::new(&[1, 0, 0, 0, 30, 0])),
        Err(CodecError::UnexpectedEnd)
    ));
}

#[test]
fn invalid_result_and_reserved_flag_bits_reject_before_payload() {
    let (_, bytes, _) = module_with_one_operation();
    for flags in (0..=u8::MAX)
        .filter(|flags| *flags >= 64 || flags & 3 == 3 || (flags & 32 != 0 && flags & 3 != 1))
    {
        let changed = replace_table(&bytes, OPERATIONS, |rows| rows[1] = flags);
        assert_eq!(
            decode_module(&changed),
            Err(CodecError::InvalidTag("OperationFlags", flags))
        );
    }
}
