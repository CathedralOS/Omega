// Tests for companion `PSIOEVD\0` round-trips, per-machine seal projection, dormant-seal validation, and exact operation/block site ownership.

use super::tests::assumption_seal;
use super::*;
use crate::semantic_module::entry_tests::{
    plain_structural_parameter, plain_structural_type, plain_value, u8_type, u32_type, u64_type,
    unit_machine,
};
use semantic_vocabulary::{
    ContractId, IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    Operation, OperationKind, OperationResult, ProofNode, ProofRule, StructuralMultiplicity,
    StructuralOperationResult, TerminalModule, ValueDeclaration,
};

fn machine_id(value: u64) -> MachineId {
    MachineId::new(value).unwrap()
}

fn plain_structural_op_result(
    place: PlaceId,
    structural_type: StructuralTypeId,
) -> OperationResult {
    OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
        place,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: vec![].into(),
        qualification_establishments: vec![].into(),
        claims: vec![].into(),
    }))
}

fn module_and_seals() -> (TerminalModule, EvidenceSeals) {
    module_and_seals_for(u32_type(), |left, right, obligation| {
        OperationKind::ExactIntegerAdd {
            left,
            right,
            obligation,
        }
    })
}

fn module_and_seals_for(
    right_type: ScalarType,
    kind: impl Fn(ValueId, ValueId, ObligationId) -> OperationKind,
) -> (TerminalModule, EvidenceSeals) {
    let mut module = TerminalModule::for_entry(machine_id(1));
    let scalar_type = u32_type();
    let mut seals = Vec::new();
    for number in 1..=2 {
        let machine = machine_id(number);
        let mut body = unit_machine(machine);
        body.declaration = None;
        body.contract.id = ContractId::new(number).unwrap();
        let value = |offset| plain_value(number * 10 + offset, scalar_type);
        let operation = |offset| OperationId::new(number * 10 + offset).unwrap();
        body.blocks[0].operations = vec![
            Operation::unsuspended(
                operation(1),
                OperationResult::Scalar(value(1)),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(1),
                },
            ),
            Operation::unsuspended(
                operation(2),
                OperationResult::Scalar(ValueDeclaration {
                    scalar_type: right_type,
                    ..value(2)
                }),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(2),
                },
            ),
            Operation::unsuspended(
                operation(3),
                OperationResult::Scalar(value(3)),
                kind(value(1).id, value(2).id, ObligationId::new(number).unwrap()),
            ),
        ]
        .into();
        let goals = MachineEvidenceGoals::new(
            &body,
            &module,
            &std::sync::OnceLock::new(),
            WantedObligations::All,
        );
        let obligation = ObligationId::new(number).unwrap();
        let goal = goals
            .obligation(obligation)
            .unwrap()
            .proposition
            .clone()
            .unwrap();
        // Correspondence tests borrow the exact goal as an assumption.
        // No proof search or kernel replay belongs to this API.
        seals.push(assumption_seal(machine, obligation, number, &goal));
        module.machines.push(body);
    }
    let evidence = EvidenceSeals::for_module(&module, seals).unwrap();
    (module, evidence)
}

#[test]
fn exact_shift_seals_require_the_shift_site_and_original_count() {
    let count_type = u8_type();
    for shift_left in [true, false] {
        let (mut module, evidence) =
            module_and_seals_for(count_type, |value, count, obligation| {
                if shift_left {
                    OperationKind::ExactIntegerShiftLeft {
                        value,
                        count,
                        obligation,
                    }
                } else {
                    OperationKind::ExactIntegerShiftRight {
                        value,
                        count,
                        obligation,
                    }
                }
            });
        let decoded =
            decode_operation_evidence(&encode_operation_evidence(&evidence).unwrap()).unwrap();
        let machine = machine_id(1);
        let obligation = ObligationId::new(1).unwrap();
        let shift = OperationId::new(13).unwrap();
        let producer = OperationId::new(12).unwrap();
        let validator = EvidenceSealValidator::new(&module, &decoded.seals);
        validator.validate_all().unwrap();
        assert_eq!(
            validator.fingerprint(machine, shift, obligation).unwrap(),
            Some((0, evidence.seals[0].fingerprint))
        );
        assert!(matches!(
            validator.fingerprint(machine, producer, obligation),
            Err(EvidenceSealValidationError::SealMismatch { .. })
        ));

        // Keep the operation, obligation, and intact seal. A different u8
        // count has its own bound even when both literals fit the u32 width.
        let operations = &mut module.machines[0].blocks[0].operations;
        let replacement = ValueId::new(14).unwrap();
        operations.insert(
            2,
            Operation::unsuspended(
                OperationId::new(14).unwrap(),
                OperationResult::Scalar(plain_value(14, count_type)),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(3),
                },
            ),
        );
        EvidenceSealValidator::new(&module, &decoded.seals)
            .validate_all()
            .unwrap();
        if let OperationKind::ExactIntegerShiftLeft { count, .. }
        | OperationKind::ExactIntegerShiftRight { count, .. } =
            &mut module.machines[0].blocks[0].operations[3].kind
        {
            *count = replacement;
        } else {
            unreachable!()
        }
        let changed = EvidenceSealValidator::new(&module, &decoded.seals);
        assert!(matches!(
            changed.fingerprint(machine, shift, obligation),
            Err(EvidenceSealValidationError::SealMismatch { .. })
        ));
        assert!(matches!(
            changed.validate_all(),
            Err(EvidenceSealValidationError::SealMismatch { .. })
        ));
    }
}

#[test]
fn saved_operation_evidence_round_trip_keeps_all_parts_and_order() {
    let (module, mut evidence) = module_and_seals();
    for seal in &mut evidence.seals {
        let mut parts = seal.decode_parts().unwrap();
        parts
            .assumptions
            .extend([Proposition::Truth, Proposition::Falsehood]);
        parts.axioms = vec![Proposition::Falsehood, Proposition::Truth];
        *seal = ObligationEvidenceSeal::seal(
            seal.machine,
            seal.obligation,
            &parts.goal,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
        )
        .unwrap();
    }
    evidence.seals.reverse();
    let bytes = encode_operation_evidence(&evidence).unwrap();
    assert_eq!(encode_operation_evidence(&evidence).unwrap(), bytes);
    let decoded = decode_operation_evidence(&bytes).unwrap();
    assert_eq!(decoded, evidence);
    assert_eq!(encode_operation_evidence(&decoded).unwrap(), bytes);
    EvidenceSealValidator::new(&module, &decoded.seals)
        .validate_all()
        .unwrap();
    let empty = EvidenceSeals {
        module: evidence.module,
        seals: Default::default(),
    };
    assert_eq!(
        decode_operation_evidence(&encode_operation_evidence(&empty).unwrap()).unwrap(),
        empty
    );
}

/// A saved artifact carries each operation seal's whole proof evidence, so a
/// proof evidence citing the float and parameter-width rules must read back
/// from the saved bytes. Kernel validity is not this record's question.
#[test]
fn saved_operation_evidence_reopens_float_and_width_proof_evidence_rules() {
    use terminal_psi::PrimitiveJudgment;
    let (module, mut evidence) = module_and_seals();
    for seal in &mut evidence.seals {
        let mut parts = seal.decode_parts().unwrap();
        let goal = parts.goal.clone();
        let leaf = |rule: ProofRule| ProofNode {
            conclusion: goal.clone(),
            rule,
        };
        let assumption = || leaf(ProofRule::Assumption { index: 0 });
        parts.proof_evidence.proof = leaf(ProofRule::FloatMeaningNormalization(vec![
            std::sync::Arc::new(leaf(ProofRule::IeeeFloatOrderChain(vec![
                std::sync::Arc::new(assumption()),
                std::sync::Arc::new(leaf(ProofRule::Primitive(
                    PrimitiveJudgment::ClosedIeeeFloatRelation,
                ))),
            ]))),
            std::sync::Arc::new(leaf(ProofRule::FloatIntegerConversion {
                premise: std::sync::Arc::new(leaf(ProofRule::IntegerPowerOfTwoOrder {
                    order: std::sync::Arc::new(assumption()),
                })),
                computed: Some(std::sync::Arc::new(leaf(ProofRule::Primitive(
                    PrimitiveJudgment::ClosedFloatIntegerRelation,
                )))),
            })),
            std::sync::Arc::new(leaf(ProofRule::IntegerFloatExact)),
            std::sync::Arc::new(leaf(ProofRule::StructuralCaseExhaustion)),
        ]));
        *seal = ObligationEvidenceSeal::seal(
            seal.machine,
            seal.obligation,
            &parts.goal,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
        )
        .unwrap();
    }
    let bytes = encode_operation_evidence(&evidence).unwrap();
    let decoded = decode_operation_evidence(&bytes).unwrap();
    assert_eq!(decoded, evidence);
    assert_eq!(encode_operation_evidence(&decoded).unwrap(), bytes);
    EvidenceSealValidator::new(&module, &decoded.seals)
        .validate_all()
        .unwrap();
}

fn mutate_rows(bytes: &[u8], mutate: impl FnOnce(&mut [u8])) -> Vec<u8> {
    let fingerprint_end = 80;
    let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
    let mut reader = crate::Reader::new(&bytes[fingerprint_end..]);
    let mut rows = crate::packed::read(&mut reader, &mut account)
        .unwrap()
        .to_vec();
    assert_eq!(reader.remaining(), 0);
    mutate(&mut rows);
    let mut writer = crate::Writer::with_bytes(bytes[..fingerprint_end].to_vec());
    crate::packed::write(&mut writer, &rows).unwrap();
    writer.finish()
}

#[test]
fn saved_operation_evidence_refuses_truncation_headers_counts_and_corrupt_fingerprints() {
    let (_, mut evidence) = module_and_seals();
    let bytes = encode_operation_evidence(&evidence).unwrap();
    let mut ordered = wire::crypto::blake3::Hasher::new();
    for seal in &evidence.seals[..] {
        ordered.update(&seal.fingerprint);
    }
    assert_eq!(&bytes[48..80], ordered.finalize().as_bytes());
    let mut damaged = bytes.clone();
    damaged[79] ^= 1;
    let mut visible = 0;
    assert!(
        super::read_seals(&damaged, |_| {
            visible += 1;
            Ok(())
        })
        .is_err()
    );
    assert_eq!(visible, 0);
    for end in 0..bytes.len() {
        assert!(
            decode_operation_evidence(&bytes[..end]).is_err(),
            "accepted {end} bytes"
        );
    }
    let header_cases: [(fn(&mut Vec<u8>), CodecError); 7] = [
        (|buf| buf[0] ^= 1, CodecError::InvalidMagic),
        (
            |buf| buf[8..10].copy_from_slice(&0_u16.to_le_bytes()),
            CodecError::UnsupportedFormatMarker(0),
        ),
        (
            |buf| buf[10..12].copy_from_slice(&0_u16.to_le_bytes()),
            CodecError::UnsupportedVocabularyMarker(0),
        ),
        (
            |buf| buf[44..48].copy_from_slice(&u32::MAX.to_le_bytes()),
            CodecError::UnexpectedEnd,
        ),
        // Retired format marker 3 must be rejected cleanly (no dual formats).
        (
            |buf| buf[8..10].copy_from_slice(&3_u16.to_le_bytes()),
            CodecError::UnsupportedFormatMarker(3),
        ),
        // Flipping any bit in the ordered commitment fails closed.
        (
            |buf| buf[48] ^= 1,
            CodecError::MalformedMathematicalProofEvidence(
                "operation evidence seal commitment mismatch",
            ),
        ),
        (|buf| buf.push(0), CodecError::TrailingBytes(1)),
    ];
    for (mutate, expected) in header_cases {
        let mut changed = bytes.clone();
        mutate(&mut changed);
        assert_eq!(decode_operation_evidence(&changed), Err(expected));
    }
    // Zeroing the machine ID right after the proposition pool fails closed.
    let changed = mutate_rows(&bytes, |rows| {
        let mut reader = crate::Reader::new(rows);
        let pool_count = psi_callable_encoding::oracle_bitstream::read_usize(&mut reader).unwrap();
        let mut prop_scratch = psi_declaration_encoding::terms::table::TermTableScratch::new();
        let mut scalar_scratch = psi_declaration_encoding::terms::table::TermTableScratch::new();
        let mut integer_scratch = psi_declaration_encoding::terms::table::TermTableScratch::new();
        for _ in 0..pool_count {
            let _ = psi_callable_encoding::oracle_bitstream::read_compact_proposition(
                &mut reader,
                &mut prop_scratch,
                &mut scalar_scratch,
                &mut integer_scratch,
            )
            .unwrap();
        }
        let machine_offset = reader.offset();
        rows[machine_offset] = 0;
    });
    assert_eq!(
        decode_operation_evidence(&changed),
        Err(CodecError::ZeroIdentity("operation evidence machine"))
    );
    // Flipping any trailing byte inside the packed body fails closed.
    let mut bad_packed = bytes;
    *bad_packed.last_mut().unwrap() ^= 1;
    assert!(decode_operation_evidence(&bad_packed).is_err());
    evidence.seals[0].fingerprint[0] ^= 1;
    assert!(encode_operation_evidence(&evidence).is_err());
}

#[test]
fn saved_operation_evidence_refuses_noncanonical_proof_evidence_children() {
    let (_, mut evidence) = module_and_seals();
    evidence.seals.make_mut().truncate(1);
    let seal = &mut evidence.seals[0];
    let mut parts = seal.decode_parts().unwrap();
    let child = std::sync::Arc::new(parts.proof_evidence.proof.clone());
    parts.proof_evidence.proof = ProofNode {
        conclusion: parts.goal.clone(),
        rule: ProofRule::ConjunctionIntroduction(vec![child.clone(), child]),
    };
    *seal = ObligationEvidenceSeal::seal(
        seal.machine,
        seal.obligation,
        &parts.goal,
        &parts.assumptions,
        &parts.axioms,
        &parts.proof_evidence,
    )
    .unwrap();
    let bytes = encode_operation_evidence(&evidence).unwrap();
    // Tampering oracle bitstream bytes (setting non-zero tail pad bits or
    // corrupting oracle choices) inside the packed body must fail closed.
    let tampered = mutate_rows(&bytes, |rows| *rows.last_mut().unwrap() ^= 0xff);
    assert!(
        decode_operation_evidence(&tampered).is_err(),
        "corrupted oracle bitstream must fail closed"
    );
}

#[test]
fn saved_operation_evidence_does_not_supply_module_or_goal_authority() {
    let (module, mut evidence) = module_and_seals();
    let parts = evidence.seals[0].decode_parts().unwrap();
    evidence.seals[0] = ObligationEvidenceSeal::seal(
        evidence.seals[0].machine,
        evidence.seals[0].obligation,
        &Proposition::Truth,
        &parts.assumptions,
        &parts.axioms,
        &parts.proof_evidence,
    )
    .unwrap();
    let decoded =
        decode_operation_evidence(&encode_operation_evidence(&evidence).unwrap()).unwrap();
    assert!(matches!(
        EvidenceSealValidator::new(&module, &decoded.seals).validate_all(),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));
    let (_, mut evidence) = module_and_seals();
    evidence.module.program_fingerprint = crate::SemanticFingerprint::from_bytes([9; 32]);
    let decoded =
        decode_operation_evidence(&encode_operation_evidence(&evidence).unwrap()).unwrap();
    assert_eq!(decoded, evidence);
    assert_eq!(
        decoded.project_for_machines(&module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::ModuleIdentityMismatch)
    );
}

#[test]
fn byte_bounds_seals_belong_to_the_exact_operation_endpoints() {
    use terminal_psi::{StructuralAccess, StructuralArgument};
    let mut module = TerminalModule::for_entry(machine_id(1));
    let mut body = unit_machine(machine_id(1));
    let count = u64_type();
    let value = |raw| ValueId::new(raw).unwrap();
    body.parameters = (1..=3).map(|raw| plain_value(raw, count)).collect();
    body.blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(plain_value(4, u8_type())),
            OperationKind::ByteSequenceRead {
                source: StructuralArgument::whole(
                    PlaceId::new(1).unwrap(),
                    StructuralAccess::SharedBorrow,
                ),
                index: value(1),
                length: value(3),
                obligation: ObligationId::new(1).unwrap(),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            plain_structural_op_result(PlaceId::new(2).unwrap(), StructuralTypeId::new(1).unwrap()),
            OperationKind::ByteSequenceSubslice {
                source: StructuralArgument::whole(
                    PlaceId::new(1).unwrap(),
                    StructuralAccess::SharedBorrow,
                ),
                start: value(1),
                end: value(2),
                length: value(3),
                obligation: ObligationId::new(2).unwrap(),
            },
        ),
    ]
    .into();
    // This API checks goal correspondence. Descriptor formation and
    // backing custody are the independent checker's separate obligations.
    let goals = MachineEvidenceGoals::new(
        &body,
        &module,
        &std::sync::OnceLock::new(),
        WantedObligations::All,
    );
    let seals = (1..=2)
        .map(|raw| {
            let obligation = ObligationId::new(raw).unwrap();
            let goal = goals
                .obligation(obligation)
                .unwrap()
                .proposition
                .clone()
                .unwrap();
            assumption_seal(machine_id(1), obligation, raw, &goal)
        })
        .collect::<Vec<_>>();
    module.machines.push(body);
    assert!(
        EvidenceSealValidator::new(&module, &seals)
            .validate_all()
            .is_ok()
    );
    let OperationKind::ByteSequenceSubslice { end, .. } =
        &mut module.machines[0].blocks[0].operations[1].kind
    else {
        unreachable!()
    };
    *end = value(3);
    assert!(matches!(
        EvidenceSealValidator::new(&module, &seals).validate_all(),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));
}

#[test]
fn operations_and_terminators_own_each_nested_array_bound() {
    use semantic_vocabulary::{ScalarTerm, StructuralPlaceKind};
    use terminal_psi::{
        ArrayExtent, StructuralAccess, StructuralPathSegment, StructuralPlaceDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let machine = machine_id(1);
    let mut module = TerminalModule::for_entry(machine);
    let mut body = unit_machine(machine);
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let signed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let structural_type_id = |raw| StructuralTypeId::new(raw).unwrap();
    let value = |raw| ValueId::new(raw).unwrap();
    let obligation = |raw| ObligationId::new(raw).unwrap();
    let root_place_id = PlaceId::new(1).unwrap();
    let operation = OperationId::new(1).unwrap();
    body.parameters = vec![
        plain_value(1, ScalarType::Integer(unsigned)),
        plain_value(2, ScalarType::Integer(signed)),
    ];
    module.types.structural_types = [
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(unsigned)),
        StructuralTypeShape::FixedArray {
            element: structural_type_id(1),
            length: ArrayExtent::Literal(5),
        },
        StructuralTypeShape::FixedArray {
            element: structural_type_id(2),
            length: ArrayExtent::Literal(2),
        },
    ]
    .into_iter()
    .enumerate()
    .map(|(position, shape)| StructuralTypeDeclaration {
        multiplicity: StructuralMultiplicity::Affine,
        ..plain_structural_type(position as u64 + 1, TerminalIdentityIndex::ABSENT.0, shape)
    })
    .collect();
    body.structural_places.push(StructuralPlaceDeclaration {
        id: root_place_id,
        kind: StructuralPlaceKind::BlockParameter {
            block: body.blocks[0].id,
            position: 0,
        },
    });
    body.blocks[0]
        .structural_parameters
        .push(plain_structural_parameter(
            root_place_id,
            0,
            structural_type_id(3),
            StructuralAccess::Owned,
        ));
    body.blocks[0].operations.push(Operation::unsuspended(
        operation,
        OperationResult::Scalar(plain_value(3, ScalarType::Integer(unsigned))),
        OperationKind::PrimitiveScalarRead {
            source: root_place_id,
            path: [1, 2]
                .into_iter()
                .map(|index| StructuralPathSegment::RuntimeIndex {
                    index: value(index),
                    obligation: obligation(index),
                })
                .collect(),
        },
    ));
    module.machines.push(body);

    let outer_index = ScalarTerm::value(value(1), ScalarType::Integer(unsigned));
    let inner_index = ScalarTerm::value(value(2), ScalarType::Integer(signed));
    let seals = [
        Proposition::LessThan(
            outer_index,
            ScalarTerm::integer(unsigned, IntegerValue::Unsigned(2)).unwrap(),
        ),
        Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::integer(signed, IntegerValue::Signed(0)).unwrap(),
                inner_index.clone(),
            ),
            Proposition::LessThan(
                inner_index,
                ScalarTerm::integer(signed, IntegerValue::Signed(5)).unwrap(),
            ),
        ]),
    ]
    .into_iter()
    .zip(1..)
    .map(|(goal, id)| assumption_seal(machine, obligation(id), id, &goal))
    .collect::<Vec<_>>();
    let validator = EvidenceSealValidator::new(&module, &seals);
    assert!(validator.validate_all().is_ok());
    for (position, seal) in seals.iter().enumerate() {
        assert_eq!(
            validator
                .fingerprint(machine, operation, seal.obligation)
                .unwrap(),
            Some((position, seal.fingerprint))
        );
    }

    // The same indexed path can be the shared discriminator read. It
    // executes after the block's operations, before either case edge.
    let mut dispatch = module.clone();
    let OperationKind::PrimitiveScalarRead { path, .. } =
        &module.machines[0].blocks[0].operations[0].kind
    else {
        unreachable!()
    };
    let source_block = dispatch.machines[0].blocks[0].id;
    let cases = [1, 2].map(|raw| semantic_vocabulary::StructuralCaseId::new(raw).unwrap());
    dispatch.types.structural_types[0].shape = StructuralTypeShape::Sum {
        cases: cases
            .iter()
            .map(|case| terminal_psi::StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: *case,
                identity: TerminalIdentityIndex::ABSENT,
                fields: vec![],
            })
            .collect(),
    };
    dispatch.machines[0].blocks[0].operations.clear();
    dispatch.machines[0].blocks[0].terminator = terminal_psi::Terminator::StructuralCase {
        source: root_place_id,
        path: path.clone(),
        cases: cases
            .iter()
            .enumerate()
            .map(
                |(position, case)| terminal_psi::StructuralCaseSuccessorEdge {
                    edge: semantic_vocabulary::EdgeId::new(position as u64 + 1).unwrap(),
                    target: semantic_vocabulary::BlockId::new(position as u64 + 2).unwrap(),
                    case: *case,
                    payload_fields: vec![],
                    structural_arguments: vec![],
                    cleanup_actions: vec![].into(),
                },
            )
            .collect(),
    };
    for raw in [2, 3] {
        let mut arm = unit_machine(machine).blocks.remove(0);
        arm.id = semantic_vocabulary::BlockId::new(raw).unwrap();
        arm.terminator = terminal_psi::Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(raw + 1).unwrap(),
            cleanup_actions: vec![].into(),
        };
        dispatch.machines[0].blocks.push(arm);
    }
    let validator = EvidenceSealValidator::new(&dispatch, &seals);
    validator.validate_all().unwrap();
    for (position, seal) in seals.iter().enumerate() {
        assert_eq!(
            validator
                .fingerprint(machine, ExecutionSite::Block(source_block), seal.obligation)
                .unwrap(),
            Some((position, seal.fingerprint))
        );
        // Operation 1 and block 1 have the same number but distinct sites.
        assert!(matches!(
            validator.fingerprint(machine, operation, seal.obligation),
            Err(EvidenceSealValidationError::SealMismatch { .. })
        ));
    }
    let mut duplicate_owner = dispatch.clone();
    duplicate_owner.machines[0].blocks[0].operations =
        module.machines[0].blocks[0].operations.clone();
    assert!(matches!(
        EvidenceSealValidator::new(&duplicate_owner, &seals).validate_all(),
        Err(EvidenceSealValidationError::UnownedSeal { .. })
    ));
    let mut changed_extent = dispatch.clone();
    let StructuralTypeShape::FixedArray { length, .. } =
        &mut changed_extent.types.structural_types[1].shape
    else {
        unreachable!()
    };
    *length = ArrayExtent::Literal(4);
    assert!(matches!(
        EvidenceSealValidator::new(&changed_extent, &seals).validate_all(),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));
    let mut changed_selector = dispatch;
    let terminal_psi::Terminator::StructuralCase { path, .. } =
        &mut changed_selector.machines[0].blocks[0].terminator
    else {
        unreachable!()
    };
    path[1] = StructuralPathSegment::RuntimeIndex {
        index: value(1),
        obligation: obligation(2),
    };
    assert!(matches!(
        EvidenceSealValidator::new(&changed_selector, &seals).validate_all(),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));

    let mut narrower = module.clone();
    let StructuralTypeShape::FixedArray { length, .. } =
        &mut narrower.types.structural_types[1].shape
    else {
        unreachable!()
    };
    *length = ArrayExtent::Literal(4);
    assert!(matches!(
        EvidenceSealValidator::new(&narrower, &seals).validate_all(),
        Err(EvidenceSealValidationError::SealMismatch { obligation: bound, .. })
            if bound == obligation(2)
    ));

    let mut ambiguous = module.clone();
    let places = &mut ambiguous.machines[0].structural_places;
    places.push(places[0]);
    assert!(matches!(
        EvidenceSealValidator::new(&ambiguous, &seals).validate_all(),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));

    for selector in [value(2), value(99)] {
        let OperationKind::PrimitiveScalarRead { path, .. } =
            &mut module.machines[0].blocks[0].operations[0].kind
        else {
            unreachable!()
        };
        path[1] = StructuralPathSegment::RuntimeIndex {
            index: selector,
            obligation: obligation(1),
        };
        assert!(matches!(
            EvidenceSealValidator::new(&module, &seals[..1]).validate_all(),
            Err(EvidenceSealValidationError::UnownedSeal { obligation: bound, .. })
                if bound == obligation(1)
        ));
    }
}

#[test]
fn projection_preserves_original_identity_coordinates_and_fingerprints() {
    let (module, evidence) = module_and_seals();
    let projected = evidence
        .project_for_machines(&module, &[machine_id(2)])
        .unwrap();
    assert_eq!(projected.module, evidence.module);
    assert_eq!(projected.seals, vec![evidence.seals[1].clone()]);
    let validator = EvidenceSealValidator::new(&module, &projected.seals);
    assert_eq!(
        validator
            .fingerprint(
                machine_id(2),
                OperationId::new(23).unwrap(),
                ObligationId::new(2).unwrap()
            )
            .unwrap(),
        Some((0, evidence.seals[1].fingerprint)),
    );
    assert_eq!(
        validator
            .fingerprint(
                machine_id(1),
                OperationId::new(13).unwrap(),
                ObligationId::new(1).unwrap()
            )
            .unwrap(),
        None,
    );
}

#[test]
fn invalid_dormant_fingerprint_and_intact_wrong_goal_are_refused() {
    let (module, evidence) = module_and_seals();
    let mut damaged = evidence.clone();
    damaged.seals[1].fingerprint[0] ^= 1;
    assert!(
        matches!(damaged.project_for_machines(&module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::SealMismatch { machine, .. }) if machine == machine_id(2))
    );
    assert!(super::EncodedOperationEvidence::encode(std::sync::Arc::new(damaged)).is_err());
    let mut wrong_goal = evidence;
    let seal = &mut wrong_goal.seals[1];
    let parts = seal.decode_parts().unwrap();
    *seal = ObligationEvidenceSeal::seal(
        seal.machine,
        seal.obligation,
        &Proposition::Truth,
        &parts.assumptions,
        &parts.axioms,
        &parts.proof_evidence,
    )
    .unwrap();
    assert!(seal.intact().unwrap());
    assert!(
        matches!(wrong_goal.project_for_machines(&module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::SealMismatch { machine, .. }) if machine == machine_id(2))
    );
    let identity = wrong_goal.module;
    let (encoded, _) =
        super::EncodedOperationEvidence::encode(std::sync::Arc::new(wrong_goal)).unwrap();
    assert!(
        matches!(encoded.project_for_machines(identity, &module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::SealMismatch { machine, .. }) if machine == machine_id(2))
    );
}

#[test]
fn duplicate_and_unowned_dormant_seals_are_refused() {
    let (module, evidence) = module_and_seals();
    let mut duplicate = evidence.clone();
    let second = duplicate.seals[1].clone();
    duplicate.seals.make_mut().push(second);
    assert!(
        matches!(duplicate.project_for_machines(&module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::DuplicateSeal { machine, .. }) if machine == machine_id(2))
    );
    let (encoded, _) =
        super::EncodedOperationEvidence::encode(std::sync::Arc::new(duplicate)).unwrap();
    assert!(
        matches!(encoded.project_for_machines(evidence.module, &module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::DuplicateSeal { machine, .. }) if machine == machine_id(2))
    );
    let mut unowned = evidence;
    unowned.seals[1].obligation = ObligationId::new(99).unwrap();
    unowned.seals[1].fingerprint = unowned.seals[1].recompute().unwrap();
    assert!(
        matches!(unowned.project_for_machines(&module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::UnownedSeal { machine, .. }) if machine == machine_id(2))
    );
}

#[test]
fn unknown_selected_machine_is_refused_even_without_seals() {
    let (module, mut evidence) = module_and_seals();
    for empty in [false, true] {
        if empty {
            evidence.seals.make_mut().clear();
        }
        assert_eq!(
            evidence.project_for_machines(&module, &[machine_id(99)]),
            Err(EvidenceSealValidationError::UnknownSelectedMachine(
                machine_id(99)
            )),
        );
    }
}

#[test]
fn same_machine_ids_cannot_rebind_a_bundle_to_another_module() {
    let (module, evidence) = module_and_seals();
    let mut another = module.clone();
    another.machines[0].blocks[0].operations[0].kind = OperationKind::IntegerConstant {
        value: IntegerValue::Unsigned(7),
    };
    let another_bundle = EvidenceSeals::for_module(&another, evidence.seals.clone()).unwrap();
    assert_ne!(evidence.module, another_bundle.module);
    let mut original = std::sync::Arc::new(evidence.clone());
    let (encoded, _) = super::EncodedOperationEvidence::encode(original.clone()).unwrap();
    assert_eq!(
        encoded.project_for_machines(another_bundle.module, &another, &[machine_id(1)]),
        Err(EvidenceSealValidationError::ModuleIdentityMismatch)
    );
    // Mutating another owner detaches it from the bundle checked at encoding.
    std::sync::Arc::make_mut(&mut original).seals[0].fingerprint[0] ^= 1;
    assert!(
        EvidenceSealValidator::new(&module, &original.seals)
            .validate_all()
            .is_err()
    );
    assert!(encoded.validator(&module).validate_all().is_ok());
    assert_eq!(
        evidence.project_for_machines(&another, &[machine_id(1)]),
        Err(EvidenceSealValidationError::ModuleIdentityMismatch)
    );
    assert_eq!(
        another_bundle.project_for_machines(&module, &[machine_id(1)]),
        Err(EvidenceSealValidationError::ModuleIdentityMismatch)
    );
}

#[test]
fn receiving_a_seal_requires_one_unique_operation_owner() {
    let (mut module, evidence) = module_and_seals();
    let mut duplicate = module.machines[0].blocks[0].operations[2].clone();
    duplicate.id = OperationId::new(14).unwrap();
    if let OperationResult::Scalar(result) = &mut duplicate.result {
        result.id = ValueId::new(14).unwrap();
    }
    module.machines[0].blocks[0].operations.push(duplicate);
    let validator = EvidenceSealValidator::new(&module, &evidence.seals);
    assert!(matches!(
        validator.fingerprint(
            machine_id(1),
            OperationId::new(13).unwrap(),
            ObligationId::new(1).unwrap()
        ),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));
}

#[test]
fn receiving_a_seal_for_a_different_actual_operation_is_refused() {
    let (module, evidence) = module_and_seals();
    let validator = EvidenceSealValidator::new(&module, &evidence.seals);
    assert!(matches!(
        validator.fingerprint(
            machine_id(1),
            OperationId::new(11).unwrap(),
            ObligationId::new(1).unwrap()
        ),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));
}

#[test]
fn a_restricted_primitive_store_owns_its_receiving_range_seal() {
    use semantic_vocabulary::BoundedIntegerType;
    use terminal_psi::{StructuralFieldType, StructuralTypeDeclaration, StructuralTypeShape};
    let mut module = TerminalModule::for_entry(machine_id(1));
    let mut body = unit_machine(machine_id(1));
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let scalar = ScalarType::Integer(integer);
    let bounded = StructuralTypeId::new(1).unwrap();
    let bounds = BoundedIntegerType::new(
        integer,
        IntegerValue::Signed(-1_000_000),
        IntegerValue::Signed(1_000_000),
    )
    .unwrap();
    module.types.structural_types = vec![StructuralTypeDeclaration {
        scalar_restriction: Some(StructuralFieldType::BoundedInteger(std::sync::Arc::new(
            bounds,
        ))),
        ..plain_structural_type(1, 1, StructuralTypeShape::PrimitiveScalar(scalar))
    }];
    let value = ValueId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    body.blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(plain_value(1, scalar)),
            OperationKind::IntegerConstant {
                value: IntegerValue::Signed(1),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            plain_structural_op_result(place, bounded),
            OperationKind::EstablishPrimitiveLocal {
                value,
                range_obligation: None,
            },
        ),
        Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::WriteOnlyPrimitiveStore {
                destination: place,
                path: vec![],
                value,
                range_obligation: Some(obligation),
            },
        ),
    ]
    .into();
    let goals = MachineEvidenceGoals::new(
        &body,
        &module,
        &std::sync::OnceLock::new(),
        WantedObligations::All,
    );
    // The checker states the same goal from the same declaration.
    let expected = terminal_semantics::scalar_field_requirement(
        &StructuralFieldType::BoundedInteger(std::sync::Arc::new(bounds)),
        value,
    )
    .unwrap();
    let goal = goals.obligation(obligation).unwrap();
    assert_eq!(
        goal.site,
        ExecutionSite::Operation(OperationId::new(3).unwrap()),
        "the store owns its range obligation"
    );
    assert_eq!(goal.proposition.as_ref(), Some(&expected));
    let seal = assumption_seal(machine_id(1), obligation, 1, &expected);
    module.machines.push(body);
    assert!(
        EvidenceSealValidator::new(&module, std::slice::from_ref(&seal))
            .validate_all()
            .is_ok()
    );
}
