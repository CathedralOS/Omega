use super::*;
use semantic_vocabulary::{
    ContractId, EvidenceIdentity, IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, OperationResult, ProofNode, ProofRule, TerminalModule,
    ValueDeclaration,
};

#[test]
fn parallel_intact_precheck_matches_on_demand_validation_for_valid_and_tampered_seals() {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let mut body = crate::semantic_module::entry_tests::unit_machine(machine);
    body.declaration = None;
    body.contract.id = ContractId::new(1).unwrap();
    let mut operations = Vec::new();
    let mut next_value_id = 1_u64;
    let mut next_operation_id = 1_u64;
    let mut obligations = Vec::new();
    for obligation_index in 1..=20_u64 {
        let left_operand = ValueDeclaration {
            id: ValueId::new(next_value_id).unwrap(),
            scalar_type,
            qualifications: Default::default(),
        };
        next_value_id += 1;
        let right_operand = ValueDeclaration {
            id: ValueId::new(next_value_id).unwrap(),
            scalar_type,
            qualifications: Default::default(),
        };
        next_value_id += 1;
        let addition_result = ValueDeclaration {
            id: ValueId::new(next_value_id).unwrap(),
            scalar_type,
            qualifications: Default::default(),
        };
        next_value_id += 1;
        let obligation_id = ObligationId::new(obligation_index).unwrap();
        let addition_operation_id = OperationId::new(next_operation_id + 2).unwrap();
        operations.push(Operation::unsuspended(
            OperationId::new(next_operation_id).unwrap(),
            OperationResult::Scalar(left_operand),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(obligation_index.into()),
            },
        ));
        operations.push(Operation::unsuspended(
            OperationId::new(next_operation_id + 1).unwrap(),
            OperationResult::Scalar(right_operand),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        operations.push(Operation::unsuspended(
            addition_operation_id,
            OperationResult::Scalar(addition_result),
            OperationKind::ExactIntegerAdd {
                left: left_operand.id,
                right: right_operand.id,
                obligation: obligation_id,
            },
        ));
        next_operation_id += 3;
        obligations.push((addition_operation_id, obligation_id));
    }
    body.blocks[0].operations = operations.into();
    let goals = MachineEvidenceGoals::new(
        &body,
        &module,
        &std::sync::OnceLock::new(),
        WantedObligations::All,
    );
    let mut seals = Vec::new();
    for &(_, obligation_id) in &obligations {
        let goal = goals
            .obligation(obligation_id)
            .unwrap()
            .proposition
            .clone()
            .unwrap();
        seals.push(
            ObligationEvidenceSeal::seal(
                machine,
                obligation_id,
                &goal,
                std::slice::from_ref(&goal),
                &[],
                &ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(obligation_id.get()).unwrap(),
                    proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    },
                },
            )
            .unwrap(),
        );
    }
    module.machines.push(body);

    let mut prechecked = EvidenceSealValidator::new(&module, &seals);
    assert!(prechecked.order.is_empty());
    prechecked.precheck_intact();
    assert_eq!(prechecked.validate_all(), Ok(()));
    assert_eq!(
        EvidenceSealValidator::validate_all_seals(&module, &seals, false),
        Ok(())
    );
    for (obligation_index, &(operation_id, obligation_id)) in obligations.iter().enumerate() {
        let actual_fingerprint = prechecked
            .fingerprint(
                machine,
                ExecutionSite::Operation(operation_id),
                obligation_id,
            )
            .unwrap();
        assert_eq!(
            actual_fingerprint,
            Some((obligation_index, seals[obligation_index].fingerprint))
        );
    }

    // EncodedOperationEvidence::validator uses zero-alloc AllIntact cache and matches sorted lookup.
    let bundle = std::sync::Arc::new(EvidenceSeals::for_module(&module, seals.clone()).unwrap());
    let (encoded, _bytes) = EncodedOperationEvidence::encode(bundle).unwrap();
    let encoded_validator = encoded.validator(&module);
    assert!(matches!(
        encoded_validator.prechecked_intact,
        PrecheckedIntact::AllIntact
    ));
    assert!(encoded_validator.order.is_empty());
    assert_eq!(encoded_validator.validate_all(), Ok(()));

    // Reversed (unsorted) seals populate `order` and agree with sorted fast path.
    let mut reversed_seals = seals.clone();
    reversed_seals.reverse();
    let unsorted = EvidenceSealValidator::new(&module, &reversed_seals);
    assert_eq!(unsorted.order.len(), reversed_seals.len());
    assert_eq!(unsorted.validate_all(), Ok(()));
    assert_eq!(
        EvidenceSealValidator::validate_all_seals(&module, &reversed_seals, false),
        Ok(())
    );
    for (obligation_index, &(operation_id, obligation_id)) in obligations.iter().enumerate() {
        let expected_rev_index = seals.len() - 1 - obligation_index;
        assert_eq!(
            unsorted
                .fingerprint(
                    machine,
                    ExecutionSite::Operation(operation_id),
                    obligation_id,
                )
                .unwrap(),
            Some((expected_rev_index, seals[obligation_index].fingerprint))
        );
    }

    // Duplicate seal on sorted fast path fails closed with DuplicateSeal.
    let mut dup_sorted = seals.clone();
    dup_sorted.push(seals.last().unwrap().clone());
    let dup_validator = EvidenceSealValidator::new(&module, &dup_sorted);
    assert!(dup_validator.order.is_empty());
    assert_eq!(
        dup_validator.validate_all(),
        Err(EvidenceSealValidationError::DuplicateSeal {
            machine,
            obligation: obligations.last().unwrap().1,
        })
    );
    assert_eq!(
        EvidenceSealValidator::validate_all_seals(&module, &dup_sorted, false),
        Err(EvidenceSealValidationError::DuplicateSeal {
            machine,
            obligation: obligations.last().unwrap().1,
        })
    );

    // Tampering with one seal's fingerprint must still fail with SealMismatch
    // when prechecked, without breaking valid sibling seals.
    seals[17].fingerprint[0] ^= 0xff;
    let mut tampered = EvidenceSealValidator::new(&module, &seals);
    tampered.precheck_intact();
    assert!(
        tampered
            .fingerprint(
                machine,
                ExecutionSite::Operation(obligations[0].0),
                obligations[0].1,
            )
            .is_ok()
    );
    assert_eq!(
        tampered.fingerprint(
            machine,
            ExecutionSite::Operation(obligations[17].0),
            obligations[17].1,
        ),
        Err(EvidenceSealValidationError::SealMismatch {
            machine,
            site: ExecutionSite::Operation(obligations[17].0),
            obligation: obligations[17].1,
        })
    );
}

#[test]
fn weighted_encoding_matches_serial_and_copy_on_write_isolates_mutations() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId};
    use terminal_psi::{ProofNode, ProofRule};

    let machine = MachineId::new(1).unwrap();
    let make_seal = |seal_index: u64, assumption_count: usize| -> ObligationEvidenceSeal {
        let obligation_id = ObligationId::new(seal_index + 1).unwrap();
        let assumption_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let mut assumptions = Vec::with_capacity(assumption_count);
        for assumption_index in 0..assumption_count {
            let assumption_value = ScalarTerm::Value {
                id: ValueId::new(assumption_index as u64 + 1).unwrap(),
                scalar_type: assumption_type,
            };
            assumptions.push(Proposition::Equal(
                assumption_value.clone(),
                assumption_value,
            ));
        }
        let goal = assumptions.first().cloned().unwrap_or(Proposition::Truth);
        ObligationEvidenceSeal::seal(
            machine,
            obligation_id,
            &goal,
            &assumptions,
            &[],
            &ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(seal_index + 1).unwrap(),
                proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                },
            },
        )
        .unwrap()
    };

    // Skewed workload: 20 small seals + 8 heavy seals with 40 assumptions each.
    let mut seals = Vec::new();
    for seal_index in 0..20u64 {
        seals.push(make_seal(seal_index, 1));
    }
    for seal_index in 20..28u64 {
        seals.push(make_seal(seal_index, 40));
    }
    let module = TerminalModule::for_entry(machine);
    let evidence = EvidenceSeals::for_module(&module, seals).unwrap();

    // Clone shares backing Arc; mutating the clone detaches via copy-on-write.
    let mut cloned = evidence.clone();
    assert!(evidence.seals.ptr_eq(&cloned.seals));
    cloned.seals[0].fingerprint[0] ^= 1;
    assert!(!evidence.seals.ptr_eq(&cloned.seals));
    assert!(encode_operation_evidence(&cloned).is_err());

    // Weighted parallel encoding matches serial encoding byte-for-byte.
    let serial_bytes = encode_operation_evidence(&evidence).unwrap();
    let decoded = decode_operation_evidence(&serial_bytes).unwrap();
    assert_eq!(decoded, evidence);

    // Negative twin in parallel: tampering one heavy seal rejects encoding.
    let mut tampered = evidence.clone();
    tampered.seals[25].fingerprint[31] ^= 0x80;
    let tampered_result = encode_operation_evidence(&tampered);
    assert!(tampered_result.is_err());
}

#[test]
fn stage06_obligation_evidence_digest_is_deterministic_non_zero_and_sensitive() {
    use semantic_vocabulary::EvidenceIdentity;
    use terminal_psi::{ProofNode, ProofRule};

    let machine = MachineId::new(1).unwrap();
    let obligation_one = ObligationId::new(1).unwrap();
    let obligation_two = ObligationId::new(2).unwrap();
    let proof_one = ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(1).unwrap(),
        proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
        proof: ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Assumption { index: 0 },
        },
    };
    let digest_one = stage06_obligation_evidence_digest(
        machine,
        obligation_one,
        &Proposition::Truth,
        &proof_one,
    )
    .unwrap();
    let digest_one_repeat = stage06_obligation_evidence_digest(
        machine,
        obligation_one,
        &Proposition::Truth,
        &proof_one,
    )
    .unwrap();
    let digest_two = stage06_obligation_evidence_digest(
        machine,
        obligation_two,
        &Proposition::Truth,
        &proof_one,
    )
    .unwrap();
    assert_ne!(digest_one, [0u8; 32]);
    assert_eq!(digest_one, digest_one_repeat);
    assert_ne!(digest_one, digest_two);

    // Domain-separated from ObligationEvidenceSeal fingerprint.
    let seal = ObligationEvidenceSeal::seal(
        machine,
        obligation_one,
        &Proposition::Truth,
        &[Proposition::Truth],
        &[],
        &proof_one,
    )
    .unwrap();
    assert_ne!(digest_one, seal.fingerprint);
}

#[test]
fn streaming_validate_all_seals_detects_duplicate_unowned_mismatch_and_identity() {
    use semantic_vocabulary::{
        EvidenceIdentity, IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType, ValueId,
    };
    use terminal_psi::{
        Operation, OperationKind, OperationResult, ProofNode, ProofRule, TerminalModule,
        ValueDeclaration,
    };

    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let machine_id = MachineId::new(1).unwrap();
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let sum = ValueId::new(3).unwrap();
    let obligation = ObligationId::new(10).unwrap();
    let other_obligation = ObligationId::new(11).unwrap();

    let make_val = |id| ValueDeclaration {
        id,
        scalar_type: u64_type,
        qualifications: Default::default(),
    };
    let mut machine = crate::semantic_module::entry_tests::unit_machine(machine_id);
    machine.declaration = None;
    machine.blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(make_val(left)),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(make_val(right)),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(2),
            },
        ),
        Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Scalar(make_val(sum)),
            OperationKind::ExactIntegerAdd {
                left,
                right,
                obligation,
            },
        ),
    ]
    .into();
    let mut module = TerminalModule::for_entry(machine_id);
    module.machines.push(machine);

    let types = terminal_semantics::SortedValueTypes::new(vec![
        (left, u64_type),
        (right, u64_type),
        (sum, u64_type),
    ])
    .unwrap();
    let (expected_obligation, expected_goal) = terminal_semantics::operation_safety_goal(
        &module.machines[0].blocks[0].operations[2],
        &types,
    )
    .unwrap()
    .unwrap();
    assert_eq!(expected_obligation, obligation);

    let make_seal = |obl: ObligationId, goal: Proposition| {
        ObligationEvidenceSeal::seal(
            machine_id,
            obl,
            &goal,
            std::slice::from_ref(&goal),
            &[],
            &ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(1).unwrap(),
                proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                },
            },
        )
        .unwrap()
    };

    let valid_seal = make_seal(obligation, expected_goal.clone());
    let evidence =
        std::sync::Arc::new(EvidenceSeals::for_module(&module, vec![valid_seal.clone()]).unwrap());
    let mut encoded_bytes = Vec::new();
    let encoded = EncodedOperationEvidence::encode_into_bytes(
        std::sync::Arc::clone(&evidence),
        &mut encoded_bytes,
    )
    .unwrap();
    let module_identity = crate::terminal_psi_identity(&module).unwrap();
    assert!(encoded.validate_all(&module, module_identity).is_ok());
    // Repeat call reuses the recorded validation result.
    assert!(encoded.validate_all(&module, module_identity).is_ok());

    // Wrong module identity fails closed.
    let other_module = TerminalModule::for_entry(MachineId::new(99).unwrap());
    let other_identity = crate::terminal_psi_identity(&other_module).unwrap();
    assert_eq!(
        encoded.validate_all(&module, other_identity),
        Err(EvidenceSealValidationError::ModuleIdentityMismatch)
    );

    // Unowned seal fails closed.
    let unowned = make_seal(other_obligation, Proposition::Truth);
    assert_eq!(
        EvidenceSealValidator::validate_all_seals(&module, &[unowned], true),
        Err(EvidenceSealValidationError::UnownedSeal {
            machine: machine_id,
            obligation: other_obligation,
        })
    );

    // Duplicate seal fails closed.
    assert_eq!(
        EvidenceSealValidator::validate_all_seals(
            &module,
            &[valid_seal.clone(), valid_seal.clone()],
            true,
        ),
        Err(EvidenceSealValidationError::DuplicateSeal {
            machine: machine_id,
            obligation,
        })
    );

    // Goal mismatch fails closed.
    let wrong_goal = make_seal(
        obligation,
        Proposition::Equal(
            ScalarTerm::Value {
                id: left,
                scalar_type: u64_type,
            },
            ScalarTerm::Value {
                id: right,
                scalar_type: u64_type,
            },
        ),
    );
    assert!(matches!(
        EvidenceSealValidator::validate_all_seals(&module, &[wrong_goal], true),
        Err(EvidenceSealValidationError::SealMismatch { .. })
    ));
}
