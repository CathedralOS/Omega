use super::*;

#[test]
fn division_and_remainder_require_unambiguous_constant_operands() {
    let machine = MachineId::new(1).unwrap();
    let other_machine = MachineId::new(2).unwrap();
    let dividend = ValueId::new(1).unwrap();
    let divisor = ValueId::new(2).unwrap();
    for operator in [ExactArithmeticKind::Divide, ExactArithmeticKind::Remainder] {
        let original = ExactOperationTokenRecord {
            machine,
            operator,
            obligation: ObligationId::new(7).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([37; 32]),
            left_value: Some(dividend),
            right_value: Some(divisor),
        };
        let audit = |constants: &[(MachineId, ValueId, i128)], literal| {
            let selected = SelectedExactTokenRecord {
                record: ExactOperationTokenRecord {
                    right_value: None,
                    ..original
                },
                literals: [None, Some(literal)],
            };
            let report =
                reconcile_selected_exact_tokens(&[original], &[], constants, vec![selected], true);
            assert!(report.denominators_conserved());
            report
        };
        let valid = [
            (machine, dividend, 0),
            (machine, divisor, 1),
            (other_machine, divisor, 0),
        ];
        assert!(audit(&valid, 1).is_clean(true));
        // Neither another operand nor another machine can justify a zero divisor.
        assert!(!audit(&valid, 0).is_clean(true));
        assert!(!audit(&valid[2..], 0).is_clean(true));
        // Identical triples are deduplicated during collection. A remaining
        // collision means two distinct constants name the same source value.
        let conflicting = [(machine, divisor, 0), (machine, divisor, 1)];
        for literal in [0, 1] {
            let report = audit(&conflicting, literal);
            assert!(
                !report.is_clean(true),
                "{operator:?} accepted ambiguous {literal}"
            );
            assert_eq!(report.exact_tokens_substituted, 1);
        }
    }
}

#[test]
fn division_rejects_every_single_bit_change_to_selected_or_retained_facts() {
    let original = ExactOperationTokenRecord {
        machine: MachineId::new(7).unwrap(),
        operator: ExactArithmeticKind::Divide,
        obligation: ObligationId::new(3).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xA5; 32]),
        left_value: Some(ValueId::new(1).unwrap()),
        right_value: Some(ValueId::new(2).unwrap()),
    };
    let audit = |selected: Option<AcceptedObligationFactIdentity>, retained| {
        let selected = selected.map(|accepted_fact| {
            let mut payloads = selected_instructions::SelectedPayloads::default();
            let instruction = SelectedInstructionKind::ExactDivideU64 {
                obligation: original.obligation,
                accepted_fact: payloads.exact_facts.push(accepted_fact),
            };
            let (operator, obligation, accepted_fact, _, _) =
                extract_selected_exact_instruction(instruction).unwrap();
            SelectedExactTokenRecord {
                record: ExactOperationTokenRecord {
                    operator,
                    obligation,
                    accepted_fact: *payloads.exact_facts.get(accepted_fact).unwrap(),
                    ..original
                },
                literals: [None; 2],
            }
        });
        let report = reconcile_selected_tokens_with_provenance(
            &[original],
            &[(original.machine, original.obligation, retained)],
            &OperandDefinitions::default(),
            &[],
            &[],
            selected.into_iter().collect(),
            true,
        );
        assert!(report.denominators_conserved());
        report
    };

    let digest = original.accepted_fact.bytes();
    let selected = audit(Some(original.accepted_fact), digest);
    assert!(selected.is_clean(true));
    assert_eq!(selected.exact_tokens_retained, 1);
    let removed = audit(None, digest);
    assert!(removed.is_clean(true));
    assert_eq!(removed.exact_tokens_as_provenance, 1);

    for bit in 0..256 {
        let mut changed = digest;
        changed[bit / 8] ^= 1 << (bit % 8);
        // A valid retained site must not excuse a corrupted selected token.
        let forged = audit(
            Some(AcceptedObligationFactIdentity::from_bytes(changed)),
            digest,
        );
        assert!(!forged.is_clean(true), "selected bit {bit}");
        assert_eq!(forged.exact_tokens_substituted, 1);
        // When the operation disappears the site is the only evidence left.
        let missing = audit(None, changed);
        assert!(!missing.is_clean(true), "retained bit {bit}");
        assert_eq!(missing.exact_tokens_absent, 1);
        assert_eq!(missing.exact_tokens_as_provenance, 0);
    }
}

#[test]
fn exact_word_operations_preserve_signedness_when_recovering_results() {
    use SelectedInstructionKind::*;
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
    let machine = MachineId::new(1).unwrap();
    let obligation = ObligationId::new(2).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([17; 32]);
    let mut payloads = selected_instructions::SelectedPayloads::default();
    let handle = payloads.exact_facts.push(accepted_fact);
    for (operator, signed, unsigned) in [
        (
            ExactArithmeticKind::Divide,
            ExactDivideI64 {
                obligation,
                accepted_fact: handle,
            },
            ExactDivideU64 {
                obligation,
                accepted_fact: handle,
            },
        ),
        (
            ExactArithmeticKind::Remainder,
            ExactRemainderI64 {
                obligation,
                accepted_fact: handle,
            },
            ExactRemainderU64 {
                obligation,
                accepted_fact: handle,
            },
        ),
        (
            ExactArithmeticKind::ShiftRight,
            ExactShiftRightI64 {
                obligation,
                accepted_fact: handle,
            },
            ExactShiftRightU64 {
                obligation,
                accepted_fact: handle,
            },
        ),
    ] {
        let check = |integer, kind, expected: bool| {
            let definition = ExactDefinition {
                operation: OperationId::new(1).unwrap(),
                value: ValueId::new(3).unwrap(),
                scalar_type: ClosedScalarType::Integer(integer),
                token: ExactOperationTokenRecord {
                    machine,
                    operator,
                    obligation,
                    accepted_fact,
                    left_value: ValueId::new(1),
                    right_value: ValueId::new(2),
                },
            };
            let recovered = temporary_exact_result(
                &payloads,
                &[&definition],
                machine,
                kind,
                definition.scalar_type.as_checking(),
            );
            assert_eq!(
                recovered,
                expected.then_some(definition.value),
                "{integer:?} {kind:?}"
            );
            let mut report = FactTransportAuditReport::default();
            let key = proof_key(&definition.token);
            let verdict = audit_selected_word(&[&definition], key, operator, kind, &mut report);
            assert_eq!(verdict.is_ok(), expected);
            assert_eq!(report.is_clean(false), expected);
            assert_eq!(report.is_clean(true), expected);
            assert_eq!(report.exact_tokens_substituted, usize::from(!expected));
            assert!(report.denominators_conserved());
        };
        for width in 1..=64 {
            let signed_type = ClosedIntegerType::new(IntegerSign::Signed, width).unwrap();
            let unsigned_type = ClosedIntegerType::new(IntegerSign::Unsigned, width).unwrap();
            check(signed_type, signed, true);
            check(signed_type, unsigned, false);
            check(unsigned_type, unsigned, true);
            // Every zero-extended input must have the same interpretation
            // in the signed word, including the largest possible value.
            let maximum = (1_u128 << width) - 1;
            check(unsigned_type, signed, i64::try_from(maximum).is_ok());
        }
        for invalid in [
            ClosedIntegerType::address(64).unwrap(),
            ClosedIntegerType::new(IntegerSign::Signed, 65).unwrap(),
            ClosedIntegerType::new(IntegerSign::Unsigned, 128).unwrap(),
        ] {
            check(invalid, signed, false);
            check(invalid, unsigned, false);
        }
    }
}

#[test]
fn exact_provenance_never_justifies_a_wrong_consumer_or_two_occurrences() {
    let original = ExactOperationTokenRecord {
        machine: MachineId::new(7).unwrap(),
        operator: ExactArithmeticKind::Subtract,
        obligation: ObligationId::new(3).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([9; 32]),
        left_value: Some(ValueId::new(1).unwrap()),
        right_value: Some(ValueId::new(2).unwrap()),
    };
    let proof = proof_key(&original);
    let report = audit_tokens_with_provenance(
        &[original],
        &[],
        &[proof],
        &OperandDefinitions::default(),
        &[],
        true,
    );
    assert!(report.is_clean(true));
    assert_eq!(report.exact_tokens_as_provenance, 1);
    assert_eq!(report.preserved_count(), 0);
    assert_eq!(report.discharged_count(), 0);
    assert_eq!(report.provenance_count(), 1);

    let forged = (proof.0, proof.1, [8; 32]);
    assert!(
        !audit_tokens_with_provenance(
            &[original],
            &[],
            &[forged],
            &OperandDefinitions::default(),
            &[],
            true
        )
        .is_clean(true)
    );
    assert!(
        !audit_tokens_with_provenance(
            &[original, original],
            &[original],
            &[proof],
            &OperandDefinitions::default(),
            &[],
            true
        )
        .is_clean(true)
    );
    let swapped = ExactOperationTokenRecord {
        left_value: original.right_value,
        right_value: original.left_value,
        ..original
    };
    let report = audit_tokens_with_provenance(
        &[original],
        &[swapped],
        &[proof],
        &OperandDefinitions::default(),
        &[],
        true,
    );
    assert!(!report.is_clean(true));
    assert_eq!(report.silent_substitution_count(), 1);
}

#[test]
fn fact_transport_exact_tokens_detect_substitution_commutation_and_strict_loss() {
    let machine_id = MachineId::new(1).unwrap();
    let left_value = ValueId::new(1).unwrap();
    let right_value = ValueId::new(2).unwrap();
    let add_token = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xAA; 32]),
        left_value: Some(left_value),
        right_value: Some(right_value),
    };
    let subtract_token = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Subtract,
        obligation: ObligationId::new(2).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xBB; 32]),
        left_value: Some(left_value),
        right_value: Some(right_value),
    };

    // 1. Commuted Add is valid translation; missing Subtract is unresolved in default mode,
    //    and fails with UnexplainedLoss in strict mode.
    let commuted_add = ExactOperationTokenRecord {
        left_value: Some(right_value),
        right_value: Some(left_value),
        ..add_token
    };
    let default_report =
        audit_exact_token_records(&[add_token, subtract_token], &[commuted_add], false);
    assert!(default_report.is_clean(false));
    assert!(default_report.denominators_conserved());
    assert_eq!(default_report.exact_tokens_in, 2);
    assert_eq!(default_report.exact_tokens_retained, 1);
    assert_eq!(default_report.exact_tokens_commuted, 1);
    assert_eq!(default_report.exact_tokens_absent, 1);
    assert_eq!(default_report.unresolved_count(), 1);

    let strict_report =
        audit_exact_token_records(&[add_token, subtract_token], &[commuted_add], true);
    assert!(!strict_report.is_clean(true));
    assert!(strict_report.denominators_conserved());
    assert_eq!(strict_report.unexplained_loss_count(), 1);

    // 2. Swapped non-commutative Subtract operands MUST be rejected as SilentSubstitution.
    let swapped_subtract = ExactOperationTokenRecord {
        left_value: Some(right_value),
        right_value: Some(left_value),
        ..subtract_token
    };
    let swapped_report = audit_exact_token_records(&[subtract_token], &[swapped_subtract], false);
    assert!(!swapped_report.is_clean(false));
    assert!(swapped_report.denominators_conserved());
    assert_eq!(swapped_report.silent_substitution_count(), 1);

    // 3. Operator substitution (Subtract -> Add reusing same digest) MUST be rejected.
    let wrong_operator = ExactOperationTokenRecord {
        operator: ExactArithmeticKind::Add,
        ..subtract_token
    };
    let wrong_operator_report =
        audit_exact_token_records(&[subtract_token], &[wrong_operator], false);
    assert!(!wrong_operator_report.is_clean(false));
    assert!(wrong_operator_report.denominators_conserved());
    assert_eq!(wrong_operator_report.silent_substitution_count(), 1);

    // 4. Forged digest MUST be rejected.
    let forged = ExactOperationTokenRecord {
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xFF; 32]),
        ..subtract_token
    };
    let forged_report = audit_exact_token_records(&[subtract_token], &[forged], false);
    assert!(!forged_report.is_clean(false));
    assert!(forged_report.denominators_conserved());
    assert_eq!(forged_report.silent_substitution_count(), 1);
}

#[test]
fn fact_transport_mut2_exact_token_operand_substitutions_and_upstream_zero_rejected() {
    let machine_id = MachineId::new(1).unwrap();
    let left_value = ValueId::new(1).unwrap();
    let right_value = ValueId::new(2).unwrap();
    let foreign_left = ValueId::new(99).unwrap();
    let foreign_right = ValueId::new(100).unwrap();

    let make_token = |operator, left, right, byte| ExactOperationTokenRecord {
        machine: machine_id,
        operator,
        obligation: ObligationId::new(7).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([byte; 32]),
        left_value: left,
        right_value: right,
    };

    // 1. Arbitrary operand substitutions on Subtract: (v1, v2) -> (v99, v100), (v1, v1), (v1, v99).
    let subtract_base = make_token(
        ExactArithmeticKind::Subtract,
        Some(left_value),
        Some(right_value),
        0x31,
    );
    for (bad_left, bad_right) in [
        (Some(foreign_left), Some(foreign_right)),
        (Some(left_value), Some(left_value)),
        (Some(left_value), Some(foreign_left)),
    ] {
        let mutated = ExactOperationTokenRecord {
            left_value: bad_left,
            right_value: bad_right,
            ..subtract_base
        };
        let report = audit_exact_token_records(&[subtract_base], &[mutated], false);
        assert!(!report.is_clean(false));
        assert!(report.denominators_conserved());
        assert_eq!(report.silent_substitution_count(), 1);
    }

    // 2. Arbitrary operand substitution on Add rejected, while commutation passes.
    let add_base = make_token(
        ExactArithmeticKind::Add,
        Some(left_value),
        Some(right_value),
        0x32,
    );
    let add_forged_operands = ExactOperationTokenRecord {
        left_value: Some(foreign_left),
        right_value: Some(foreign_right),
        ..add_base
    };
    let add_bad_report = audit_exact_token_records(&[add_base], &[add_forged_operands], false);
    assert!(!add_bad_report.is_clean(false));
    assert!(add_bad_report.denominators_conserved());
    assert_eq!(add_bad_report.silent_substitution_count(), 1);

    // 3. Immediate operand substitution (Some(v1), None) -> (Some(v99), None) rejected.
    let immediate_base = make_token(ExactArithmeticKind::Add, Some(left_value), None, 0x33);
    let immediate_bad = ExactOperationTokenRecord {
        left_value: Some(foreign_left),
        right_value: None,
        ..immediate_base
    };
    let immediate_report = audit_exact_token_records(&[immediate_base], &[immediate_bad], false);
    assert!(!immediate_report.is_clean(false));
    assert!(immediate_report.denominators_conserved());
    assert_eq!(immediate_report.silent_substitution_count(), 1);

    // 4. Folded immediate Subtract (v1, v2) -> (v2, None) rejected; folded Add (v1, v2) -> (v2, None) commuted.
    let folded_subtract_bad = ExactOperationTokenRecord {
        left_value: Some(right_value),
        right_value: None,
        ..subtract_base
    };
    let folded_sub_report =
        audit_exact_token_records(&[subtract_base], &[folded_subtract_bad], false);
    assert!(!folded_sub_report.is_clean(false));
    assert!(folded_sub_report.denominators_conserved());
    assert_eq!(folded_sub_report.silent_substitution_count(), 1);

    let folded_add_commuted = ExactOperationTokenRecord {
        left_value: Some(right_value),
        right_value: None,
        ..add_base
    };
    let folded_add_report = audit_exact_token_records(&[add_base], &[folded_add_commuted], true);
    assert!(folded_add_report.is_clean(true));
    assert!(folded_add_report.denominators_conserved());
    assert_eq!(folded_add_report.exact_tokens_commuted, 1);

    // 5. All non-commutative operators (Divide, Remainder, ShiftLeft, ShiftRight) reject swaps.
    for operator in [
        ExactArithmeticKind::Divide,
        ExactArithmeticKind::Remainder,
        ExactArithmeticKind::ShiftLeft,
        ExactArithmeticKind::ShiftRight,
    ] {
        let base = make_token(operator, Some(left_value), Some(right_value), 0x34);
        let swapped = ExactOperationTokenRecord {
            left_value: Some(right_value),
            right_value: Some(left_value),
            ..base
        };
        let report = audit_exact_token_records(&[base], &[swapped], false);
        assert!(!report.is_clean(false), "{operator:?} swap must fail");
        assert!(report.denominators_conserved());
        assert_eq!(report.silent_substitution_count(), 1);
    }

    // 6. Upstream zero_identity digest MUST be rejected as SilentSubstitution.
    let upstream_zero = make_token(
        ExactArithmeticKind::Add,
        Some(left_value),
        Some(right_value),
        0x00,
    );
    let upstream_zero_report = audit_exact_token_records(&[upstream_zero], &[], false);
    assert!(!upstream_zero_report.is_clean(false));
    assert!(upstream_zero_report.denominators_conserved());
    assert_eq!(upstream_zero_report.silent_substitution_count(), 1);
    assert_eq!(upstream_zero_report.exact_tokens_substituted, 1);
}

#[test]
fn reconcile_selected_tokens_disambiguates_multiple_inlined_sites_with_same_proof_key() {
    let machine = MachineId::new(1).unwrap();
    let obligation = ObligationId::new(2).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([0x42; 32]);
    let v_left_a = ValueId::new(26).unwrap();
    let v_const_five = ValueId::new(25).unwrap();
    let v_left_b = ValueId::new(44).unwrap();
    let v_right_b = ValueId::new(42).unwrap();

    // Two inlined copies of the same callee Subtract operation share one ProofKey:
    // site A subtracts constant 5; site B subtracts a non-constant runtime operand.
    let site_a = ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Subtract,
        obligation,
        accepted_fact,
        left_value: Some(v_left_a),
        right_value: Some(v_const_five),
    };
    let site_b = ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Subtract,
        obligation,
        accepted_fact,
        left_value: Some(v_left_b),
        right_value: Some(v_right_b),
    };
    let constants = [(machine, v_const_five, 5)];

    let selected_a = SelectedExactTokenRecord {
        record: ExactOperationTokenRecord {
            right_value: None,
            ..site_a
        },
        literals: [None, Some(5)],
    };
    let selected_b = SelectedExactTokenRecord {
        record: site_b,
        literals: [None, None],
    };

    // Order [site_b, site_a] ensures single-hit binary_search_by_key would have picked site_b.
    let report = reconcile_selected_exact_tokens(
        &[site_b, site_a],
        &[],
        &constants,
        vec![selected_a, selected_b],
        true,
    );
    assert!(report.is_clean(true), "unexpected violations: {report:?}");
    assert!(report.denominators_conserved());
    assert_eq!(report.exact_tokens_retained, 2);

    // A forged literal (6 instead of 5) must still be rejected as SilentSubstitution.
    let forged_a = SelectedExactTokenRecord {
        record: ExactOperationTokenRecord {
            right_value: None,
            ..site_a
        },
        literals: [None, Some(6)],
    };
    let forged_report = reconcile_selected_exact_tokens(
        &[site_b, site_a],
        &[],
        &constants,
        vec![forged_a, selected_b],
        true,
    );
    assert!(!forged_report.is_clean(true));
    assert!(forged_report.denominators_conserved());
    assert_eq!(forged_report.silent_substitution_count(), 1);
}

#[test]
fn audit_selected_word_accepts_duplicate_inlined_definitions_with_same_type_and_rejects_mismatch() {
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
    let machine = MachineId::new(1).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([0x55; 32]);
    let mut payloads = selected_instructions::SelectedPayloads::default();
    let kind = SelectedInstructionKind::ExactDivideI64 {
        obligation,
        accepted_fact: payloads.exact_facts.push(accepted_fact),
    };
    let signed_i8 =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 8).unwrap());
    let unsigned_u64 =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let make_def = |operation_id, value_id, scalar_type| ExactDefinition {
        operation: OperationId::new(operation_id).unwrap(),
        value: ValueId::new(value_id).unwrap(),
        scalar_type,
        token: ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Divide,
            obligation,
            accepted_fact,
            left_value: ValueId::new(value_id + 10),
            right_value: ValueId::new(value_id + 20),
        },
    };

    let copy_a = make_def(1, 3, signed_i8);
    let copy_b = make_def(2, 4, signed_i8);
    let key = proof_key(&copy_a.token);

    let mut ok_report = FactTransportAuditReport::default();
    assert!(
        audit_selected_word(
            &[&copy_a, &copy_b],
            key,
            ExactArithmeticKind::Divide,
            kind,
            &mut ok_report,
        )
        .is_ok()
    );
    assert!(ok_report.is_clean(true));
    // Recovering a single temporary ValueId still requires a unique definition.
    assert_eq!(
        temporary_exact_result(
            &payloads,
            &[&copy_a, &copy_b],
            machine,
            kind,
            signed_i8.as_checking(),
        ),
        None
    );

    let conflicting = make_def(3, 5, unsigned_u64);
    let mut err_report = FactTransportAuditReport::default();
    assert!(
        audit_selected_word(
            &[&copy_a, &conflicting],
            key,
            ExactArithmeticKind::Divide,
            kind,
            &mut err_report,
        )
        .is_err()
    );
    assert_eq!(err_report.silent_substitution_count(), 1);
    assert!(err_report.denominators_conserved());
}
