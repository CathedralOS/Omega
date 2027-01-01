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

#[test]
fn inlined_exact_instruction_uses_enclosing_source_machine_namespace() {
    use legalized_operations::LegalizedOperationPlan;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionPlan, SelectedInstructionProvenance,
        SelectedOperand, SelectedProgramContracts, SelectedTerminator, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, ScalarType};
    use terminal_psi::TerminalModule;

    let placeholder = selected_instructions::test_support::placeholder_plan(1);
    let target = placeholder.target;
    let env = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.add_i64).unwrap().operands[0].class;

    let callee = MachineId::new(1).unwrap();
    let caller = MachineId::new(2).unwrap();
    let obligation = ObligationId::new(2).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([0x7A; 32]);
    let u32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

    let callee_left = ValueId::new(15).unwrap();
    let callee_right = ValueId::new(16).unwrap();
    let caller_left = ValueId::new(30).unwrap();
    let caller_const = ValueId::new(31).unwrap();
    let caller_result = ValueId::new(32).unwrap();

    let upstream_tokens = [
        ExactOperationTokenRecord {
            machine: callee,
            operator: ExactArithmeticKind::Multiply,
            obligation,
            accepted_fact,
            left_value: Some(callee_left),
            right_value: Some(callee_right),
        },
        ExactOperationTokenRecord {
            machine: caller,
            operator: ExactArithmeticKind::Multiply,
            obligation,
            accepted_fact,
            left_value: Some(caller_left),
            right_value: Some(caller_const),
        },
    ];
    let constants = [(caller, caller_const, 3303i128)];

    let build_plan = |immediate: i32| {
        let mut payloads = selected_instructions::SelectedPayloads::default();
        let fact_handle = payloads.exact_facts.push(accepted_fact);
        let mut inlined_provenance = SelectedInstructionProvenance::default();
        inlined_provenance.set_inlined_machine(callee);
        let v_arg = VirtualRegisterId(0);
        let v_res = VirtualRegisterId(1);
        let make_operand = |operand, virtual_register, access| SelectedOperand {
            operand,
            virtual_register,
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let make_vreg = |id, origin| VirtualRegister {
            id,
            scalar_type: u32_type,
            class: gpr,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let caller_fn = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                payloads,
                machine: caller,
                attachment: None,
                provenance: crate::fact_transport::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: vec![
                    make_vreg(
                        v_arg,
                        VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: caller_left,
                        },
                    ),
                    make_vreg(
                        v_res,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: caller_result,
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::ExactMultiplyI64Immediate {
                        immediate,
                        obligation,
                        accepted_fact: fact_handle,
                    },
                    constraint: keys.add_i64,
                    operands: vec![
                        make_operand(0, v_arg, RegisterOperandAccess::Use),
                        make_operand(1, v_res, RegisterOperandAccess::Def),
                    ]
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: inlined_provenance,
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: vec![make_operand(0, v_res, RegisterOperandAccess::Use)].into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };
        let selected_plan = SelectedInstructionPlan {
            contracts: std::sync::Arc::new(SelectedProgramContracts::default()),
            psi: placeholder.psi,
            work_schedule: placeholder.work_schedule,
            target,
            entry: caller,
            functions: vec![caller_fn].into(),
        };
        let legalized_plan = LegalizedOperationPlan {
            psi: placeholder.psi,
            work_schedule: placeholder.work_schedule,
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([0u8; 32]),
            target,
            profile: None,
            entry: caller,
            invariant_scalar_parameters: Default::default(),
            installation_operations: Vec::new(),
            scalar_slabs: Vec::new(),
            function_abis: std::sync::Arc::from([]),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            execution: None,
            proved_value_ranges: ProvedValueRanges::empty(),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
        };
        (
            TerminalModule::for_entry(caller),
            legalized_plan,
            selected_plan,
        )
    };

    // Positive twin: inlined ExactMultiplyI64Immediate(caller_left, 3303) inside `caller`
    // must match `caller`'s Stage 04 token and constant even though `inlined_machine` is `callee`
    // and `callee` also has a standalone upstream token with different ValueIds.
    let (module, legalized, selected) = build_plan(3303);
    let mut collect_report = FactTransportAuditReport::default();
    let collected = collect_selected_exact_tokens(
        &module,
        &legalized,
        &selected,
        &OperandDefinitions::default(),
        &constants,
        &mut collect_report,
    );
    assert!(collect_report.violations.is_empty());
    assert_eq!(collected.len(), 1);
    assert_eq!(collected[0].record.machine, caller);

    let report_with_both = reconcile_selected_exact_tokens(
        &upstream_tokens,
        &[],
        &constants,
        collected.clone(),
        false,
    );
    assert!(
        report_with_both.is_clean(false),
        "unexpected violations: {report_with_both:?}"
    );
    assert!(report_with_both.denominators_conserved());
    assert_eq!(report_with_both.exact_tokens_retained, 1);

    let report =
        reconcile_selected_exact_tokens(&upstream_tokens[1..], &[], &constants, collected, true);
    assert!(report.is_clean(true), "unexpected violations: {report:?}");
    assert!(report.denominators_conserved());
    assert_eq!(report.exact_tokens_retained, 1);

    // Negative twin: forging the immediate to 3304 must still be rejected as SilentSubstitution.
    let (forged_module, forged_legalized, forged_selected) = build_plan(3304);
    let mut forged_collect_report = FactTransportAuditReport::default();
    let forged_collected = collect_selected_exact_tokens(
        &forged_module,
        &forged_legalized,
        &forged_selected,
        &OperandDefinitions::default(),
        &constants,
        &mut forged_collect_report,
    );
    let forged_report =
        reconcile_selected_exact_tokens(&upstream_tokens, &[], &constants, forged_collected, false);
    assert!(!forged_report.is_clean(false));
    assert!(forged_report.denominators_conserved());
    assert_eq!(forged_report.silent_substitution_count(), 1);
}

#[test]
fn widened_integer_constant_propagates_only_for_value_preserving_widenings() {
    use crate::fact_transport::legalized_tokens::lookup_integer_constant;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
    use legalized_operations::{
        LegalizedOperationPlan, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
        LegalizedScalarReturn, LegalizedScalarReturnValue, LegalizedScalarTerminator,
        LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerValue,
    };
    use terminal_psi::TerminalModule;

    let placeholder = selected_instructions::test_support::placeholder_plan(1);
    let machine = MachineId::new(1).unwrap();
    let block_id = BlockId::new(1).unwrap();
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let u16_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let i16_ty = ClosedIntegerType::new(IntegerSign::Signed, 16).unwrap();
    let u32_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();

    let v_const_u16 = ValueId::new(1).unwrap();
    let v_wide_u32 = ValueId::new(2).unwrap();
    let v_wide_u64 = ValueId::new(3).unwrap();
    let v_const_i16 = ValueId::new(4).unwrap();
    let v_invalid_u32 = ValueId::new(5).unwrap();

    let def = |value, int_ty, node| LegalizedValueDefinition {
        value,
        scalar_type: ClosedScalarType::Integer(int_ty),
        definition_site: ValueDefinitionSite::Node {
            block: block_id,
            node,
        },
    };
    let instructions = vec![
        LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: Some(def(v_const_u16, u16_ty, 1)),
            kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(3303)),
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        },
        LegalizedScalarInstruction {
            operation: OperationId::new(2).unwrap(),
            result: Some(def(v_wide_u32, u32_ty, 2)),
            kind: LegalizedScalarInstructionKind::IntegerWiden {
                operand: v_const_u16,
                source_type: u16_ty,
            },
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        },
        LegalizedScalarInstruction {
            operation: OperationId::new(3).unwrap(),
            result: Some(def(v_wide_u64, u64_ty, 3)),
            kind: LegalizedScalarInstructionKind::IntegerWiden {
                operand: v_wide_u32,
                source_type: u32_ty,
            },
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        },
        LegalizedScalarInstruction {
            operation: OperationId::new(4).unwrap(),
            result: Some(def(v_const_i16, i16_ty, 4)),
            kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-1)),
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        },
        // Non-value-preserving signed-to-unsigned widening must not propagate.
        LegalizedScalarInstruction {
            operation: OperationId::new(5).unwrap(),
            result: Some(def(v_invalid_u32, u32_ty, 5)),
            kind: LegalizedScalarInstructionKind::IntegerWiden {
                operand: v_const_i16,
                source_type: i16_ty,
            },
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        },
    ];
    let call_plan = calling_conventions::evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(ValueShape::integer(8, 8)),
        },
    )
    .unwrap();
    let fixture = crate::fact_transport::fixtures::FunctionFixture {
        machine,
        attachment: None,
        provenance: crate::fact_transport::TerminalPsiProvenance::default(),
        call_plan,
        entry_block: block_id,
        parameters: Vec::new(),
        blocks: vec![crate::fact_transport::fixtures::BlockFixture {
            id: block_id,
            parameters: Vec::new(),
            structural_parameters: Default::default(),
            instructions,
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                effect,
                value: LegalizedScalarReturnValue::Value {
                    value: v_wide_u64,
                    scalar_type: ClosedScalarType::Integer(u64_ty),
                },
                ownership: Vec::new().into(),
                work: Vec::new().into(),
            }),
        }],
        structural: None,
    };
    let legalized_plan = LegalizedOperationPlan {
        psi: placeholder.psi,
        work_schedule: placeholder.work_schedule,
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([0u8; 32]),
        target: placeholder.target,
        profile: None,
        entry: machine,
        invariant_scalar_parameters: Default::default(),
        installation_operations: Vec::new(),
        scalar_slabs: vec![crate::fact_transport::fixture_slab(fixture)],
        function_abis: std::sync::Arc::from([]),
        borrowed_storage_layouts: Default::default(),
        publication: Default::default(),
        execution: None,
        proved_value_ranges: ProvedValueRanges::empty(),
        place_facts: Default::default(),
        inlined_origins: Default::default(),
    };
    let module = TerminalModule::for_entry(machine);
    let constants = collect_integer_constants(&module, &legalized_plan, &[machine]);

    // Positive twins: chained value-preserving u16 -> u32 -> u64 widenings carry 3303.
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_const_u16),
        Some(3303)
    );
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_wide_u32),
        Some(3303)
    );
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_wide_u64),
        Some(3303)
    );

    // Negative twin: signed i16 -> unsigned u32 does not satisfy `can_widen_to` and fails closed.
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_const_i16),
        Some(-1)
    );
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_invalid_u32),
        None
    );
}

#[test]
fn algebraic_identity_propagation_tracks_exact_identities_and_rejects_non_identities() {
    use crate::fact_transport::legalized_tokens::lookup_integer_constant;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
    use legalized_operations::{
        LegalizedExactIntegerOperator, LegalizedOperationPlan, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerValue,
    };
    use terminal_psi::TerminalModule;

    let placeholder = selected_instructions::test_support::placeholder_plan(1);
    let machine = MachineId::new(1).unwrap();
    let block_id = BlockId::new(1).unwrap();
    let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let val = |raw| ValueId::new(raw).unwrap();
    let def = |value, node| LegalizedValueDefinition {
        value,
        scalar_type: ClosedScalarType::Integer(u64_ty),
        definition_site: ValueDefinitionSite::Node {
            block: block_id,
            node,
        },
    };
    let inst = |op, value, kind| LegalizedScalarInstruction {
        operation: OperationId::new(op).unwrap(),
        result: Some(def(value, op as u32)),
        kind,
        effect,
        ownership: Vec::new().into(),
        work: Vec::new().into(),
    };
    let fact = |marker| AcceptedObligationFactIdentity::from_bytes([marker; 32]);

    let v_x = val(1);
    let v_y = val(2);
    let v_zero = val(3);
    let v_one = val(4);
    let v_two = val(5);
    let v_max = val(6);
    let v_sub_zero = val(7); // x - 0 -> x
    let v_mul_zero = val(8); // x * 0 -> 0
    let v_add_mul_zero = val(9); // y + (x * 0) -> y (chained fixed-point)
    let v_mul_one = val(10); // x * 1 -> x
    let v_self_sub = val(11); // x - x -> 0
    let v_sub_one = val(12); // x - 1 (NOT identity)
    let v_zero_sub_x = val(13); // 0 - x (NOT identity)
    let v_mul_two = val(14); // x * 2 (NOT identity)
    let v_overflow_add = val(15); // u64::MAX + 1 (overflow must fail closed)

    let offset = val(34);
    let folded_base = val(35);
    let instructions = vec![
        inst(
            1,
            v_zero,
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0)),
        ),
        inst(
            2,
            v_one,
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
        ),
        inst(
            3,
            v_two,
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(2)),
        ),
        inst(
            4,
            v_max,
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(u128::from(u64::MAX))),
        ),
        inst(
            5,
            v_sub_zero,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Subtract,
                left: v_x,
                right: v_zero,
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: fact(1),
            },
        ),
        inst(
            6,
            v_mul_zero,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Multiply,
                left: v_x,
                right: v_zero,
                obligation: ObligationId::new(2).unwrap(),
                accepted_fact: fact(2),
            },
        ),
        inst(
            7,
            v_add_mul_zero,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Add,
                left: v_y,
                right: v_mul_zero,
                obligation: ObligationId::new(3).unwrap(),
                accepted_fact: fact(3),
            },
        ),
        inst(
            8,
            v_mul_one,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Multiply,
                left: v_x,
                right: v_one,
                obligation: ObligationId::new(4).unwrap(),
                accepted_fact: fact(4),
            },
        ),
        inst(
            9,
            v_self_sub,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Subtract,
                left: v_x,
                right: v_x,
                obligation: ObligationId::new(5).unwrap(),
                accepted_fact: fact(5),
            },
        ),
        inst(
            10,
            v_sub_one,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Subtract,
                left: v_x,
                right: v_one,
                obligation: ObligationId::new(6).unwrap(),
                accepted_fact: fact(6),
            },
        ),
        inst(
            11,
            v_zero_sub_x,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Subtract,
                left: v_zero,
                right: v_x,
                obligation: ObligationId::new(7).unwrap(),
                accepted_fact: fact(7),
            },
        ),
        inst(
            12,
            v_mul_two,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Multiply,
                left: v_x,
                right: v_two,
                obligation: ObligationId::new(8).unwrap(),
                accepted_fact: fact(8),
            },
        ),
        inst(
            13,
            v_overflow_add,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Add,
                left: v_max,
                right: v_one,
                obligation: ObligationId::new(9).unwrap(),
                accepted_fact: fact(9),
            },
        ),
        inst(
            16,
            offset,
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(32)),
        ),
        inst(
            17,
            folded_base,
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Add,
                left: v_zero,
                right: offset,
                obligation: ObligationId::new(17).unwrap(),
                accepted_fact: fact(17),
            },
        ),
    ];
    let call_plan = calling_conventions::evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(ValueShape::integer(8, 8)),
        },
    )
    .unwrap();
    let fixture = crate::fact_transport::fixtures::FunctionFixture {
        machine,
        attachment: None,
        provenance: crate::fact_transport::TerminalPsiProvenance::default(),
        call_plan,
        entry_block: block_id,
        parameters: Vec::new(),
        blocks: vec![crate::fact_transport::fixtures::BlockFixture {
            id: block_id,
            parameters: Vec::new(),
            structural_parameters: Default::default(),
            instructions,
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                effect,
                value: LegalizedScalarReturnValue::Value {
                    value: v_add_mul_zero,
                    scalar_type: ClosedScalarType::Integer(u64_ty),
                },
                ownership: Vec::new().into(),
                work: Vec::new().into(),
            }),
        }],
        structural: None,
    };
    let legalized_plan = LegalizedOperationPlan {
        psi: placeholder.psi,
        work_schedule: placeholder.work_schedule,
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([0u8; 32]),
        target: placeholder.target,
        profile: None,
        entry: machine,
        invariant_scalar_parameters: Default::default(),
        installation_operations: Vec::new(),
        scalar_slabs: vec![crate::fact_transport::fixture_slab(fixture)],
        function_abis: std::sync::Arc::from([]),
        borrowed_storage_layouts: Default::default(),
        publication: Default::default(),
        execution: None,
        proved_value_ranges: ProvedValueRanges::empty(),
        place_facts: Default::default(),
        inlined_origins: Default::default(),
    };
    let module = TerminalModule::for_entry(machine);
    let mut constants = collect_integer_constants(&module, &legalized_plan, &[machine]);
    let mut definitions = OperandDefinitions::default();
    propagate_algebraic_identities(
        &legalized_plan,
        &[machine],
        &mut constants,
        &mut definitions,
    );

    // Selection commutes (0 + 32) + bit_offset to bit_offset + 32.
    let folded_add = |variable, immediate| {
        let original = ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Add,
            obligation: ObligationId::new(18).unwrap(),
            accepted_fact: fact(18),
            left_value: Some(folded_base),
            right_value: Some(v_x),
        };
        let selected = SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                left_value: Some(variable),
                right_value: None,
                ..original
            },
            literals: [None, Some(immediate)],
        };
        reconcile_selected_tokens_with_provenance(
            &[original],
            &[],
            &definitions,
            &[],
            &constants,
            vec![selected],
            true,
        )
    };
    assert!(folded_add(v_x, 32).is_clean(true));
    for invalid in [folded_add(v_x, 33), folded_add(v_y, 32)] {
        assert_eq!(invalid.silent_substitution_count(), 1);
        assert!(invalid.denominators_conserved());
    }

    // Positive twins: sound identities forward and absorbing operations produce constant 0.
    let audit_sub = |upstream_left, downstream_left| {
        let upstream = ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Subtract,
            obligation: ObligationId::new(20).unwrap(),
            accepted_fact: fact(20),
            left_value: Some(upstream_left),
            right_value: Some(v_y),
        };
        let downstream = ExactOperationTokenRecord {
            left_value: Some(downstream_left),
            ..upstream
        };
        audit_tokens_with_provenance(
            &[upstream],
            &[downstream],
            &[],
            &definitions,
            &constants,
            true,
        )
    };
    assert!(audit_sub(v_sub_zero, v_x).is_clean(true));
    assert!(audit_sub(v_mul_one, v_x).is_clean(true));
    assert!(audit_sub(v_add_mul_zero, v_y).is_clean(true));
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_mul_zero),
        Some(0)
    );
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_self_sub),
        Some(0)
    );

    // Negative twins: non-identities and overflowing constant folds must fail closed.
    for non_identity in [v_sub_one, v_zero_sub_x, v_mul_two] {
        let report = audit_sub(non_identity, v_x);
        assert_eq!(report.silent_substitution_count(), 1, "{report:?}");
    }
    assert_eq!(
        lookup_integer_constant(&constants, machine, v_overflow_add),
        None
    );
}
