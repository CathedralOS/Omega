use super::*;

#[test]
fn fact_transport_mut2_backed_non_exact_facts_enforce_operator_and_operands() {
    let machine_id = MachineId::new(1).unwrap();
    let dividend_value = ValueId::new(1).unwrap();
    let divisor_value = ValueId::new(2).unwrap();
    let divide_obligation = ObligationId::new(10).unwrap();
    let remainder_obligation = ObligationId::new(11).unwrap();
    let byte_read_obligation = ObligationId::new(12).unwrap();
    let subslice_obligation = ObligationId::new(13).unwrap();
    let element_view_obligation = ObligationId::new(14).unwrap();
    let divide_digest = [0xA1; 32];
    let remainder_digest = [0xA2; 32];
    let byte_read_digest = [0xA3; 32];
    let subslice_digest = [0xA4; 32];
    let element_view_digest = [0xA5; 32];

    let mut backed_facts = vec![
        BackedNonExactFact {
            machine: machine_id,
            obligation: divide_obligation,
            accepted_fact: divide_digest,
            kind: BackedNonExactKind::WrappingDivide {
                left_value: dividend_value,
                right_value: divisor_value,
            },
        },
        BackedNonExactFact {
            machine: machine_id,
            obligation: remainder_obligation,
            accepted_fact: remainder_digest,
            kind: BackedNonExactKind::WrappingRemainder {
                left_value: dividend_value,
                right_value: divisor_value,
            },
        },
        BackedNonExactFact {
            machine: machine_id,
            obligation: byte_read_obligation,
            accepted_fact: byte_read_digest,
            kind: BackedNonExactKind::StructuralAddOnly,
        },
        BackedNonExactFact {
            machine: machine_id,
            obligation: subslice_obligation,
            accepted_fact: subslice_digest,
            kind: BackedNonExactKind::StructuralAddOrSubtract,
        },
        BackedNonExactFact {
            machine: machine_id,
            obligation: element_view_obligation,
            accepted_fact: element_view_digest,
            kind: BackedNonExactKind::StructuralSubtractOrDivide,
        },
    ];
    backed_facts.sort_unstable();

    let make_selected = |operator, obligation, digest, left, right| SelectedExactTokenRecord {
        record: ExactOperationTokenRecord {
            machine: machine_id,
            operator,
            obligation,
            accepted_fact: AcceptedObligationFactIdentity::from_bytes(digest),
            left_value: left,
            right_value: right,
        },
        literals: [None, None],
    };

    // 1. Valid WrappingDivide(v1, v2) -> ExactDivideU64(v1, v2) passes cleanly.
    let valid_divide = make_selected(
        ExactArithmeticKind::Divide,
        divide_obligation,
        divide_digest,
        Some(dividend_value),
        Some(divisor_value),
    );
    let valid_divide_report =
        reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![valid_divide], true);
    assert!(valid_divide_report.is_clean(true));
    assert!(valid_divide_report.denominators_conserved());
    assert_eq!(valid_divide_report.exact_tokens_in, 1);
    assert_eq!(valid_divide_report.exact_tokens_retained, 1);

    // 2. Valid WrappingRemainder(v1, v2) -> ExactRemainderU64(v1, v2) passes cleanly.
    let valid_remainder = make_selected(
        ExactArithmeticKind::Remainder,
        remainder_obligation,
        remainder_digest,
        Some(dividend_value),
        Some(divisor_value),
    );
    let valid_remainder_report =
        reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![valid_remainder], true);
    assert!(valid_remainder_report.is_clean(true));
    assert!(valid_remainder_report.denominators_conserved());
    assert_eq!(valid_remainder_report.exact_tokens_retained, 1);

    // 3. Swapped non-commutative WrappingDivide(v1, v2) -> ExactDivideU64(v2, v1) MUST fail.
    let swapped_divide = make_selected(
        ExactArithmeticKind::Divide,
        divide_obligation,
        divide_digest,
        Some(divisor_value),
        Some(dividend_value),
    );
    let swapped_divide_report =
        reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![swapped_divide], false);
    assert!(!swapped_divide_report.is_clean(false));
    assert!(swapped_divide_report.denominators_conserved());
    assert_eq!(swapped_divide_report.exact_tokens_in, 1);
    assert_eq!(swapped_divide_report.exact_tokens_substituted, 1);
    assert_eq!(swapped_divide_report.silent_substitution_count(), 1);

    // 4. Swapped non-commutative WrappingRemainder(v1, v2) -> ExactRemainderU64(v2, v1) MUST fail.
    let swapped_remainder = make_selected(
        ExactArithmeticKind::Remainder,
        remainder_obligation,
        remainder_digest,
        Some(divisor_value),
        Some(dividend_value),
    );
    let swapped_remainder_report =
        reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![swapped_remainder], false);
    assert!(!swapped_remainder_report.is_clean(false));
    assert!(swapped_remainder_report.denominators_conserved());
    assert_eq!(swapped_remainder_report.silent_substitution_count(), 1);

    // 5. Operator substitution WrappingDivide -> ExactRemainderU64 / ExactSubtractI64 MUST fail.
    for bad_operator in [
        ExactArithmeticKind::Remainder,
        ExactArithmeticKind::Subtract,
    ] {
        let substituted_divide = make_selected(
            bad_operator,
            divide_obligation,
            divide_digest,
            Some(dividend_value),
            Some(divisor_value),
        );
        let bad_report = reconcile_selected_exact_tokens(
            &[],
            &backed_facts,
            &[],
            vec![substituted_divide],
            false,
        );
        assert!(
            !bad_report.is_clean(false),
            "WrappingDivide -> {bad_operator:?} must be rejected"
        );
        assert!(bad_report.denominators_conserved());
        assert_eq!(bad_report.silent_substitution_count(), 1);
    }

    // 6. Structural ByteSequenceRead allows Add, rejects Multiply/Divide/Subtract.
    let valid_byte_read = make_selected(
        ExactArithmeticKind::Add,
        byte_read_obligation,
        byte_read_digest,
        None,
        None,
    );
    let valid_byte_read_report =
        reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![valid_byte_read], true);
    assert!(valid_byte_read_report.is_clean(true));
    assert!(valid_byte_read_report.denominators_conserved());

    for disallowed_operator in [
        ExactArithmeticKind::Multiply,
        ExactArithmeticKind::Divide,
        ExactArithmeticKind::Subtract,
        ExactArithmeticKind::Remainder,
        ExactArithmeticKind::ShiftLeft,
        ExactArithmeticKind::ShiftRight,
    ] {
        let bad_byte_read = make_selected(
            disallowed_operator,
            byte_read_obligation,
            byte_read_digest,
            None,
            None,
        );
        let bad_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![bad_byte_read], false);
        assert!(
            !bad_report.is_clean(false),
            "ByteSequenceRead -> {disallowed_operator:?} must be rejected"
        );
        assert!(bad_report.denominators_conserved());
        assert_eq!(bad_report.silent_substitution_count(), 1);
    }

    // 7. Structural subslice allows Add|Subtract and rejects Multiply/Divide;
    //    EstablishElementView allows Subtract|Divide and rejects Multiply/Add.
    let valid_subslice = vec![
        make_selected(
            ExactArithmeticKind::Add,
            subslice_obligation,
            subslice_digest,
            None,
            None,
        ),
        make_selected(
            ExactArithmeticKind::Subtract,
            subslice_obligation,
            subslice_digest,
            None,
            None,
        ),
        make_selected(
            ExactArithmeticKind::Subtract,
            element_view_obligation,
            element_view_digest,
            None,
            None,
        ),
        make_selected(
            ExactArithmeticKind::Divide,
            element_view_obligation,
            element_view_digest,
            None,
            None,
        ),
    ];
    let valid_structural_report =
        reconcile_selected_exact_tokens(&[], &backed_facts, &[], valid_subslice, true);
    assert!(valid_structural_report.is_clean(true));
    assert!(valid_structural_report.denominators_conserved());
    assert_eq!(valid_structural_report.exact_tokens_retained, 4);

    for (bad_operator, obligation, digest) in [
        (
            ExactArithmeticKind::Multiply,
            subslice_obligation,
            subslice_digest,
        ),
        (
            ExactArithmeticKind::Divide,
            subslice_obligation,
            subslice_digest,
        ),
        (
            ExactArithmeticKind::Multiply,
            element_view_obligation,
            element_view_digest,
        ),
        (
            ExactArithmeticKind::Add,
            element_view_obligation,
            element_view_digest,
        ),
    ] {
        let bad_token = make_selected(bad_operator, obligation, digest, None, None);
        let bad_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![bad_token], false);
        assert!(!bad_report.is_clean(false));
        assert!(bad_report.denominators_conserved());
        assert_eq!(bad_report.silent_substitution_count(), 1);
    }
}

#[test]
fn fact_transport_mut2_negative_constant_immediate_flip_verifies_immediate_and_negation() {
    let machine_id = MachineId::new(1).unwrap();
    let operand_value = ValueId::new(1).unwrap();
    let negative_five_value = ValueId::new(2).unwrap();
    let add_obligation = ObligationId::new(20).unwrap();
    let subtract_obligation = ObligationId::new(21).unwrap();
    let add_digest = AcceptedObligationFactIdentity::from_bytes([0xB1; 32]);
    let mut payloads = selected_instructions::SelectedPayloads::default();
    let handle = payloads.exact_facts.push(add_digest);
    let subtract_digest = AcceptedObligationFactIdentity::from_bytes([0xB2; 32]);

    let upstream_add = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Add,
        obligation: add_obligation,
        accepted_fact: add_digest,
        left_value: Some(operand_value),
        right_value: Some(negative_five_value),
    };
    let upstream_subtract = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Subtract,
        obligation: subtract_obligation,
        accepted_fact: subtract_digest,
        left_value: Some(operand_value),
        right_value: Some(negative_five_value),
    };
    let negative_constants = vec![(machine_id, negative_five_value, -5i128)];

    // Verify SelectedInstructionKind extraction distinguishes immediate values from binary instructions.
    let extracted_positive_immediate =
        extract_selected_exact_instruction(SelectedInstructionKind::ExactSubtractI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::unsigned(5),
            obligation: add_obligation,
            accepted_fact: handle,
        })
        .expect("ExactSubtractI64Immediate must extract");
    assert_eq!(
        extracted_positive_immediate.0,
        ExactArithmeticKind::Subtract
    );
    assert!(extracted_positive_immediate.3);
    assert_eq!(extracted_positive_immediate.4, Some(5));

    let extracted_unnegated_immediate =
        extract_selected_exact_instruction(SelectedInstructionKind::ExactSubtractI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::signed(-5),
            obligation: add_obligation,
            accepted_fact: handle,
        })
        .expect("ExactSubtractI64Immediate signed must extract");
    assert_eq!(extracted_unnegated_immediate.4, Some(-5));

    let extracted_binary =
        extract_selected_exact_instruction(SelectedInstructionKind::ExactSubtractI64 {
            obligation: add_obligation,
            accepted_fact: handle,
        })
        .expect("ExactSubtractI64 must extract");
    assert!(!extracted_binary.3);
    assert_eq!(extracted_binary.4, None);

    // 1. Valid ExactAdd(v_x, -5) -> ExactSubtractI64Immediate(v_x, 5) passes cleanly.
    let valid_flip_sub = SelectedExactTokenRecord {
        record: ExactOperationTokenRecord {
            machine: machine_id,
            operator: ExactArithmeticKind::Subtract,
            obligation: add_obligation,
            accepted_fact: add_digest,
            left_value: Some(operand_value),
            right_value: None,
        },
        literals: [None, Some(5)],
    };
    let valid_sub_report = reconcile_selected_exact_tokens(
        &[upstream_add],
        &[],
        &negative_constants,
        vec![valid_flip_sub],
        true,
    );
    assert!(valid_sub_report.is_clean(true));
    assert!(valid_sub_report.denominators_conserved());
    assert_eq!(valid_sub_report.exact_tokens_retained, 1);

    // 2. Valid ExactSubtract(v_x, -5) -> ExactAddI64Immediate(v_x, 5) passes cleanly.
    let valid_flip_add = SelectedExactTokenRecord {
        record: ExactOperationTokenRecord {
            machine: machine_id,
            operator: ExactArithmeticKind::Add,
            obligation: subtract_obligation,
            accepted_fact: subtract_digest,
            left_value: Some(operand_value),
            right_value: None,
        },
        literals: [None, Some(5)],
    };
    let valid_add_report = reconcile_selected_exact_tokens(
        &[upstream_subtract],
        &[],
        &negative_constants,
        vec![valid_flip_add],
        true,
    );
    assert!(valid_add_report.is_clean(true));
    assert!(valid_add_report.denominators_conserved());
    assert_eq!(valid_add_report.exact_tokens_retained, 1);

    // 3. Unnegated ExactSubtractI64Immediate(v_x, -5) MUST be rejected as SilentSubstitution.
    let unnegated_flip = SelectedExactTokenRecord {
        literals: [None, Some(-5)],
        ..valid_flip_sub
    };
    let unnegated_report = reconcile_selected_exact_tokens(
        &[upstream_add],
        &[],
        &negative_constants,
        vec![unnegated_flip],
        false,
    );
    assert!(!unnegated_report.is_clean(false));
    assert!(unnegated_report.denominators_conserved());
    assert_eq!(unnegated_report.silent_substitution_count(), 1);

    // 4. Wrong immediate ExactSubtractI64Immediate(v_x, 999) MUST be rejected as SilentSubstitution.
    let wrong_immediate_flip = SelectedExactTokenRecord {
        literals: [None, Some(999)],
        ..valid_flip_sub
    };
    let wrong_immediate_report = reconcile_selected_exact_tokens(
        &[upstream_add],
        &[],
        &negative_constants,
        vec![wrong_immediate_flip],
        false,
    );
    assert!(!wrong_immediate_report.is_clean(false));
    assert!(wrong_immediate_report.denominators_conserved());
    assert_eq!(wrong_immediate_report.silent_substitution_count(), 1);

    // 5. Binary scratch ExactSubtractI64(v_x, scratch) with no recorded literal
    //    MUST be rejected as SilentSubstitution.
    let binary_scratch = SelectedExactTokenRecord {
        literals: [None, None],
        ..valid_flip_sub
    };
    let binary_scratch_report = reconcile_selected_exact_tokens(
        &[upstream_add],
        &[],
        &negative_constants,
        vec![binary_scratch],
        false,
    );
    assert!(!binary_scratch_report.is_clean(false));
    assert!(binary_scratch_report.denominators_conserved());
    assert_eq!(binary_scratch_report.silent_substitution_count(), 1);
}
