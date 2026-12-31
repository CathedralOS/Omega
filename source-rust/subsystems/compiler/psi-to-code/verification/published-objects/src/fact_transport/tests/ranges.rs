use super::*;

#[test]
fn fact_transport_positive_ranges_orders_and_seals_pass() {
    let (module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let mut ranges = ProvedValueRanges::from_machines(module.machines.iter());
    let seal = sealed_index_order_record(
        machine_id,
        OperationId::new(10).unwrap(),
        ObligationId::new(4).unwrap(),
        [0xAB; 32],
        index_parameter,
        length_parameter,
    );
    ranges.set_sealed_index_orders(vec![seal]);

    let report =
        audit_proved_value_ranges_snapshot(&module, &[machine_id], &ranges, &ranges, &ranges);

    assert!(
        report.is_clean(true),
        "unexpected violations: {:?}",
        report.violations
    );
    assert!(report.denominators_conserved());
    assert_eq!(report.machines_checked, 1);
    assert_eq!(report.entry_ranges_in, 3);
    assert_eq!(report.entry_ranges_preserved, 3);
    assert_eq!(report.parameter_orders_in, 1);
    assert_eq!(report.parameter_orders_preserved, 1);
    assert_eq!(report.sealed_index_orders_in, 1);
    assert_eq!(report.sealed_index_orders_preserved, 1);
}

#[test]
fn fact_transport_mut1_dropped_ranges_and_seals_are_rejected() {
    let (module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
    upstream.set_sealed_index_orders(vec![sealed_index_order_record(
        machine_id,
        OperationId::new(10).unwrap(),
        ObligationId::new(4).unwrap(),
        [0x11; 32],
        index_parameter,
        length_parameter,
    )]);

    let dropped = ProvedValueRanges::empty();
    let report =
        audit_proved_value_ranges_snapshot(&module, &[machine_id], &upstream, &upstream, &dropped);

    assert!(!report.is_clean(false));
    assert!(report.denominators_conserved());
    assert_eq!(report.entry_ranges_lost, 3);
    assert_eq!(report.parameter_orders_lost, 1);
    assert_eq!(report.sealed_index_orders_lost, 1);
    assert_eq!(report.unexplained_loss_count(), 5);
}

#[test]
fn fact_transport_mut2_tampered_seal_digest_or_operands_are_rejected() {
    let (module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
    upstream.set_sealed_index_orders(vec![sealed_index_order_record(
        machine_id,
        OperationId::new(10).unwrap(),
        ObligationId::new(4).unwrap(),
        [0x22; 32],
        index_parameter,
        length_parameter,
    )]);

    let mut tampered = ProvedValueRanges::from_machines(module.machines.iter());
    tampered.set_sealed_index_orders(vec![sealed_index_order_record(
        machine_id,
        OperationId::new(10).unwrap(),
        ObligationId::new(4).unwrap(),
        [0x99; 32],
        length_parameter,
        index_parameter,
    )]);

    let report =
        audit_proved_value_ranges_snapshot(&module, &[machine_id], &upstream, &upstream, &tampered);

    assert!(!report.is_clean(false));
    assert!(report.denominators_conserved());
    assert_eq!(report.sealed_index_orders_substituted, 1);
    assert_eq!(report.silent_substitution_count(), 1);
}

#[test]
fn fact_transport_mut4_widened_entry_range_is_rejected() {
    let (module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let upstream = ProvedValueRanges::from_machines(module.machines.iter());

    let widened_machine = MachineValueRanges {
        parameters: vec![
            // Widened upper bound from 100 -> 200 (invalid scope widening!).
            (index_parameter, ValueRange::new(0, 200).unwrap()),
            (
                length_parameter,
                ValueRange::new(0, i128::from(u64::MAX)).unwrap(),
            ),
        ],
        // Widened return range from [0, 100] -> [0, 500].
        return_range: Some(ValueRange::new(0, 500).unwrap()),
    };
    let widened = ProvedValueRanges::from_entries(vec![(machine_id, widened_machine)]);

    let report =
        audit_proved_value_ranges_snapshot(&module, &[machine_id], &upstream, &upstream, &widened);

    assert!(!report.is_clean(false));
    assert!(report.denominators_conserved());
    assert_eq!(report.entry_ranges_widened, 2);
    assert_eq!(report.invalid_scope_widening_count(), 2);
    assert_eq!(report.parameter_orders_lost, 1);
}

#[test]
fn fact_transport_mut4_over_narrowed_entry_and_return_ranges_are_rejected() {
    let (module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let upstream = ProvedValueRanges::from_machines(module.machines.iter());

    let over_narrowed_machine = MachineValueRanges {
        parameters: vec![
            // Unproved over-narrowing from [0, 100] -> [42, 42].
            (index_parameter, ValueRange::new(42, 42).unwrap()),
            (
                length_parameter,
                ValueRange::new(0, i128::from(u64::MAX)).unwrap(),
            ),
        ],
        // Unproved over-narrowing from [0, 100] -> [0, 0].
        return_range: Some(ValueRange::new(0, 0).unwrap()),
    };
    let over_narrowed = ProvedValueRanges::from_entries(vec![(machine_id, over_narrowed_machine)]);

    let report = audit_proved_value_ranges_snapshot(
        &module,
        &[machine_id],
        &upstream,
        &upstream,
        &over_narrowed,
    );

    assert!(!report.is_clean(false));
    assert!(report.denominators_conserved());
    assert_eq!(report.entry_ranges_substituted, 2);
    assert_eq!(report.silent_substitution_count(), 2);
    assert_eq!(report.parameter_orders_lost, 1);
}

#[test]
fn fact_transport_mut4_order_strengthening_empty_and_fabricated_orders_are_rejected() {
    // 1. Strengthening LESS_OR_EQUAL -> EQUAL and LESS_OR_EQUAL -> EMPTY(0).
    let (mut module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let index_term = ScalarTerm::Value {
        id: index_parameter,
        scalar_type: u64_scalar(),
    };
    let length_term = ScalarTerm::Value {
        id: length_parameter,
        scalar_type: u64_scalar(),
    };
    // Replace `index < length` with weaker `index <= length`.
    module.machines[0].contract.requires[1] =
        Proposition::LessOrEqual(index_term.clone(), length_term.clone());
    let upstream = ProvedValueRanges::from_machines(module.machines.iter());

    // Build downstream with strengthened `index == length`.
    let mut strengthened_module = module.clone();
    strengthened_module.machines[0].contract.requires[1] =
        Proposition::Equal(index_term.clone(), length_term.clone());
    let strengthened = ProvedValueRanges::from_machines(strengthened_module.machines.iter());
    let strengthened_report = audit_proved_value_ranges_snapshot(
        &module,
        &[machine_id],
        &upstream,
        &upstream,
        &strengthened,
    );
    assert!(!strengthened_report.is_clean(false));
    assert!(strengthened_report.denominators_conserved());
    assert_eq!(strengthened_report.parameter_orders_substituted, 1);
    assert_eq!(strengthened_report.silent_substitution_count(), 1);

    // Build downstream with contradictory empty bitmask ValueOrder(0) via `index < length && index == length`.
    let mut contradictory_module = module.clone();
    contradictory_module.machines[0]
        .contract
        .requires
        .push(Proposition::LessThan(
            index_term.clone(),
            length_term.clone(),
        ));
    contradictory_module.machines[0]
        .contract
        .requires
        .push(Proposition::Equal(index_term.clone(), length_term.clone()));
    let contradictory = ProvedValueRanges::from_machines(contradictory_module.machines.iter());
    assert_eq!(
        contradictory.parameter_order(machine_id, index_parameter, length_parameter),
        Some(ValueOrder::LESS.intersect(ValueOrder::EQUAL))
    );
    let empty_order_report = audit_proved_value_ranges_snapshot(
        &module,
        &[machine_id],
        &upstream,
        &upstream,
        &contradictory,
    );
    assert!(!empty_order_report.is_clean(false));
    assert!(empty_order_report.denominators_conserved());
    assert_eq!(empty_order_report.parameter_orders_substituted, 1);
    assert_eq!(empty_order_report.silent_substitution_count(), 1);

    // 2. Unconstrained parameter pair with fabricated downstream parameter_order.
    let mut unconstrained_module = module.clone();
    unconstrained_module.machines[0]
        .contract
        .requires
        .truncate(1);
    let clean_unconstrained =
        ProvedValueRanges::from_machines(unconstrained_module.machines.iter());
    let fabricated_order_report = audit_proved_value_ranges_snapshot(
        &unconstrained_module,
        &[machine_id],
        &clean_unconstrained,
        &clean_unconstrained,
        &upstream,
    );
    assert!(!fabricated_order_report.is_clean(false));
    assert!(fabricated_order_report.denominators_conserved());
    assert_eq!(fabricated_order_report.parameter_orders_in, 1);
    assert_eq!(fabricated_order_report.parameter_orders_substituted, 1);
    assert_eq!(fabricated_order_report.silent_substitution_count(), 1);
}

#[test]
fn fact_transport_mut2_coexisting_forged_and_duplicate_sealed_index_orders_rejected() {
    let (module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let valid_seal = sealed_index_order_record(
        machine_id,
        OperationId::new(10).unwrap(),
        ObligationId::new(4).unwrap(),
        [0x44; 32],
        index_parameter,
        length_parameter,
    );
    let forged_same_site = sealed_index_order_record(
        machine_id,
        OperationId::new(10).unwrap(),
        ObligationId::new(4).unwrap(),
        [0x99; 32],
        length_parameter,
        index_parameter,
    );

    let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
    upstream.set_sealed_index_orders(vec![valid_seal]);

    // 1. Coexisting forged seal at the exact same (machine, op, obligation) site: [S1] vs [S1, S_forged].
    let mut coexisting = ProvedValueRanges::from_machines(module.machines.iter());
    coexisting.set_sealed_index_orders(vec![valid_seal, forged_same_site]);
    let coexisting_report = audit_proved_value_ranges_snapshot(
        &module,
        &[machine_id],
        &upstream,
        &upstream,
        &coexisting,
    );
    assert!(!coexisting_report.is_clean(false));
    assert!(coexisting_report.denominators_conserved());
    assert_eq!(coexisting_report.sealed_index_orders_in, 2);
    assert_eq!(coexisting_report.sealed_index_orders_preserved, 1);
    assert_eq!(coexisting_report.sealed_index_orders_substituted, 1);
    assert_eq!(coexisting_report.silent_substitution_count(), 1);

    // 2. Duplicate seal: [S1] vs [S1, S1].
    let mut duplicated = ProvedValueRanges::from_machines(module.machines.iter());
    duplicated.set_sealed_index_orders(vec![valid_seal, valid_seal]);
    let duplicate_report = audit_proved_value_ranges_snapshot(
        &module,
        &[machine_id],
        &upstream,
        &upstream,
        &duplicated,
    );
    assert!(!duplicate_report.is_clean(false));
    assert!(duplicate_report.denominators_conserved());
    assert_eq!(duplicate_report.sealed_index_orders_in, 2);
    assert_eq!(duplicate_report.sealed_index_orders_preserved, 1);
    assert_eq!(duplicate_report.sealed_index_orders_substituted, 1);
    assert_eq!(duplicate_report.silent_substitution_count(), 1);
}

#[test]
fn fact_transport_stage00_to_stage02_dropped_psioevd_seal_is_rejected() {
    let (mut module, machine_id, index_parameter, length_parameter, _) =
        sample_terminal_module_with_contract();
    let operation_id = OperationId::new(10).unwrap();
    let obligation_id = ObligationId::new(4).unwrap();
    // Attach a ByteSequenceRead operation owning `obligation_id` so Stage 00 extraction finds it.
    module.machines[0].blocks[0].operations.push(Operation {
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        id: operation_id,
        result: terminal_psi::OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(4).unwrap(),
            scalar_type: u64_scalar(),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }),
        kind: OperationKind::ExactIntegerSubtract {
            left: length_parameter,
            right: index_parameter,
            obligation: obligation_id,
        },
    });
    let goal = Proposition::LessThan(
        ScalarTerm::Value {
            id: index_parameter,
            scalar_type: u64_scalar(),
        },
        ScalarTerm::Value {
            id: length_parameter,
            scalar_type: u64_scalar(),
        },
    );
    let stage00_seal = ObligationEvidenceSeal::from_unsealed_parts(
        machine_id,
        obligation_id,
        &goal,
        std::slice::from_ref(&goal),
        &[],
        &ProofEvidenceEnvelope {
            identity: semantic_vocabulary::EvidenceIdentity::new(obligation_id.get()).unwrap(),
            proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
            proof: terminal_psi::ProofNode {
                conclusion: goal.clone(),
                rule: terminal_psi::ProofRule::Assumption { index: 0 },
            },
        },
        [0x77; 32],
    )
    .unwrap();
    // Stage 02..06 have empty sealed_index_orders -> Stage 00 -> Stage 02 drop MUST be caught!
    let empty_seals_ranges = ProvedValueRanges::from_machines(module.machines.iter());
    let report = audit_proved_value_ranges_snapshot_with_evidence(
        &module,
        &[machine_id],
        &empty_seals_ranges,
        &empty_seals_ranges,
        &empty_seals_ranges,
        Some(&[stage00_seal]),
    );
    assert!(!report.is_clean(false));
    assert!(report.denominators_conserved());
    assert_eq!(report.sealed_index_orders_in, 1);
    assert_eq!(report.sealed_index_orders_lost, 1);
    assert_eq!(report.unexplained_loss_count(), 1);
    assert!(matches!(
        report.violations.first(),
        Some(FactTransportViolation::UnexplainedLoss {
            stage_boundary: "stage00_to_stage02",
            ..
        })
    ));
}
