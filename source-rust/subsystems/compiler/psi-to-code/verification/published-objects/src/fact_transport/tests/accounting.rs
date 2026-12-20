use super::*;

#[test]
fn fact_transport_denominators_conserved_across_all_violation_modes() {
    let (module, machine_id, _, _, _) = sample_terminal_module_with_contract();
    let upstream = ProvedValueRanges::from_machines(module.machines.iter());
    let empty = ProvedValueRanges::empty();

    // Dropping at Stage 02 (abstract_ranges = empty) MUST emit 1 violation per fact
    // attributed to stage00_to_stage02 (never 3x duplicated across Stage 02/04/06!).
    let stage02_drop =
        audit_proved_value_ranges_snapshot(&module, &[machine_id], &empty, &empty, &empty);
    assert!(!stage02_drop.is_clean(false));
    assert!(stage02_drop.denominators_conserved());
    assert_eq!(stage02_drop.entry_ranges_in, 3);
    assert_eq!(stage02_drop.entry_ranges_lost, 3);
    assert_eq!(stage02_drop.parameter_orders_in, 1);
    assert_eq!(stage02_drop.parameter_orders_lost, 1);
    assert_eq!(stage02_drop.violations.len(), 4);
    assert!(stage02_drop.violations.iter().all(|violation| matches!(
        violation,
        FactTransportViolation::UnexplainedLoss {
            stage_boundary: "stage00_to_stage02",
            ..
        }
    )));

    // Unknown MachineId must fail closed (not silently skipped) and conserve denominators.
    let unknown_machine = MachineId::new(999).unwrap();
    let unknown_report = audit_proved_value_ranges_snapshot(
        &module,
        &[unknown_machine],
        &upstream,
        &upstream,
        &upstream,
    );
    assert!(!unknown_report.is_clean(false));
    assert!(unknown_report.denominators_conserved());
    assert_eq!(unknown_report.silent_substitution_count(), 1);
}

#[test]
fn fact_transport_checks_the_accounting_even_without_a_violation_record() {
    let mut report = FactTransportAuditReport {
        entry_ranges_in: 1,
        ..Default::default()
    };
    assert!(!report.is_clean(false), "missing outcome");
    report.entry_ranges_preserved = 1;
    assert!(report.is_clean(true));
    report.unsupported_facts = 1;
    assert!(report.is_clean(false));
    assert!(!report.is_clean(true));
    report.unsupported_facts = 0;
    report.invalidated_reused = 1;
    assert!(!report.is_clean(false));
    report.invalidated_reused = 0;
    report.exact_tokens_in = 1;
    report.exact_tokens_commuted = 1;
    assert!(
        !report.is_clean(false),
        "commuted without any retained token"
    );
    report.exact_tokens_commuted = 0;
    report.provenance_obligations_retained = 1;
    assert!(
        !report.is_clean(true),
        "unrelated provenance hid a missing token"
    );
    report.provenance_obligations_retained = 0;
    report.parameter_orders_preserved = 1;
    assert!(!report.is_clean(true));
    report.parameter_orders_preserved = 0;
    report.sealed_index_orders_preserved = 1;
    assert!(!report.is_clean(true));
    report.sealed_index_orders_preserved = 0;
    report.entry_ranges_preserved = 2;
    assert!(!report.is_clean(true));
    report.entry_ranges_preserved = 1;
    report.exact_tokens_in = 0;
    report.entry_ranges_in = 2;
    report.exact_tokens_retained = 1;
    assert!(!report.is_clean(true));
    report.exact_tokens_retained = 0;
    report.entry_ranges_in = 1;
    report.exact_tokens_in = 1;
    report.exact_tokens_as_provenance = 1;
    assert!(report.is_clean(true));
    report.exact_tokens_as_provenance = 0;
    // A balanced total alone identifies neither the proof nor its barrier.
    for (discharged, invalidated) in [(1, 0), (0, 1)] {
        report.discharged_facts = discharged;
        report.invalidated_facts = invalidated;
        assert!(report.denominators_conserved());
        assert!(!report.is_clean(true), "unwitnessed disposition");
        assert!(report.is_clean(false));
        assert_eq!(report.supported_count(), 1);
        assert_eq!(report.unresolved_count(), 1);
    }
    report.inapplicable_facts = usize::MAX;
    assert!(!report.is_clean(false));
}

#[test]
fn fact_transport_provenance_default_mode_preserves_absent_in_unresolved_denominator() {
    let machine_id = MachineId::new(1).unwrap();
    let known_first = ObligationId::new(10).unwrap();
    let known_second = ObligationId::new(11).unwrap();

    let default_report = audit_selected_provenance_obligations(
        &[(machine_id, known_first), (machine_id, known_second)],
        &[(machine_id, known_first)],
        false,
    );
    assert!(default_report.is_clean(false));
    assert!(!default_report.is_clean(true));
    assert!(default_report.denominators_conserved());
    assert_eq!(default_report.provenance_obligations_in, 2);
    assert_eq!(default_report.provenance_obligations_retained, 1);
    assert_eq!(default_report.provenance_obligations_absent, 1);
    assert_eq!(default_report.unresolved_count(), 1);
    assert_eq!(default_report.total_facts_in(), 2);
}

#[test]
fn fact_transport_provenance_obligations_reject_forged_and_report_all_denominators() {
    let machine_id = MachineId::new(1).unwrap();
    let known_first = ObligationId::new(10).unwrap();
    let known_second = ObligationId::new(11).unwrap();
    let forged_obligation = ObligationId::new(99).unwrap();

    let retained_report = audit_selected_provenance_obligations(
        &[(machine_id, known_first), (machine_id, known_second)],
        &[(machine_id, known_first), (machine_id, known_second)],
        true,
    );
    assert!(retained_report.is_clean(true));
    assert!(retained_report.denominators_conserved());
    assert_eq!(retained_report.provenance_count(), 2);
    let line = retained_report.format_report_line("rust", "stage04_to_stage06", "unit_test");
    for required_key in [
        "supported=",
        "unsupported=",
        "unresolved=",
        "inapplicable=",
        "facts_in=",
        "preserved=",
        "translated=",
        "invalidated=",
        "discharged=",
        "provenance=",
        "unexplained_loss=",
        "avoidable_rediscovery=",
        "invalidated_reused=",
        "silent_substitution=",
    ] {
        assert!(
            line.contains(required_key),
            "report line missing key `{required_key}`: {line}"
        );
    }

    let forged_report = audit_selected_provenance_obligations(
        &[(machine_id, known_first)],
        &[(machine_id, forged_obligation)],
        false,
    );
    assert!(!forged_report.is_clean(false));
    assert!(forged_report.denominators_conserved());
    assert_eq!(forged_report.silent_substitution_count(), 1);

    let dropped_report = audit_selected_provenance_obligations(
        &[(machine_id, known_first), (machine_id, known_second)],
        &[(machine_id, known_first)],
        true,
    );
    assert!(!dropped_report.is_clean(true));
    assert!(dropped_report.denominators_conserved());
    assert_eq!(dropped_report.unexplained_loss_count(), 1);
    assert_eq!(dropped_report.unresolved_count(), 1);

    let first = (machine_id, known_first);
    let second = (machine_id, known_second);
    let forged = (machine_id, forged_obligation);
    let mixed = audit_selected_provenance_obligations(
        &[second, first, second],
        &[forged, second, forged],
        true,
    );
    assert!(mixed.denominators_conserved());
    assert_eq!(mixed.provenance_obligations_retained, 1);
    assert_eq!(mixed.provenance_obligations_absent, 1);
    assert_eq!(mixed.silent_substitution_count(), 1);
    assert_eq!(mixed.unexplained_loss_count(), 1);
}
