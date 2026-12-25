use super::contracts::ExpectedMachineFacts;
use super::{FactTransportAuditReport, FactTransportViolation};
use operation_evidence::value_ranges::{ProvedValueRanges, ValueOrder, ValueRange};
use semantic_vocabulary::{MachineId, ValueId};
use terminal_psi::TerminalMachine;

#[derive(Clone, Copy, PartialEq, Eq)]
enum RangeOutcome {
    Preserved,
    Lost,
    Widened(ValueRange),
    OverNarrowed(ValueRange),
}

fn classify_range(expected: ValueRange, actual: Option<ValueRange>) -> RangeOutcome {
    match actual {
        None => RangeOutcome::Lost,
        Some(found) if found == expected => RangeOutcome::Preserved,
        Some(found) if found.min < expected.min || found.max > expected.max => {
            RangeOutcome::Widened(found)
        }
        Some(found) => RangeOutcome::OverNarrowed(found),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OrderOutcome {
    Preserved,
    Lost,
    Widened(ValueOrder),
    Strengthened(ValueOrder),
}

fn classify_order(expected: ValueOrder, actual: Option<ValueOrder>) -> OrderOutcome {
    match actual {
        None => OrderOutcome::Lost,
        Some(found) if found == expected => OrderOutcome::Preserved,
        Some(found) if found.intersect(expected) != found => OrderOutcome::Widened(found),
        Some(found) => OrderOutcome::Strengthened(found),
    }
}

pub(super) fn check_machine_ranges_across_stages(
    report: &mut FactTransportAuditReport,
    machine_id: MachineId,
    terminal_machine: &TerminalMachine,
    expected: &ExpectedMachineFacts,
    abstract_ranges: &ProvedValueRanges,
    legalized_ranges: &ProvedValueRanges,
    selected_ranges: &ProvedValueRanges,
) {
    let stages: [(&'static str, &ProvedValueRanges); 3] = [
        ("stage00_to_stage02", abstract_ranges),
        ("stage02_to_stage04", legalized_ranges),
        ("stage04_to_stage06", selected_ranges),
    ];

    // 1. Expected parameter ranges: attribute each failure once to its earliest failing boundary.
    for &(parameter_id, expected_range) in &expected.ranges.parameters {
        report.entry_ranges_in += 1;
        let mut preserved_across_all = true;
        for &(stage_boundary, stage_ranges) in &stages {
            let actual = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.parameter(parameter_id));
            match classify_range(expected_range, actual) {
                RangeOutcome::Preserved => {}
                RangeOutcome::Lost => {
                    preserved_across_all = false;
                    report.entry_ranges_lost += 1;
                    report
                        .violations
                        .push(FactTransportViolation::UnexplainedLoss {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter {:?} range [{}, {}] dropped",
                                parameter_id, expected_range.min, expected_range.max
                            )
                            .into(),
                        });
                    break;
                }
                RangeOutcome::Widened(actual_range) => {
                    preserved_across_all = false;
                    report.entry_ranges_widened += 1;
                    report
                        .violations
                        .push(FactTransportViolation::InvalidScopeWidening {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter {:?} range widened from [{}, {}] to [{}, {}]",
                                parameter_id,
                                expected_range.min,
                                expected_range.max,
                                actual_range.min,
                                actual_range.max
                            )
                            .into(),
                        });
                    break;
                }
                RangeOutcome::OverNarrowed(actual_range) => {
                    preserved_across_all = false;
                    report.entry_ranges_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter {:?} range unproved over-narrowing from [{}, {}] to [{}, {}]",
                                parameter_id,
                                expected_range.min,
                                expected_range.max,
                                actual_range.min,
                                actual_range.max
                            )
                            .into(),
                        });
                    break;
                }
            }
        }
        if preserved_across_all {
            report.entry_ranges_preserved += 1;
        }
    }

    // 2. Fabricated extra parameter ranges absent from Stage 00 contract.
    let mut fabricated_parameters: Vec<ValueId> = Vec::new();
    for &(_, stage_ranges) in &stages {
        if let Some(actual_machine) = stage_ranges.machine(machine_id) {
            for &(actual_parameter, _) in &actual_machine.parameters {
                if expected.ranges.parameter(actual_parameter).is_none() {
                    fabricated_parameters.push(actual_parameter);
                }
            }
        }
    }
    fabricated_parameters.sort_unstable();
    fabricated_parameters.dedup();
    for fabricated_parameter in fabricated_parameters {
        for &(stage_boundary, stage_ranges) in &stages {
            if let Some(fabricated_range) = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.parameter(fabricated_parameter))
            {
                report.entry_ranges_in += 1;
                report.entry_ranges_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary,
                        machine: machine_id,
                        detail: format!(
                            "fabricated parameter {:?} range [{}, {}] absent from MachineContract",
                            fabricated_parameter, fabricated_range.min, fabricated_range.max
                        )
                        .into(),
                    });
                break;
            }
        }
    }

    // 3. Expected or fabricated return range.
    if let Some(expected_return) = expected.ranges.return_range {
        report.entry_ranges_in += 1;
        let mut preserved_across_all = true;
        for &(stage_boundary, stage_ranges) in &stages {
            let actual = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.return_range);
            match classify_range(expected_return, actual) {
                RangeOutcome::Preserved => {}
                RangeOutcome::Lost => {
                    preserved_across_all = false;
                    report.entry_ranges_lost += 1;
                    report
                        .violations
                        .push(FactTransportViolation::UnexplainedLoss {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "return range [{}, {}] dropped",
                                expected_return.min, expected_return.max
                            )
                            .into(),
                        });
                    break;
                }
                RangeOutcome::Widened(actual_return) => {
                    preserved_across_all = false;
                    report.entry_ranges_widened += 1;
                    report
                        .violations
                        .push(FactTransportViolation::InvalidScopeWidening {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "return range widened from [{}, {}] to [{}, {}]",
                                expected_return.min,
                                expected_return.max,
                                actual_return.min,
                                actual_return.max
                            )
                            .into(),
                        });
                    break;
                }
                RangeOutcome::OverNarrowed(actual_return) => {
                    preserved_across_all = false;
                    report.entry_ranges_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "return range unproved over-narrowing from [{}, {}] to [{}, {}]",
                                expected_return.min,
                                expected_return.max,
                                actual_return.min,
                                actual_return.max
                            )
                            .into(),
                        });
                    break;
                }
            }
        }
        if preserved_across_all {
            report.entry_ranges_preserved += 1;
        }
    } else {
        for &(stage_boundary, stage_ranges) in &stages {
            if let Some(fabricated_return) = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.return_range)
            {
                report.entry_ranges_in += 1;
                report.entry_ranges_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary,
                        machine: machine_id,
                        detail: format!(
                            "fabricated return range [{}, {}] absent from MachineContract::ensures",
                            fabricated_return.min, fabricated_return.max
                        )
                        .into(),
                    });
                break;
            }
        }
    }

    // 4. Expected parameter orders: attribute each failure once to its earliest failing boundary.
    for &((left_parameter, right_parameter), expected_order) in &expected.orders {
        report.parameter_orders_in += 1;
        let mut preserved_across_all = true;
        for &(stage_boundary, stage_ranges) in &stages {
            let actual = stage_ranges.parameter_order(machine_id, left_parameter, right_parameter);
            match classify_order(expected_order, actual) {
                OrderOutcome::Preserved => {}
                OrderOutcome::Lost => {
                    preserved_across_all = false;
                    report.parameter_orders_lost += 1;
                    report
                        .violations
                        .push(FactTransportViolation::UnexplainedLoss {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter order ({:?}, {:?}) = {:?} dropped",
                                left_parameter, right_parameter, expected_order
                            )
                            .into(),
                        });
                    break;
                }
                OrderOutcome::Widened(actual_order) => {
                    preserved_across_all = false;
                    report.parameter_orders_widened += 1;
                    report
                        .violations
                        .push(FactTransportViolation::InvalidScopeWidening {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter order ({:?}, {:?}) widened from {:?} to {:?}",
                                left_parameter, right_parameter, expected_order, actual_order
                            )
                            .into(),
                        });
                    break;
                }
                OrderOutcome::Strengthened(actual_order) => {
                    preserved_across_all = false;
                    report.parameter_orders_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary,
                        machine: machine_id,
                        detail: format!(
                            "parameter order ({:?}, {:?}) unproved strengthening from {:?} to {:?}",
                            left_parameter, right_parameter, expected_order, actual_order
                        )
                        .into(),
                    });
                    break;
                }
            }
        }
        if preserved_across_all {
            report.parameter_orders_preserved += 1;
        }
    }

    // 5. Fabricated extra parameter orders on unconstrained parameter pairs.
    let mut all_parameter_ids: Vec<ValueId> = terminal_machine
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect();
    for &(_, stage_ranges) in &stages {
        if let Some(actual_machine) = stage_ranges.machine(machine_id) {
            all_parameter_ids.extend(actual_machine.parameters.iter().map(|(id, _)| *id));
        }
    }
    all_parameter_ids.sort_unstable();
    all_parameter_ids.dedup();

    for left_index in 0..all_parameter_ids.len() {
        for right_index in (left_index + 1)..all_parameter_ids.len() {
            let left_parameter = all_parameter_ids[left_index];
            let right_parameter = all_parameter_ids[right_index];
            if expected
                .orders
                .binary_search_by_key(&(left_parameter, right_parameter), |(pair, _)| *pair)
                .is_ok()
            {
                continue;
            }
            for &(stage_boundary, stage_ranges) in &stages {
                if let Some(fabricated_order) =
                    stage_ranges.parameter_order(machine_id, left_parameter, right_parameter)
                {
                    report.parameter_orders_in += 1;
                    report.parameter_orders_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "fabricated parameter order ({:?}, {:?}) = {:?} absent from MachineContract::requires",
                                left_parameter, right_parameter, fabricated_order
                            )
                            .into(),
                        });
                    break;
                }
            }
        }
    }
}
