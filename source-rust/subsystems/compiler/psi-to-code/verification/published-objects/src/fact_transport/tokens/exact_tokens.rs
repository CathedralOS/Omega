use super::backed_facts::{BackedNonExactFact, verify_backed_non_exact_token};
use super::operands::{OperandDefinitions, equivalent_definitions};
use super::selected_tokens::{SelectedExactTokenRecord, restore_operands};
use super::{
    ExactArithmeticKind, ExactOperationTokenRecord, FactTransportAuditReport,
    FactTransportViolation, sort_by_key_if_needed,
};
use optimization_core::AcceptedObligationFactIdentity;
use semantic_vocabulary::{MachineId, ObligationId, ValueId};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OperandMatch {
    Exact,
    Commuted,
    Mismatch(&'static str),
}

pub(super) fn check_exact_operands(
    operator: ExactArithmeticKind,
    upstream_left: Option<ValueId>,
    upstream_right: Option<ValueId>,
    downstream_left: Option<ValueId>,
    downstream_right: Option<ValueId>,
) -> OperandMatch {
    match (
        upstream_left,
        upstream_right,
        downstream_left,
        downstream_right,
    ) {
        (Some(expected_left), Some(expected_right), Some(actual_left), Some(actual_right)) => {
            if actual_left == expected_left && actual_right == expected_right {
                OperandMatch::Exact
            } else if expected_left != expected_right
                && actual_left == expected_right
                && actual_right == expected_left
            {
                if operator.is_commutative() {
                    OperandMatch::Commuted
                } else {
                    OperandMatch::Mismatch("non-commutative operands swapped")
                }
            } else {
                OperandMatch::Mismatch("binary operands substituted")
            }
        }
        (Some(expected_left), None, Some(actual_left), None) => {
            if actual_left == expected_left {
                OperandMatch::Exact
            } else {
                OperandMatch::Mismatch("immediate left operand substituted")
            }
        }
        (Some(expected_left), Some(expected_right), Some(actual_left), None) => {
            if actual_left == expected_left {
                OperandMatch::Exact
            } else if operator.is_commutative() && actual_left == expected_right {
                if expected_left != expected_right {
                    OperandMatch::Commuted
                } else {
                    OperandMatch::Exact
                }
            } else {
                OperandMatch::Mismatch("folded/immediate left operand substituted")
            }
        }
        (Some(expected_left), Some(expected_right), None, Some(actual_right)) => {
            if actual_right == expected_right {
                OperandMatch::Exact
            } else if operator.is_commutative() && actual_right == expected_left {
                if expected_left != expected_right {
                    OperandMatch::Commuted
                } else {
                    OperandMatch::Exact
                }
            } else {
                OperandMatch::Mismatch("right operand substituted")
            }
        }
        (Some(_), None, Some(_), Some(_)) | (None, Some(_), Some(_), Some(_)) => {
            OperandMatch::Mismatch("immediate operand shape altered to binary")
        }
        // Only when downstream vregs carry no VirtualRegisterOrigin source_value
        // (for example, Stage 06 synthesized InstructionScratch operands):
        (_, _, None, None) | (None, None, _, _) => OperandMatch::Exact,
        _ => OperandMatch::Mismatch("operand identity mismatch"),
    }
}

pub(super) type ProofKey = (MachineId, ObligationId, [u8; 32]);

pub(super) fn proof_key(record: &ExactOperationTokenRecord) -> ProofKey {
    (
        record.machine,
        record.obligation,
        record.accepted_fact.bytes(),
    )
}

pub(super) fn audit_tokens_with_provenance(
    upstream_tokens: &[ExactOperationTokenRecord],
    downstream_tokens: &[ExactOperationTokenRecord],
    retained_proofs: &[ProofKey],
    definitions: &OperandDefinitions,
    integer_constants: &[(MachineId, ValueId, i128)],
    strict: bool,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();
    if upstream_tokens.is_empty() && downstream_tokens.is_empty() {
        return report;
    }

    let mut sorted_upstream: Vec<ExactOperationTokenRecord> = upstream_tokens.to_vec();
    sort_by_key_if_needed(&mut sorted_upstream, |record| {
        (
            record.machine,
            record.obligation,
            record.accepted_fact.bytes(),
        )
    });
    let mut retained_flags = vec![false; sorted_upstream.len()];
    let mut upstream_invalid = vec![false; sorted_upstream.len()];
    let zero_identity = AcceptedObligationFactIdentity::from_bytes([0u8; 32]);

    for (index, upstream) in sorted_upstream.iter().enumerate() {
        if upstream.accepted_fact == zero_identity {
            upstream_invalid[index] = true;
            report.exact_tokens_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: upstream.machine,
                    detail: format!(
                        "upstream zero accepted_fact digest on {:?} obligation {:?}",
                        upstream.operator, upstream.obligation
                    )
                    .into(),
                });
        }
    }

    let mut downstream_substituted = 0usize;
    for downstream in downstream_tokens {
        if downstream.accepted_fact == zero_identity {
            downstream_substituted += 1;
            report.exact_tokens_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: downstream.machine,
                    detail: format!(
                        "zero accepted_fact digest on {:?} obligation {:?}",
                        downstream.operator, downstream.obligation
                    )
                    .into(),
                });
            continue;
        }

        let search_key = (
            downstream.machine,
            downstream.obligation,
            downstream.accepted_fact.bytes(),
        );
        let start = sorted_upstream.partition_point(|record| {
            (
                record.machine,
                record.obligation,
                record.accepted_fact.bytes(),
            ) < search_key
        });
        let mut matched_index: Option<usize> = None;
        let mut commuted_match = false;
        let mut equivalent_match = false;
        let mut substitution_reason: Option<String> = None;

        let mut cursor = start;
        while cursor < sorted_upstream.len() {
            let candidate = &sorted_upstream[cursor];
            if (
                candidate.machine,
                candidate.obligation,
                candidate.accepted_fact.bytes(),
            ) != search_key
            {
                break;
            }
            if upstream_invalid[cursor] {
                cursor += 1;
                continue;
            }
            if candidate.operator != downstream.operator {
                substitution_reason = Some(format!(
                    "exact operator substituted from {:?} to {:?} for obligation {:?}",
                    candidate.operator, downstream.operator, downstream.obligation
                ));
                cursor += 1;
                continue;
            }
            let operand_outcome = check_exact_operands(
                candidate.operator,
                candidate.left_value,
                candidate.right_value,
                downstream.left_value,
                downstream.right_value,
            );
            let (operands_commuted, equivalent) = match operand_outcome {
                OperandMatch::Exact => (false, false),
                OperandMatch::Commuted => (true, false),
                OperandMatch::Mismatch(_)
                    if equivalent_definitions(
                        definitions,
                        integer_constants,
                        candidate,
                        downstream,
                    ) =>
                {
                    (false, true)
                }
                OperandMatch::Mismatch(reason) => {
                    substitution_reason = Some(format!(
                        "{reason} on {:?} for obligation {:?}: expected {:?} and {:?}, found {:?} and {:?}",
                        candidate.operator,
                        downstream.obligation,
                        candidate.left_value,
                        candidate.right_value,
                        downstream.left_value,
                        downstream.right_value
                    ));
                    cursor += 1;
                    continue;
                }
            };
            if !retained_flags[cursor] || matched_index.is_none() {
                matched_index = Some(cursor);
                commuted_match = operands_commuted;
                equivalent_match = equivalent;
                if !retained_flags[cursor] {
                    break;
                }
            }
            cursor += 1;
        }

        if let Some(index) = matched_index {
            if !retained_flags[index] {
                retained_flags[index] = true;
                if commuted_match {
                    report.exact_tokens_commuted += 1;
                } else if equivalent_match {
                    report.exact_tokens_equivalent_inputs += 1;
                }
            }
        } else {
            downstream_substituted += 1;
            report.exact_tokens_substituted += 1;
            let detail = substitution_reason.unwrap_or_else(|| {
                format!(
                    "downstream {:?} obligation {:?} carries an unbacked or forged accepted_fact digest",
                    downstream.operator, downstream.obligation
                )
            });
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: downstream.machine,
                    detail: detail.into(),
                });
        }
    }

    report.exact_tokens_retained = retained_flags.iter().filter(|retained| **retained).count();
    report.exact_tokens_in = sorted_upstream.len() + downstream_substituted;

    for (index, missing) in sorted_upstream.iter().enumerate() {
        if retained_flags[index] || upstream_invalid[index] {
            continue;
        }
        // Every upstream copy of a proof key must be backed by its own verified
        // site in `retained_proofs` (one accepted site cannot cover two copies,
        // while N distinct inlined sites carry N verified entries).
        let key = proof_key(missing);
        let proof_start = retained_proofs.partition_point(|candidate| *candidate < key);
        let proof_count = retained_proofs[proof_start..]
            .iter()
            .take_while(|candidate| **candidate == key)
            .count();
        let upstream_start = sorted_upstream.partition_point(|record| proof_key(record) < key);
        let upstream_count = sorted_upstream[upstream_start..]
            .iter()
            .take_while(|record| proof_key(record) == key)
            .count();
        if proof_count >= upstream_count && proof_count != 0 {
            report.exact_tokens_as_provenance += 1;
            continue;
        }
        report.exact_tokens_absent += 1;
        if strict {
            report
                    .violations
                    .push(FactTransportViolation::UnexplainedLoss {
                        stage_boundary: "stage04_to_stage06",
                        machine: missing.machine,
                        detail: format!(
                            "exact {:?} token for obligation {:?} absent after Stage 06 without recorded disposition",
                            missing.operator, missing.obligation
                        )
                        .into(),
                    });
        }
    }

    report
}

#[cfg(test)]
pub(super) fn reconcile_selected_exact_tokens(
    upstream_tokens: &[ExactOperationTokenRecord],
    backed_non_exact_facts: &[BackedNonExactFact],
    integer_constants: &[(MachineId, ValueId, i128)],
    selected_tokens: Vec<SelectedExactTokenRecord>,
    strict: bool,
) -> FactTransportAuditReport {
    reconcile_selected_tokens_with_provenance(
        upstream_tokens,
        &[],
        &OperandDefinitions::default(),
        backed_non_exact_facts,
        integer_constants,
        selected_tokens,
        strict,
    )
}

pub(super) fn reconcile_selected_tokens_with_provenance(
    upstream_tokens: &[ExactOperationTokenRecord],
    retained_proofs: &[ProofKey],
    definitions: &OperandDefinitions,
    backed_non_exact_facts: &[BackedNonExactFact],
    integer_constants: &[(MachineId, ValueId, i128)],
    selected_tokens: Vec<SelectedExactTokenRecord>,
    strict: bool,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();

    let mut indexed: Vec<_> = upstream_tokens.iter().collect();
    sort_by_key_if_needed(&mut indexed, |record| proof_key(record));

    let zero_identity = AcceptedObligationFactIdentity::from_bytes([0u8; 32]);
    let mut remaining_downstream = Vec::with_capacity(selected_tokens.len());
    for mut selected_token in selected_tokens {
        let key = (
            selected_token.record.machine,
            selected_token.record.obligation,
            selected_token.record.accepted_fact.bytes(),
        );
        let start = indexed.partition_point(|record| proof_key(record) < key);
        let end = start
            + indexed[start..]
                .iter()
                .take_while(|record| proof_key(record) == key)
                .count();
        let candidates = &indexed[start..end];
        if selected_token.record.accepted_fact != zero_identity && candidates.is_empty() {
            let backed_start = backed_non_exact_facts.partition_point(|entry| {
                (entry.machine, entry.obligation, entry.accepted_fact) < key
            });
            let mut backed_end = backed_start;
            while backed_end < backed_non_exact_facts.len()
                && (
                    backed_non_exact_facts[backed_end].machine,
                    backed_non_exact_facts[backed_end].obligation,
                    backed_non_exact_facts[backed_end].accepted_fact,
                ) == key
            {
                backed_end += 1;
            }
            if backed_start < backed_end {
                report.exact_tokens_in += 1;
                match verify_backed_non_exact_token(
                    &backed_non_exact_facts[backed_start..backed_end],
                    &selected_token.record,
                ) {
                    Ok(()) => {
                        report.exact_tokens_retained += 1;
                    }
                    Err(detail) => {
                        report.exact_tokens_substituted += 1;
                        report
                            .violations
                            .push(FactTransportViolation::SilentSubstitution {
                                stage_boundary: "stage04_to_stage06",
                                machine: selected_token.record.machine,
                                detail: detail.into(),
                            });
                    }
                }
                continue;
            }
        }
        if !candidates.is_empty() {
            let mut best_restored: Option<SelectedExactTokenRecord> = None;
            let mut best_rank = 0u8;
            for &source in candidates {
                let mut attempt = selected_token;
                if !restore_operands(source, &mut attempt, integer_constants) {
                    continue;
                }
                let rank = if attempt.record.operator != source.operator {
                    1
                } else {
                    match check_exact_operands(
                        source.operator,
                        source.left_value,
                        source.right_value,
                        attempt.record.left_value,
                        attempt.record.right_value,
                    ) {
                        OperandMatch::Exact => 4,
                        OperandMatch::Commuted => 3,
                        OperandMatch::Mismatch(_)
                            if equivalent_definitions(
                                definitions,
                                integer_constants,
                                source,
                                &attempt.record,
                            ) =>
                        {
                            2
                        }
                        OperandMatch::Mismatch(_) => 1,
                    }
                };
                if rank > best_rank {
                    best_rank = rank;
                    best_restored = Some(attempt);
                    if rank == 4 {
                        break;
                    }
                }
            }
            let Some(restored) = best_restored else {
                let source = candidates[0];
                report.exact_tokens_in += 1;
                report.exact_tokens_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary: "stage04_to_stage06",
                        machine: source.machine,
                        detail: format!(
                            "unverified operands on {:?} for {:?}: expected {:?} and {:?}, found {:?} and {:?}, literals {:?}",
                            source.operator, source.obligation, source.left_value, source.right_value,
                            selected_token.record.left_value, selected_token.record.right_value, selected_token.literals
                        )
                        .into(),
                    });
                continue;
            };
            selected_token = restored;
        }
        remaining_downstream.push(selected_token.record);
    }

    let token_report = audit_tokens_with_provenance(
        upstream_tokens,
        &remaining_downstream,
        retained_proofs,
        definitions,
        integer_constants,
        strict,
    );
    report.merge(&token_report);
    report
}
