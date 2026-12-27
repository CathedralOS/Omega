use super::{
    ExpectedStage00IndexSeal, FactTransportAuditReport, FactTransportViolation, sort_if_needed,
};
use operation_evidence::value_ranges::SealedIndexOrder;
use semantic_vocabulary::{
    IntegerSign, MachineId, ObligationId, OperationId, Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{
    ElementViewRegion, OperationKind, ReferenceStorageView, StructuralPathSegment, TerminalMachine,
};

#[derive(Clone, Copy)]
pub(super) struct Stage00IndexSealCandidate {
    pub(super) machine: MachineId,
    obligation: ObligationId,
    index: ValueId,
    length: ValueId,
}

pub(super) fn index_stage00_index_seals(
    evidence_seals: &[ObligationEvidenceSeal],
) -> Vec<Stage00IndexSealCandidate> {
    let mut candidates = Vec::new();
    for seal in evidence_seals {
        if seal.fingerprint == [0u8; 32] {
            continue;
        }
        let Ok(goal) = seal.goal() else {
            continue;
        };
        let Proposition::LessThan(
            ScalarTerm::Value {
                id: index,
                scalar_type: ScalarType::Integer(index_type),
            },
            ScalarTerm::Value {
                id: length,
                scalar_type: ScalarType::Integer(length_type),
            },
        ) = &goal
        else {
            continue;
        };
        if index == length
            || index_type != length_type
            || index_type.sign() != IntegerSign::Unsigned
            || index_type.is_address()
            || index_type.bits() != Some(64)
        {
            continue;
        }
        candidates.push(Stage00IndexSealCandidate {
            machine: seal.machine,
            obligation: seal.obligation,
            index: *index,
            length: *length,
        });
    }
    if candidates.len() > 1 && !candidates.is_sorted_by_key(|candidate| candidate.machine) {
        candidates.sort_by_key(|candidate| candidate.machine);
    }
    candidates
}

pub(super) fn extract_expected_stage00_index_seals(
    terminal_machine: &TerminalMachine,
    machine_seals: &[Stage00IndexSealCandidate],
) -> Vec<ExpectedStage00IndexSeal> {
    if machine_seals.is_empty() {
        return Vec::new();
    }
    let mut operation_obligations: Vec<(ObligationId, OperationId)> = Vec::new();
    let scalar_types: Vec<(ValueId, ScalarType)> = terminal_machine
        .scalar_values()
        .map(|declaration| (declaration.id, declaration.scalar_type))
        .collect();
    let value_types = terminal_semantics::SortedValueTypes::new(scalar_types);

    for operation in terminal_machine.operations() {
        if let Some(ref resolved_types) = value_types
            && let Ok(Some((obligation, _))) =
                terminal_semantics::operation_safety_goal(operation, resolved_types)
        {
            operation_obligations.push((obligation, operation.id));
        }
        for projection in operation.kind.structural_projections() {
            for (_, obligation) in projection
                .path
                .iter()
                .filter_map(StructuralPathSegment::runtime_index)
            {
                operation_obligations.push((obligation, operation.id));
            }
        }
        if let OperationKind::EstablishReference {
            storage:
                Some(ReferenceStorageView {
                    window_end: Some((_, obligation)),
                    ..
                }),
            ..
        } = &operation.kind
        {
            operation_obligations.push((*obligation, operation.id));
        }
        if let OperationKind::EstablishElementView {
            region:
                ElementViewRegion::WholeRepresentation { obligation, .. }
                | ElementViewRegion::RepresentationBytes { obligation, .. },
            ..
        } = &operation.kind
        {
            operation_obligations.push((*obligation, operation.id));
        }
        if let OperationKind::WriteOnlyPrimitiveStore {
            range_obligation: Some(obligation),
            ..
        } = &operation.kind
        {
            operation_obligations.push((*obligation, operation.id));
        }
    }
    sort_if_needed(&mut operation_obligations);
    operation_obligations.dedup();

    let mut expected = Vec::new();
    for seal in machine_seals {
        let start =
            operation_obligations.partition_point(|(obligation, _)| *obligation < seal.obligation);
        for &(obligation, operation) in &operation_obligations[start..] {
            if obligation != seal.obligation {
                break;
            }
            expected.push(ExpectedStage00IndexSeal {
                machine: terminal_machine.id,
                operation,
                obligation,
                index: seal.index,
                length: seal.length,
            });
        }
    }
    expected
}

pub(super) fn check_sealed_index_orders_across_stages(
    report: &mut FactTransportAuditReport,
    machine_id: MachineId,
    expected_stage00: Option<&[ExpectedStage00IndexSeal]>,
    abstract_seals: &[SealedIndexOrder],
    legalized_seals: &[SealedIndexOrder],
    selected_seals: &[SealedIndexOrder],
) {
    let zero_digest = [0u8; 32];
    let mut abstract_flagged_stage00 = vec![false; abstract_seals.len()];
    let mut legalized_matched = vec![false; legalized_seals.len()];
    let mut selected_matched = vec![false; selected_seals.len()];

    // Stage 00 -> Stage 02 cross-check when PSIOEVD\0 seals are provided.
    if let Some(stage00_seals) = expected_stage00 {
        let mut abstract_matched_by_stage00 = vec![false; abstract_seals.len()];
        for expected_seal in stage00_seals {
            if let Some(position) = abstract_seals.iter().enumerate().find_map(|(index, seal)| {
                (!abstract_matched_by_stage00[index]
                    && seal.machine == expected_seal.machine
                    && seal.operation == expected_seal.operation
                    && seal.obligation == expected_seal.obligation
                    && seal.index == expected_seal.index
                    && seal.length == expected_seal.length
                    && seal.accepted_fact != zero_digest)
                    .then_some(index)
            }) {
                abstract_matched_by_stage00[position] = true;
            } else if let Some(position) =
                abstract_seals.iter().enumerate().find_map(|(index, seal)| {
                    (!abstract_matched_by_stage00[index]
                        && seal.machine == expected_seal.machine
                        && seal.operation == expected_seal.operation
                        && seal.obligation == expected_seal.obligation)
                        .then_some(index)
                })
            {
                abstract_matched_by_stage00[position] = true;
                abstract_flagged_stage00[position] = true;
                report.sealed_index_orders_in += 1;
                report.sealed_index_orders_substituted += 1;
                let altered = &abstract_seals[position];
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary: "stage00_to_stage02",
                        machine: machine_id,
                        detail: format!(
                            "Stage 02 SealedIndexOrder altered from Stage 00 PSIOEVD at op {:?} obligation {:?}: expected ({:?} < {:?}), got ({:?} < {:?})",
                            expected_seal.operation,
                            expected_seal.obligation,
                            expected_seal.index,
                            expected_seal.length,
                            altered.index,
                            altered.length
                        )
                        .into(),
                    });
                consume_exact_copy(altered, legalized_seals, &mut legalized_matched);
                consume_exact_copy(altered, selected_seals, &mut selected_matched);
            } else {
                report.sealed_index_orders_in += 1;
                report.sealed_index_orders_lost += 1;
                report
                    .violations
                    .push(FactTransportViolation::UnexplainedLoss {
                        stage_boundary: "stage00_to_stage02",
                        machine: machine_id,
                        detail: format!(
                            "Stage 00 PSIOEVD index seal at op {:?} obligation {:?} ({:?} < {:?}) dropped before Stage 02",
                            expected_seal.operation,
                            expected_seal.obligation,
                            expected_seal.index,
                            expected_seal.length
                        )
                        .into(),
                    });
            }
        }

        // Any Stage 02 seal not backed by a Stage 00 expected seal is forged at Stage 00->02.
        for (index, seal) in abstract_seals.iter().enumerate() {
            if !abstract_matched_by_stage00[index] {
                abstract_flagged_stage00[index] = true;
                report.sealed_index_orders_in += 1;
                report.sealed_index_orders_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary: "stage00_to_stage02",
                        machine: machine_id,
                        detail: format!(
                            "forged Stage 02 SealedIndexOrder at op {:?} obligation {:?} absent from Stage 00 PSIOEVD",
                            seal.operation, seal.obligation
                        )
                        .into(),
                    });
                consume_exact_copy(seal, legalized_seals, &mut legalized_matched);
                consume_exact_copy(seal, selected_seals, &mut selected_matched);
            }
        }
    }

    // Stage 02 -> Stage 04 -> Stage 06 1-to-1 tracking for each valid Stage 02 seal.
    for (upstream_index, upstream) in abstract_seals.iter().enumerate() {
        if abstract_flagged_stage00[upstream_index] {
            continue;
        }
        report.sealed_index_orders_in += 1;

        if upstream.accepted_fact == zero_digest {
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "upstream SealedIndexOrder at op {:?} obligation {:?} carries zero digest",
                        upstream.operation, upstream.obligation
                    )
                    .into(),
                });
            consume_exact_copy(upstream, legalized_seals, &mut legalized_matched);
            consume_exact_copy(upstream, selected_seals, &mut selected_matched);
            continue;
        }

        let duplicate_upstream_site = abstract_seals[..upstream_index].iter().any(|prior| {
            prior.machine == upstream.machine
                && prior.operation == upstream.operation
                && prior.obligation == upstream.obligation
        });
        if duplicate_upstream_site {
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "duplicate upstream SealedIndexOrder at op {:?} obligation {:?}",
                        upstream.operation, upstream.obligation
                    )
                    .into(),
                });
            consume_exact_copy(upstream, legalized_seals, &mut legalized_matched);
            consume_exact_copy(upstream, selected_seals, &mut selected_matched);
            continue;
        }

        // Check Stage 02 -> Stage 04
        if let Some(legalized_pos) =
            find_unmatched_exact(upstream, legalized_seals, &legalized_matched)
        {
            legalized_matched[legalized_pos] = true;
        } else if let Some(altered_pos) =
            find_unmatched_same_site(upstream, legalized_seals, &legalized_matched)
        {
            legalized_matched[altered_pos] = true;
            let altered = &legalized_seals[altered_pos];
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder altered at op {:?} obligation {:?}: expected ({:?} < {:?}), got ({:?} < {:?})",
                        upstream.operation,
                        upstream.obligation,
                        upstream.index,
                        upstream.length,
                        altered.index,
                        altered.length
                    )
                    .into(),
                });
            consume_exact_copy(altered, selected_seals, &mut selected_matched);
            continue;
        } else {
            report.sealed_index_orders_lost += 1;
            report
                .violations
                .push(FactTransportViolation::UnexplainedLoss {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder at op {:?} obligation {:?} ({:?} < {:?}) dropped",
                        upstream.operation, upstream.obligation, upstream.index, upstream.length
                    )
                    .into(),
                });
            continue;
        }

        // Check Stage 04 -> Stage 06
        if let Some(selected_pos) =
            find_unmatched_exact(upstream, selected_seals, &selected_matched)
        {
            selected_matched[selected_pos] = true;
            report.sealed_index_orders_preserved += 1;
        } else if let Some(altered_pos) =
            find_unmatched_same_site(upstream, selected_seals, &selected_matched)
        {
            selected_matched[altered_pos] = true;
            let altered = &selected_seals[altered_pos];
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder altered at op {:?} obligation {:?}: expected ({:?} < {:?}), got ({:?} < {:?})",
                        upstream.operation,
                        upstream.obligation,
                        upstream.index,
                        upstream.length,
                        altered.index,
                        altered.length
                    )
                    .into(),
                });
        } else {
            report.sealed_index_orders_lost += 1;
            report
                .violations
                .push(FactTransportViolation::UnexplainedLoss {
                    stage_boundary: "stage04_to_stage06",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder at op {:?} obligation {:?} ({:?} < {:?}) dropped",
                        upstream.operation, upstream.obligation, upstream.index, upstream.length
                    )
                    .into(),
                });
        }
    }

    // Any unmatched legalized seal is zero-digest, duplicate, or forged at Stage 02 -> Stage 04.
    for (index, downstream) in legalized_seals.iter().enumerate() {
        if legalized_matched[index] {
            continue;
        }
        report.sealed_index_orders_in += 1;
        report.sealed_index_orders_substituted += 1;
        let detail = describe_unmatched_downstream_seal(downstream, abstract_seals, zero_digest);
        report
            .violations
            .push(FactTransportViolation::SilentSubstitution {
                stage_boundary: "stage02_to_stage04",
                machine: machine_id,
                detail: detail.into(),
            });
        consume_exact_copy(downstream, selected_seals, &mut selected_matched);
    }

    // Any unmatched selected seal is zero-digest, duplicate, or forged at Stage 04 -> Stage 06.
    for (index, downstream) in selected_seals.iter().enumerate() {
        if selected_matched[index] {
            continue;
        }
        report.sealed_index_orders_in += 1;
        report.sealed_index_orders_substituted += 1;
        let detail = describe_unmatched_downstream_seal(downstream, abstract_seals, zero_digest);
        report
            .violations
            .push(FactTransportViolation::SilentSubstitution {
                stage_boundary: "stage04_to_stage06",
                machine: machine_id,
                detail: detail.into(),
            });
    }
}

fn find_unmatched_exact(
    target: &SealedIndexOrder,
    seals: &[SealedIndexOrder],
    matched: &[bool],
) -> Option<usize> {
    seals
        .iter()
        .enumerate()
        .find_map(|(index, candidate)| (!matched[index] && candidate == target).then_some(index))
}

fn find_unmatched_same_site(
    target: &SealedIndexOrder,
    seals: &[SealedIndexOrder],
    matched: &[bool],
) -> Option<usize> {
    seals.iter().enumerate().find_map(|(index, candidate)| {
        (!matched[index]
            && candidate.machine == target.machine
            && candidate.operation == target.operation
            && candidate.obligation == target.obligation)
            .then_some(index)
    })
}

fn consume_exact_copy(target: &SealedIndexOrder, seals: &[SealedIndexOrder], matched: &mut [bool]) {
    if let Some(position) = find_unmatched_exact(target, seals, matched) {
        matched[position] = true;
    }
}

fn describe_unmatched_downstream_seal(
    downstream: &SealedIndexOrder,
    upstream_seals: &[SealedIndexOrder],
    zero_digest: [u8; 32],
) -> String {
    if downstream.accepted_fact == zero_digest {
        format!(
            "downstream SealedIndexOrder at op {:?} obligation {:?} carries zero digest",
            downstream.operation, downstream.obligation
        )
    } else if upstream_seals.contains(downstream) {
        format!(
            "duplicate downstream SealedIndexOrder at op {:?} obligation {:?}",
            downstream.operation, downstream.obligation
        )
    } else if upstream_seals.iter().any(|candidate| {
        candidate.machine == downstream.machine
            && candidate.operation == downstream.operation
            && candidate.obligation == downstream.obligation
    }) {
        format!(
            "coexisting forged downstream SealedIndexOrder at already-matched site op {:?} obligation {:?}",
            downstream.operation, downstream.obligation
        )
    } else {
        format!(
            "forged downstream SealedIndexOrder at op {:?} obligation {:?} with no upstream seal",
            downstream.operation, downstream.obligation
        )
    }
}
