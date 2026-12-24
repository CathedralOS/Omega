// Fact-boundary ledger summarization, validation, and subject-coverage checks.

use super::*;

/// Computes the deterministic accounting summary for `ledger` (including
/// invalidated-reuse and silent-substitution counts derived from the
/// anti-escape-hatch rules).
pub fn summarize_boundary_ledger(ledger: &FactBoundaryLedger) -> FactBoundaryAccountingReport {
    analyze_boundary_ledger(ledger).0
}

/// Pure, deterministic anti-escape-hatch validator for a stage-boundary fact
/// ledger. Returns `Ok(report)` iff zero violations are found; otherwise returns
/// all detected violations in deterministic order.
pub fn validate_boundary_ledger(
    ledger: &FactBoundaryLedger,
) -> Result<FactBoundaryAccountingReport, Vec<FactTransportValidationError>> {
    let (report, errors) = analyze_boundary_ledger(ledger);
    if errors.is_empty() {
        Ok(report)
    } else {
        Err(errors)
    }
}

pub(super) fn analyze_boundary_ledger(
    ledger: &FactBoundaryLedger,
) -> (
    FactBoundaryAccountingReport,
    Vec<FactTransportValidationError>,
) {
    let mut errors = Vec::new();

    if ledger.boundary.violates_firewall_a() {
        errors.push(FactTransportValidationError::FirewallAViolation {
            boundary: ledger.boundary,
        });
    }
    if ledger.boundary.is_backward_transition() {
        errors.push(FactTransportValidationError::BackwardStageBoundary {
            boundary: ledger.boundary,
        });
    }
    if (ledger.inventoried_families_mask & !FactFamily::ALL_MASK) != 0 {
        errors.push(FactTransportValidationError::InvalidFamilyMask {
            mask: ledger.inventoried_families_mask,
        });
    }

    let mut preserved: u64 = 0;
    let mut translated: u64 = 0;
    let mut legitimately_invalidated: u64 = 0;
    let mut discharged: u64 = 0;
    let mut retained_as_provenance: u64 = 0;
    let mut unexplained_loss: u64 = 0;
    let mut invalidated_reused_count: u64 = 0;
    let mut silent_substitution_count: u64 = 0;
    let mut accounted_clean_mask: u16 = 0;
    let mut unexplained_family_mask: u16 = 0;

    for (fact_index, fact) in ledger.facts.iter().enumerate() {
        let expected_fact_id = fact_index as u32;
        if fact.fact_id != expected_fact_id {
            errors.push(FactTransportValidationError::MisalignedFactId {
                expected_fact_id,
                found_fact_id: fact.fact_id,
            });
        }

        if fact.origin_stage == FactOriginStage::PsiOptimize {
            errors.push(FactTransportValidationError::FirewallAViolation {
                boundary: StageBoundary::new(fact.origin_stage, ledger.boundary.to_stage),
            });
        } else if fact.origin_stage.stage_order() > ledger.boundary.to_stage.stage_order() {
            errors.push(FactTransportValidationError::BackwardStageBoundary {
                boundary: StageBoundary::new(fact.origin_stage, ledger.boundary.to_stage),
            });
        }

        validate_subject(ledger, fact.fact_id, fact.subject, &mut errors);

        if !fact.validity_scope.is_valid_coordinate() {
            errors.push(FactTransportValidationError::InvalidScopeCoordinate {
                fact_id: fact.fact_id,
                scope: fact.validity_scope,
            });
        }

        if !fact.evidence_kind.has_valid_witness() {
            errors.push(
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: fact.fact_id,
                    evidence_kind: fact.evidence_kind,
                },
            );
        }

        let is_target_lowering_legalization_translation = matches!(
            fact.disposition,
            BoundaryDisposition::Translated {
                proof_rule: TranslationBasis::TargetLoweringLegalization,
                ..
            }
        );
        if fact.evidence_kind.is_target_specific()
            && (fact.origin_stage.is_target_independent()
                || ledger.boundary.to_stage.is_target_independent())
        {
            errors.push(FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: fact.fact_id,
                origin_stage: fact.origin_stage,
                evidence_kind: fact.evidence_kind,
            });
        } else if fact.evidence_kind.is_target_specific()
            && ledger.boundary.from_stage.is_target_independent()
            && !is_target_lowering_legalization_translation
        {
            errors.push(FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: fact.fact_id,
                origin_stage: ledger.boundary.from_stage,
                evidence_kind: fact.evidence_kind,
            });
        }

        let active_subject = match fact.disposition {
            BoundaryDisposition::Translated { new_subject, .. } => new_subject,
            BoundaryDisposition::Preserved
            | BoundaryDisposition::LegitimatelyInvalidated { .. }
            | BoundaryDisposition::Discharged { .. }
            | BoundaryDisposition::RetainedAsProvenance { .. }
            | BoundaryDisposition::UnexplainedLoss => fact.subject,
        };
        let keeps_subject_alive = matches!(
            fact.disposition,
            BoundaryDisposition::Preserved
                | BoundaryDisposition::Translated { .. }
                | BoundaryDisposition::RetainedAsProvenance { .. }
        );

        let steps = match fact
            .transform_history
            .range_checked(ledger.transform_steps.len())
        {
            Some(range) => Some(&ledger.transform_steps[range]),
            None => {
                errors.push(FactTransportValidationError::InvalidTransformHistorySpan {
                    fact_id: fact.fact_id,
                    offset: fact.transform_history.offset,
                    count: fact.transform_history.count,
                    arena_length: ledger.transform_steps.len(),
                });
                None
            }
        };

        let mut checked_fact_subject_merge = false;

        if let Some(step_slice) = steps {
            for (step_offset, step) in step_slice.iter().enumerate() {
                let step_index = step_offset as u32;
                let is_final_step = step_offset + 1 == step_slice.len();
                if step.boundary.violates_firewall_a() {
                    errors.push(FactTransportValidationError::FirewallAViolation {
                        boundary: step.boundary,
                    });
                }
                if step.boundary.is_backward_transition() {
                    errors.push(FactTransportValidationError::BackwardStageBoundary {
                        boundary: step.boundary,
                    });
                }
                let maximum_step_to_stage =
                    if matches!(fact.disposition, BoundaryDisposition::Translated { .. }) {
                        ledger.boundary.to_stage
                    } else {
                        ledger.boundary.from_stage
                    };
                if step.boundary.to_stage.stage_order() > maximum_step_to_stage.stage_order() {
                    errors.push(FactTransportValidationError::BackwardStageBoundary {
                        boundary: StageBoundary::new(step.boundary.to_stage, maximum_step_to_stage),
                    });
                }
                match ledger.rule_names.get(step.rule_identifier as usize) {
                    None => errors.push(FactTransportValidationError::InvalidRuleIdentifier {
                        fact_id: fact.fact_id,
                        step_index,
                        rule_identifier: step.rule_identifier,
                        rule_table_length: ledger.rule_names.len(),
                    }),
                    Some(rule_name) if rule_name.trim().is_empty() => {
                        errors.push(FactTransportValidationError::EmptyRuleName {
                            fact_id: fact.fact_id,
                            step_index,
                            rule_identifier: step.rule_identifier,
                        });
                    }
                    Some(_) => {}
                }

                validate_subject(ledger, fact.fact_id, step.prior_subject, &mut errors);

                if !step.prior_scope.is_valid_coordinate() {
                    errors.push(FactTransportValidationError::InvalidScopeCoordinate {
                        fact_id: fact.fact_id,
                        scope: step.prior_scope,
                    });
                } else if step.prior_scope.widens_to(fact.validity_scope) {
                    errors.push(FactTransportValidationError::InvalidScopeWidening {
                        fact_id: fact.fact_id,
                        prior_scope: step.prior_scope,
                        widened_scope: fact.validity_scope,
                    });
                }

                if !step.prior_evidence.has_valid_witness() {
                    errors.push(
                        FactTransportValidationError::InvalidSupportingEvidenceWitness {
                            fact_id: fact.fact_id,
                            evidence_kind: step.prior_evidence,
                        },
                    );
                }

                if step.prior_evidence.is_target_specific()
                    && (step.boundary.from_stage.is_target_independent()
                        || step.boundary.to_stage.is_target_independent())
                {
                    errors.push(FactTransportValidationError::TargetSpecificEvidenceLeak {
                        fact_id: fact.fact_id,
                        origin_stage: step.boundary.from_stage,
                        evidence_kind: step.prior_evidence,
                    });
                }

                if step.translation_basis == TranslationBasis::TargetLoweringLegalization
                    && (step.boundary.to_stage.is_target_independent()
                        || ledger.boundary.to_stage.is_target_independent()
                        || matches!(fact.disposition, BoundaryDisposition::Preserved))
                {
                    errors.push(
                        FactTransportValidationError::InvalidTargetLoweringLegalization {
                            fact_id: fact.fact_id,
                            boundary: step.boundary,
                        },
                    );
                }

                if let Some(next_step) = step_slice.get(step_offset + 1) {
                    if step.boundary.to_stage.stage_order()
                        > next_step.boundary.from_stage.stage_order()
                    {
                        errors.push(FactTransportValidationError::BackwardStageBoundary {
                            boundary: StageBoundary::new(
                                step.boundary.to_stage,
                                next_step.boundary.from_stage,
                            ),
                        });
                    }
                    if step.prior_scope.is_valid_coordinate()
                        && next_step.prior_scope.is_valid_coordinate()
                        && step.prior_scope.widens_to(next_step.prior_scope)
                    {
                        errors.push(FactTransportValidationError::InvalidScopeWidening {
                            fact_id: fact.fact_id,
                            prior_scope: step.prior_scope,
                            widened_scope: next_step.prior_scope,
                        });
                    }
                    if step.prior_evidence != next_step.prior_evidence {
                        let allowed_step_legalization = step.translation_basis
                            == TranslationBasis::TargetLoweringLegalization
                            && step.prior_evidence.is_target_independent()
                            && next_step.prior_evidence.is_target_specific()
                            && next_step.prior_evidence.has_valid_witness()
                            && !step.boundary.to_stage.is_target_independent()
                            && !ledger.boundary.to_stage.is_target_independent()
                            && !matches!(fact.disposition, BoundaryDisposition::Preserved);
                        if !allowed_step_legalization {
                            silent_substitution_count = silent_substitution_count.saturating_add(1);
                            errors.push(FactTransportValidationError::SilentEvidenceSubstitution {
                                fact_id: fact.fact_id,
                                prior_evidence: step.prior_evidence,
                                current_evidence: next_step.prior_evidence,
                            });
                        }
                    }
                } else if step.prior_evidence != fact.evidence_kind {
                    let allowed_target_legalization = step.translation_basis
                        == TranslationBasis::TargetLoweringLegalization
                        && step.prior_evidence.is_target_independent()
                        && fact.evidence_kind.is_target_specific()
                        && fact.evidence_kind.has_valid_witness()
                        && !step.boundary.to_stage.is_target_independent()
                        && !ledger.boundary.to_stage.is_target_independent()
                        && matches!(
                            fact.disposition,
                            BoundaryDisposition::Translated {
                                proof_rule: TranslationBasis::TargetLoweringLegalization,
                                ..
                            }
                        );
                    if !allowed_target_legalization {
                        silent_substitution_count = silent_substitution_count.saturating_add(1);
                        errors.push(FactTransportValidationError::SilentEvidenceSubstitution {
                            fact_id: fact.fact_id,
                            prior_evidence: step.prior_evidence,
                            current_evidence: fact.evidence_kind,
                        });
                    }
                }

                if keeps_subject_alive {
                    let step_loses_subjects = if step.translation_basis
                        == TranslationBasis::ManyToOneCarrierMerge
                    {
                        if is_final_step && step.prior_subject == fact.subject {
                            checked_fact_subject_merge = true;
                        }
                        !many_to_one_preserves_leaves(ledger, step.prior_subject, active_subject)
                    } else if let FactSubjectIdentity::MultiSubject(prior_set) = step.prior_subject
                    {
                        !subject_covers_multi_set(ledger, active_subject, prior_set)
                    } else {
                        false
                    };
                    if step_loses_subjects {
                        silent_substitution_count = silent_substitution_count.saturating_add(1);
                        errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                            fact_id: fact.fact_id,
                            expected_subject: step.prior_subject,
                            observed_subject: active_subject,
                        });
                    } else if (matches!(fact.disposition, BoundaryDisposition::Preserved)
                        && step.prior_subject != fact.subject)
                        || (matches!(
                            fact.disposition,
                            BoundaryDisposition::RetainedAsProvenance { .. }
                        ) && !subject_covers_subject(ledger, fact.subject, step.prior_subject))
                    {
                        silent_substitution_count = silent_substitution_count.saturating_add(1);
                        errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                            fact_id: fact.fact_id,
                            expected_subject: step.prior_subject,
                            observed_subject: fact.subject,
                        });
                    }
                }
            }
        }

        match fact.disposition {
            BoundaryDisposition::Preserved => {
                preserved = preserved.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
            }
            BoundaryDisposition::Translated {
                new_subject,
                proof_rule,
            } => {
                translated = translated.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                validate_subject(ledger, fact.fact_id, new_subject, &mut errors);
                if proof_rule == TranslationBasis::TargetLoweringLegalization
                    && ledger.boundary.to_stage.is_target_independent()
                    && steps.is_none_or(<[FactTransformStep]>::is_empty)
                {
                    errors.push(
                        FactTransportValidationError::InvalidTargetLoweringLegalization {
                            fact_id: fact.fact_id,
                            boundary: ledger.boundary,
                        },
                    );
                }
                match steps.and_then(|step_slice| step_slice.last()) {
                    None => {
                        errors.push(FactTransportValidationError::MissingTranslationHistory {
                            fact_id: fact.fact_id,
                            proof_rule,
                        });
                    }
                    Some(final_step) => {
                        if final_step.boundary != ledger.boundary {
                            errors.push(
                                FactTransportValidationError::TranslationBoundaryMismatch {
                                    fact_id: fact.fact_id,
                                    expected_boundary: ledger.boundary,
                                    recorded_boundary: final_step.boundary,
                                },
                            );
                        }
                        if final_step.translation_basis != proof_rule {
                            errors.push(FactTransportValidationError::TranslationHistoryMismatch {
                                fact_id: fact.fact_id,
                                expected_basis: proof_rule,
                                recorded_basis: final_step.translation_basis,
                            });
                        }
                        if final_step.prior_subject != fact.subject {
                            silent_substitution_count = silent_substitution_count.saturating_add(1);
                            errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                                fact_id: fact.fact_id,
                                expected_subject: fact.subject,
                                observed_subject: final_step.prior_subject,
                            });
                        }
                    }
                }
                if proof_rule == TranslationBasis::ManyToOneCarrierMerge
                    && !checked_fact_subject_merge
                    && !many_to_one_preserves_leaves(ledger, fact.subject, new_subject)
                {
                    silent_substitution_count = silent_substitution_count.saturating_add(1);
                    errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                        fact_id: fact.fact_id,
                        expected_subject: fact.subject,
                        observed_subject: new_subject,
                    });
                }
            }
            BoundaryDisposition::LegitimatelyInvalidated {
                reason,
                barrier_site,
            } => {
                legitimately_invalidated = legitimately_invalidated.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                if barrier_site == UNASSIGNED_SITE_ID {
                    errors.push(FactTransportValidationError::MissingInvalidationBarrier {
                        fact_id: fact.fact_id,
                        reason,
                    });
                }
            }
            BoundaryDisposition::Discharged {
                reason,
                witness_site,
            } => {
                discharged = discharged.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                if witness_site == UNASSIGNED_SITE_ID {
                    errors.push(FactTransportValidationError::MissingDischargeWitness {
                        fact_id: fact.fact_id,
                        reason,
                    });
                }
            }
            BoundaryDisposition::RetainedAsProvenance { physical_carrier } => {
                retained_as_provenance = retained_as_provenance.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                if physical_carrier == UNASSIGNED_CARRIER_ID {
                    errors.push(FactTransportValidationError::MissingPhysicalCarrier {
                        fact_id: fact.fact_id,
                    });
                }
            }
            BoundaryDisposition::UnexplainedLoss => {
                unexplained_loss = unexplained_loss.saturating_add(1);
                unexplained_family_mask |= fact.fact_family.bit_mask();
                errors.push(FactTransportValidationError::UnexplainedFactLoss {
                    fact_id: fact.fact_id,
                    fact_family: fact.fact_family,
                });
            }
        }
    }

    for (use_offset, consumer_use) in ledger.consumer_uses.iter().enumerate() {
        let Some(fact) = ledger.facts.get(consumer_use.fact_id as usize) else {
            errors.push(FactTransportValidationError::InvalidConsumerFactReference {
                use_index: use_offset as u32,
                fact_id: consumer_use.fact_id,
                facts_length: ledger.facts.len(),
            });
            continue;
        };

        if consumer_use.use_site == UNASSIGNED_SITE_ID {
            errors.push(FactTransportValidationError::InvalidConsumerUseSite {
                use_index: use_offset as u32,
                fact_id: consumer_use.fact_id,
                use_site: consumer_use.use_site,
            });
        }

        if consumer_use.crossed_barrier_site != UNASSIGNED_SITE_ID {
            invalidated_reused_count = invalidated_reused_count.saturating_add(1);
            errors.push(FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: consumer_use.fact_id,
                barrier_site: consumer_use.crossed_barrier_site,
                use_site: consumer_use.use_site,
            });
        } else if let BoundaryDisposition::LegitimatelyInvalidated { barrier_site, .. } =
            fact.disposition
            && (barrier_site == UNASSIGNED_SITE_ID
                || consumer_use.use_site == UNASSIGNED_SITE_ID
                || consumer_use.use_site >= barrier_site)
        {
            invalidated_reused_count = invalidated_reused_count.saturating_add(1);
            errors.push(FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: consumer_use.fact_id,
                barrier_site,
                use_site: consumer_use.use_site,
            });
        }

        if let BoundaryDisposition::Discharged {
            reason: DischargeReason::ProvenDeadSiteEliminated,
            witness_site,
        } = fact.disposition
        {
            invalidated_reused_count = invalidated_reused_count.saturating_add(1);
            errors.push(FactTransportValidationError::DeadDischargedFactReused {
                fact_id: consumer_use.fact_id,
                witness_site,
                use_site: consumer_use.use_site,
            });
        }

        let active_subject = match fact.disposition {
            BoundaryDisposition::Translated { new_subject, .. } => new_subject,
            BoundaryDisposition::Preserved
            | BoundaryDisposition::LegitimatelyInvalidated { .. }
            | BoundaryDisposition::Discharged { .. }
            | BoundaryDisposition::RetainedAsProvenance { .. }
            | BoundaryDisposition::UnexplainedLoss => fact.subject,
        };
        if !consumer_subject_matches(ledger, active_subject, consumer_use.observed_subject) {
            silent_substitution_count = silent_substitution_count.saturating_add(1);
            errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                fact_id: consumer_use.fact_id,
                expected_subject: active_subject,
                observed_subject: consumer_use.observed_subject,
            });
        }

        if consumer_use.observed_evidence != fact.evidence_kind {
            silent_substitution_count = silent_substitution_count.saturating_add(1);
            errors.push(FactTransportValidationError::SilentEvidenceSubstitution {
                fact_id: consumer_use.fact_id,
                prior_evidence: fact.evidence_kind,
                current_evidence: consumer_use.observed_evidence,
            });
        }

        if !consumer_use.use_scope.is_valid_coordinate() {
            errors.push(FactTransportValidationError::InvalidScopeCoordinate {
                fact_id: consumer_use.fact_id,
                scope: consumer_use.use_scope,
            });
        } else if fact.validity_scope.widens_to(consumer_use.use_scope) {
            errors.push(FactTransportValidationError::InvalidScopeWidening {
                fact_id: consumer_use.fact_id,
                prior_scope: fact.validity_scope,
                widened_scope: consumer_use.use_scope,
            });
        }
    }

    let valid_inventoried_mask = ledger.inventoried_families_mask & FactFamily::ALL_MASK;
    let accounted_families_mask =
        (accounted_clean_mask & !unexplained_family_mask) & valid_inventoried_mask;
    let facts_in = ledger.facts.len() as u64;

    let report = FactBoundaryAccountingReport {
        compiler_implementation: ledger.compiler_implementation,
        boundary: ledger.boundary,
        machine_id: ledger.machine_id,
        inventoried_families_mask: valid_inventoried_mask,
        accounted_families_mask,
        inventoried_families_total: u64::from(valid_inventoried_mask.count_ones()),
        inventoried_families_accounted: u64::from(accounted_families_mask.count_ones()),
        facts_in,
        preserved,
        translated,
        legitimately_invalidated,
        discharged,
        retained_as_provenance,
        unexplained_loss,
        avoidable_rediscovery_count: ledger.avoidable_rediscovery_count,
        invalidated_reused_count,
        silent_substitution_count,
        denominators: ledger.denominators,
        telemetry: ledger.telemetry,
    };

    if (report.facts_in as u128) != report.exact_disposition_sum() {
        errors.push(FactTransportValidationError::DispositionCountMismatch {
            facts_in: report.facts_in,
            disposition_sum: report.disposition_sum(),
        });
    }

    (report, errors)
}

// Below 16 members, linear slice scans avoid heap allocation and hashing
// overhead; above 16 members, `members_subset_of` and `validate_subject` switch
// to a power-of-two open-addressed index table to avoid O(n^2) validation.
pub(super) const MULTI_SUBJECT_INLINE_THRESHOLD: usize = 16;

pub(super) fn subject_hash(subject: FactSubjectIdentity) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(subject) as usize
}

pub(super) fn members_subset_of(
    required_members: &[FactSubjectIdentity],
    candidate_members: &[FactSubjectIdentity],
) -> bool {
    if required_members.len() <= MULTI_SUBJECT_INLINE_THRESHOLD
        || candidate_members.len() <= MULTI_SUBJECT_INLINE_THRESHOLD
    {
        return required_members
            .iter()
            .all(|required_member| candidate_members.contains(required_member));
    }
    let capacity = candidate_members
        .len()
        .saturating_mul(2)
        .max(MULTI_SUBJECT_INLINE_THRESHOLD * 2)
        .next_power_of_two();
    let mask = capacity - 1;
    let mut candidate_slots = vec![None; capacity];
    for (member_index, &member) in candidate_members.iter().enumerate() {
        let mut slot_position = subject_hash(member) & mask;
        loop {
            match candidate_slots[slot_position] {
                Some(existing_index) if candidate_members[existing_index] == member => break,
                Some(_) => slot_position = (slot_position + 1) & mask,
                None => {
                    candidate_slots[slot_position] = Some(member_index);
                    break;
                }
            }
        }
    }
    required_members.iter().all(|&required_member| {
        let mut slot_position = subject_hash(required_member) & mask;
        while let Some(existing_index) = candidate_slots[slot_position] {
            if candidate_members[existing_index] == required_member {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
        false
    })
}

pub(super) fn validate_subject(
    ledger: &FactBoundaryLedger,
    fact_id: u32,
    subject: FactSubjectIdentity,
    errors: &mut Vec<FactTransportValidationError>,
) {
    match subject {
        FactSubjectIdentity::MultiSubject(subject_set) => {
            let Some(members) = ledger.subject_members_slice(subject_set) else {
                errors.push(FactTransportValidationError::InvalidMultiSubjectSet {
                    fact_id,
                    offset: subject_set.offset,
                    count: subject_set.count,
                    arena_length: ledger.subject_members.len(),
                });
                return;
            };
            if members.is_empty() {
                errors.push(FactTransportValidationError::InvalidMultiSubjectSet {
                    fact_id,
                    offset: subject_set.offset,
                    count: subject_set.count,
                    arena_length: ledger.subject_members.len(),
                });
                return;
            }
            let mut seen_slots = if members.len() > MULTI_SUBJECT_INLINE_THRESHOLD {
                let capacity = members
                    .len()
                    .saturating_mul(2)
                    .max(MULTI_SUBJECT_INLINE_THRESHOLD * 2)
                    .next_power_of_two();
                vec![None; capacity]
            } else {
                Vec::new()
            };
            for (member_offset, &member) in members.iter().enumerate() {
                if member.is_multi_subject() {
                    errors.push(FactTransportValidationError::NestedMultiSubjectSet {
                        fact_id,
                        member_index: member_offset as u32,
                    });
                    continue;
                }
                if !member.is_valid_coordinate() {
                    errors.push(FactTransportValidationError::InvalidSubjectCoordinate {
                        fact_id,
                        subject: member,
                    });
                }
                let is_duplicate = if seen_slots.is_empty() {
                    members[..member_offset].contains(&member)
                } else {
                    let mask = seen_slots.len() - 1;
                    let mut slot_position = subject_hash(member) & mask;
                    loop {
                        match seen_slots[slot_position] {
                            Some(existing_index) if members[existing_index] == member => {
                                break true;
                            }
                            Some(_) => slot_position = (slot_position + 1) & mask,
                            None => {
                                seen_slots[slot_position] = Some(member_offset);
                                break false;
                            }
                        }
                    }
                };
                if is_duplicate {
                    errors.push(FactTransportValidationError::DuplicateMultiSubjectMember {
                        fact_id,
                        duplicate_subject: member,
                    });
                }
            }
        }
        other @ (FactSubjectIdentity::SsaValue(_)
        | FactSubjectIdentity::ExactStorageVersion { .. }
        | FactSubjectIdentity::OperationSite { .. }
        | FactSubjectIdentity::EdgeSite(_)
        | FactSubjectIdentity::TerminatorSite(_)) => {
            if !other.is_valid_coordinate() {
                errors.push(FactTransportValidationError::InvalidSubjectCoordinate {
                    fact_id,
                    subject: other,
                });
            }
        }
    }
}

pub(super) fn subject_covers_multi_set(
    ledger: &FactBoundaryLedger,
    candidate_subject: FactSubjectIdentity,
    required_set: MultiSubjectSet,
) -> bool {
    let Some(required_members) = ledger.subject_members_slice(required_set) else {
        return false;
    };
    let FactSubjectIdentity::MultiSubject(candidate_set) = candidate_subject else {
        return false;
    };
    let Some(candidate_members) = ledger.subject_members_slice(candidate_set) else {
        return false;
    };
    members_subset_of(required_members, candidate_members)
}

pub(super) fn many_to_one_preserves_leaves(
    ledger: &FactBoundaryLedger,
    prior_subject: FactSubjectIdentity,
    merged_subject: FactSubjectIdentity,
) -> bool {
    let FactSubjectIdentity::MultiSubject(merged_set) = merged_subject else {
        return false;
    };
    let Some(merged_members) = ledger.subject_members_slice(merged_set) else {
        return false;
    };
    match prior_subject {
        FactSubjectIdentity::MultiSubject(prior_set) => {
            let Some(prior_members) = ledger.subject_members_slice(prior_set) else {
                return false;
            };
            members_subset_of(prior_members, merged_members)
        }
        single_leaf @ (FactSubjectIdentity::SsaValue(_)
        | FactSubjectIdentity::ExactStorageVersion { .. }
        | FactSubjectIdentity::OperationSite { .. }
        | FactSubjectIdentity::EdgeSite(_)
        | FactSubjectIdentity::TerminatorSite(_)) => merged_members.contains(&single_leaf),
    }
}

pub(super) fn subject_covers_subject(
    ledger: &FactBoundaryLedger,
    container_subject: FactSubjectIdentity,
    required_subject: FactSubjectIdentity,
) -> bool {
    if container_subject == required_subject {
        return true;
    }
    match required_subject {
        FactSubjectIdentity::MultiSubject(required_set) => {
            subject_covers_multi_set(ledger, container_subject, required_set)
        }
        single_leaf @ (FactSubjectIdentity::SsaValue(_)
        | FactSubjectIdentity::ExactStorageVersion { .. }
        | FactSubjectIdentity::OperationSite { .. }
        | FactSubjectIdentity::EdgeSite(_)
        | FactSubjectIdentity::TerminatorSite(_)) => {
            if let FactSubjectIdentity::MultiSubject(container_set) = container_subject
                && let Some(members) = ledger.subject_members_slice(container_set)
            {
                members.contains(&single_leaf)
            } else {
                false
            }
        }
    }
}

pub(super) fn consumer_subject_matches(
    ledger: &FactBoundaryLedger,
    active_subject: FactSubjectIdentity,
    observed_subject: FactSubjectIdentity,
) -> bool {
    if active_subject == observed_subject {
        return true;
    }
    if let FactSubjectIdentity::MultiSubject(active_set) = active_subject
        && let Some(members) = ledger.subject_members_slice(active_set)
    {
        return members.contains(&observed_subject);
    }
    false
}
