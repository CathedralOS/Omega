// Unit tests for fact-boundary ledger validation and accounting report formatting.

use super::*;

fn sample_digest(seed: u8) -> [u8; 32] {
    let mut digest = [0u8; 32];
    for (byte_index, slot) in digest.iter_mut().enumerate() {
        *slot = seed.wrapping_add(byte_index as u8).max(1);
    }
    digest
}

fn clean_multi_disposition_ledger() -> FactBoundaryLedger {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        42,
        FactFamily::ALL_MASK,
    );

    let remap_rule = ledger.intern_rule_name("value_id_to_vreg");
    let merge_rule = ledger.intern_rule_name("cse_many_to_one_merge");

    // 0: Preserved
    let preserved_evidence = SupportingEvidenceKind::CheckedContractClause(0);
    let preserved_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(101),
        FactValidityScope::MachineEntry,
        preserved_evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: preserved_fact_id,
        use_site: 500,
        use_scope: FactValidityScope::BlockDominated(7),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::SsaValue(101),
        observed_evidence: preserved_evidence,
    });

    // 1: Translated (1:1 remap)
    let remap_evidence = SupportingEvidenceKind::SealedObligation(sample_digest(3));
    let remap_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::IdentityRemap,
        rule_identifier: remap_rule,
        prior_subject: FactSubjectIdentity::OperationSite {
            block_id: 2,
            operation_id: 11,
        },
        prior_scope: FactValidityScope::BlockDominated(2),
        prior_evidence: remap_evidence,
    }]);
    let translated_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::RelationalOrderEquality,
        FactSubjectIdentity::OperationSite {
            block_id: 2,
            operation_id: 11,
        },
        FactValidityScope::PostOperation(11),
        remap_evidence,
        remap_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::OperationSite {
                block_id: 2,
                operation_id: 911,
            },
            proof_rule: TranslationBasis::IdentityRemap,
        },
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: translated_fact_id,
        use_site: 911,
        use_scope: FactValidityScope::PostOperation(11),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::OperationSite {
            block_id: 2,
            operation_id: 911,
        },
        observed_evidence: remap_evidence,
    });

    // 2: Translated (many-to-one carrier merge preserving leaf subject)
    let merged_set = ledger.push_multi_subject_set(&[
        FactSubjectIdentity::SsaValue(201),
        FactSubjectIdentity::SsaValue(202),
    ]);
    let merge_evidence = SupportingEvidenceKind::SealedObligation(sample_digest(9));
    let merge_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::ManyToOneCarrierMerge,
        rule_identifier: merge_rule,
        prior_subject: FactSubjectIdentity::SsaValue(201),
        prior_scope: FactValidityScope::BlockDominated(3),
        prior_evidence: merge_evidence,
    }]);
    let merged_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OperationSafetyObligation,
        FactSubjectIdentity::SsaValue(201),
        FactValidityScope::BlockDominated(3),
        merge_evidence,
        merge_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::MultiSubject(merged_set),
            proof_rule: TranslationBasis::ManyToOneCarrierMerge,
        },
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: merged_fact_id,
        use_site: 610,
        use_scope: FactValidityScope::PostOperation(610),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::SsaValue(201),
        observed_evidence: merge_evidence,
    });

    // 3: LegitimatelyInvalidated (with valid barrier; used strictly before barrier)
    let storage_evidence = SupportingEvidenceKind::CheckedStorageVersion(77);
    let invalidated_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::FieldPathStorageVersion,
        FactSubjectIdentity::ExactStorageVersion {
            storage_target_id: 300,
            storage_version: 4,
        },
        FactValidityScope::BlockDominated(5),
        storage_evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::LegitimatelyInvalidated {
            reason: InvalidationReason::AliasingWrite,
            barrier_site: 800,
        },
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: invalidated_fact_id,
        use_site: 799,
        use_scope: FactValidityScope::PostOperation(799),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::ExactStorageVersion {
            storage_target_id: 300,
            storage_version: 4,
        },
        observed_evidence: storage_evidence,
    });

    // 4: Discharged (with valid witness)
    let branch_evidence = SupportingEvidenceKind::CheckedBranchGuard(12);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ControlFlowReachabilityRanking,
        FactSubjectIdentity::EdgeSite(12),
        FactValidityScope::BranchEdge(12),
        branch_evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::Discharged {
            reason: DischargeReason::CheckedConsumerSatisfied,
            witness_site: 1200,
        },
    );

    // 5: RetainedAsProvenance (with valid physical carrier)
    let carrier_evidence = SupportingEvidenceKind::SealedObligation(sample_digest(17));
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OwnershipCleanup,
        FactSubjectIdentity::TerminatorSite(99),
        FactValidityScope::LoanLifetime(99),
        carrier_evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: 19,
        },
    );

    ledger.denominators = AccountingDenominators {
        supported_cases: 6,
        unsupported_cases: 1,
        unresolved_cases: 2,
        inapplicable_cases: 3,
    };
    ledger.telemetry = AccountingTelemetry {
        wall_ms: 14,
        peak_rss_kib: 65536,
        artifact_bytes: 8192,
        proof_searches: 11,
        proof_verifications: 6,
    };
    ledger
}

#[test]
fn clean_boundary_ledger_passes_and_preserves_conservation() {
    let ledger = clean_multi_disposition_ledger();
    let report = validate_boundary_ledger(&ledger).expect("clean ledger should pass");
    assert!(report.is_accounting_clean());
    assert_eq!(report.facts_in, 6);
    assert_eq!(report.preserved, 1);
    assert_eq!(report.translated, 2);
    assert_eq!(report.legitimately_invalidated, 1);
    assert_eq!(report.discharged, 1);
    assert_eq!(report.retained_as_provenance, 1);
    assert_eq!(report.unexplained_loss, 0);
    assert_eq!(report.invalidated_reused_count, 0);
    assert_eq!(report.silent_substitution_count, 0);
    assert_eq!(report.facts_in, report.disposition_sum());
    assert_eq!(report.inventoried_families_total, 9);
    assert_eq!(report.inventoried_families_accounted, 6);
    assert_eq!(report.denominators.total_cases(), 12);
}

#[test]
fn unexplained_loss_fails_closed() {
    let mut ledger = clean_multi_disposition_ledger();
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::SynchronizationEffect,
        FactSubjectIdentity::OperationSite {
            block_id: 9,
            operation_id: 44,
        },
        FactValidityScope::PostOperation(44),
        SupportingEvidenceKind::SealedObligation(sample_digest(21)),
        SliceSpan::EMPTY,
        BoundaryDisposition::UnexplainedLoss,
    );
    let errors = validate_boundary_ledger(&ledger).expect_err("unexplained loss must fail");
    assert!(
        errors.contains(&FactTransportValidationError::UnexplainedFactLoss {
            fact_id: 6,
            fact_family: FactFamily::SynchronizationEffect,
        })
    );
    let report = summarize_boundary_ledger(&ledger);
    assert_eq!(report.unexplained_loss, 1);
    assert!(!report.is_accounting_clean());
}

#[test]
fn escape_hatch_sentinels_are_rejected() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        7,
        FactFamily::ALL_MASK,
    );
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(1),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::SealedObligation([0u8; 32]),
        SliceSpan::EMPTY,
        BoundaryDisposition::LegitimatelyInvalidated {
            reason: InvalidationReason::AliasingWrite,
            barrier_site: UNASSIGNED_SITE_ID,
        },
    );
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(2),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(UNASSIGNED_CARRIER_ID),
        SliceSpan::EMPTY,
        BoundaryDisposition::Discharged {
            reason: DischargeReason::IdentityFoldWitnessed,
            witness_site: UNASSIGNED_SITE_ID,
        },
    );
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(3),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedBranchGuard(UNASSIGNED_SITE_ID),
        SliceSpan::EMPTY,
        BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: UNASSIGNED_CARRIER_ID,
        },
    );

    let errors = validate_boundary_ledger(&ledger).expect_err("sentinels must fail");
    assert!(errors.contains(
        &FactTransportValidationError::InvalidSupportingEvidenceWitness {
            fact_id: 0,
            evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
        }
    ));
    assert!(
        errors.contains(&FactTransportValidationError::MissingInvalidationBarrier {
            fact_id: 0,
            reason: InvalidationReason::AliasingWrite,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::MissingDischargeWitness {
            fact_id: 1,
            reason: DischargeReason::IdentityFoldWitnessed,
        })
    );
    assert!(errors.contains(&FactTransportValidationError::MissingPhysicalCarrier { fact_id: 2 }));
}

#[test]
fn kernel_proof_digest_and_obligation_verdict_reject_sentinels() {
    assert!(SupportingEvidenceKind::KernelProofDigest(sample_digest(3)).has_valid_witness());
    assert!(!SupportingEvidenceKind::KernelProofDigest([0u8; 32]).has_valid_witness());
    assert!(SupportingEvidenceKind::CheckedObligationVerdict(4).has_valid_witness());
    assert!(
        !SupportingEvidenceKind::CheckedObligationVerdict(UNASSIGNED_SITE_ID).has_valid_witness()
    );
    assert_ne!(
        SupportingEvidenceKind::KernelProofDigest(sample_digest(3)),
        SupportingEvidenceKind::SealedObligation(sample_digest(3)),
        "an unsealed kernel proof must never be labelled as a PSIOEVD seal"
    );
}

#[test]
fn stale_fact_reuse_across_barrier_and_dead_site_reuse_are_rejected() {
    let mut ledger = clean_multi_disposition_ledger();
    // Fact 3 is invalidated at barrier_site = 800. Reusing at 800 must fail.
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: 3,
        use_site: 800,
        use_scope: FactValidityScope::PostOperation(800),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::ExactStorageVersion {
            storage_target_id: 300,
            storage_version: 4,
        },
        observed_evidence: SupportingEvidenceKind::CheckedStorageVersion(77),
    });
    // Explicit crossed barrier on a preserved fact must also fail.
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: 0,
        use_site: 510,
        use_scope: FactValidityScope::BlockDominated(7),
        crossed_barrier_site: 505,
        observed_subject: FactSubjectIdentity::SsaValue(101),
        observed_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    });
    // Dead-site discharge reused must fail.
    let dead_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::DataDomainInvariantWindow,
        FactSubjectIdentity::OperationSite {
            block_id: 4,
            operation_id: 88,
        },
        FactValidityScope::InvariantWindow(88),
        SupportingEvidenceKind::SealedObligation(sample_digest(31)),
        SliceSpan::EMPTY,
        BoundaryDisposition::Discharged {
            reason: DischargeReason::ProvenDeadSiteEliminated,
            witness_site: 88,
        },
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: dead_fact_id,
        use_site: 89,
        use_scope: FactValidityScope::InvariantWindow(88),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::OperationSite {
            block_id: 4,
            operation_id: 88,
        },
        observed_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(31)),
    });

    let errors = validate_boundary_ledger(&ledger).expect_err("stale/dead reuse must fail");
    assert!(errors.contains(
        &FactTransportValidationError::StaleFactReusedAcrossBarrier {
            fact_id: 3,
            barrier_site: 800,
            use_site: 800,
        }
    ));
    assert!(errors.contains(
        &FactTransportValidationError::StaleFactReusedAcrossBarrier {
            fact_id: 0,
            barrier_site: 505,
            use_site: 510,
        }
    ));
    assert!(
        errors.contains(&FactTransportValidationError::DeadDischargedFactReused {
            fact_id: dead_fact_id,
            witness_site: 88,
            use_site: 89,
        })
    );
    let summary = summarize_boundary_ledger(&ledger);
    assert_eq!(summary.invalidated_reused_count, 3);
    assert!(!summary.is_accounting_clean());
}

#[test]
fn silent_subject_evidence_and_scope_widening_are_rejected() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        9,
        FactFamily::ALL_MASK,
    );
    let rule_id = ledger.intern_rule_name("bad_rewrite");

    // 0: Preserved with changed subject in transform history + swapped evidence + scope widening.
    let changed_subject_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::ExactOperationPreservation,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(10),
        prior_scope: FactValidityScope::BranchEdge(5),
        prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
    }]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OperationSafetyObligation,
        FactSubjectIdentity::SsaValue(11),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::SealedObligation(sample_digest(2)),
        changed_subject_steps,
        BoundaryDisposition::Preserved,
    );

    // 1: Translated without history.
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(20),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(1),
        SliceSpan::EMPTY,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(21),
            proof_rule: TranslationBasis::IdentityRemap,
        },
    );

    // 2: ManyToOneCarrierMerge that drops leaf SsaValue(30).
    let dropped_set = ledger.push_multi_subject_set(&[FactSubjectIdentity::SsaValue(31)]);
    let dropped_subject_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::ManyToOneCarrierMerge,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(30),
        prior_scope: FactValidityScope::BlockDominated(1),
        prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(4)),
    }]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OperationSafetyObligation,
        FactSubjectIdentity::SsaValue(30),
        FactValidityScope::BlockDominated(1),
        SupportingEvidenceKind::SealedObligation(sample_digest(4)),
        dropped_subject_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::MultiSubject(dropped_set),
            proof_rule: TranslationBasis::ManyToOneCarrierMerge,
        },
    );

    let errors = validate_boundary_ledger(&ledger).expect_err("substitutions must fail");
    assert!(
        errors.contains(&FactTransportValidationError::InvalidScopeWidening {
            fact_id: 0,
            prior_scope: FactValidityScope::BranchEdge(5),
            widened_scope: FactValidityScope::MachineEntry,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
            fact_id: 0,
            prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
            current_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(2)),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
            fact_id: 0,
            expected_subject: FactSubjectIdentity::SsaValue(10),
            observed_subject: FactSubjectIdentity::SsaValue(11),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::MissingTranslationHistory {
            fact_id: 1,
            proof_rule: TranslationBasis::IdentityRemap,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
            fact_id: 2,
            expected_subject: FactSubjectIdentity::SsaValue(30),
            observed_subject: FactSubjectIdentity::MultiSubject(dropped_set),
        })
    );
    let summary = summarize_boundary_ledger(&ledger);
    assert_eq!(summary.silent_substitution_count, 3);
}

#[test]
fn firewall_a_and_firewall_c_are_enforced() {
    let forward_firewall_a = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        StageBoundary::new(FactOriginStage::SourceCheck06, FactOriginStage::PsiOptimize),
        1,
        FactFamily::ALL_MASK,
    );
    let forward_errors = validate_boundary_ledger(&forward_firewall_a)
        .expect_err("SourceCheck06 -> PsiOptimize violates Firewall A");
    assert!(
        forward_errors.contains(&FactTransportValidationError::FirewallAViolation {
            boundary: StageBoundary::new(
                FactOriginStage::SourceCheck06,
                FactOriginStage::PsiOptimize,
            ),
        })
    );

    let reverse_firewall_a = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::SourceCheck06),
        1,
        FactFamily::ALL_MASK,
    );
    let reverse_errors = validate_boundary_ledger(&reverse_firewall_a)
        .expect_err("PsiOptimize -> SourceCheck06 violates Firewall A");
    assert!(
        reverse_errors.contains(&FactTransportValidationError::FirewallAViolation {
            boundary: StageBoundary::new(
                FactOriginStage::PsiOptimize,
                FactOriginStage::SourceCheck06,
            ),
        })
    );

    let mut firewall_c_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        StageBoundary::new(
            FactOriginStage::PsiPublish07,
            FactOriginStage::NativeAdmit00,
        ),
        1,
        FactFamily::ALL_MASK,
    );
    firewall_c_ledger.push_fact(
        FactOriginStage::PsiPublish07,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(5),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::TargetSpecificDerivation(3),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    let firewall_c_errors = validate_boundary_ledger(&firewall_c_ledger)
        .expect_err("target-specific derivation in target-independent stage violates Firewall C");
    assert!(firewall_c_errors.contains(
        &FactTransportValidationError::TargetSpecificEvidenceLeak {
            fact_id: 0,
            origin_stage: FactOriginStage::PsiPublish07,
            evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(3),
        }
    ));
}

#[test]
fn multi_subject_bounds_nesting_and_duplicates_are_rejected() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        5,
        FactFamily::ALL_MASK,
    );
    // Out-of-bounds overflow set
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::MultiSubject(MultiSubjectSet::new(u32::MAX, 2)),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(0),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    // Empty set
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::MultiSubject(MultiSubjectSet::new(0, 0)),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(1),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    // Nested MultiSubject + duplicate leaves
    let inner = ledger.push_multi_subject_set(&[FactSubjectIdentity::SsaValue(1)]);
    let bad_set = ledger.push_multi_subject_set(&[
        FactSubjectIdentity::MultiSubject(inner),
        FactSubjectIdentity::SsaValue(2),
        FactSubjectIdentity::SsaValue(2),
    ]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::MultiSubject(bad_set),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(2),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );

    let errors = validate_boundary_ledger(&ledger).expect_err("invalid sets must fail");
    assert!(
        errors.contains(&FactTransportValidationError::InvalidMultiSubjectSet {
            fact_id: 0,
            offset: u32::MAX,
            count: 2,
            arena_length: 4,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::InvalidMultiSubjectSet {
            fact_id: 1,
            offset: 0,
            count: 0,
            arena_length: 4,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::NestedMultiSubjectSet {
            fact_id: 2,
            member_index: 0,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::DuplicateMultiSubjectMember {
            fact_id: 2,
            duplicate_subject: FactSubjectIdentity::SsaValue(2),
        })
    );
}

#[test]
fn target_lowering_legalization_permits_explicit_evidence_transition() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeAdmit00,
        FactOriginStage::NativeTargetLower04,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        12,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let rule_id = ledger.intern_rule_name("abi_width_legalize");
    let steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::TargetLoweringLegalization,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(4),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    }]);
    ledger.push_fact(
        FactOriginStage::NativeTargetLower04,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(4),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::TargetSpecificDerivation(7),
        steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(40),
            proof_rule: TranslationBasis::TargetLoweringLegalization,
        },
    );
    let report = validate_boundary_ledger(&ledger)
        .expect("explicit target lowering legalization into native stage should pass");
    assert!(report.is_accounting_clean());
}

#[test]
fn canonical_report_line_round_trips_losslessly_and_validates_masks() {
    let ledger = clean_multi_disposition_ledger();
    let report = validate_boundary_ledger(&ledger).expect("clean ledger");
    let rendered = report.render_canonical_line();
    let parsed = FactBoundaryAccountingReport::parse_canonical_line(&rendered)
        .expect("canonical report line should round-trip losslessly");
    assert_eq!(parsed, report);
    assert_eq!(parsed.denominators.unsupported_cases, 1);
    assert_eq!(parsed.denominators.unresolved_cases, 2);
    assert_eq!(parsed.denominators.inapplicable_cases, 3);

    // Tampering with mask/count consistency must fail parsing.
    let tampered = rendered.replace(
        "inventoried_families_total=9",
        "inventoried_families_total=8",
    );
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&tampered),
        Err(FactReportParseError::InconsistentFamilyMask { .. })
    ));
}

#[test]
fn record_storage_round_trips_fact_boundary_ledger() {
    let ledger = clean_multi_disposition_ledger();
    let limits = record_storage::RecordLimits::default();
    let encoded =
        record_storage::encode(&ledger, limits).expect("record storage encode should succeed");
    let decoded: FactBoundaryLedger =
        record_storage::decode(&encoded, limits).expect("record storage decode should succeed");
    assert_eq!(decoded, ledger);
}

#[test]
fn backward_boundary_invalid_mask_misaligned_id_and_mismatches_are_rejected() {
    let backward_boundary = StageBoundary::new(
        FactOriginStage::NativeSelect05,
        FactOriginStage::NativeTargetLower04,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        backward_boundary,
        3,
        FactFamily::ALL_MASK | (1u16 << 12),
    );
    let rule_id = ledger.intern_rule_name("wrong_basis_rule");
    let steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary: StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        ),
        translation_basis: TranslationBasis::IdentityRemap,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(1),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    }]);
    ledger.facts.push(TrackedSemanticFact {
        fact_id: 99,
        origin_stage: FactOriginStage::SourceCheck06,
        fact_family: FactFamily::ArithmeticRange,
        subject: FactSubjectIdentity::SsaValue(1),
        validity_scope: FactValidityScope::MachineEntry,
        evidence_kind: SupportingEvidenceKind::CheckedContractClause(0),
        transform_history: steps,
        disposition: BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(2),
            proof_rule: TranslationBasis::ContractProvenanceProjection,
        },
    });
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: 42,
        use_site: 10,
        use_scope: FactValidityScope::MachineEntry,
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::SsaValue(2),
        observed_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    });

    let errors = validate_boundary_ledger(&ledger).expect_err("malformed ledger must fail");
    assert!(
        errors.contains(&FactTransportValidationError::BackwardStageBoundary {
            boundary: backward_boundary,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::InvalidFamilyMask {
            mask: FactFamily::ALL_MASK | (1u16 << 12),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::MisalignedFactId {
            expected_fact_id: 0,
            found_fact_id: 99,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::TranslationHistoryMismatch {
            fact_id: 99,
            expected_basis: TranslationBasis::ContractProvenanceProjection,
            recorded_basis: TranslationBasis::IdentityRemap,
        })
    );
    assert!(errors.contains(
        &FactTransportValidationError::InvalidConsumerFactReference {
            use_index: 0,
            fact_id: 42,
            facts_length: 1,
        }
    ));
}

#[test]
fn merge_same_boundary_accumulates_counts_and_rejects_mismatched_boundaries() {
    let first_report =
        validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("first report");
    let mut merged = first_report;
    let mut second_report = first_report;
    second_report.telemetry.peak_rss_kib = 131_072;
    merged
        .merge_same_boundary(&second_report)
        .expect("same boundary should merge");
    assert_eq!(merged.facts_in, 12);
    assert_eq!(merged.preserved, 2);
    assert_eq!(merged.translated, 4);
    assert_eq!(merged.telemetry.wall_ms, 28);
    assert_eq!(merged.telemetry.peak_rss_kib, 131_072);
    assert_eq!(merged.denominators.total_cases(), 24);
    assert!(merged.is_accounting_clean());

    let mut other_boundary = first_report;
    other_boundary.boundary = StageBoundary::new(
        FactOriginStage::NativeAdmit00,
        FactOriginStage::NativeTargetLower04,
    );
    assert!(matches!(
        merged.merge_same_boundary(&other_boundary),
        Err(FactReportParseError::BoundaryMismatch { .. })
    ));
}

#[test]
fn firewall_a_rejects_all_psi_optimize_boundaries_origins_and_future_origins() {
    for forbidden_boundary in [
        StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::PsiPublish07),
        StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::NativeAdmit00),
        StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::PsiOptimize),
    ] {
        assert!(forbidden_boundary.violates_firewall_a());
        let ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            forbidden_boundary,
            1,
            FactFamily::ALL_MASK,
        );
        let errors = validate_boundary_ledger(&ledger)
            .expect_err("any boundary touching PsiOptimize must fail Firewall A");
        assert!(
            errors.contains(&FactTransportValidationError::FirewallAViolation {
                boundary: forbidden_boundary,
            })
        );
    }

    let boundary = StageBoundary::new(
        FactOriginStage::PsiPublish07,
        FactOriginStage::NativeAdmit00,
    );
    let mut origin_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        2,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    origin_ledger.push_fact(
        FactOriginStage::PsiOptimize,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(1),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(0),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    origin_ledger.push_fact(
        FactOriginStage::NativeEmit11,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(2),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(1),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    let errors =
        validate_boundary_ledger(&origin_ledger).expect_err("invalid origin stages must fail");
    assert!(
        errors.contains(&FactTransportValidationError::FirewallAViolation {
            boundary: StageBoundary::new(
                FactOriginStage::PsiOptimize,
                FactOriginStage::NativeAdmit00,
            ),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::BackwardStageBoundary {
            boundary: StageBoundary::new(
                FactOriginStage::NativeEmit11,
                FactOriginStage::NativeAdmit00,
            ),
        })
    );
}

#[test]
fn target_lowering_legalization_blocks_evidence_swaps_preserved_and_target_independent() {
    let native_boundary = StageBoundary::new(
        FactOriginStage::NativeAdmit00,
        FactOriginStage::NativeTargetLower04,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        native_boundary,
        10,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let rule_id = ledger.intern_rule_name("legalize_rule");

    // Fact 0: TargetLoweringLegalization swapping target-independent SealedObligation A -> B.
    let swap_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary: native_boundary,
        translation_basis: TranslationBasis::TargetLoweringLegalization,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(1),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
    }]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(1),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::SealedObligation(sample_digest(2)),
        swap_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(11),
            proof_rule: TranslationBasis::TargetLoweringLegalization,
        },
    );

    // Fact 1: Preserved + TargetLoweringLegalization swapping evidence.
    let preserved_swap_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary: native_boundary,
        translation_basis: TranslationBasis::TargetLoweringLegalization,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(2),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    }]);
    ledger.push_fact(
        FactOriginStage::NativeTargetLower04,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(2),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::TargetSpecificDerivation(7),
        preserved_swap_steps,
        BoundaryDisposition::Preserved,
    );

    // Fact 2: Preserved TargetSpecificDerivation across target-independent from_stage.
    ledger.push_fact(
        FactOriginStage::NativeTargetLower04,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(3),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::TargetSpecificDerivation(9),
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );

    let errors = validate_boundary_ledger(&ledger).expect_err("legalization bypass must fail");
    assert!(
        errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
            fact_id: 0,
            prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
            current_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(2)),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
            fact_id: 1,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
            current_evidence: SupportingEvidenceKind::TargetSpecificDerivation(7),
        })
    );
    assert!(errors.contains(
        &FactTransportValidationError::InvalidTargetLoweringLegalization {
            fact_id: 1,
            boundary: native_boundary,
        }
    ));
    assert!(
        errors.contains(&FactTransportValidationError::TargetSpecificEvidenceLeak {
            fact_id: 2,
            origin_stage: FactOriginStage::NativeAdmit00,
            evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(9),
        })
    );

    // TargetLoweringLegalization on target-independent boundary must fail even with same evidence.
    let portable_boundary = StageBoundary::new(
        FactOriginStage::SourceCheck06,
        FactOriginStage::PsiPublish07,
    );
    let mut portable_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        portable_boundary,
        11,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let portable_rule = portable_ledger.intern_rule_name("bad_portable_legalize");
    let portable_steps = portable_ledger.push_transform_steps(&[FactTransformStep {
        boundary: portable_boundary,
        translation_basis: TranslationBasis::TargetLoweringLegalization,
        rule_identifier: portable_rule,
        prior_subject: FactSubjectIdentity::SsaValue(4),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    }]);
    portable_ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(4),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(0),
        portable_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(14),
            proof_rule: TranslationBasis::TargetLoweringLegalization,
        },
    );
    let portable_errors = validate_boundary_ledger(&portable_ledger)
        .expect_err("TargetLoweringLegalization on target-independent stage must fail");
    assert!(portable_errors.contains(
        &FactTransportValidationError::InvalidTargetLoweringLegalization {
            fact_id: 0,
            boundary: portable_boundary,
        }
    ));
}

#[test]
fn multi_step_history_continuity_dedup_and_retained_provenance_are_enforced() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        20,
        FactFamily::OperationSafetyObligation.bit_mask(),
    );
    let rule_id = ledger.intern_rule_name("multi_step_rule");
    let evidence_a = SupportingEvidenceKind::SealedObligation(sample_digest(11));
    let evidence_b = SupportingEvidenceKind::SealedObligation(sample_digest(12));

    // Fact 0: 2-step chain dropping SsaValue(10), masked BranchEdge->MachineEntry->BranchEdge,
    // out-of-order step boundaries, mismatched final boundary, and intermediate evidence swap.
    let merged_only_twenty = ledger.push_multi_subject_set(&[
        FactSubjectIdentity::SsaValue(20),
        FactSubjectIdentity::SsaValue(30),
    ]);
    let bad_chain = ledger.push_transform_steps(&[
        FactTransformStep {
            boundary: StageBoundary::new(
                FactOriginStage::NativeAllocate07,
                FactOriginStage::NativeEmit11,
            ),
            translation_basis: TranslationBasis::ManyToOneCarrierMerge,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(10),
            prior_scope: FactValidityScope::BranchEdge(5),
            prior_evidence: evidence_a,
        },
        FactTransformStep {
            boundary: StageBoundary::new(
                FactOriginStage::SourceCheck06,
                FactOriginStage::PsiPublish07,
            ),
            translation_basis: TranslationBasis::ManyToOneCarrierMerge,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(20),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: evidence_b,
        },
    ]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OperationSafetyObligation,
        FactSubjectIdentity::SsaValue(20),
        FactValidityScope::BranchEdge(5),
        evidence_b,
        bad_chain,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::MultiSubject(merged_only_twenty),
            proof_rule: TranslationBasis::ManyToOneCarrierMerge,
        },
    );

    // Fact 1: RetainedAsProvenance with mismatched prior_subject.
    let retained_steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::IdentityRemap,
        rule_identifier: rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(10),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: evidence_a,
    }]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OperationSafetyObligation,
        FactSubjectIdentity::SsaValue(999),
        FactValidityScope::MachineEntry,
        evidence_a,
        retained_steps,
        BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: 5,
        },
    );

    let errors = validate_boundary_ledger(&ledger).expect_err("multi-step violations fail");
    assert!(
        errors.contains(&FactTransportValidationError::InvalidScopeWidening {
            fact_id: 0,
            prior_scope: FactValidityScope::BranchEdge(5),
            widened_scope: FactValidityScope::MachineEntry,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
            fact_id: 0,
            prior_evidence: evidence_a,
            current_evidence: evidence_b,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::TranslationBoundaryMismatch {
            fact_id: 0,
            expected_boundary: boundary,
            recorded_boundary: StageBoundary::new(
                FactOriginStage::SourceCheck06,
                FactOriginStage::PsiPublish07,
            ),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
            fact_id: 0,
            expected_subject: FactSubjectIdentity::SsaValue(10),
            observed_subject: FactSubjectIdentity::MultiSubject(merged_only_twenty),
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
            fact_id: 1,
            expected_subject: FactSubjectIdentity::SsaValue(10),
            observed_subject: FactSubjectIdentity::SsaValue(999),
        })
    );

    // Dropping a leaf from a prior MultiSubject under ManyToOneCarrierMerge must count once.
    let mut dedup_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        21,
        FactFamily::OperationSafetyObligation.bit_mask(),
    );
    let dedup_rule = dedup_ledger.intern_rule_name("merge_drop_once");
    let prior_pair = dedup_ledger.push_multi_subject_set(&[
        FactSubjectIdentity::SsaValue(30),
        FactSubjectIdentity::SsaValue(31),
    ]);
    let shrunken_single = dedup_ledger.push_multi_subject_set(&[FactSubjectIdentity::SsaValue(31)]);
    let dedup_steps = dedup_ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::ManyToOneCarrierMerge,
        rule_identifier: dedup_rule,
        prior_subject: FactSubjectIdentity::MultiSubject(prior_pair),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: evidence_a,
    }]);
    dedup_ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::OperationSafetyObligation,
        FactSubjectIdentity::MultiSubject(prior_pair),
        FactValidityScope::MachineEntry,
        evidence_a,
        dedup_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::MultiSubject(shrunken_single),
            proof_rule: TranslationBasis::ManyToOneCarrierMerge,
        },
    );
    let dedup_errors =
        validate_boundary_ledger(&dedup_ledger).expect_err("shrunken multi-subject must fail");
    let subject_error_count = dedup_errors
        .iter()
        .filter(|error| {
            matches!(
                error,
                FactTransportValidationError::SilentSubjectSubstitution { .. }
            )
        })
        .count();
    assert_eq!(subject_error_count, 1);
    assert_eq!(
        summarize_boundary_ledger(&dedup_ledger).silent_substitution_count,
        1
    );
}

#[test]
fn block_dominated_to_loop_invariant_and_unassigned_use_site_and_missing_barrier_reuse_fail() {
    assert!(FactValidityScope::BlockDominated(7).widens_to(FactValidityScope::LoopInvariant(7)));
    assert!(
        !FactSubjectIdentity::MultiSubject(MultiSubjectSet::new(u32::MAX, 1)).is_valid_coordinate()
    );

    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        30,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let evidence = SupportingEvidenceKind::CheckedContractClause(0);
    let preserved_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(1),
        FactValidityScope::BlockDominated(7),
        evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: preserved_fact_id,
        use_site: UNASSIGNED_SITE_ID,
        use_scope: FactValidityScope::LoopInvariant(7),
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::SsaValue(1),
        observed_evidence: evidence,
    });

    let missing_barrier_fact_id = ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(2),
        FactValidityScope::MachineEntry,
        evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::LegitimatelyInvalidated {
            reason: InvalidationReason::AliasingWrite,
            barrier_site: UNASSIGNED_SITE_ID,
        },
    );
    ledger.push_consumer_use(FactConsumerUse {
        fact_id: missing_barrier_fact_id,
        use_site: 10,
        use_scope: FactValidityScope::MachineEntry,
        crossed_barrier_site: UNASSIGNED_SITE_ID,
        observed_subject: FactSubjectIdentity::SsaValue(2),
        observed_evidence: evidence,
    });

    let errors = validate_boundary_ledger(&ledger).expect_err("scope/sentinel/barrier fail");
    assert!(
        errors.contains(&FactTransportValidationError::InvalidConsumerUseSite {
            use_index: 0,
            fact_id: preserved_fact_id,
            use_site: UNASSIGNED_SITE_ID,
        })
    );
    assert!(
        errors.contains(&FactTransportValidationError::InvalidScopeWidening {
            fact_id: preserved_fact_id,
            prior_scope: FactValidityScope::BlockDominated(7),
            widened_scope: FactValidityScope::LoopInvariant(7),
        })
    );
    assert!(errors.contains(
        &FactTransportValidationError::StaleFactReusedAcrossBarrier {
            fact_id: missing_barrier_fact_id,
            barrier_site: UNASSIGNED_SITE_ID,
            use_site: 10,
        }
    ));
    let summary = summarize_boundary_ledger(&ledger);
    assert_eq!(summary.invalidated_reused_count, 1);
    assert!(!summary.is_accounting_clean());
}

#[test]
fn overflow_conservation_laundering_and_merge_mask_safety_are_enforced() {
    let base_report =
        validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("base report");

    let mut overflowing_report = base_report;
    overflowing_report.facts_in = u64::MAX;
    overflowing_report.preserved = u64::MAX;
    overflowing_report.translated = 500;
    overflowing_report.legitimately_invalidated = 0;
    overflowing_report.discharged = 0;
    overflowing_report.retained_as_provenance = 0;
    overflowing_report.unexplained_loss = 0;
    assert_eq!(overflowing_report.checked_disposition_sum(), None);
    assert!(!overflowing_report.is_accounting_clean());

    let mut max_clean = base_report;
    max_clean.facts_in = u64::MAX;
    max_clean.preserved = u64::MAX;
    max_clean.translated = 0;
    max_clean.legitimately_invalidated = 0;
    max_clean.discharged = 0;
    max_clean.retained_as_provenance = 0;
    max_clean.unexplained_loss = 0;
    let mut unclean_small = base_report;
    unclean_small.facts_in = 100;
    unclean_small.preserved = 0;
    unclean_small.translated = 0;
    unclean_small.legitimately_invalidated = 0;
    unclean_small.discharged = 0;
    unclean_small.retained_as_provenance = 0;
    unclean_small.unexplained_loss = 0;
    assert!(matches!(
        max_clean.merge_same_boundary(&unclean_small),
        Err(FactReportParseError::DispositionConservationMismatch {
            facts_in: 100,
            disposition_sum: 0,
        })
    ));
    let mut clean_small = unclean_small;
    clean_small.preserved = 100;
    assert!(matches!(
        max_clean.merge_same_boundary(&clean_small),
        Err(FactReportParseError::CounterOverflow { field: "facts_in" })
    ));

    let mut invalid_mask_other = base_report;
    invalid_mask_other.inventoried_families_mask = 0x8001;
    invalid_mask_other.inventoried_families_total = 2;
    let mut clean_target = base_report;
    assert!(matches!(
        clean_target.merge_same_boundary(&invalid_mask_other),
        Err(FactReportParseError::InconsistentFamilyMask { .. })
    ));

    // Machine 1 clean in ArithmeticRange; Machine 2 inventoried ArithmeticRange but left it unaccounted.
    let mut clean_machine = base_report;
    clean_machine.inventoried_families_mask = FactFamily::ArithmeticRange.bit_mask();
    clean_machine.accounted_families_mask = FactFamily::ArithmeticRange.bit_mask();
    clean_machine.inventoried_families_total = 1;
    clean_machine.inventoried_families_accounted = 1;

    let mut leaky_machine = base_report;
    leaky_machine.inventoried_families_mask =
        FactFamily::ArithmeticRange.bit_mask() | FactFamily::RelationalOrderEquality.bit_mask();
    leaky_machine.accounted_families_mask = FactFamily::RelationalOrderEquality.bit_mask();
    leaky_machine.inventoried_families_total = 2;
    leaky_machine.inventoried_families_accounted = 1;

    clean_machine
        .merge_same_boundary(&leaky_machine)
        .expect("valid masks should merge");
    assert_eq!(
        clean_machine.inventoried_families_mask,
        FactFamily::ArithmeticRange.bit_mask() | FactFamily::RelationalOrderEquality.bit_mask()
    );
    assert_eq!(
        clean_machine.accounted_families_mask,
        FactFamily::RelationalOrderEquality.bit_mask()
    );
    assert_eq!(clean_machine.inventoried_families_total, 2);
    assert_eq!(clean_machine.inventoried_families_accounted, 1);
}

#[test]
fn canonical_line_parser_rejects_conservation_whitespace_signed_and_invalid_boundaries() {
    let report = validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("report");
    let rendered = report.render_canonical_line();

    // Conservation mismatch
    let bad_conservation = rendered.replace("facts_in=6", "facts_in=999");
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&bad_conservation),
        Err(FactReportParseError::DispositionConservationMismatch {
            facts_in: 999,
            disposition_sum: 6,
        })
    ));

    // Embedded newline, tab, double space, leading/trailing space
    let with_newline = rendered.replacen(' ', "\n", 1);
    let with_tab = rendered.replacen(' ', "\t", 1);
    let with_double_space = rendered.replacen(' ', "  ", 1);
    let with_leading_space = format!(" {rendered}");
    let with_trailing_space = format!("{rendered} ");
    for bad_whitespace in [
        with_newline,
        with_tab,
        with_double_space,
        with_leading_space,
        with_trailing_space,
    ] {
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&bad_whitespace),
            Err(FactReportParseError::MalformedField { .. })
        ));
    }

    // Signed '+' integer prefix
    let signed_u64 = rendered.replace("machine_id=42", "machine_id=+42");
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&signed_u64),
        Err(FactReportParseError::InvalidIntegerValue {
            field: "machine_id",
            ..
        })
    ));
    let signed_u16 = rendered.replace(
        "inventoried_families_mask=511",
        "inventoried_families_mask=+511",
    );
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&signed_u16),
        Err(FactReportParseError::InvalidIntegerValue {
            field: "inventoried_families_mask",
            ..
        })
    ));

    // Firewall A and backward boundaries
    let firewall_a_line = rendered.replace(
        "from_stage=native_target_lower_04 to_stage=native_select_05",
        "from_stage=psi_optimize to_stage=psi_publish_07",
    );
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&firewall_a_line),
        Err(FactReportParseError::InvalidStageBoundary { .. })
    ));
    let backward_line = rendered.replace(
        "from_stage=native_target_lower_04 to_stage=native_select_05",
        "from_stage=native_emit_11 to_stage=source_check_06",
    );
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&backward_line),
        Err(FactReportParseError::InvalidStageBoundary { .. })
    ));
}

#[test]
fn firewall_c_rejects_non_legalization_dispositions_and_two_step_smuggling() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeAdmit00,
        FactOriginStage::NativeTargetLower04,
    );

    // S1a-S1c: empty-history TargetSpecificDerivation under RetainedAsProvenance,
    // LegitimatelyInvalidated, and Discharged across target-independent from_stage.
    for disposition in [
        BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: 5,
        },
        BoundaryDisposition::LegitimatelyInvalidated {
            reason: InvalidationReason::AliasingWrite,
            barrier_site: 100,
        },
        BoundaryDisposition::Discharged {
            reason: DischargeReason::CheckedConsumerSatisfied,
            witness_site: 200,
        },
    ] {
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            51,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        ledger.push_fact(
            FactOriginStage::NativeTargetLower04,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::TargetSpecificDerivation(9),
            SliceSpan::EMPTY,
            disposition,
        );
        let errors = validate_boundary_ledger(&ledger).expect_err(
            "non-TargetLoweringLegalization target-specific evidence across target-independent from_stage must fail",
        );
        assert!(
            errors.contains(&FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: 0,
                origin_stage: FactOriginStage::NativeAdmit00,
                evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(9),
            })
        );
    }

    // S1d: 2-step TargetLoweringLegalization smuggling under RetainedAsProvenance.
    let mut smuggle_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        52,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let legalize_rule = smuggle_ledger.intern_rule_name("legalize_step");
    let remap_rule = smuggle_ledger.intern_rule_name("remap_step");
    let smuggled_steps = smuggle_ledger.push_transform_steps(&[
        FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::TargetLoweringLegalization,
            rule_identifier: legalize_rule,
            prior_subject: FactSubjectIdentity::SsaValue(1),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        },
        FactTransformStep {
            boundary: StageBoundary::new(
                FactOriginStage::NativeTargetLower04,
                FactOriginStage::NativeTargetLower04,
            ),
            translation_basis: TranslationBasis::IdentityRemap,
            rule_identifier: remap_rule,
            prior_subject: FactSubjectIdentity::SsaValue(1),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::TargetSpecificDerivation(7),
        },
    ]);
    smuggle_ledger.push_fact(
        FactOriginStage::NativeTargetLower04,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(1),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::TargetSpecificDerivation(7),
        smuggled_steps,
        BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: 5,
        },
    );
    let smuggle_errors = validate_boundary_ledger(&smuggle_ledger)
        .expect_err("2-step RetainedAsProvenance legalization smuggling must fail");
    assert!(
        smuggle_errors.contains(&FactTransportValidationError::TargetSpecificEvidenceLeak {
            fact_id: 0,
            origin_stage: FactOriginStage::NativeAdmit00,
            evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(7),
        })
    );
    assert!(
        smuggle_errors.contains(&FactTransportValidationError::BackwardStageBoundary {
            boundary: StageBoundary::new(
                FactOriginStage::NativeTargetLower04,
                FactOriginStage::NativeAdmit00,
            ),
        })
    );
}

#[test]
fn merge_same_boundary_blocks_conservation_laundering_overflow_and_invalid_boundaries() {
    let base_report =
        validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("base report");

    // S2a: +50 / -50 conservation laundering across two unbalanced reports.
    let mut over_counted = base_report;
    over_counted.facts_in = 100;
    over_counted.preserved = 150;
    over_counted.translated = 0;
    over_counted.legitimately_invalidated = 0;
    over_counted.discharged = 0;
    over_counted.retained_as_provenance = 0;
    over_counted.unexplained_loss = 0;
    let mut under_counted = over_counted;
    under_counted.preserved = 50;
    let over_snapshot = over_counted;
    assert!(matches!(
        over_counted.merge_same_boundary(&under_counted),
        Err(FactReportParseError::DispositionConservationMismatch {
            facts_in: 100,
            disposition_sum: 150,
        })
    ));
    assert_eq!(over_counted, over_snapshot);

    // S2b: 0/MAX + MAX/0 laundering.
    let mut zero_facts_max_preserved = over_counted;
    zero_facts_max_preserved.facts_in = 0;
    zero_facts_max_preserved.preserved = u64::MAX;
    let mut max_facts_zero_preserved = over_counted;
    max_facts_zero_preserved.facts_in = u64::MAX;
    max_facts_zero_preserved.preserved = 0;
    assert!(matches!(
        zero_facts_max_preserved.merge_same_boundary(&max_facts_zero_preserved),
        Err(FactReportParseError::DispositionConservationMismatch { .. })
    ));

    // S2c: clean MAX + unbalanced (0 facts_in, 500 translated) exact-sum > u64::MAX overflow.
    let mut clean_max = base_report;
    clean_max.facts_in = u64::MAX;
    clean_max.preserved = u64::MAX;
    clean_max.translated = 0;
    clean_max.legitimately_invalidated = 0;
    clean_max.discharged = 0;
    clean_max.retained_as_provenance = 0;
    clean_max.unexplained_loss = 0;
    let mut unbalanced_translated = base_report;
    unbalanced_translated.facts_in = 0;
    unbalanced_translated.preserved = 0;
    unbalanced_translated.translated = 500;
    unbalanced_translated.legitimately_invalidated = 0;
    unbalanced_translated.discharged = 0;
    unbalanced_translated.retained_as_provenance = 0;
    unbalanced_translated.unexplained_loss = 0;
    let clean_max_snapshot = clean_max;
    assert!(matches!(
        clean_max.merge_same_boundary(&unbalanced_translated),
        Err(FactReportParseError::DispositionConservationMismatch {
            facts_in: 0,
            disposition_sum: 500,
        })
    ));
    assert_eq!(clean_max, clean_max_snapshot);

    // S2d: merging Firewall A or backward stage boundaries must fail.
    for invalid_boundary in [
        StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::PsiPublish07),
        StageBoundary::new(
            FactOriginStage::NativeEmit11,
            FactOriginStage::SourceCheck06,
        ),
    ] {
        let mut left_invalid = base_report;
        left_invalid.boundary = invalid_boundary;
        let right_invalid = left_invalid;
        assert!(matches!(
            left_invalid.merge_same_boundary(&right_invalid),
            Err(FactReportParseError::InvalidStageBoundary { boundary })
                if boundary == invalid_boundary
        ));
    }
}

#[test]
fn parser_and_validator_reject_impossible_family_counts_leading_zeros_and_blank_rules() {
    let base_report =
        validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("base report");

    // S4c: facts_in=0 with 9/9 families accounted.
    let mut zero_facts_all_accounted = base_report;
    zero_facts_all_accounted.inventoried_families_mask = FactFamily::ALL_MASK;
    zero_facts_all_accounted.accounted_families_mask = FactFamily::ALL_MASK;
    zero_facts_all_accounted.inventoried_families_total = 9;
    zero_facts_all_accounted.inventoried_families_accounted = 9;
    zero_facts_all_accounted.facts_in = 0;
    zero_facts_all_accounted.preserved = 0;
    zero_facts_all_accounted.translated = 0;
    zero_facts_all_accounted.legitimately_invalidated = 0;
    zero_facts_all_accounted.discharged = 0;
    zero_facts_all_accounted.retained_as_provenance = 0;
    zero_facts_all_accounted.unexplained_loss = 0;
    let zero_facts_line = zero_facts_all_accounted.render_canonical_line();
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&zero_facts_line),
        Err(FactReportParseError::InconsistentFamilyMask { .. })
    ));
    let mut merge_target = base_report;
    assert!(matches!(
        merge_target.merge_same_boundary(&zero_facts_all_accounted),
        Err(FactReportParseError::InconsistentFamilyMask { .. })
    ));

    // S4d: unexplained_loss > 0 with ALL_MASK accounted.
    let mut loss_with_all_accounted = zero_facts_all_accounted;
    loss_with_all_accounted.facts_in = 10;
    loss_with_all_accounted.preserved = 9;
    loss_with_all_accounted.unexplained_loss = 1;
    let loss_all_line = loss_with_all_accounted.render_canonical_line();
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&loss_all_line),
        Err(FactReportParseError::InconsistentFamilyMask { .. })
    ));
    assert!(matches!(
        merge_target.merge_same_boundary(&loss_with_all_accounted),
        Err(FactReportParseError::InconsistentFamilyMask { .. })
    ));

    // Minor #3: leading zeros in canonical integer fields must fail.
    let rendered = base_report.render_canonical_line();
    let leading_zero_u64 = rendered.replace("machine_id=42", "machine_id=0042");
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&leading_zero_u64),
        Err(FactReportParseError::InvalidIntegerValue {
            field: "machine_id",
            ..
        })
    ));
    let leading_zero_u16 = rendered.replace(
        "inventoried_families_mask=511",
        "inventoried_families_mask=0511",
    );
    assert!(matches!(
        FactBoundaryAccountingReport::parse_canonical_line(&leading_zero_u16),
        Err(FactReportParseError::InvalidIntegerValue {
            field: "inventoried_families_mask",
            ..
        })
    ));

    // Minor #3: whitespace-only rule name ("   ") must fail with EmptyRuleName.
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut whitespace_rule_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        53,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let blank_rule_id = whitespace_rule_ledger.intern_rule_name("   ");
    let blank_steps = whitespace_rule_ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::IdentityRemap,
        rule_identifier: blank_rule_id,
        prior_subject: FactSubjectIdentity::SsaValue(1),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
    }]);
    whitespace_rule_ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::SsaValue(1),
        FactValidityScope::MachineEntry,
        SupportingEvidenceKind::CheckedContractClause(0),
        blank_steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(2),
            proof_rule: TranslationBasis::IdentityRemap,
        },
    );
    let rule_errors = validate_boundary_ledger(&whitespace_rule_ledger)
        .expect_err("whitespace-only rule name must fail");
    assert!(
        rule_errors.contains(&FactTransportValidationError::EmptyRuleName {
            fact_id: 0,
            step_index: 0,
            rule_identifier: blank_rule_id,
        })
    );
}

#[test]
fn large_multi_subject_sets_use_open_addressed_dedup_and_subset_checks() {
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );
    let mut ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        99,
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let merge_rule = ledger.intern_rule_name("large_many_to_one_merge");
    let prior_members: Vec<FactSubjectIdentity> =
        (1..=24).map(FactSubjectIdentity::SsaValue).collect();
    let merged_members: Vec<FactSubjectIdentity> =
        (1..=32).map(FactSubjectIdentity::SsaValue).collect();
    let prior_set = ledger.push_multi_subject_set(&prior_members);
    let merged_set = ledger.push_multi_subject_set(&merged_members);
    let evidence = SupportingEvidenceKind::CheckedContractClause(3);
    let steps = ledger.push_transform_steps(&[FactTransformStep {
        boundary,
        translation_basis: TranslationBasis::ManyToOneCarrierMerge,
        rule_identifier: merge_rule,
        prior_subject: FactSubjectIdentity::MultiSubject(prior_set),
        prior_scope: FactValidityScope::MachineEntry,
        prior_evidence: evidence,
    }]);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::MultiSubject(prior_set),
        FactValidityScope::MachineEntry,
        evidence,
        steps,
        BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::MultiSubject(merged_set),
            proof_rule: TranslationBasis::ManyToOneCarrierMerge,
        },
    );
    let report = validate_boundary_ledger(&ledger)
        .expect("large superset many-to-one merge should validate cleanly");
    assert_eq!(report.translated, 1);

    let mut dup_members = merged_members.clone();
    dup_members.push(FactSubjectIdentity::SsaValue(17));
    let dup_set = ledger.push_multi_subject_set(&dup_members);
    ledger.push_fact(
        FactOriginStage::SourceCheck06,
        FactFamily::ArithmeticRange,
        FactSubjectIdentity::MultiSubject(dup_set),
        FactValidityScope::MachineEntry,
        evidence,
        SliceSpan::EMPTY,
        BoundaryDisposition::Preserved,
    );
    let errors = validate_boundary_ledger(&ledger)
        .expect_err("large multi-subject duplicate member must fail");
    assert!(
        errors.contains(&FactTransportValidationError::DuplicateMultiSubjectMember {
            fact_id: 1,
            duplicate_subject: FactSubjectIdentity::SsaValue(17),
        })
    );
}
