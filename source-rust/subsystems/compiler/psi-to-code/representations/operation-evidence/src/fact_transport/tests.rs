// Unit tests for native fact-transport tables and proved-value-range boundary verification.

use super::*;
use crate::value_ranges::{MachineValueRanges, SealedIndexOrder};
use semantic_vocabulary::fact_transport::FactOriginStage;

fn non_zero_machine(raw: u64) -> MachineId {
    MachineId::new(raw).expect("non-zero machine id")
}

fn non_zero_contract(raw: u64) -> ContractId {
    ContractId::new(raw).expect("non-zero contract id")
}

fn non_zero_value(raw: u64) -> ValueId {
    ValueId::new(raw).expect("non-zero value id")
}

fn non_zero_operation(raw: u64) -> OperationId {
    OperationId::new(raw).expect("non-zero operation id")
}

fn non_zero_obligation(raw: u64) -> ObligationId {
    ObligationId::new(raw).expect("non-zero obligation id")
}

fn closed_range(min: i128, max: i128) -> ValueRange {
    ValueRange::new(min, max).expect("valid closed interval")
}

fn sample_digest(seed: u8) -> [u8; 32] {
    let mut digest = [0u8; 32];
    for (byte_index, slot) in digest.iter_mut().enumerate() {
        *slot = seed.wrapping_add(byte_index as u8).max(1);
    }
    digest
}

#[test]
fn empty_builder_allocates_nothing_and_proved_ranges_stays_none() {
    let built = NativeFactTransportBuilder::default().build();
    assert!(built.is_none());
    let empty = ProvedValueRanges::empty();
    assert!(empty.is_empty());
    assert!(empty.fact_transport().is_none());
    assert!(empty.verify_transport_integrity().is_ok());
}

#[test]
fn entry_range_and_order_provenance_canonicalize_and_reject_tampering() {
    let machine = non_zero_machine(11);
    let contract = non_zero_contract(22);
    let first_value = non_zero_value(100);
    let second_value = non_zero_value(200);

    let range_row = EntryContractRangeProvenance::new(
        machine,
        contract,
        first_value,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(5),
        closed_range(0, 64),
    );
    assert!(range_row.has_canonical_identity());
    assert_eq!(
        range_row.supporting_evidence(),
        SupportingEvidenceKind::CheckedContractClause(0)
    );

    // Pass operands in reversed order (200, 100) with LESS; canonical form must swap and reverse.
    let order_row = EntryContractOrderProvenance::new(
        machine,
        contract,
        second_value,
        first_value,
        EntryContractClauseOrigin::SourceCheckedRequires { clause_index: 1 },
        sample_digest(9),
        ValueOrder::LESS,
    );
    assert_eq!(order_row.left, first_value);
    assert_eq!(order_row.right, second_value);
    assert_eq!(order_row.proved_order, ValueOrder::LESS.reversed());
    assert!(order_row.has_canonical_identity());

    let mut builder = NativeFactTransportBuilder::default();
    builder.push_entry_range_provenance(range_row);
    builder.push_entry_order_provenance(order_row);
    let table = builder.build().expect("non-empty builder yields table");
    assert!(table.verify_canonical_identities().is_ok());
    assert_eq!(
        table.entry_range_provenance(machine, first_value),
        &[range_row]
    );
    assert_eq!(
        table.entry_order_provenance(machine, second_value, first_value),
        &[order_row]
    );

    // Tamper proved_range without updating provenance_identity -> must fail closed.
    let mut tampered_row = range_row;
    tampered_row.proved_range = closed_range(0, 1024);
    assert!(!tampered_row.has_canonical_identity());
    let mut tampered_builder = NativeFactTransportBuilder::default();
    tampered_builder.push_entry_range_provenance(tampered_row);
    let tampered_table = tampered_builder.build().expect("table");
    assert_eq!(
        tampered_table.verify_canonical_identities(),
        Err(FactTransportIntegrityError::InvalidEntryRangeProvenance {
            machine,
            value: first_value,
        })
    );

    // Tamper proved_order without updating provenance_identity -> must fail closed.
    let mut tampered_order = order_row;
    tampered_order.proved_order = ValueOrder::EQUAL;
    assert!(!tampered_order.has_canonical_identity());
    let mut tampered_order_builder = NativeFactTransportBuilder::default();
    tampered_order_builder.push_entry_order_provenance(tampered_order);
    let tampered_order_table = tampered_order_builder.build().expect("table");
    assert_eq!(
        tampered_order_table.verify_canonical_identities(),
        Err(FactTransportIntegrityError::InvalidEntryOrderProvenance {
            machine,
            left: first_value,
            right: second_value,
        })
    );
}

#[test]
fn many_to_one_carrier_origins_preserve_both_independent_proof_identities() {
    let machine = non_zero_machine(1138);
    let carrier = PhysicalCarrier::VirtualRegister(7);
    let first_subject = FactSubjectIdentity::OperationSite {
        block_id: 1,
        operation_id: 53,
    };
    let second_subject = FactSubjectIdentity::OperationSite {
        block_id: 1,
        operation_id: 110,
    };
    let first_proof = RetainedProofIdentity {
        obligation: non_zero_obligation(1),
        accepted_fact: sample_digest(53),
        operation: Some(non_zero_operation(53)),
        subject_index: 0,
        disposition: BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: carrier.encoded_carrier_id(),
        },
    };
    let second_proof = RetainedProofIdentity {
        obligation: non_zero_obligation(2),
        accepted_fact: sample_digest(110),
        operation: Some(non_zero_operation(110)),
        subject_index: 0,
        disposition: BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: carrier.encoded_carrier_id(),
        },
    };

    let mut builder = NativeFactTransportBuilder::default();
    builder.push_carrier_origin(machine, carrier, &[first_subject], &[first_proof]);
    builder.push_carrier_origin(machine, carrier, &[second_subject], &[second_proof]);
    let table = builder.build().expect("merged carrier table");
    assert!(table.verify_canonical_identities().is_ok());

    let origins = table
        .carrier_origins(machine, carrier)
        .expect("merged carrier origins");
    assert_eq!(origins.subjects, &[first_subject, second_subject]);
    assert_eq!(origins.proofs.len(), 2);
    assert_eq!(origins.proofs[0].obligation, non_zero_obligation(1));
    assert_eq!(origins.proofs[0].subject_index, 0);
    assert_eq!(origins.proofs[1].obligation, non_zero_obligation(2));
    assert_eq!(origins.proofs[1].subject_index, 1);

    // Dropping the second independent proof identity across a boundary must fail closed.
    let mut dropped_builder = NativeFactTransportBuilder::default();
    dropped_builder.push_carrier_origin(machine, carrier, &[first_subject], &[first_proof]);
    let upstream = ProvedValueRanges::empty().with_fact_transport(Some(table));
    let downstream = ProvedValueRanges::empty().with_fact_transport(dropped_builder.build());
    let boundary = StageBoundary::new(
        FactOriginStage::NativeSelect05,
        FactOriginStage::NativeOptimize06,
    );
    let errors = upstream
        .verify_transport_boundary(&downstream, boundary)
        .expect_err("dropping second independent proof identity on shared carrier must fail");
    assert!(errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::UnexplainedFactLoss {
            fact_family: FactFamily::OperationSafetyObligation,
            ..
        }
    )));
}

#[test]
fn boundary_verification_passes_identical_ranges_and_catches_drop_and_mutation() {
    let machine = non_zero_machine(1);
    let contract = non_zero_contract(1);
    let parameter_value = non_zero_value(10);
    let index_value = non_zero_value(11);
    let length_value = non_zero_value(12);
    let operation = non_zero_operation(30);
    let obligation = non_zero_obligation(40);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeAdmit00,
        FactOriginStage::NativeTargetLower04,
    );

    let mut transport_builder = NativeFactTransportBuilder::default();
    transport_builder.push_entry_range_provenance(EntryContractRangeProvenance::new(
        machine,
        contract,
        parameter_value,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(13),
        closed_range(0, 100),
    ));
    transport_builder.push_sealed_site_fact(SealedSiteFact {
        machine,
        owner: SealedSiteOwner::Operation(operation),
        obligation,
        accepted_fact: sample_digest(41),
        fact_family: FactFamily::OperationSafetyObligation,
        subject: FactSubjectIdentity::OperationSite {
            block_id: 1,
            operation_id: 30,
        },
        validity_scope: FactValidityScope::PostOperation(30),
    });
    let transport_table = transport_builder.build();

    let mut upstream = ProvedValueRanges::from_entries(vec![(
        machine,
        MachineValueRanges {
            parameters: vec![(parameter_value, closed_range(0, 100))],
            return_range: Some(closed_range(1, 10)),
        },
    )])
    .with_fact_transport(transport_table);
    upstream.set_sealed_index_orders(vec![SealedIndexOrder {
        machine,
        operation,
        obligation,
        accepted_fact: sample_digest(77),
        index: index_value,
        length: length_value,
    }]);

    // Identical downstream passes cleanly.
    let downstream_clean = upstream.clone();
    let report = upstream
        .verify_transport_boundary(&downstream_clean, boundary)
        .expect("identical transport should pass");
    assert!(report.is_accounting_clean());
    assert_eq!(report.facts_in, 5);
    assert_eq!(report.preserved, 5);

    // Dropping SealedIndexOrder fails closed with UnexplainedFactLoss.
    let mut downstream_dropped_seal = upstream.clone();
    downstream_dropped_seal.set_sealed_index_orders(Vec::new());
    let dropped_errors = upstream
        .verify_transport_boundary(&downstream_dropped_seal, boundary)
        .expect_err("dropped SealedIndexOrder must fail");
    assert!(dropped_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::UnexplainedFactLoss {
            fact_family: FactFamily::RelationalOrderEquality,
            ..
        }
    )));

    // Widening a parameter ValueRange fails closed with SilentEvidenceSubstitution.
    let mut downstream_widened = ProvedValueRanges::from_entries(vec![(
        machine,
        MachineValueRanges {
            parameters: vec![(parameter_value, closed_range(0, 999))],
            return_range: Some(closed_range(1, 10)),
        },
    )])
    .with_fact_transport(upstream.fact_transport().cloned().map(Arc::new));
    downstream_widened.set_sealed_index_orders(vec![SealedIndexOrder {
        machine,
        operation,
        obligation,
        accepted_fact: sample_digest(77),
        index: index_value,
        length: length_value,
    }]);
    let widened_errors = upstream
        .verify_transport_boundary(&downstream_widened, boundary)
        .expect_err("mutated ValueRange must fail");
    assert!(widened_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentEvidenceSubstitution { .. }
    )));
}

#[test]
fn merged_carrier_preserves_out_of_bounds_subject_index_and_rejects_invalid_translated_proof() {
    let machine = non_zero_machine(404);
    let carrier = PhysicalCarrier::EClass(9);
    let first_subject = FactSubjectIdentity::SsaValue(1);
    let second_subject = FactSubjectIdentity::SsaValue(2);

    // Batch 1 has 1 subject (index 0) but proof references OOB index 1.
    // Merging batch 2 (adding a second subject) must NOT turn index 1 valid.
    let bad_index_proof = RetainedProofIdentity {
        obligation: non_zero_obligation(10),
        accepted_fact: sample_digest(10),
        operation: Some(non_zero_operation(10)),
        subject_index: 1,
        disposition: BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: carrier.encoded_carrier_id(),
        },
    };
    let valid_second_proof = RetainedProofIdentity {
        obligation: non_zero_obligation(11),
        accepted_fact: sample_digest(11),
        operation: Some(non_zero_operation(11)),
        subject_index: 0,
        disposition: BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: carrier.encoded_carrier_id(),
        },
    };
    let mut oob_builder = NativeFactTransportBuilder::default();
    oob_builder.push_carrier_origin(machine, carrier, &[first_subject], &[bad_index_proof]);
    oob_builder.push_carrier_origin(machine, carrier, &[second_subject], &[valid_second_proof]);
    let oob_table = oob_builder.build().expect("non-empty builder yields table");
    assert_eq!(
        oob_table.verify_canonical_identities(),
        Err(FactTransportIntegrityError::InvalidCarrierProof {
            machine,
            carrier,
            obligation: non_zero_obligation(10),
        })
    );

    // A Translated disposition with UNASSIGNED_SITE_ID coordinate must also fail closed.
    let invalid_translated_proof = RetainedProofIdentity {
        obligation: non_zero_obligation(12),
        accepted_fact: sample_digest(12),
        operation: Some(non_zero_operation(12)),
        subject_index: 0,
        disposition: BoundaryDisposition::Translated {
            new_subject: FactSubjectIdentity::SsaValue(UNASSIGNED_SITE_ID),
            proof_rule: semantic_vocabulary::fact_transport::TranslationBasis::IdentityRemap,
        },
    };
    let mut invalid_translated_builder = NativeFactTransportBuilder::default();
    invalid_translated_builder.push_carrier_origin(
        machine,
        carrier,
        &[first_subject],
        &[invalid_translated_proof],
    );
    let invalid_translated_table = invalid_translated_builder
        .build()
        .expect("non-empty builder yields table");
    assert_eq!(
        invalid_translated_table.verify_canonical_identities(),
        Err(FactTransportIntegrityError::InvalidCarrierProof {
            machine,
            carrier,
            obligation: non_zero_obligation(12),
        })
    );
}

#[test]
fn shared_carrier_canonical_sort_and_unbound_subject_drop_and_substitution_fail() {
    let machine = non_zero_machine(500);
    let carrier = PhysicalCarrier::EClass(3);
    let subject_one = FactSubjectIdentity::SsaValue(1);
    let subject_two = FactSubjectIdentity::SsaValue(2);
    let subject_other = FactSubjectIdentity::SsaValue(999);
    let unbound_proof = RetainedProofIdentity {
        obligation: non_zero_obligation(7),
        accepted_fact: sample_digest(7),
        operation: Some(non_zero_operation(7)),
        subject_index: UNASSIGNED_CARRIER_ID,
        disposition: BoundaryDisposition::RetainedAsProvenance {
            physical_carrier: carrier.encoded_carrier_id(),
        },
    };
    let boundary = StageBoundary::new(
        FactOriginStage::NativeSelect05,
        FactOriginStage::NativeOptimize06,
    );

    let mut upstream_builder = NativeFactTransportBuilder::default();
    upstream_builder.push_carrier_origin(
        machine,
        carrier,
        &[subject_one, subject_two],
        &[unbound_proof],
    );
    let upstream = ProvedValueRanges::empty().with_fact_transport(upstream_builder.build());

    // Probe 07C: Reordering the exact same subject set must canonicalize and pass.
    let mut reordered_builder = NativeFactTransportBuilder::default();
    reordered_builder.push_carrier_origin(
        machine,
        carrier,
        &[subject_two, subject_one],
        &[unbound_proof],
    );
    let reordered = ProvedValueRanges::empty().with_fact_transport(reordered_builder.build());
    assert!(
        upstream
            .verify_transport_boundary(&reordered, boundary)
            .is_ok()
    );

    // Probe 07A: Shrinking [S1, S2] -> [S1] with unbound proof must fail closed.
    let mut dropped_builder = NativeFactTransportBuilder::default();
    dropped_builder.push_carrier_origin(machine, carrier, &[subject_one], &[unbound_proof]);
    let dropped = ProvedValueRanges::empty().with_fact_transport(dropped_builder.build());
    let drop_errors = upstream
        .verify_transport_boundary(&dropped, boundary)
        .expect_err("dropping second subject from shared carrier must fail");
    assert!(drop_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentSubjectSubstitution { .. }
    )));

    // Probe 07B: Substituting [S1, S2] -> [S1, S999] with bound subject_index=0 must fail.
    let mut bound_proof = unbound_proof;
    bound_proof.subject_index = 0;
    let mut substituted_builder = NativeFactTransportBuilder::default();
    substituted_builder.push_carrier_origin(
        machine,
        carrier,
        &[subject_one, subject_other],
        &[bound_proof],
    );
    let substituted = ProvedValueRanges::empty().with_fact_transport(substituted_builder.build());
    let substitute_errors = upstream
        .verify_transport_boundary(&substituted, boundary)
        .expect_err("substituting second subject on shared carrier must fail");
    assert!(substitute_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentSubjectSubstitution { .. }
    )));
}

#[test]
fn sealed_site_family_scope_and_carrier_proof_disposition_tampering_fail() {
    let machine = non_zero_machine(600);
    let operation = non_zero_operation(60);
    let obligation = non_zero_obligation(61);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );

    let base_site_fact = SealedSiteFact {
        machine,
        owner: SealedSiteOwner::Operation(operation),
        obligation,
        accepted_fact: sample_digest(61),
        fact_family: FactFamily::OwnershipCleanup,
        subject: FactSubjectIdentity::OperationSite {
            block_id: 1,
            operation_id: 60,
        },
        validity_scope: FactValidityScope::MachineEntry,
    };
    let mut upstream_site_builder = NativeFactTransportBuilder::default();
    upstream_site_builder.push_sealed_site_fact(base_site_fact);
    let upstream_site =
        ProvedValueRanges::empty().with_fact_transport(upstream_site_builder.build());

    // Probe 09: Mutating fact_family on SealedSiteFact must fail closed.
    let mut mutated_family = base_site_fact;
    mutated_family.fact_family = FactFamily::SynchronizationEffect;
    let mut family_builder = NativeFactTransportBuilder::default();
    family_builder.push_sealed_site_fact(mutated_family);
    let downstream_family = ProvedValueRanges::empty().with_fact_transport(family_builder.build());
    let family_errors = upstream_site
        .verify_transport_boundary(&downstream_family, boundary)
        .expect_err("SealedSiteFact fact_family mutation must fail");
    assert!(family_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentEvidenceSubstitution { .. }
    )));

    // Probe 10: Narrowing/corrupting validity_scope under Preserved must fail closed.
    let mut mutated_scope = base_site_fact;
    mutated_scope.validity_scope = FactValidityScope::PostOperation(99_999);
    let mut scope_builder = NativeFactTransportBuilder::default();
    scope_builder.push_sealed_site_fact(mutated_scope);
    let downstream_scope = ProvedValueRanges::empty().with_fact_transport(scope_builder.build());
    let scope_errors = upstream_site
        .verify_transport_boundary(&downstream_scope, boundary)
        .expect_err("SealedSiteFact validity_scope mutation must fail");
    assert!(scope_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentEvidenceSubstitution { .. }
    )));

    // Probe 08: Mutating RetainedProofIdentity.disposition must fail closed.
    let carrier = PhysicalCarrier::VirtualRegister(12);
    let subject = FactSubjectIdentity::SsaValue(12);
    let upstream_proof = RetainedProofIdentity {
        obligation,
        accepted_fact: sample_digest(62),
        operation: Some(operation),
        subject_index: 0,
        disposition: BoundaryDisposition::Preserved,
    };
    let mut upstream_carrier_builder = NativeFactTransportBuilder::default();
    upstream_carrier_builder.push_carrier_origin(machine, carrier, &[subject], &[upstream_proof]);
    let upstream_carrier =
        ProvedValueRanges::empty().with_fact_transport(upstream_carrier_builder.build());

    let mut tampered_proof = upstream_proof;
    tampered_proof.disposition = BoundaryDisposition::Discharged {
        reason: semantic_vocabulary::fact_transport::DischargeReason::ProvenDeadSiteEliminated,
        witness_site: 999,
    };
    let mut tampered_carrier_builder = NativeFactTransportBuilder::default();
    tampered_carrier_builder.push_carrier_origin(machine, carrier, &[subject], &[tampered_proof]);
    let downstream_carrier =
        ProvedValueRanges::empty().with_fact_transport(tampered_carrier_builder.build());
    let disposition_errors = upstream_carrier
        .verify_transport_boundary(&downstream_carrier, boundary)
        .expect_err("RetainedProofIdentity disposition mutation must fail");
    assert!(disposition_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentEvidenceSubstitution { .. }
    )));
}

#[test]
fn empty_carrier_zero_proof_carrier_and_identity_hardening_are_enforced() {
    let machine = non_zero_machine(700);
    let contract = non_zero_contract(701);
    let first_value = non_zero_value(10);
    let carrier = PhysicalCarrier::VirtualRegister(4);
    let other_carrier = PhysicalCarrier::VirtualRegister(5);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeSelect05,
        FactOriginStage::NativeOptimize06,
    );

    // Probe 06A: Empty push_carrier_origin allocates nothing; manually built empty entry fails.
    let mut empty_push_builder = NativeFactTransportBuilder::default();
    empty_push_builder.push_carrier_origin(machine, carrier, &[], &[]);
    assert!(empty_push_builder.build().is_none());

    let manual_empty_table = NativeFactTransportTable {
        carrier_entries: Arc::from([PhysicalCarrierEntry {
            machine,
            carrier,
            subject_offset: 0,
            subject_len: 0,
            proof_offset: 0,
            proof_len: 0,
        }]),
        ..NativeFactTransportTable::default()
    };
    assert_eq!(
        manual_empty_table.verify_canonical_identities(),
        Err(FactTransportIntegrityError::EmptyCarrierEntry { machine, carrier })
    );

    // Non-panicking carrier_origins_for_entry on out-of-bounds PhysicalCarrierEntry.
    let out_of_bounds_entry = PhysicalCarrierEntry {
        machine,
        carrier,
        subject_offset: 99,
        subject_len: 5,
        proof_offset: 0,
        proof_len: 0,
    };
    assert!(
        NativeFactTransportTable::default()
            .carrier_origins_for_entry(&out_of_bounds_entry)
            .is_none()
    );

    // Probe 06B: Single-subject zero-proof carrier drop and mutation must fail closed.
    let mut zero_proof_builder = NativeFactTransportBuilder::default();
    zero_proof_builder.push_carrier_origin(
        machine,
        carrier,
        &[FactSubjectIdentity::SsaValue(10)],
        &[],
    );
    let zero_proof_upstream =
        ProvedValueRanges::empty().with_fact_transport(zero_proof_builder.build());
    assert!(
        zero_proof_upstream
            .verify_transport_boundary(&zero_proof_upstream, boundary)
            .is_ok()
    );
    let drop_zero_proof_errors = zero_proof_upstream
        .verify_transport_boundary(&ProvedValueRanges::empty(), boundary)
        .expect_err("dropping single-subject zero-proof carrier must fail");
    assert!(drop_zero_proof_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::UnexplainedFactLoss { .. }
    )));
    let mut mutated_zero_proof_builder = NativeFactTransportBuilder::default();
    mutated_zero_proof_builder.push_carrier_origin(
        machine,
        carrier,
        &[FactSubjectIdentity::SsaValue(99)],
        &[],
    );
    let mutated_zero_proof =
        ProvedValueRanges::empty().with_fact_transport(mutated_zero_proof_builder.build());
    let mutate_zero_proof_errors = zero_proof_upstream
        .verify_transport_boundary(&mutated_zero_proof, boundary)
        .expect_err("mutating single-subject zero-proof carrier must fail");
    assert!(mutate_zero_proof_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::SilentSubjectSubstitution { .. }
    )));

    // Probe 04: Translated with MultiSubject on RetainedProofIdentity must fail.
    let mut multi_translated_builder = NativeFactTransportBuilder::default();
    multi_translated_builder.push_carrier_origin(
        machine,
        carrier,
        &[FactSubjectIdentity::SsaValue(1)],
        &[RetainedProofIdentity {
            obligation: non_zero_obligation(1),
            accepted_fact: sample_digest(1),
            operation: None,
            subject_index: 0,
            disposition: BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::MultiSubject(
                    semantic_vocabulary::fact_transport::MultiSubjectSet::new(0, 1),
                ),
                proof_rule: semantic_vocabulary::fact_transport::TranslationBasis::IdentityRemap,
            },
        }],
    );
    assert!(matches!(
        multi_translated_builder
            .build()
            .expect("table")
            .verify_canonical_identities(),
        Err(FactTransportIntegrityError::InvalidCarrierProof { .. })
    ));

    // Probe 05: Mismatched or invalid-tag physical_carrier on RetainedAsProvenance must fail.
    for bad_carrier_id in [other_carrier.encoded_carrier_id(), 0xC000_0000] {
        let mut mismatched_carrier_builder = NativeFactTransportBuilder::default();
        mismatched_carrier_builder.push_carrier_origin(
            machine,
            carrier,
            &[FactSubjectIdentity::SsaValue(1)],
            &[RetainedProofIdentity {
                obligation: non_zero_obligation(2),
                accepted_fact: sample_digest(2),
                operation: None,
                subject_index: 0,
                disposition: BoundaryDisposition::RetainedAsProvenance {
                    physical_carrier: bad_carrier_id,
                },
            }],
        );
        assert!(matches!(
            mismatched_carrier_builder
                .build()
                .expect("table")
                .verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidCarrierProof { .. })
        ));
    }

    // Probe 01: Forged DeclaredCarrierType clause_digest must fail has_canonical_identity().
    let forged_declared = EntryContractRangeProvenance::new(
        machine,
        contract,
        first_value,
        EntryContractClauseOrigin::DeclaredCarrierType,
        sample_digest(99),
        closed_range(0, 255),
    );
    assert!(!forged_declared.has_canonical_identity());
    let valid_declared = EntryContractRangeProvenance::for_declared_carrier(
        machine,
        contract,
        first_value,
        closed_range(0, 255),
    );
    assert!(valid_declared.has_canonical_identity());

    // Probe 02: Self-order left == right must fail has_canonical_identity().
    let self_order = EntryContractOrderProvenance::new(
        machine,
        contract,
        first_value,
        first_value,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(4),
        ValueOrder::LESS,
    );
    assert!(!self_order.has_canonical_identity());
}

#[test]
fn multi_row_reflexivity_and_deterministic_sort_key_dedup_hold_across_all_five_tables() {
    let machine = non_zero_machine(800);
    let contract_one = non_zero_contract(1);
    let contract_two = non_zero_contract(2);
    let value_one = non_zero_value(10);
    let value_two = non_zero_value(20);
    let value_three = non_zero_value(30);
    let operation = non_zero_operation(80);
    let obligation = non_zero_obligation(81);
    let carrier = PhysicalCarrier::SelectedInstruction(8);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );

    // Probe 03: Dedup with interleaved contracts (1, 2, 1) must deduplicate to 2 rows.
    let range_contract_one = EntryContractRangeProvenance::new(
        machine,
        contract_one,
        value_one,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(1),
        closed_range(0, 100),
    );
    let range_contract_one_second_clause = EntryContractRangeProvenance::new(
        machine,
        contract_one,
        value_one,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(2),
        closed_range(10, 50),
    );
    let range_contract_two = EntryContractRangeProvenance::new(
        machine,
        contract_two,
        value_one,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(1),
        closed_range(0, 100),
    );
    let order_contract_one = EntryContractOrderProvenance::new(
        machine,
        contract_one,
        value_one,
        value_two,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(3),
        ValueOrder::LESS,
    );
    let order_contract_one_second = EntryContractOrderProvenance::new(
        machine,
        contract_one,
        value_one,
        value_two,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(4),
        ValueOrder::LESS_OR_EQUAL,
    );
    let order_contract_two = EntryContractOrderProvenance::new(
        machine,
        contract_two,
        value_one,
        value_two,
        EntryContractClauseOrigin::Requires { clause_index: 0 },
        sample_digest(3),
        ValueOrder::LESS,
    );

    let mut dedup_builder = NativeFactTransportBuilder::default();
    dedup_builder.push_entry_range_provenance(range_contract_one);
    dedup_builder.push_entry_range_provenance(range_contract_two);
    dedup_builder.push_entry_range_provenance(range_contract_one);
    dedup_builder.push_entry_order_provenance(order_contract_one);
    dedup_builder.push_entry_order_provenance(order_contract_two);
    dedup_builder.push_entry_order_provenance(order_contract_one);
    let dedup_table = dedup_builder.build().expect("dedup table");
    assert_eq!(dedup_table.all_entry_range_provenance().len(), 2);
    assert_eq!(dedup_table.all_entry_order_provenance().len(), 2);

    // Probes 11A-11E: Identical upstream == downstream with 2 rows sharing coarse key
    // across all 5 tables must satisfy reflexivity.
    let mut builder = NativeFactTransportBuilder::default();
    builder.push_entry_range_provenance(range_contract_one);
    builder.push_entry_range_provenance(range_contract_one_second_clause);
    builder.push_entry_order_provenance(order_contract_one);
    builder.push_entry_order_provenance(order_contract_one_second);
    builder.push_sealed_site_fact(SealedSiteFact {
        machine,
        owner: SealedSiteOwner::Operation(operation),
        obligation,
        accepted_fact: sample_digest(11),
        fact_family: FactFamily::OwnershipCleanup,
        subject: FactSubjectIdentity::OperationSite {
            block_id: 1,
            operation_id: 80,
        },
        validity_scope: FactValidityScope::PostOperation(80),
    });
    builder.push_sealed_site_fact(SealedSiteFact {
        machine,
        owner: SealedSiteOwner::Operation(operation),
        obligation,
        accepted_fact: sample_digest(12),
        fact_family: FactFamily::OperationSafetyObligation,
        subject: FactSubjectIdentity::OperationSite {
            block_id: 1,
            operation_id: 80,
        },
        validity_scope: FactValidityScope::PostOperation(80),
    });
    builder.push_carrier_origin(
        machine,
        carrier,
        &[
            FactSubjectIdentity::SsaValue(10),
            FactSubjectIdentity::SsaValue(20),
        ],
        &[
            RetainedProofIdentity {
                obligation,
                accepted_fact: sample_digest(21),
                operation: Some(operation),
                subject_index: 0,
                disposition: BoundaryDisposition::RetainedAsProvenance {
                    physical_carrier: carrier.encoded_carrier_id(),
                },
            },
            RetainedProofIdentity {
                obligation,
                accepted_fact: sample_digest(22),
                operation: Some(operation),
                subject_index: 1,
                disposition: BoundaryDisposition::Preserved,
            },
        ],
    );

    let mut reflexive = ProvedValueRanges::empty().with_fact_transport(builder.build());
    reflexive.set_sealed_index_orders(vec![
        SealedIndexOrder {
            machine,
            operation,
            obligation,
            accepted_fact: sample_digest(31),
            index: value_one,
            length: value_two,
        },
        SealedIndexOrder {
            machine,
            operation,
            obligation,
            accepted_fact: sample_digest(32),
            index: value_two,
            length: value_three,
        },
    ]);
    let report = reflexive
        .verify_transport_boundary(&reflexive, boundary)
        .expect("multi-row tables must satisfy reflexivity");
    assert!(report.is_accounting_clean());
    assert_eq!(report.facts_in, 10);
}

#[test]
fn core_proved_value_ranges_integrity_unsorted_params_is_empty_and_boundary_ledgers_hold() {
    let machine = non_zero_machine(900);
    let value_one = non_zero_value(1);
    let value_two = non_zero_value(2);
    let operation = non_zero_operation(90);
    let obligation = non_zero_obligation(91);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );

    // is_empty() handles explicitly attached empty NativeFactTransportTable.
    let attached_empty = ProvedValueRanges::empty()
        .with_fact_transport(Some(Arc::new(NativeFactTransportTable::default())));
    assert!(attached_empty.is_empty());

    // Probe 12A: Zero accepted_fact on SealedIndexOrder must fail verify_transport_integrity.
    let mut zero_seal_downstream = ProvedValueRanges::empty();
    zero_seal_downstream.set_sealed_index_orders(vec![SealedIndexOrder {
        machine,
        operation,
        obligation,
        accepted_fact: [0u8; 32],
        index: value_one,
        length: value_two,
    }]);
    assert!(matches!(
        zero_seal_downstream.verify_transport_integrity(),
        Err(FactTransportIntegrityError::InvalidSealedIndexOrder { .. })
    ));
    assert!(
        ProvedValueRanges::empty()
            .verify_transport_boundary(&zero_seal_downstream, boundary)
            .is_err()
    );

    // Probe 12B: Inverted ValueRange { min > max } must fail verify_transport_integrity.
    let inverted_parameter = ProvedValueRanges::from_entries(vec![(
        machine,
        MachineValueRanges {
            parameters: vec![(value_one, ValueRange { min: 100, max: 0 })],
            return_range: None,
        },
    )]);
    assert!(matches!(
        inverted_parameter.verify_transport_integrity(),
        Err(FactTransportIntegrityError::InvalidParameterRange { .. })
    ));
    let inverted_return = ProvedValueRanges::from_entries(vec![(
        machine,
        MachineValueRanges {
            parameters: Vec::new(),
            return_range: Some(ValueRange { min: 50, max: 10 }),
        },
    )]);
    assert!(matches!(
        inverted_return.verify_transport_integrity(),
        Err(FactTransportIntegrityError::InvalidReturnRange { .. })
    ));

    // Probe 12C: Unsorted parameters passed to from_entries are sorted and reflexive.
    let unsorted_input = ProvedValueRanges::from_entries(vec![(
        machine,
        MachineValueRanges {
            parameters: vec![
                (value_two, closed_range(0, 20)),
                (value_one, closed_range(0, 10)),
            ],
            return_range: None,
        },
    )]);
    assert!(
        unsorted_input
            .verify_transport_boundary(&unsorted_input, boundary)
            .is_ok()
    );

    // Probe 12D: Dropping embedded boundary_ledgers downstream must fail closed.
    let embedded_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        machine.get(),
        FactFamily::ArithmeticRange.bit_mask(),
    );
    let mut ledger_builder = NativeFactTransportBuilder::default();
    ledger_builder.push_boundary_ledger(embedded_ledger);
    let upstream_with_ledger =
        ProvedValueRanges::empty().with_fact_transport(ledger_builder.build());
    assert!(
        upstream_with_ledger
            .verify_transport_boundary(&upstream_with_ledger, boundary)
            .is_ok()
    );
    let dropped_ledger_errors = upstream_with_ledger
        .verify_transport_boundary(&ProvedValueRanges::empty(), boundary)
        .expect_err("dropping embedded boundary_ledgers downstream must fail");
    assert!(dropped_ledger_errors.iter().any(|error| matches!(
        error,
        FactTransportValidationError::UnexplainedFactLoss { .. }
    )));
}

#[test]
fn multi_family_embedded_boundary_ledger_accounts_all_families_on_preserve_merge_and_drop() {
    let machine = non_zero_machine(950);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );

    let all_family_ledger = FactBoundaryLedger::new(
        CompilerImplementation::Rust,
        boundary,
        machine.get(),
        FactFamily::ALL_MASK,
    );
    let mut builder = NativeFactTransportBuilder::default();
    builder.push_boundary_ledger(all_family_ledger);
    let ranges = ProvedValueRanges::empty().with_fact_transport(builder.build());

    let single_report = ranges
        .verify_transport_boundary(&ranges, boundary)
        .expect("clean 9-family embedded ledger must pass");
    assert!(single_report.is_accounting_clean());
    assert_eq!(single_report.facts_in, 9);
    assert_eq!(single_report.preserved, 9);
    assert_eq!(
        single_report.inventoried_families_mask,
        FactFamily::ALL_MASK
    );
    assert_eq!(single_report.accounted_families_mask, FactFamily::ALL_MASK);
    assert_eq!(single_report.inventoried_families_total, 9);
    assert_eq!(single_report.inventoried_families_accounted, 9);

    let mut merged_corpus_report = single_report;
    merged_corpus_report
        .merge_same_boundary(&single_report)
        .expect("merging two clean 9/9 reports must succeed");
    assert!(merged_corpus_report.is_accounting_clean());
    assert_eq!(
        merged_corpus_report.inventoried_families_mask,
        FactFamily::ALL_MASK
    );
    assert_eq!(
        merged_corpus_report.accounted_families_mask,
        FactFamily::ALL_MASK
    );
    assert_eq!(merged_corpus_report.inventoried_families_total, 9);
    assert_eq!(merged_corpus_report.inventoried_families_accounted, 9);

    // Dropping the 9-family embedded ledger must mark all 9 families unexplained.
    let dropped_ledger = ranges.account_transport_boundary(&ProvedValueRanges::empty(), boundary);
    let dropped_summary =
        semantic_vocabulary::fact_transport::summarize_boundary_ledger(&dropped_ledger);
    assert_eq!(dropped_summary.unexplained_loss, 9);
    assert_eq!(
        dropped_summary.inventoried_families_mask,
        FactFamily::ALL_MASK
    );
    assert_eq!(dropped_summary.accounted_families_mask, 0);
    assert_eq!(dropped_summary.inventoried_families_accounted, 0);
    let dropped_errors = ranges
        .verify_transport_boundary(&ProvedValueRanges::empty(), boundary)
        .expect_err("dropping 9-family embedded ledger must fail");
    for family in FactFamily::ALL {
        assert!(dropped_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss { fact_family, .. }
                if *fact_family == family
        )));
    }
}

#[test]
fn duplicate_machine_duplicate_parameter_declared_carrier_order_and_self_index_order_fail() {
    let machine = non_zero_machine(960);
    let contract = non_zero_contract(961);
    let first_value = non_zero_value(10);
    let second_value = non_zero_value(20);
    let operation = non_zero_operation(962);
    let obligation = non_zero_obligation(963);
    let boundary = StageBoundary::new(
        FactOriginStage::NativeTargetLower04,
        FactOriginStage::NativeSelect05,
    );

    // Minor N1: Duplicate MachineId in ProvedValueRanges::from_entries must fail integrity.
    let duplicate_machine = ProvedValueRanges::from_entries(vec![
        (
            machine,
            MachineValueRanges {
                parameters: vec![(first_value, closed_range(0, 10))],
                return_range: None,
            },
        ),
        (
            machine,
            MachineValueRanges {
                parameters: vec![(first_value, closed_range(0, 20))],
                return_range: None,
            },
        ),
    ]);
    assert_eq!(
        duplicate_machine.verify_transport_integrity(),
        Err(FactTransportIntegrityError::DuplicateMachineFacts { machine })
    );
    assert!(
        duplicate_machine
            .verify_transport_boundary(&duplicate_machine, boundary)
            .is_err()
    );

    // Minor N1: Duplicate parameter ValueId in one machine must fail integrity.
    let duplicate_parameter = ProvedValueRanges::from_entries(vec![(
        machine,
        MachineValueRanges {
            parameters: vec![
                (first_value, closed_range(0, 10)),
                (first_value, closed_range(0, 20)),
            ],
            return_range: None,
        },
    )]);
    assert_eq!(
        duplicate_parameter.verify_transport_integrity(),
        Err(FactTransportIntegrityError::DuplicateParameterRange {
            machine,
            value: first_value,
        })
    );
    assert!(
        duplicate_parameter
            .verify_transport_boundary(&duplicate_parameter, boundary)
            .is_err()
    );

    // Minor N2: EntryContractOrderProvenance with DeclaredCarrierType must fail.
    let declared_carrier_order = EntryContractOrderProvenance::new(
        machine,
        contract,
        first_value,
        second_value,
        EntryContractClauseOrigin::DeclaredCarrierType,
        sample_digest(44),
        ValueOrder::LESS,
    );
    assert!(!declared_carrier_order.has_canonical_identity());
    let mut order_builder = NativeFactTransportBuilder::default();
    order_builder.push_entry_order_provenance(declared_carrier_order);
    assert_eq!(
        order_builder
            .build()
            .expect("table")
            .verify_canonical_identities(),
        Err(FactTransportIntegrityError::InvalidEntryOrderProvenance {
            machine,
            left: first_value,
            right: second_value,
        })
    );

    // Minor N2: SealedIndexOrder with index == length must fail verify_transport_integrity.
    let mut self_index_order = ProvedValueRanges::empty();
    self_index_order.set_sealed_index_orders(vec![SealedIndexOrder {
        machine,
        operation,
        obligation,
        accepted_fact: sample_digest(55),
        index: first_value,
        length: first_value,
    }]);
    assert_eq!(
        self_index_order.verify_transport_integrity(),
        Err(FactTransportIntegrityError::InvalidSealedIndexOrder {
            machine,
            operation,
            obligation,
        })
    );
    assert!(
        self_index_order
            .verify_transport_boundary(&self_index_order, boundary)
            .is_err()
    );
}

#[test]
fn multi_batch_carrier_merge_sorts_dedups_and_reconciles_proofs() {
    let machine = MachineId::new(17).expect("machine");
    let carrier = PhysicalCarrier::VirtualRegister(9);
    let subj_a = FactSubjectIdentity::SsaValue(1);
    let subj_b = FactSubjectIdentity::SsaValue(2);
    let subj_c = FactSubjectIdentity::SsaValue(3);
    let ob1 = ObligationId::new(11).expect("obligation");
    let ob2 = ObligationId::new(22).expect("obligation");
    let op1 = Some(OperationId::new(31).expect("operation"));
    let op2 = Some(OperationId::new(32).expect("operation"));

    let mut builder = NativeFactTransportBuilder::default();
    builder.push_carrier_origin(
        machine,
        carrier,
        &[subj_c, subj_a],
        &[
            RetainedProofIdentity {
                obligation: ob2,
                accepted_fact: sample_digest(2),
                operation: op2,
                subject_index: 0,
                disposition: BoundaryDisposition::RetainedAsProvenance {
                    physical_carrier: carrier.encoded_carrier_id(),
                },
            },
            RetainedProofIdentity {
                obligation: ob1,
                accepted_fact: sample_digest(1),
                operation: op1,
                subject_index: 1,
                disposition: BoundaryDisposition::RetainedAsProvenance {
                    physical_carrier: carrier.encoded_carrier_id(),
                },
            },
        ],
    );
    builder.push_carrier_origin(
        machine,
        carrier,
        &[subj_b, subj_a],
        &[
            RetainedProofIdentity {
                obligation: ob1,
                accepted_fact: sample_digest(1),
                operation: op1,
                subject_index: 1,
                disposition: BoundaryDisposition::RetainedAsProvenance {
                    physical_carrier: carrier.encoded_carrier_id(),
                },
            },
            RetainedProofIdentity {
                obligation: ob1,
                accepted_fact: sample_digest(3),
                operation: op2,
                subject_index: 0,
                disposition: BoundaryDisposition::RetainedAsProvenance {
                    physical_carrier: carrier.encoded_carrier_id(),
                },
            },
        ],
    );
    let table = builder.build().expect("merged carrier table");
    table
        .verify_canonical_identities()
        .expect("merged carrier table must verify canonically");
    let origins = table
        .carrier_origins(machine, carrier)
        .expect("carrier origins");
    assert_eq!(origins.subjects, &[subj_a, subj_b, subj_c]);
    assert_eq!(origins.proofs.len(), 3);
    assert_eq!(origins.proofs[0].subject_index, 0);
    assert_eq!(origins.proofs[1].subject_index, 1);
    assert_eq!(origins.proofs[2].subject_index, 2);

    assert!(sorted_subjects_is_subset(
        &[subj_a, subj_c],
        &[subj_a, subj_b, subj_c]
    ));
    assert!(!sorted_subjects_is_subset(
        &[subj_a, subj_c],
        &[subj_a, subj_b]
    ));
}
