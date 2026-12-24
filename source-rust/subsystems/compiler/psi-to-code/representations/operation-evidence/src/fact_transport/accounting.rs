// Witness digests, downstream proof matching, and proved-value-range boundary accounting.
// Mirrors Omega `operation-evidence/fact_transport/accounting.omg`.

use super::*;

pub(super) fn parameter_range_witness_digest(
    machine: MachineId,
    value: ValueId,
    range: ValueRange,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PROVED_PARAMETER_RANGE_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.u64(value.get());
    encoder.raw(&range.min.to_le_bytes());
    encoder.raw(&range.max.to_le_bytes());
    encoder.finish()
}

pub(super) fn return_range_witness_digest(machine: MachineId, range: ValueRange) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PROVED_RETURN_RANGE_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.raw(&range.min.to_le_bytes());
    encoder.raw(&range.max.to_le_bytes());
    encoder.finish()
}

pub(super) fn parameter_order_witness_digest(
    machine: MachineId,
    left: ValueId,
    right: ValueId,
    order: ValueOrder,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PROVED_PARAMETER_ORDER_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.u64(left.get());
    encoder.u64(right.get());
    encoder.byte(order.raw_bits());
    encoder.finish()
}

pub(super) fn distinct_nonzero_digest(mut digest: [u8; 32], avoid: [u8; 32]) -> [u8; 32] {
    if digest == avoid {
        digest[0] ^= 0x01;
    }
    if digest == [0u8; 32] {
        digest[0] = 0x01;
        if digest == avoid {
            digest[0] = 0x02;
        }
    }
    digest
}

pub(super) fn encode_validity_scope(encoder: &mut DomainDigestEncoder, scope: FactValidityScope) {
    match scope {
        FactValidityScope::MachineEntry => encoder.byte(0),
        FactValidityScope::BlockDominated(site) => {
            encoder.byte(1);
            encoder.u64(site);
        }
        FactValidityScope::BranchEdge(site) => {
            encoder.byte(2);
            encoder.u64(site);
        }
        FactValidityScope::PostOperation(site) => {
            encoder.byte(3);
            encoder.u64(site);
        }
        FactValidityScope::LoopInvariant(site) => {
            encoder.byte(4);
            encoder.u64(site);
        }
        FactValidityScope::LoanLifetime(site) => {
            encoder.byte(5);
            encoder.u64(site);
        }
        FactValidityScope::InvariantWindow(site) => {
            encoder.byte(6);
            encoder.u64(site);
        }
    }
}

pub(super) fn encode_subject_identity(
    encoder: &mut DomainDigestEncoder,
    subject: FactSubjectIdentity,
) {
    match subject {
        FactSubjectIdentity::SsaValue(value_id) => {
            encoder.byte(0);
            encoder.u64(value_id);
        }
        FactSubjectIdentity::ExactStorageVersion {
            storage_target_id,
            storage_version,
        } => {
            encoder.byte(1);
            encoder.u64(storage_target_id);
            encoder.u64(storage_version);
        }
        FactSubjectIdentity::OperationSite {
            block_id,
            operation_id,
        } => {
            encoder.byte(2);
            encoder.u64(block_id);
            encoder.u64(operation_id);
        }
        FactSubjectIdentity::EdgeSite(edge_id) => {
            encoder.byte(3);
            encoder.u64(edge_id);
        }
        FactSubjectIdentity::TerminatorSite(terminator_id) => {
            encoder.byte(4);
            encoder.u64(terminator_id);
        }
        FactSubjectIdentity::MultiSubject(subject_set) => {
            encoder.byte(5);
            encoder.u32(subject_set.offset);
            encoder.u32(subject_set.count);
        }
    }
}

pub(super) fn encode_boundary_disposition(
    encoder: &mut DomainDigestEncoder,
    disposition: BoundaryDisposition,
) {
    match disposition {
        BoundaryDisposition::Preserved => encoder.byte(0),
        BoundaryDisposition::Translated {
            new_subject,
            proof_rule,
        } => {
            encoder.byte(1);
            encode_subject_identity(encoder, new_subject);
            encoder.byte(proof_rule as u8);
        }
        BoundaryDisposition::LegitimatelyInvalidated {
            reason,
            barrier_site,
        } => {
            encoder.byte(2);
            encoder.byte(reason as u8);
            encoder.u64(barrier_site);
        }
        BoundaryDisposition::Discharged {
            reason,
            witness_site,
        } => {
            encoder.byte(3);
            encoder.byte(reason as u8);
            encoder.u64(witness_site);
        }
        BoundaryDisposition::RetainedAsProvenance { physical_carrier } => {
            encoder.byte(4);
            encoder.u32(physical_carrier);
        }
        BoundaryDisposition::UnexplainedLoss => encoder.byte(5),
    }
}

pub(super) fn mutated_sealed_site_witness_digest(
    candidate: &SealedSiteFact,
    avoid: [u8; 32],
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(SEALED_SITE_MUTATION_WITNESS_DOMAIN);
    encoder.u64(candidate.machine.get());
    encoder.u64(candidate.obligation.get());
    encoder.raw(&candidate.accepted_fact);
    encoder.byte(candidate.fact_family.bit_index());
    encode_subject_identity(&mut encoder, candidate.subject);
    encode_validity_scope(&mut encoder, candidate.validity_scope);
    distinct_nonzero_digest(encoder.finish(), avoid)
}

pub(super) fn mutated_carrier_proof_disposition_digest(
    candidate: &RetainedProofIdentity,
    avoid: [u8; 32],
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(CARRIER_PROOF_DISPOSITION_WITNESS_DOMAIN);
    encoder.u64(candidate.obligation.get());
    encoder.raw(&candidate.accepted_fact);
    encoder.u32(candidate.subject_index);
    encode_boundary_disposition(&mut encoder, candidate.disposition);
    distinct_nonzero_digest(encoder.finish(), avoid)
}

pub(super) fn carrier_subject_witness_digest(
    machine: MachineId,
    carrier: PhysicalCarrier,
    subject: FactSubjectIdentity,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(CARRIER_SUBJECT_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.u32(carrier.encoded_carrier_id());
    encode_subject_identity(&mut encoder, subject);
    distinct_nonzero_digest(encoder.finish(), [0u8; 32])
}

pub(super) fn boundary_ledger_witness_digest(ledger: &FactBoundaryLedger) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(BOUNDARY_LEDGER_WITNESS_DOMAIN);
    encoder.byte(match ledger.compiler_implementation {
        CompilerImplementation::Rust => 0,
        CompilerImplementation::Omega => 1,
    });
    encoder.byte(ledger.boundary.from_stage.canonical_tag());
    encoder.byte(ledger.boundary.to_stage.canonical_tag());
    encoder.u64(ledger.machine_id);
    encoder.u16(ledger.inventoried_families_mask);
    encoder.u64(ledger.facts.len() as u64);
    encoder.u64(ledger.consumer_uses.len() as u64);
    encoder.u64(ledger.avoidable_rediscovery_count);
    encoder.u64(ledger.denominators.supported_cases);
    encoder.u64(ledger.denominators.unsupported_cases);
    encoder.u64(ledger.denominators.unresolved_cases);
    encoder.u64(ledger.denominators.inapplicable_cases);
    distinct_nonzero_digest(encoder.finish(), [0u8; 32])
}

pub(super) fn non_matching_leaf_subject(avoid: FactSubjectIdentity) -> FactSubjectIdentity {
    let fallback = FactSubjectIdentity::TerminatorSite(0);
    if avoid != fallback {
        fallback
    } else {
        FactSubjectIdentity::TerminatorSite(1)
    }
}

pub(super) fn sorted_subjects_is_subset(
    required: &[FactSubjectIdentity],
    available: &[FactSubjectIdentity],
) -> bool {
    if required.len() > available.len() {
        return false;
    }
    let mut available_index = 0usize;
    for required_subject in required {
        while available_index < available.len() && &available[available_index] < required_subject {
            available_index += 1;
        }
        if available_index == available.len() || &available[available_index] != required_subject {
            return false;
        }
        available_index += 1;
    }
    true
}

pub(super) fn find_downstream_carrier_proof(
    upstream_origins: PhysicalCarrierOrigins<'_>,
    upstream_proof: &RetainedProofIdentity,
    downstream_origins: PhysicalCarrierOrigins<'_>,
) -> Option<RetainedProofIdentity> {
    let proofs = downstream_origins.proofs;
    let exact_start = proofs.partition_point(|candidate| {
        (
            candidate.obligation,
            candidate.accepted_fact,
            candidate.operation,
        ) < (
            upstream_proof.obligation,
            upstream_proof.accepted_fact,
            upstream_proof.operation,
        )
    });
    for candidate in &proofs[exact_start..] {
        if candidate.obligation != upstream_proof.obligation
            || candidate.accepted_fact != upstream_proof.accepted_fact
            || candidate.operation != upstream_proof.operation
        {
            break;
        }
        if carrier_proof_matches_exact(
            upstream_origins,
            upstream_proof,
            downstream_origins,
            candidate,
        ) {
            return Some(*candidate);
        }
    }

    let obligation_start =
        proofs.partition_point(|candidate| candidate.obligation < upstream_proof.obligation);
    for candidate in &proofs[obligation_start..] {
        if candidate.obligation != upstream_proof.obligation {
            break;
        }
        if candidate.operation == upstream_proof.operation {
            return Some(*candidate);
        }
    }
    None
}

pub(super) fn carrier_proof_matches_exact(
    upstream_origins: PhysicalCarrierOrigins<'_>,
    upstream_proof: &RetainedProofIdentity,
    downstream_origins: PhysicalCarrierOrigins<'_>,
    downstream_proof: &RetainedProofIdentity,
) -> bool {
    if downstream_proof.obligation != upstream_proof.obligation
        || downstream_proof.accepted_fact != upstream_proof.accepted_fact
        || downstream_proof.operation != upstream_proof.operation
        || downstream_proof.disposition != upstream_proof.disposition
    {
        return false;
    }
    match (
        upstream_proof.subject_index == UNASSIGNED_CARRIER_ID,
        downstream_proof.subject_index == UNASSIGNED_CARRIER_ID,
    ) {
        (true, true) => true,
        (false, false) => {
            let upstream_bound = upstream_origins
                .subjects
                .get(upstream_proof.subject_index as usize);
            let downstream_bound = downstream_origins
                .subjects
                .get(downstream_proof.subject_index as usize);
            upstream_bound.is_some() && upstream_bound == downstream_bound
        }
        _ => false,
    }
}

pub(super) fn first_accounted_machine_id(upstream: &ProvedValueRanges) -> u64 {
    if let Some((machine, _, _)) = upstream.machine_facts_iter().next() {
        return machine.get();
    }
    if let Some(order) = upstream.all_sealed_index_orders().first() {
        return order.machine.get();
    }
    if let Some(table) = upstream.fact_transport() {
        if let Some(row) = table.all_entry_range_provenance().first() {
            return row.machine.get();
        }
        if let Some(row) = table.all_entry_order_provenance().first() {
            return row.machine.get();
        }
        if let Some(fact) = table.all_sealed_site_facts().first() {
            return fact.machine.get();
        }
        if let Some(entry) = table.all_carrier_entries().first() {
            return entry.machine.get();
        }
        if let Some(ledger) = table.boundary_ledgers().first() {
            return ledger.machine_id;
        }
    }
    0
}

/// Accounts every established semantic fact in `upstream` against `downstream`
/// across `boundary`, recording `Preserved`, `RetainedAsProvenance`,
/// `UnexplainedLoss`, and downstream `FactConsumerUse` receipts for independent
/// anti-escape-hatch verification.
pub(crate) fn account_proved_value_ranges_boundary(
    upstream: &ProvedValueRanges,
    downstream: &ProvedValueRanges,
    boundary: StageBoundary,
) -> FactBoundaryLedger {
    let primary_machine = first_accounted_machine_id(upstream);
    let mut ledger =
        FactBoundaryLedger::new(CompilerImplementation::Rust, boundary, primary_machine, 0);
    let mut observed_family_mask: u16 = 0;

    // 1. Machine parameter ranges, return ranges, and parameter order relations.
    for (machine_id, ranges, orders) in upstream.machine_facts_iter() {
        for &(value_id, upstream_range) in &ranges.parameters {
            observed_family_mask |= FactFamily::ArithmeticRange.bit_mask();
            let subject = FactSubjectIdentity::SsaValue(value_id.get());
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                parameter_range_witness_digest(machine_id, value_id, upstream_range),
            );
            let downstream_range = downstream
                .machine(machine_id)
                .and_then(|downstream_ranges| downstream_ranges.parameter(value_id));
            match downstream_range {
                Some(observed_range) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    let observed_evidence = SupportingEvidenceKind::SealedObligation(
                        parameter_range_witness_digest(machine_id, value_id, observed_range),
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: value_id.get(),
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }

        if let Some(upstream_return) = ranges.return_range {
            observed_family_mask |= FactFamily::ArithmeticRange.bit_mask();
            let subject = FactSubjectIdentity::TerminatorSite(machine_id.get());
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                return_range_witness_digest(machine_id, upstream_return),
            );
            let downstream_return = downstream
                .machine(machine_id)
                .and_then(|downstream_ranges| downstream_ranges.return_range);
            match downstream_return {
                Some(observed_return) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    let observed_evidence = SupportingEvidenceKind::SealedObligation(
                        return_range_witness_digest(machine_id, observed_return),
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: machine_id.get(),
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }

        for &((left, right), upstream_order) in orders {
            observed_family_mask |= FactFamily::RelationalOrderEquality.bit_mask();
            let subject = if left == right {
                FactSubjectIdentity::SsaValue(left.get())
            } else {
                let pair_set = ledger.push_multi_subject_set(&[
                    FactSubjectIdentity::SsaValue(left.get()),
                    FactSubjectIdentity::SsaValue(right.get()),
                ]);
                FactSubjectIdentity::MultiSubject(pair_set)
            };
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                parameter_order_witness_digest(machine_id, left, right, upstream_order),
            );
            match downstream.parameter_order(machine_id, left, right) {
                Some(observed_order) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::RelationalOrderEquality,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    let observed_evidence = SupportingEvidenceKind::SealedObligation(
                        parameter_order_witness_digest(machine_id, left, right, observed_order),
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: left.get(),
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::RelationalOrderEquality,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }
    }

    // 2. Site-scoped SealedIndexOrder facts.
    for order in upstream.all_sealed_index_orders() {
        observed_family_mask |= FactFamily::RelationalOrderEquality.bit_mask();
        let subject = FactSubjectIdentity::OperationSite {
            block_id: order.machine.get(),
            operation_id: order.operation.get(),
        };
        let scope = FactValidityScope::PostOperation(order.operation.get());
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(order.accepted_fact);
        let downstream_orders = downstream.sealed_index_orders(order.machine);
        let downstream_match = downstream_orders
            .binary_search(order)
            .ok()
            .map(|found_index| &downstream_orders[found_index])
            .or_else(|| {
                let start_index = downstream_orders.partition_point(|candidate| {
                    (candidate.operation, candidate.obligation)
                        < (order.operation, order.obligation)
                });
                downstream_orders.get(start_index).filter(|candidate| {
                    candidate.operation == order.operation
                        && candidate.obligation == order.obligation
                })
            });
        match downstream_match {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_subject =
                    if candidate.index == order.index && candidate.length == order.length {
                        subject
                    } else {
                        FactSubjectIdentity::ExactStorageVersion {
                            storage_target_id: candidate.index.get(),
                            storage_version: candidate.length.get(),
                        }
                    };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: order.operation.get(),
                    use_scope: scope,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject,
                    observed_evidence: SupportingEvidenceKind::SealedObligation(
                        candidate.accepted_fact,
                    ),
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    // 3. Attached NativeFactTransportTable entries (when present on upstream).
    if let Some(upstream_table) = upstream.fact_transport() {
        account_native_transport_table(
            &mut ledger,
            &mut observed_family_mask,
            upstream_table,
            downstream.fact_transport(),
            boundary,
        );
    }

    ledger.inventoried_families_mask = observed_family_mask;
    ledger.denominators.supported_cases = ledger.facts.len() as u64;
    ledger
}

pub(super) fn account_native_transport_table(
    ledger: &mut FactBoundaryLedger,
    observed_family_mask: &mut u16,
    upstream_table: &NativeFactTransportTable,
    downstream_table: Option<&NativeFactTransportTable>,
    boundary: StageBoundary,
) {
    for row in upstream_table.all_entry_range_provenance() {
        *observed_family_mask |= FactFamily::ArithmeticRange.bit_mask();
        let subject = FactSubjectIdentity::SsaValue(row.value.get());
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(row.provenance_identity);
        let downstream_row = downstream_table.and_then(|table| {
            let candidates = table.entry_range_provenance(row.machine, row.value);
            let row_sort_key = row.sort_key();
            candidates
                .binary_search_by_key(&row_sort_key, EntryContractRangeProvenance::sort_key)
                .ok()
                .map(|found_index| &candidates[found_index])
                .or_else(|| {
                    let digest_start = candidates.partition_point(|candidate| {
                        (
                            candidate.contract,
                            candidate.clause_origin,
                            candidate.clause_digest,
                        ) < (row.contract, row.clause_origin, row.clause_digest)
                    });
                    candidates.get(digest_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                            && candidate.clause_digest == row.clause_digest
                    })
                })
                .or_else(|| {
                    let origin_start = candidates.partition_point(|candidate| {
                        (candidate.contract, candidate.clause_origin)
                            < (row.contract, row.clause_origin)
                    });
                    candidates.get(origin_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                    })
                })
        });
        match downstream_row {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::ArithmeticRange,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_evidence = if candidate == row {
                    upstream_evidence
                } else {
                    let recomputed = EntryContractRangeProvenance::compute_identity(
                        candidate.machine,
                        candidate.contract,
                        candidate.value,
                        candidate.clause_origin,
                        candidate.clause_digest,
                        candidate.proved_range,
                    );
                    let digest = if candidate.provenance_identity != row.provenance_identity {
                        candidate.provenance_identity
                    } else {
                        distinct_nonzero_digest(recomputed, row.provenance_identity)
                    };
                    SupportingEvidenceKind::SealedObligation(digest)
                };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: row.value.get(),
                    use_scope: FactValidityScope::MachineEntry,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject: subject,
                    observed_evidence,
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::ArithmeticRange,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    for row in upstream_table.all_entry_order_provenance() {
        *observed_family_mask |= FactFamily::RelationalOrderEquality.bit_mask();
        let subject = if row.left == row.right {
            FactSubjectIdentity::SsaValue(row.left.get())
        } else {
            let pair_set = ledger.push_multi_subject_set(&[
                FactSubjectIdentity::SsaValue(row.left.get()),
                FactSubjectIdentity::SsaValue(row.right.get()),
            ]);
            FactSubjectIdentity::MultiSubject(pair_set)
        };
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(row.provenance_identity);
        let downstream_row = downstream_table.and_then(|table| {
            let candidates = table.entry_order_provenance(row.machine, row.left, row.right);
            let row_sort_key = row.sort_key();
            candidates
                .binary_search_by_key(&row_sort_key, EntryContractOrderProvenance::sort_key)
                .ok()
                .map(|found_index| &candidates[found_index])
                .or_else(|| {
                    let digest_start = candidates.partition_point(|candidate| {
                        (
                            candidate.contract,
                            candidate.clause_origin,
                            candidate.clause_digest,
                        ) < (row.contract, row.clause_origin, row.clause_digest)
                    });
                    candidates.get(digest_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                            && candidate.clause_digest == row.clause_digest
                    })
                })
                .or_else(|| {
                    let origin_start = candidates.partition_point(|candidate| {
                        (candidate.contract, candidate.clause_origin)
                            < (row.contract, row.clause_origin)
                    });
                    candidates.get(origin_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                    })
                })
        });
        match downstream_row {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_evidence = if candidate == row {
                    upstream_evidence
                } else {
                    let recomputed = EntryContractOrderProvenance::compute_identity(
                        candidate.machine,
                        candidate.contract,
                        candidate.left,
                        candidate.right,
                        candidate.clause_origin,
                        candidate.clause_digest,
                        candidate.proved_order,
                    );
                    let digest = if candidate.provenance_identity != row.provenance_identity {
                        candidate.provenance_identity
                    } else {
                        distinct_nonzero_digest(recomputed, row.provenance_identity)
                    };
                    SupportingEvidenceKind::SealedObligation(digest)
                };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: row.left.get(),
                    use_scope: FactValidityScope::MachineEntry,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject: subject,
                    observed_evidence,
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    for site_fact in upstream_table.all_sealed_site_facts() {
        *observed_family_mask |= site_fact.fact_family.bit_mask();
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(site_fact.accepted_fact);
        let downstream_fact = downstream_table.and_then(|table| {
            let candidates = table.sealed_site_facts(site_fact.machine);
            candidates
                .binary_search(site_fact)
                .ok()
                .map(|found_index| &candidates[found_index])
                .or_else(|| {
                    let start_index = candidates.partition_point(|candidate| {
                        (candidate.owner, candidate.obligation)
                            < (site_fact.owner, site_fact.obligation)
                    });
                    candidates.get(start_index).filter(|candidate| {
                        candidate.owner == site_fact.owner
                            && candidate.obligation == site_fact.obligation
                    })
                })
        });
        match downstream_fact {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    site_fact.fact_family,
                    site_fact.subject,
                    site_fact.validity_scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_evidence = if candidate.accepted_fact != site_fact.accepted_fact {
                    SupportingEvidenceKind::SealedObligation(candidate.accepted_fact)
                } else if candidate.fact_family != site_fact.fact_family
                    || candidate.validity_scope != site_fact.validity_scope
                {
                    SupportingEvidenceKind::SealedObligation(mutated_sealed_site_witness_digest(
                        candidate,
                        site_fact.accepted_fact,
                    ))
                } else {
                    upstream_evidence
                };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: site_fact.owner.site_coordinate(),
                    use_scope: candidate.validity_scope,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject: candidate.subject,
                    observed_evidence,
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    site_fact.fact_family,
                    site_fact.subject,
                    site_fact.validity_scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    for entry in upstream_table.all_carrier_entries() {
        let Some(origins) = upstream_table.carrier_origins_for_entry(entry) else {
            continue;
        };
        let carrier_id = entry.carrier.encoded_carrier_id();
        let downstream_origins =
            downstream_table.and_then(|table| table.carrier_origins(entry.machine, entry.carrier));

        if origins.proofs.is_empty() {
            for &subject in origins.subjects {
                *observed_family_mask |= FactFamily::OperationSafetyObligation.bit_mask();
                let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                    carrier_subject_witness_digest(entry.machine, entry.carrier, subject),
                );
                match downstream_origins {
                    Some(candidate_origins) => {
                        let fact_id = ledger.push_fact(
                            boundary.from_stage,
                            FactFamily::OperationSafetyObligation,
                            subject,
                            FactValidityScope::MachineEntry,
                            upstream_evidence,
                            SliceSpan::EMPTY,
                            BoundaryDisposition::RetainedAsProvenance {
                                physical_carrier: carrier_id,
                            },
                        );
                        let observed_subject =
                            if candidate_origins.subjects.binary_search(&subject).is_ok() {
                                subject
                            } else {
                                candidate_origins
                                    .subjects
                                    .first()
                                    .copied()
                                    .filter(|&observed| observed != subject)
                                    .unwrap_or_else(|| non_matching_leaf_subject(subject))
                            };
                        ledger.push_consumer_use(FactConsumerUse {
                            fact_id,
                            use_site: entry.machine.get(),
                            use_scope: FactValidityScope::MachineEntry,
                            crossed_barrier_site: UNASSIGNED_SITE_ID,
                            observed_subject,
                            observed_evidence: upstream_evidence,
                        });
                    }
                    None => {
                        ledger.push_fact(
                            boundary.from_stage,
                            FactFamily::OperationSafetyObligation,
                            subject,
                            FactValidityScope::MachineEntry,
                            upstream_evidence,
                            SliceSpan::EMPTY,
                            BoundaryDisposition::UnexplainedLoss,
                        );
                    }
                }
            }
            continue;
        }

        let carrier_preserves_all_subjects = downstream_origins.is_some_and(|candidate_origins| {
            sorted_subjects_is_subset(origins.subjects, candidate_origins.subjects)
        });

        for proof in origins.proofs {
            *observed_family_mask |= FactFamily::OperationSafetyObligation.bit_mask();
            let bound_upstream_subject = if proof.subject_index != UNASSIGNED_CARRIER_ID {
                origins.subjects.get(proof.subject_index as usize).copied()
            } else {
                None
            };
            let subject = if let Some(bound_subject) = bound_upstream_subject {
                bound_subject
            } else if origins.subjects.len() == 1 {
                origins.subjects[0]
            } else if origins.subjects.len() > 1 {
                let merged_set = ledger.push_multi_subject_set(origins.subjects);
                FactSubjectIdentity::MultiSubject(merged_set)
            } else {
                FactSubjectIdentity::OperationSite {
                    block_id: entry.machine.get(),
                    operation_id: proof
                        .operation
                        .map_or(proof.obligation.get(), OperationId::get),
                }
            };
            let scope = proof
                .operation
                .map_or(FactValidityScope::MachineEntry, |site| {
                    FactValidityScope::PostOperation(site.get())
                });
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(proof.accepted_fact);
            let downstream_proof = downstream_origins.and_then(|candidate_origins| {
                find_downstream_carrier_proof(origins, proof, candidate_origins)
                    .map(|candidate| (candidate_origins, candidate))
            });
            match downstream_proof {
                Some((candidate_origins, candidate)) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::OperationSafetyObligation,
                        subject,
                        scope,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::RetainedAsProvenance {
                            physical_carrier: carrier_id,
                        },
                    );
                    let observed_subject = if let Some(bound_subject) = bound_upstream_subject {
                        let candidate_bound = if candidate.subject_index != UNASSIGNED_CARRIER_ID {
                            candidate_origins
                                .subjects
                                .get(candidate.subject_index as usize)
                                .copied()
                        } else {
                            None
                        };
                        if candidate_bound == Some(bound_subject) && carrier_preserves_all_subjects
                        {
                            bound_subject
                        } else if let Some(other_bound) =
                            candidate_bound.filter(|&observed| observed != bound_subject)
                        {
                            other_bound
                        } else {
                            non_matching_leaf_subject(bound_subject)
                        }
                    } else if origins.subjects.len() > 1 {
                        if candidate.subject_index == UNASSIGNED_CARRIER_ID
                            && carrier_preserves_all_subjects
                        {
                            subject
                        } else if !candidate_origins.subjects.is_empty() {
                            let mismatched_set =
                                ledger.push_multi_subject_set(candidate_origins.subjects);
                            FactSubjectIdentity::MultiSubject(mismatched_set)
                        } else {
                            let fallback_set = ledger.push_multi_subject_set(&[
                                FactSubjectIdentity::TerminatorSite(entry.machine.get()),
                            ]);
                            FactSubjectIdentity::MultiSubject(fallback_set)
                        }
                    } else if origins.subjects.len() == 1 {
                        let single_subject = origins.subjects[0];
                        let matches_single_subject = carrier_preserves_all_subjects
                            && (candidate.subject_index == UNASSIGNED_CARRIER_ID
                                || candidate_origins
                                    .subjects
                                    .get(candidate.subject_index as usize)
                                    == Some(&single_subject));
                        if matches_single_subject {
                            single_subject
                        } else {
                            candidate_origins
                                .subjects
                                .first()
                                .copied()
                                .filter(|&observed| observed != single_subject)
                                .unwrap_or_else(|| non_matching_leaf_subject(single_subject))
                        }
                    } else if candidate.subject_index == UNASSIGNED_CARRIER_ID
                        && candidate_origins.subjects.is_empty()
                    {
                        subject
                    } else {
                        candidate_origins
                            .subjects
                            .first()
                            .copied()
                            .filter(|&observed| observed != subject)
                            .unwrap_or_else(|| non_matching_leaf_subject(subject))
                    };
                    let observed_evidence = if candidate.accepted_fact != proof.accepted_fact {
                        SupportingEvidenceKind::SealedObligation(candidate.accepted_fact)
                    } else if candidate.disposition != proof.disposition {
                        SupportingEvidenceKind::SealedObligation(
                            mutated_carrier_proof_disposition_digest(
                                &candidate,
                                proof.accepted_fact,
                            ),
                        )
                    } else {
                        upstream_evidence
                    };
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: proof
                            .operation
                            .map_or(proof.obligation.get(), OperationId::get),
                        use_scope: scope,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::OperationSafetyObligation,
                        subject,
                        scope,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }
    }

    for (ledger_index, upstream_ledger) in upstream_table.boundary_ledgers().iter().enumerate() {
        let valid_ledger_mask = upstream_ledger.inventoried_families_mask & FactFamily::ALL_MASK;
        let covered_family_mask = if valid_ledger_mask != 0 {
            valid_ledger_mask
        } else {
            FactFamily::OperationSafetyObligation.bit_mask()
        };
        *observed_family_mask |= covered_family_mask;
        let machine_site = if upstream_ledger.machine_id == UNASSIGNED_SITE_ID {
            0
        } else {
            upstream_ledger.machine_id
        };
        let upstream_digest = boundary_ledger_witness_digest(upstream_ledger);
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(upstream_digest);
        let downstream_match = downstream_table.and_then(|table| {
            let mut key_match = None;
            for candidate in table.boundary_ledgers() {
                if candidate == upstream_ledger {
                    return Some(candidate);
                }
                if key_match.is_none()
                    && candidate.compiler_implementation == upstream_ledger.compiler_implementation
                    && candidate.boundary == upstream_ledger.boundary
                    && candidate.machine_id == upstream_ledger.machine_id
                {
                    key_match = Some(candidate);
                }
            }
            key_match
        });
        let observed_evidence = downstream_match.map(|candidate| {
            if candidate == upstream_ledger {
                upstream_evidence
            } else {
                SupportingEvidenceKind::SealedObligation(distinct_nonzero_digest(
                    boundary_ledger_witness_digest(candidate),
                    upstream_digest,
                ))
            }
        });
        for family in FactFamily::ALL {
            if (covered_family_mask & family.bit_mask()) == 0 {
                continue;
            }
            let operation_coordinate = (ledger_index as u64)
                .saturating_mul(FactFamily::ALL.len() as u64)
                .saturating_add(u64::from(family.bit_index()))
                .min(UNASSIGNED_SITE_ID - 1);
            let subject = FactSubjectIdentity::OperationSite {
                block_id: machine_site,
                operation_id: operation_coordinate,
            };
            match observed_evidence {
                Some(evidence) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        family,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: machine_site,
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence: evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        family,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }
    }
}

pub(super) fn map_integrity_error_to_validation_errors(
    error: FactTransportIntegrityError,
) -> Vec<FactTransportValidationError> {
    match error {
        FactTransportIntegrityError::DuplicateMachineFacts { machine } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(machine.get()),
                },
            ]
        }
        FactTransportIntegrityError::DuplicateParameterRange { value, .. }
        | FactTransportIntegrityError::InvalidParameterRange { value, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(value.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidReturnRange { machine, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(machine.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidSealedIndexOrder { .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
                },
            ]
        }
        FactTransportIntegrityError::InvalidEntryRangeProvenance { value, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(value.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidEntryOrderProvenance { left, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(left.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidSealedSiteFact { .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
                },
            ]
        }
        FactTransportIntegrityError::InvalidPhysicalCarrierHandle { .. }
        | FactTransportIntegrityError::InvalidCarrierSliceBounds { .. }
        | FactTransportIntegrityError::EmptyCarrierEntry { .. }
        | FactTransportIntegrityError::MissingMultiOriginProofIdentity { .. } => {
            vec![FactTransportValidationError::MissingPhysicalCarrier { fact_id: 0 }]
        }
        FactTransportIntegrityError::InvalidCarrierSubject { subject, .. } => {
            vec![FactTransportValidationError::InvalidSubjectCoordinate {
                fact_id: 0,
                subject,
            }]
        }
        FactTransportIntegrityError::InvalidCarrierProof { .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
                },
            ]
        }
        FactTransportIntegrityError::InvalidBoundaryLedger { errors, .. } => errors,
    }
}

/// Verifies both canonical side-table integrity (upstream and downstream) and
/// stage-boundary fact accounting conservation with zero silent loss or tampering.
pub(crate) fn verify_proved_value_ranges_boundary(
    upstream: &ProvedValueRanges,
    downstream: &ProvedValueRanges,
    boundary: StageBoundary,
) -> Result<FactBoundaryAccountingReport, Vec<FactTransportValidationError>> {
    let mut errors = Vec::new();
    if let Err(integrity_error) = upstream.verify_transport_integrity() {
        errors.extend(map_integrity_error_to_validation_errors(integrity_error));
    }
    if let Err(integrity_error) = downstream.verify_transport_integrity() {
        errors.extend(map_integrity_error_to_validation_errors(integrity_error));
    }
    let ledger = account_proved_value_ranges_boundary(upstream, downstream, boundary);
    match validate_boundary_ledger(&ledger) {
        Ok(report) if errors.is_empty() => Ok(report),
        Ok(_) => Err(errors),
        Err(ledger_errors) => {
            errors.extend(ledger_errors);
            Err(errors)
        }
    }
}
