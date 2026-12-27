// Extracts opt-in Stage 06 -> Stage 07 boundary semantic facts for accepted machines before proof trees are released.

use crate::discharge::{Discharged, MachineDischarge};
use checked_program::{
    CheckedFact, CheckedFactTransport, CheckedSemanticFacts, UnresolvedCheckedFact,
    UnresolvedFactReason,
};
use semantic_vocabulary::{
    BlockId, BoundaryDisposition, DischargeReason, FactFamily, FactSubjectIdentity,
    FactValidityScope, InvalidationReason, MachineId, ObligationId, OperationId,
    SupportingEvidenceKind,
};
use terminal_check_tables::obligations::{CrashSite, ExecutionSite, ObligationKind};
use terminal_check_tables::{MachineTables, ProgramPoint};
use terminal_codec::{ObligationEvidenceSeal, stage06_obligation_evidence_digest};
use terminal_psi::TerminalMachine;

/// Extracts opt-in Stage 06 -> Stage 07 accounting rows for one accepted
/// machine before its proof trees are released.
pub(crate) fn extract_machine_facts(
    machine: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
    result: &MachineDischarge,
    machine_seals: &[ObligationEvidenceSeal],
) -> CheckedSemanticFacts {
    let mut extracted = CheckedSemanticFacts::default();
    let operation_blocks = build_operation_block_index(lowered);

    for (obligation, row) in tables.obligations.iter() {
        let Some(Ok(discharged)) = result.verdicts.get(obligation).map(Result::as_ref) else {
            continue;
        };

        let sealed_fingerprint = machine_seals
            .iter()
            .find(|seal| seal.machine == machine && seal.obligation == obligation)
            .map(|seal| seal.fingerprint);

        let evidence_kind =
            match resolve_evidence_kind(machine, obligation, discharged, sealed_fingerprint) {
                Some(kind) => kind,
                None => {
                    extracted.unresolved.push(UnresolvedCheckedFact {
                        machine,
                        obligation: Some(obligation),
                        reason: UnresolvedFactReason::ProofDigestUnavailable,
                    });
                    continue;
                }
            };

        let Some((fact_family, subject, validity_scope, default_transport)) = classify_obligation(
            obligation,
            row.created_at,
            &row.kind,
            discharged,
            lowered,
            &operation_blocks,
        ) else {
            extracted.unresolved.push(UnresolvedCheckedFact {
                machine,
                obligation: Some(obligation),
                reason: UnresolvedFactReason::NoSubjectCoordinate,
            });
            continue;
        };

        let transport = if sealed_fingerprint.is_some() {
            CheckedFactTransport::Sealed
        } else {
            default_transport
        };

        extracted.facts.push(CheckedFact {
            machine,
            obligation: Some(obligation),
            fact_family,
            subject,
            validity_scope,
            evidence_kind,
            transport,
        });
    }

    extracted
}

fn build_operation_block_index(lowered: &TerminalMachine) -> Vec<(OperationId, BlockId)> {
    let mut index = Vec::new();
    for block in &lowered.blocks {
        for operation in &block.operations {
            index.push((operation.id, block.id));
        }
    }
    index.sort_unstable_by_key(|(operation, _)| *operation);
    index
}

fn lookup_operation_block(
    operation_blocks: &[(OperationId, BlockId)],
    operation: OperationId,
) -> Option<BlockId> {
    operation_blocks
        .binary_search_by_key(&operation, |(entry_operation, _)| *entry_operation)
        .ok()
        .map(|position| operation_blocks[position].1)
}

// Only real `PSIOEVD\0` seals report `SealedObligation`; unsealed kernel proofs
// report `KernelProofDigest` (returning `None` -> `ProofDigestUnavailable` if
// digest encoding fails, never falling back to a weaker kind); structural
// verdicts without a proof tree report `CheckedObligationVerdict`.
fn resolve_evidence_kind(
    machine: MachineId,
    obligation: ObligationId,
    discharged: &Discharged,
    sealed_fingerprint: Option<[u8; 32]>,
) -> Option<SupportingEvidenceKind> {
    if let Some(fingerprint) = sealed_fingerprint {
        return (fingerprint != [0u8; 32])
            .then_some(SupportingEvidenceKind::SealedObligation(fingerprint));
    }
    match discharged {
        Discharged::ProofEvidence(evidence) => {
            let digest = stage06_obligation_evidence_digest(
                machine,
                obligation,
                &evidence.goal,
                &evidence.proof_evidence,
            )
            .ok()?;
            Some(SupportingEvidenceKind::KernelProofDigest(digest))
        }
        Discharged::OperationSeal(seal) => (seal.fingerprint != [0u8; 32])
            .then_some(SupportingEvidenceKind::SealedObligation(seal.fingerprint)),
        Discharged::MixedConjunction(mixed) => {
            if mixed.proof_evidence.is_empty() {
                return Some(SupportingEvidenceKind::CheckedObligationVerdict(
                    obligation.get(),
                ));
            }
            let first = mixed.proof_evidence.first()?;
            let digest = stage06_obligation_evidence_digest(
                machine,
                obligation,
                &first.goal,
                &first.proof_evidence,
            )
            .ok()?;
            Some(SupportingEvidenceKind::KernelProofDigest(digest))
        }
        Discharged::RetainedMembership
        | Discharged::Identity(_)
        | Discharged::SpecializedIndex(_)
        | Discharged::Identities(_)
        | Discharged::ConservedContent(_)
        | Discharged::Law(_)
        | Discharged::TargetCondition(_)
        | Discharged::EveryExit(_)
        | Discharged::Window(_)
        | Discharged::Preserved
        | Discharged::Lent
        | Discharged::FiniteIntegerRanking(_)
        | Discharged::Verified => Some(SupportingEvidenceKind::CheckedObligationVerdict(
            obligation.get(),
        )),
    }
}

fn classify_obligation(
    obligation: ObligationId,
    created_at: ProgramPoint,
    kind: &ObligationKind,
    discharged: &Discharged,
    lowered: &TerminalMachine,
    operation_blocks: &[(OperationId, BlockId)],
) -> Option<(
    FactFamily,
    FactSubjectIdentity,
    FactValidityScope,
    CheckedFactTransport,
)> {
    let default_scope = scope_for_program_point(created_at);
    let closed_checked = CheckedFactTransport::ClosedAtCheck(BoundaryDisposition::Discharged {
        reason: DischargeReason::CheckedConsumerSatisfied,
        witness_site: obligation.get(),
    });
    match *kind {
        ObligationKind::Claim { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::OwnershipCleanup,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::Loan { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::BorrowLoanDisjointness,
                subject,
                FactValidityScope::LoanLifetime(obligation.get()),
                closed_checked,
            ))
        }
        ObligationKind::DomainDebt { .. } | ObligationKind::RestorationWindow { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::DataDomainInvariantWindow,
                subject,
                FactValidityScope::InvariantWindow(obligation.get()),
                closed_checked,
            ))
        }
        ObligationKind::EstablishmentDebt { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::FieldPathStorageVersion,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::ExecutableMembership { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::DataDomainInvariantWindow,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::IrrefutableCase { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::ControlFlowReachabilityRanking,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::IntegerWidthPositive { parameter } => Some((
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(parameter.get()),
            FactValidityScope::MachineEntry,
            CheckedFactTransport::ClosedAtCheck(BoundaryDisposition::Discharged {
                reason: DischargeReason::ConstantEvaluationClosed,
                witness_site: obligation.get(),
            }),
        )),
        ObligationKind::RecordIndexCompatibility { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::RelationalOrderEquality,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::TheoremRequirement { edge, .. } => Some((
            FactFamily::RelationalOrderEquality,
            FactSubjectIdentity::EdgeSite(edge.get()),
            FactValidityScope::BranchEdge(edge.get()),
            closed_checked,
        )),
        ObligationKind::CallRequirement { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::RelationalOrderEquality,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::CollectionRequirement { .. } => {
            let subject = subject_for_program_point(created_at, operation_blocks)?;
            Some((
                FactFamily::OperationSafetyObligation,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::OperationSafety { site }
        | ObligationKind::AssemblyInstructionContract { site, .. } => {
            let (subject, scope) = match site {
                ExecutionSite::Operation(operation) => {
                    let block = lookup_operation_block(operation_blocks, operation)?;
                    (
                        FactSubjectIdentity::OperationSite {
                            block_id: block.get(),
                            operation_id: operation.get(),
                        },
                        FactValidityScope::PostOperation(operation.get()),
                    )
                }
                ExecutionSite::Block(block) => (
                    FactSubjectIdentity::TerminatorSite(block.get()),
                    FactValidityScope::BlockDominated(block.get()),
                ),
            };
            Some((
                FactFamily::OperationSafetyObligation,
                subject,
                scope,
                closed_checked,
            ))
        }
        ObligationKind::DataDomain { operation, .. } => {
            let block = lookup_operation_block(operation_blocks, operation)?;
            let subject = FactSubjectIdentity::OperationSite {
                block_id: block.get(),
                operation_id: operation.get(),
            };
            match discharged {
                Discharged::Preserved => Some((
                    FactFamily::FieldPathStorageVersion,
                    subject,
                    FactValidityScope::PostOperation(operation.get()),
                    closed_checked,
                )),
                Discharged::Window(_) => Some((
                    FactFamily::DataDomainInvariantWindow,
                    subject,
                    FactValidityScope::InvariantWindow(obligation.get()),
                    CheckedFactTransport::ClosedAtCheck(
                        BoundaryDisposition::LegitimatelyInvalidated {
                            reason: InvalidationReason::InvariantWindowOpened,
                            barrier_site: operation.get(),
                        },
                    ),
                )),
                Discharged::RetainedMembership
                | Discharged::Identity(_)
                | Discharged::SpecializedIndex(_)
                | Discharged::Identities(_)
                | Discharged::MixedConjunction(_)
                | Discharged::ConservedContent(_)
                | Discharged::ProofEvidence(_)
                | Discharged::OperationSeal(_)
                | Discharged::Law(_)
                | Discharged::TargetCondition(_)
                | Discharged::EveryExit(_)
                | Discharged::Lent
                | Discharged::FiniteIntegerRanking(_)
                | Discharged::Verified => Some((
                    FactFamily::DataDomainInvariantWindow,
                    subject,
                    FactValidityScope::PostOperation(operation.get()),
                    closed_checked,
                )),
            }
        }
        ObligationKind::ArrivalInvariant { edge } => Some((
            FactFamily::RelationalOrderEquality,
            FactSubjectIdentity::EdgeSite(edge.get()),
            FactValidityScope::BranchEdge(edge.get()),
            closed_checked,
        )),
        ObligationKind::NormalGuarantee { exit, .. } => {
            let family = match discharged {
                Discharged::ConservedContent(_) => FactFamily::OwnershipCleanup,
                Discharged::RetainedMembership
                | Discharged::Identity(_)
                | Discharged::SpecializedIndex(_)
                | Discharged::Identities(_)
                | Discharged::MixedConjunction(_)
                | Discharged::ProofEvidence(_)
                | Discharged::OperationSeal(_)
                | Discharged::Law(_)
                | Discharged::TargetCondition(_)
                | Discharged::EveryExit(_)
                | Discharged::Window(_)
                | Discharged::Preserved
                | Discharged::Lent
                | Discharged::FiniteIntegerRanking(_)
                | Discharged::Verified => FactFamily::RelationalOrderEquality,
            };
            Some((
                family,
                FactSubjectIdentity::EdgeSite(exit.get()),
                FactValidityScope::BranchEdge(exit.get()),
                closed_checked,
            ))
        }
        ObligationKind::PublishedGuarantee { .. } => Some((
            FactFamily::RelationalOrderEquality,
            FactSubjectIdentity::TerminatorSite(lowered.entry.get()),
            FactValidityScope::MachineEntry,
            CheckedFactTransport::PublishedGuarantee,
        )),
        ObligationKind::CrashCoverage { site, .. } => {
            let subject = match site {
                CrashSite::Operation(operation) => {
                    let block = lookup_operation_block(operation_blocks, operation)?;
                    FactSubjectIdentity::OperationSite {
                        block_id: block.get(),
                        operation_id: operation.get(),
                    }
                }
                CrashSite::Block(block) => FactSubjectIdentity::TerminatorSite(block.get()),
            };
            Some((
                FactFamily::ControlFlowReachabilityRanking,
                subject,
                default_scope,
                closed_checked,
            ))
        }
        ObligationKind::WellFoundedness { component } => Some((
            FactFamily::ControlFlowReachabilityRanking,
            FactSubjectIdentity::TerminatorSite(lowered.entry.get()),
            FactValidityScope::LoopInvariant(component.get()),
            closed_checked,
        )),
        ObligationKind::RankComparison { edge, .. } => Some((
            FactFamily::ControlFlowReachabilityRanking,
            FactSubjectIdentity::EdgeSite(edge.get()),
            FactValidityScope::BranchEdge(edge.get()),
            closed_checked,
        )),
    }
}

fn scope_for_program_point(point: ProgramPoint) -> FactValidityScope {
    match point {
        ProgramPoint::BlockEntry(block) => FactValidityScope::BlockDominated(block.get()),
        ProgramPoint::AfterOperation(operation) => {
            FactValidityScope::PostOperation(operation.get())
        }
        ProgramPoint::Edge(edge)
        | ProgramPoint::BeforeCleanup { edge, .. }
        | ProgramPoint::AfterCleanup { edge, .. } => FactValidityScope::BranchEdge(edge.get()),
    }
}

fn subject_for_program_point(
    point: ProgramPoint,
    operation_blocks: &[(OperationId, BlockId)],
) -> Option<FactSubjectIdentity> {
    match point {
        ProgramPoint::BlockEntry(block) => Some(FactSubjectIdentity::TerminatorSite(block.get())),
        ProgramPoint::AfterOperation(operation) => {
            let block = lookup_operation_block(operation_blocks, operation)?;
            Some(FactSubjectIdentity::OperationSite {
                block_id: block.get(),
                operation_id: operation.get(),
            })
        }
        ProgramPoint::Edge(edge)
        | ProgramPoint::BeforeCleanup { edge, .. }
        | ProgramPoint::AfterCleanup { edge, .. } => {
            Some(FactSubjectIdentity::EdgeSite(edge.get()))
        }
    }
}
