//! Stage 06 facts recorded for the opt-in Stage 06 -> Stage 07 accounting
//! check (`FactAccountingMode::AccountPublicationBoundary`).
//!
//! Default compilation never builds these rows. When accounting is requested,
//! Stage 06 records one flat row per accepted fact before it releases proof
//! trees and checking tables, and Stage 07 checks every row against the
//! published artifact. Each row states how it reaches Stage 07:
//!
//! - a `PSIOEVD\0` seal, which must arrive with the same fingerprint;
//! - a published `ensures` clause, which must arrive in the machine contract
//!   or be listed as withheld;
//! - nothing, because the checker consumed it, in which case Stage 06 records
//!   the discharge or invalidation that closes it at this boundary.
//!
//! Facts Stage 06 cannot name with a real coordinate or evidence witness are
//! counted as unresolved instead of being given a substitute identity.

use semantic_vocabulary::{
    BoundaryDisposition, CompilerImplementation, DischargeReason, FactBoundaryLedger, FactFamily,
    FactOriginStage, FactSubjectIdentity, FactTransportValidationError, FactValidityScope,
    MachineId, ObligationId, SliceSpan, StageBoundary, SupportingEvidenceKind,
    fact_transport::FactBoundaryAccountingReport, validate_boundary_ledger,
};
use terminal_codec::{CanonicalTerminalArtifact, ObligationEvidenceSeal};

/// How one Stage 06 fact reaches the published artifact.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckedFactTransport {
    /// The fact travels as the `PSIOEVD\0` seal for its obligation. Its
    /// evidence must be `SupportingEvidenceKind::SealedObligation`.
    Sealed,
    /// The fact travels as an `ensures` clause of its machine's published
    /// contract carrying the same obligation.
    PublishedGuarantee,
    /// The fact has no carrier in the published artifact. Stage 06 closes it
    /// with this discharge or invalidation.
    ClosedAtCheck(BoundaryDisposition),
}

/// One accepted Stage 06 fact with real subject, scope and evidence.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckedFact {
    pub machine: MachineId,
    /// The checker obligation behind this fact, when it has one.
    pub obligation: Option<ObligationId>,
    pub fact_family: FactFamily,
    pub subject: FactSubjectIdentity,
    pub validity_scope: FactValidityScope,
    pub evidence_kind: SupportingEvidenceKind,
    pub transport: CheckedFactTransport,
}

/// Why Stage 06 could not record an accepted fact with real identities.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnresolvedFactReason {
    /// The kernel accepted a proof, but its canonical digest could not be computed.
    ProofDigestUnavailable,
    /// The fact's program point has no subject coordinate in the shared vocabulary.
    NoSubjectCoordinate,
}

/// An accepted fact counted in the unresolved denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnresolvedCheckedFact {
    pub machine: MachineId,
    pub obligation: Option<ObligationId>,
    pub reason: UnresolvedFactReason,
}

/// A proved machine `ensures` clause that Stage 07 withholds from the
/// published contract because a Psi module cannot express its built value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WithheldGuaranteeFact {
    pub machine: MachineId,
    pub obligation: ObligationId,
}

/// Flat Stage 06 fact table for one accepted closure, sorted by machine.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CheckedSemanticFacts {
    pub facts: Vec<CheckedFact>,
    pub unresolved: Vec<UnresolvedCheckedFact>,
    pub withheld_guarantees: Vec<WithheldGuaranteeFact>,
}

/// One machine's Stage 06 -> Stage 07 ledger and its validated report.
pub type MachineBoundaryAccounting = (FactBoundaryLedger, FactBoundaryAccountingReport);

impl CheckedSemanticFacts {
    /// Sorts every table by machine so accounting can take per-machine slices.
    pub fn sort_by_machine(&mut self) {
        self.facts
            .sort_by_key(|fact| (fact.machine, fact.obligation));
        self.unresolved.sort_unstable();
        self.withheld_guarantees.sort_unstable();
        self.withheld_guarantees.dedup();
    }

    /// Checks every recorded fact against the published artifact and returns
    /// one validated `SourceCheck06 -> PsiPublish07` ledger per machine.
    ///
    /// A sealed fact is preserved only when the published `PSIOEVD\0` carries
    /// the same machine, obligation and fingerprint. A published guarantee is
    /// preserved only when the published contract still carries its
    /// obligation, or discharged when Stage 07 withheld it. Anything else is
    /// an `UnexplainedLoss`, and validation fails closed.
    pub fn account_publication_boundary(
        &self,
        published: &CanonicalTerminalArtifact,
    ) -> Result<Vec<MachineBoundaryAccounting>, Vec<FactTransportValidationError>> {
        let boundary = StageBoundary::new(
            FactOriginStage::SourceCheck06,
            FactOriginStage::PsiPublish07,
        );
        let module = published.semantic_module();
        let published_seals: &[ObligationEvidenceSeal] = published
            .published_evidence()
            .map_or(&[][..], |evidence| evidence.seals.as_slice());

        let mut machines: Vec<MachineId> = module.machines.iter().map(|row| row.id).collect();
        machines.extend(self.facts.iter().map(|fact| fact.machine));
        machines.extend(self.unresolved.iter().map(|row| row.machine));
        machines.sort_unstable();
        machines.dedup();

        let mut results = Vec::with_capacity(machines.len());
        let mut errors = Vec::new();
        for machine in machines {
            let published_machine = module.machine(machine);
            let mut ledger =
                FactBoundaryLedger::new(CompilerImplementation::Rust, boundary, machine.get(), 0);
            for fact in machine_slice(&self.facts, machine, |row| row.machine) {
                let disposition = match fact.transport {
                    CheckedFactTransport::Sealed => {
                        let arrived = match (fact.obligation, fact.evidence_kind) {
                            (
                                Some(obligation),
                                SupportingEvidenceKind::SealedObligation(fingerprint),
                            ) => published_seals.iter().any(|seal| {
                                seal.machine == machine
                                    && seal.obligation == obligation
                                    && seal.fingerprint == fingerprint
                            }),
                            _ => false,
                        };
                        if arrived {
                            BoundaryDisposition::Preserved
                        } else {
                            BoundaryDisposition::UnexplainedLoss
                        }
                    }
                    CheckedFactTransport::PublishedGuarantee => {
                        match (fact.obligation, published_machine) {
                            (Some(obligation), Some(published_machine))
                                if published_machine
                                    .contract
                                    .ensures
                                    .iter()
                                    .any(|clause| clause.obligation == obligation) =>
                            {
                                BoundaryDisposition::Preserved
                            }
                            (Some(obligation), _)
                                if self
                                    .withheld_guarantees
                                    .binary_search(&WithheldGuaranteeFact {
                                        machine,
                                        obligation,
                                    })
                                    .is_ok() =>
                            {
                                BoundaryDisposition::Discharged {
                                    reason: DischargeReason::CheckedConsumerSatisfied,
                                    witness_site: obligation.get(),
                                }
                            }
                            _ => BoundaryDisposition::UnexplainedLoss,
                        }
                    }
                    CheckedFactTransport::ClosedAtCheck(disposition) => disposition,
                };
                ledger.inventoried_families_mask |= fact.fact_family.bit_mask();
                ledger.denominators.supported_cases += 1;
                ledger.push_fact(
                    FactOriginStage::SourceCheck06,
                    fact.fact_family,
                    fact.subject,
                    fact.validity_scope,
                    fact.evidence_kind,
                    SliceSpan::EMPTY,
                    disposition,
                );
            }
            ledger.denominators.unresolved_cases =
                machine_slice(&self.unresolved, machine, |row| row.machine).len() as u64;
            match validate_boundary_ledger(&ledger) {
                Ok(report) => results.push((ledger, report)),
                Err(mut machine_errors) => errors.append(&mut machine_errors),
            }
        }
        if errors.is_empty() {
            Ok(results)
        } else {
            Err(errors)
        }
    }
}

fn machine_slice<Row>(
    rows: &[Row],
    machine: MachineId,
    machine_of: impl Fn(&Row) -> MachineId,
) -> &[Row] {
    let start = rows.partition_point(|row| machine_of(row) < machine);
    let count = rows[start..].partition_point(|row| machine_of(row) == machine);
    &rows[start..start + count]
}
