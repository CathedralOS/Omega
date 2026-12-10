/*
Reusing a saved proof. A consumer re-decides a proof found elsewhere instead of
searching for one. The compile reaches this module in one place: a machine
stage 04 generated from a generic machine takes its proof_evidence from that
machine's check form (`Carried`, decided in `discharge`).

A consumer never trusts a saved proof's statement of what it proves. It
computes the goal and the hypotheses from its own lowered program and tables,
exactly as `discharge` does, and takes from the saved evidence only the
proof_evidence. The proof kernel then decides that proof_evidence for that goal
under those hypotheses (`verify`, the same acceptance path as `discharge`).
Nothing here searches: this module cannot reach the prover.

A stale proof (the goal changed), a proof whose assumption is gone, or a proof
attached to the wrong obligation or machine fails because the kernel checks
the proof_evidence's conclusion against the consumer's goal and each cited
hypothesis against the consumer's own.
*/

mod carry;
mod specialization;
#[cfg(test)]
mod tests;
mod transport;

pub(crate) use carry::Carry;
#[cfg(any(test, feature = "test-support"))]
pub use specialization::reverify_specialization;
pub use specialization::{Carried, CarriedForm, Selection};
#[cfg(any(test, feature = "test-support"))]
pub use transport::{reverify, reverify_at_call};

#[cfg(any(test, feature = "test-support"))]
use carry::ScalarActuals;
use specialization::{Instantiation, TypeArgument};
use transport::{Cited, Moved, Transport};

use arena::IdTable;
#[cfg(any(test, feature = "test-support"))]
use proof_admission::{
    AcceptedFact, ProofEvidenceEnvelope, EvidenceRoute, IntegerAffineWitness, Obligation,
    ObligationClass, ProofNode, ProofRule, ProofSystemMarker, verify_obligation,
};
#[cfg(not(any(test, feature = "test-support")))]
use proof_admission::{
    ProofEvidenceEnvelope, IntegerAffineWitness, ProofNode, ProofRule, ProofSystemMarker,
};
use semantic_vocabulary::{
    EvidenceIdentity, IntegerMathTerm, MachineId, ObligationId, Proposition, PropositionContext,
    ScalarTerm, ScalarType, StructuralTypeId, ValueId,
};
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::{Justification, RigidType};
use terminal_check_tables::{
    Checked, Construct, InvocationId, KnowledgeId, MachineTables, Refusal, RefusalReason,
    UnprovedCause,
};
use terminal_psi::TerminalMachine;

use crate::{Discharge, Discharged, Evidence, Hypotheses, refusal};
