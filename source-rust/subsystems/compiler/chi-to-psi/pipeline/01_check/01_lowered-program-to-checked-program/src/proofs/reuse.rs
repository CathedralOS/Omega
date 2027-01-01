// Proof reuse for generic specializations (`Carried`, decided in `discharge`).
// When stage 04 generates a specialized machine from a generic machine, we
// carry the generic check form's proof evidence onto the specialization
// (`carry.rs`), infer the concrete type/value/width/extent bindings from the
// two lowered contracts (`specialization.rs`), rewrite value IDs and hypothesis
// citations (`transport.rs`), and hand the moved proof tree straight to the
// proof kernel (`crate::verify`).
//
// Scope boundary: a consumer never trusts a saved proof's statement of what it
// proves, and this module cannot reach `Prover` or run any search. We compute
// every goal and hypothesis list from the consumer's own lowered program and
// tables, take only the proof tree from the saved evidence, and let the kernel
// reject any stale goal, missing assumption, or mismatched machine.
//
// Provenance: unit tests covering type/width/IEEE/float-meaning/integer-float
// transport live in `reuse/tests.rs`, with specialization refusal tests in
// `reuse/specialization.rs`.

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
    AcceptedFact, EvidenceRoute, IntegerAffineWitness, Obligation, ObligationClass,
    ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker, verify_obligation,
};
#[cfg(not(any(test, feature = "test-support")))]
use proof_admission::{
    IntegerAffineWitness, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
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
