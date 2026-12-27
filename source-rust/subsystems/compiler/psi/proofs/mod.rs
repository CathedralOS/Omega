// This module holds the proof-carrying side of `Psi`: `ProgramProofs` gathers
// all per-module proof tables (theorem parameters/applications/citations,
// indexed theorems, propositions, evidence terms, contract lanes, proof outputs,
// recursive termination components, scalar block invariants, operation crash
// contracts, closed conformance applications, and assembly linear disposals).
//
// Submodules split the data model by job: `proof_evidence` owns the kernel
// `ProofNode`/`ProofRule` DAG and admission envelopes, `theorem_parameters` and
// `theorems` own erased logical formals and indexed theorems,
// `proof_application_scope` owns the arena-backed call graph for proof
// applications, and `evidence` holds the domain-specific contract and witness
// records.

//! Theorems, evidence, checked obligations and their application scope.

mod declarations;
pub mod evidence;
pub mod proof_application_scope;
pub mod proof_evidence;
mod proposition_features;
pub mod theorem_parameters;
pub mod theorems;

pub use declarations::{AssemblyLinearDisposal, ProgramProofs};
pub use proposition_features::PropositionFeatures;

pub(crate) fn purge_thread_local_scratch() {
    proof_evidence::purge_thread_local_scratch();
}
