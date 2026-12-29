//! Check explicit mathematical proof evidence records with the selected predicative kernel.
//! Terms, declarations, reductions and typing judgments belong to this package.

// Predicative dependent-type proof-checking kernel for Psi mathematical evidence.
//
// We separate the kernel into a small checking core (`term`, `substitution`,
// `conversion`, `typing`, `signature`, `inductive`) and zero-assumption
// foundational libraries built on top of it (`arithmetic`, `quotient`,
// `plain_data`, `indexed_data`, `scheme_dsl`). `proof_evidence` and its
// `abstraction`/`strict` siblings package full signatures, contexts, and
// judgments for single and batched verification while tracking exact
// assumption-closure attribution.
//
// This crate is a `#![forbid(unsafe_code)]` verifier only: it checks explicit
// proof terms and emits self-contained foundational theories, and intentionally
// does not perform proof search, tactic synthesis, or compiler-side lowering.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "arithmetic/arithmetic.rs"]
pub mod arithmetic;
mod conversion;
#[path = "inductive/indexed_data.rs"]
mod indexed_data;
#[path = "inductive/inductive.rs"]
mod inductive;
#[path = "inductive/plain_data.rs"]
mod plain_data;
#[path = "proof_evidence/proof_evidence.rs"]
mod proof_evidence;
#[path = "proof_evidence/abstraction.rs"]
mod proof_evidence_abstraction;
#[path = "proof_evidence/strict.rs"]
mod proof_evidence_strict;
#[path = "quotient/quotient.rs"]
mod quotient;
pub mod scheme_dsl;
mod signature;
#[path = "term/substitution.rs"]
mod substitution;
#[path = "term/term.rs"]
mod term;
#[path = "typing/typing.rs"]
mod typing;

#[cfg(test)]
#[path = "unit_tests/unit_tests.rs"]
mod unit_tests;

pub use conversion::Budget;
pub use conversion::{
    DEFAULT_CONVERSION_STEPS, convertible, convertible_retaining, weak_head_normalize,
    weak_head_normalize_retaining,
};
pub use indexed_data::{
    ConstructorArguments, DeclaredIndexedData, IndexedCase, IndexedData, IndexedDataError,
    IndexedField, IndexedInduction, IndexedInstance, IndexedValue,
};
pub use inductive::{declare_inductive_family, declare_mutual_inductive_family};
pub use plain_data::{GenericPlainData, GenericPlainField, PlainData, PlainField};
pub use proof_evidence::{
    MathematicalProofEvidence, MathematicalProofEvidenceBatchError,
    proof_evidence_assumption_closure, proof_evidence_assumption_closure_count,
    proof_evidence_type_signature_prefix, verify_mathematical_proof_evidence,
    verify_mathematical_proof_evidence_batch,
};
pub use proof_evidence_abstraction::{
    AbstractedProofEvidence, AbstractedType, MathematicalJudgmentType,
    ProofEvidenceAbstractionError, abstract_definition_parameters, abstract_judgment_type,
    abstract_proof_evidence_assumptions, quantify_declaration_parameters,
};
pub use proof_evidence_strict::{
    StrictAndAbstractError, StrictProofEvidenceError, strict_and_abstract_proof_evidence,
    strict_proof_evidence_context,
};
pub use quotient::{
    EquivalenceProofs, QUOTIENT, QUOTIENT_BETA, QUOTIENT_BOX_PROP, QUOTIENT_COVERAGE,
    QUOTIENT_EFFECTIVE, QUOTIENT_ELIM, QUOTIENT_ID_CANCEL, QUOTIENT_ID_SYM, QUOTIENT_ID_TRANS,
    QUOTIENT_IND_PROP, QUOTIENT_IS_SET, QUOTIENT_LIFT, QUOTIENT_LIFT_BETA, QUOTIENT_PROJECT,
    QUOTIENT_PROP_IS_SET, QUOTIENT_SET, QUOTIENT_SOUND, QUOTIENT_TRANSPORT,
    QUOTIENT_TRANSPORT_CONST, QUOTIENT_UNIQUE, QuotientFamily, quotient_scheme,
};
pub use signature::{
    Declaration, DeclarationKind, Signature, SignatureCheckError, assumption_closure,
    check_signature, check_signature_with_attribution, extend_signature,
    judgment_assumption_closure,
};
pub use substitution::{
    instantiate, instantiate_levels, shift, substitute, universe_parameter_arity,
};
pub use term::{
    FrozenTermPrefix, KernelSort, KernelTerm, Level, Sort, Term, TermArena, TermHandle, TermId,
    sorts_equal,
};
pub use typing::{Context, CoreError, check_type, infer_sort, infer_type};

/// Release thread-local kernel verification and substitution scratch on this thread.
pub fn purge_thread_local_scratch() {
    typing::purge_thread_local_scratch();
    substitution::purge_thread_local_scratch();
}
