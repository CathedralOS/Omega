// Post-layout x86 branch relaxation evidence and content-digest identities.
//
// We group the per-sweep attempt/action records (`relaxation`) and their
// domain-separated revision and artifact digest encoders (`relaxation_identity`)
// behind `X86BranchRelaxationIdentity` so replay checks can verify near-to-short
// branch rewrites against the exact baseline and output revisions.

register_homes::identity_newtype! { pub struct X86BranchRelaxationIdentity([u8; 32]); }

pub mod relaxation;

pub mod relaxation_identity;

pub use relaxation::{
    X86BranchRelaxationAction, X86BranchRelaxationAttempt, X86BranchRelaxationAttemptOutcome,
    X86BranchRelaxationPolicy, X86BranchRelaxationRevisionIdentity,
};
