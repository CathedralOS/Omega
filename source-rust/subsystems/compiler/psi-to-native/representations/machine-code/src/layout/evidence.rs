register_homes::identity_newtype! { pub struct X86BranchRelaxationIdentity([u8; 32]); }

pub mod relaxation;

pub mod relaxation_identity;

pub use relaxation::{
    X86BranchRelaxationAction, X86BranchRelaxationAttempt, X86BranchRelaxationAttemptOutcome,
    X86BranchRelaxationPolicy, X86BranchRelaxationRevisionIdentity,
};
