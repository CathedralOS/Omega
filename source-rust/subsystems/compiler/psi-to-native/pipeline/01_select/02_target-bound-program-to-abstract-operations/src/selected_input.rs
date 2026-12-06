//! Retain the authorized program and its selected execution scope through native lowering.
//! The checked access establishments belong to the same entry as the lowered plan.
mod error;
mod establishment;
mod native;
mod scalar_applications;

pub(crate) use error::ArtifactLoweringError;
pub use establishment::TerminalAccessViewEstablishment;
pub(crate) use native::NativeScopePreparation;
pub use native::{NativeExecutionSelection, VerifiedNativeArtifactInput};
pub use scalar_applications::NativeScalarApplications;
