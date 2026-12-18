//! Retain the authorized program and its selected execution scope through native lowering.
//! The checked access establishments belong to the same entry as the lowered plan.

// Mechanism:
// This module bridges an authorized Terminal artifact and its target/scope selection into a
// `VerifiedNativeArtifactInput`. `NativeScopePreparation::prepare` checks that any supplied
// `NativeExecutionScope` matches the artifact, entry, target profile, providers, and callbacks
// (or admits full-module layouts when no scope is given). `NativeScopePreparation::lower` then
// validates operation evidence seals against the full module before sharing the `Arc`, binds any
// `NativeScalarApplications` closure against the target's carrier layout, address model, provider
// custody, and `scalar_demand`, overlays resolved record geometry onto the structural types,
// lowers the selected machines, and orders/checks caller-supplied access-view establishments
// (including synthetic minted establishments for private entry RAM) for exclusive-borrow aliasing.
//
// Scope boundary:
// We validate and assemble the target-bound lowering inputs here, but we do not select providers
// (owned by `bind_target_program`) or lower individual Psi operations (delegated to
// `abstract_lowering::operations`).

mod error;
mod establishment;
mod native;
mod scalar_applications;

pub(crate) use error::ArtifactLoweringError;
pub use establishment::TerminalAccessViewEstablishment;
pub(crate) use native::NativeScopePreparation;
pub use native::{NativeExecutionSelection, VerifiedNativeArtifactInput};
pub use scalar_applications::NativeScalarApplications;
