// We verify that Build-selected provider plans, boundary applications,
// candidate bodies, installation reach, and authored root grants all match
// their exact accepted Terminal declarations. Both admission and native
// planning run these checks over already-accepted Terminal records so neither
// stage can silently substitute a different declaration, application, or
// package owner.

// This crate only checks correspondence over accepted Terminal records; it
// does not select providers, construct plans, or lower native code.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
#[path = "bodies/bodies.rs"]
mod bodies;
mod boundary;
pub mod callbacks;
pub mod external_providers;
mod installation_reach;
pub mod intrinsic_selection;
pub use installation_reach::{InstallationReachRow, resolve_installation_reach};

pub use bodies::{CallbackProviderDeclarations, selected_external_execution};

pub use boundary::{CompilerIntrinsicPlanProvenance, select_boundary_applications};

pub mod trust;
