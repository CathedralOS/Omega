#![deny(clippy::wildcard_enum_match_arm)]
// Descriptive vocabulary for access operations, field observation demands, boundary service
// reach sets, and offered resource capabilities (`ResourceProfile` / `ResourceRegion`).
//
// This crate re-exports `extent_contracts` (from `../extents/src/lib.rs`) alongside the
// policy-side types: `access_operations` classifies read/write obligations and borrow polarity;
// `fields` and `observation` model stable, external, and atomic permissions with
// wire-compatible encodings; `boundary_reach` maintains canonical sorted service-reach sets;
// and `resources` describes what a backing memory region offers.
//
// Scope: these values are purely descriptive — they express what a policy requests and what a
// resource offers, and cannot admit a placement or authorize live access. Placement validation
// and admission live in `access/validated-placements`. This crate forbids `unsafe` code.
#![forbid(unsafe_code)]

mod access_operations;
mod boundary_reach;
mod diagnostic;
#[path = "../extents/src/lib.rs"]
pub mod extent_contracts;
mod fields;
mod normalized_identity;
mod observation;
mod resources;
pub use access_operations::{AccessOperation, AtomicAccessOperation, BorrowPolarity};
pub use boundary_reach::{BoundaryReach, BoundaryServiceReachId};
pub use diagnostic::AccessPlanDiagnostic;
pub use fields::{
    AccessExposure, AccessPermissions, AtomicPermissions, ExternalRead, FieldAccess,
    ObservationModel, StablePermissions,
};
pub(crate) use normalized_identity::normalized_identity;
pub use observation::ObservationDemand;
pub use resources::{
    AtomicCapability, AtomicTransferRule, ExternalCapability, ExternalReadBehavior,
    PeerWritability, ResourceProfile, ResourceRegion, StableCapability, TransferRule,
};
normalized_identity!(
    ResourceProfileReceiptId,
    "resource-profile receipt identity cannot be zero"
);
