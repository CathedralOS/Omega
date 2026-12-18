// We materialize explicit fixed-view copies (`fixed_view_copy`) across
// authenticated precolored segment transitions, producing a transformed
// selected CFG, while re-exporting `pressure_rematerialization` for the shared
// allocation-recovery surface.
//
// `FixedViewCopyReceipt` records the copy plan identity, its input identities,
// the transformed program's function and copy counts, and the work budget
// consumed so downstream reanalysis and custody checks can bind one
// transformation to its exact inputs and output.

// Scope boundary: this module only materializes fixed-view copies and re-exports
// pressure rematerialization. It does not re-run liveness, live-range, or
// allocation-legality analyses over the transformed CFG (see
// `../../reanalysis/reanalysis.rs`) and does not assign physical register homes.

#[path = "fixed_view_copy/fixed_view_copy.rs"]
pub(crate) mod fixed_view_copy;
pub(super) use crate::allocation::pressure_rematerialization_recovery as pressure_rematerialization;

pub(crate) use fixed_view_copy::materialize_fixed_view_copies;
pub use fixed_view_copy::{
    FixedViewCopy, FixedViewCopyDestination, FixedViewCopyPlan, FixedViewCopyPolicy,
    MaterializedFixedViewCopies,
};
pub(crate) use fixed_view_copy::{FixedViewCopyError, FixedViewCopyReceipt};
pub(crate) use pressure_rematerialization::{
    FunctionPressureRematerialization, PressureRematerializationAction,
    PressureRematerializationPlan, PressureRematerializationReceipt,
    PressureRematerializationRewrite,
};
pub use pressure_rematerialization::{
    PressureRematerializationError, PressureRematerializationPolicy,
    ValidatedPressureRematerialization, rematerialize_selected_active_resident,
};
