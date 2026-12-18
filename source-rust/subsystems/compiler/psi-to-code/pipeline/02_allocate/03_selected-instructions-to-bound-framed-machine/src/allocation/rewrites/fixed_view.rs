// We group the two staged fixed-view rewrite passes that sit between allocation
// legality and home assignment:
// - `fixed_precolored_segment_homes`: derives fixed/precolored split
//   requirements and segment homes from `StagedOptimizedAllocationLegality`.
// - `fixed_view_copies`: materializes the corresponding fixed-view copies and
//   records their custody receipt.

#[path = "fixed_view/fixed_precolored_segment_homes/fixed_precolored_segment_homes.rs"]
pub(crate) mod fixed_precolored_segment_homes;
#[path = "fixed_view/fixed_view_copies/fixed_view_copies.rs"]
pub(crate) mod fixed_view_copies;

pub(crate) use fixed_precolored_segment_homes::StagedOptimizedFixedPrecoloredSegmentHomes;
pub use fixed_precolored_segment_homes::{
    OptimizedFixedPrecoloredSegmentHomeCustodyError,
    probe_optimized_fixed_precolored_segment_homes, stage_optimized_fixed_precolored_segment_homes,
};
pub use fixed_view_copies::{
    OptimizedFixedViewCopyCustodyError, stage_optimized_fixed_view_copies,
};
pub(crate) use fixed_view_copies::{
    StagedOptimizedFixedViewCopies, StagedOptimizedFixedViewCopyCustodyReceipt,
};
