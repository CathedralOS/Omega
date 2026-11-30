pub(crate) mod fixed_precolored_segment_homes;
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
