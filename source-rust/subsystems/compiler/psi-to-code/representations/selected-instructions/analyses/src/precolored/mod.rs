// Pre-allocation analyses for virtual registers bound to fixed physical
// register views. The three submodules form a pipeline:
// `fixed_precolored_intervals` resolves each fixed constraint to an exact
// half-open `[start, start + 1)` point interval; `fixed_precolored_split_requirements`
// finds where a live range must be split across conflicting fixed views or
// non-fixed spans; and `fixed_precolored_segment_homes` (crate-internal)
// assigns concrete register homes to the resulting segments.

//! Fixed precolored intervals, segment homes, and split requirements.

#[path = "fixed_precolored_intervals/fixed_precolored_intervals.rs"]
pub mod fixed_precolored_intervals;
#[path = "fixed_precolored_segment_homes/fixed_precolored_segment_homes.rs"]
pub(crate) mod fixed_precolored_segment_homes;
#[path = "fixed_precolored_split_requirements/fixed_precolored_split_requirements.rs"]
pub mod fixed_precolored_split_requirements;
