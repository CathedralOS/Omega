// Scalar read semantics built on top of `Storage::reaching`: `read_selectors`
// maps dynamic subscripts to lookup keys and contract coordinates,
// `read_observations` records dominating reads for reuse while payloads remain
// unwritten, `read_premises` derives read/membership/dispatch equations and
// type/domain premises, `goal_observations` resolves indexed-store alternatives
// for scalar goals, and `array_extents` lowers static fixed-array lengths.

pub(super) mod array_extents;
pub(super) mod goal_observations;
pub(super) mod packed_lanes;
pub(super) mod read_observations;
pub(super) mod read_premises;
pub(super) mod read_selectors;
