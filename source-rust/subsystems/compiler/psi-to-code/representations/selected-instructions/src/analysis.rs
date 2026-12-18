// Pre-allocation analysis representations for selected instructions: register constraints
// (`constraints`), structural invariants (`invariants`), block/instruction liveness
// (`liveness`), virtual live-range fragments and interference (`live_ranges`), compaction
// tables (`compaction`), and reusable scratch buffers (`scratch`).
//
// Scope boundary: this module owns the data structures and structural invariants only;
// the analysis passes that populate and validate them live in `selected-instructions/analyses`.

pub mod compaction;
pub mod constraints;
pub mod invariants;
pub mod live_ranges;
pub mod liveness;
pub mod scratch;
