#![forbid(unsafe_code)]

//! Pure frontend-free internal Chi handoff types shared between `source-to-chi`
//! extraction (`prepared-typed-trees-to-chi`) and `chi-to-psi` lowering
//! (`chi-to-lowered-program`).
//!
//! Scope boundary: this crate owns closed body/signature IR, read-side metadata
//! catalogs, boundary/callable declaration inputs, and owned post-extraction
//! handoff tables with zero dependencies on frontend syntax, resolution,
//! typing, or preparation crates.

pub use source_declarations::declaration_selection;

/// Shared upper bound for packed column slabs streamed into Stage 07.
pub const MACHINE_WAVE: usize = 256;

/// Upper bound for bottom-up call-graph analysis waves inside lowering so
/// callees summarize before callers while bounding adapted row residency.
pub const ANALYSIS_WAVE: usize = 1024;

/// Upper bound for simultaneously resident speculative `Plan`/`ClaimsPlan`
/// outputs in storage lowering so peak memory stays bounded without evicting
/// warm descriptor rows between waves.
pub const PLAN_WAVE: usize = 512;

/// Keep adapted descriptor rows resident across storage analysis passes for
/// modules up to this machine count so `results`, `default_obligations`,
/// `ends`, storage planning, claims, and `write_frames` share one adaptation
/// pass per machine and drop the entire bundle before checking begins.
/// Larger modules evict between waves to bound peak residency.
pub const KEEP_WARM_STORAGE_MACHINES: usize = 16_384;

#[path = "body/body.rs"]
pub mod body;
#[path = "callables/callables.rs"]
pub mod callables;
pub mod canonical;
#[path = "declare/declare.rs"]
pub mod declare;
pub mod frame_types;
pub mod handoff;
pub mod index_slots;
pub mod package_openings;
pub mod policy;
#[path = "publication/publication.rs"]
pub mod publication;
#[path = "publication/qualifications.rs"]
pub mod qualifications;
#[path = "read/read.rs"]
pub mod read;
pub mod unserved;

pub use body::{
    Ceiling, Outcome, RecordType, Signature, StorageShape, Termination, ValueType, borrowed_access,
    operational_retain, require_access, source_multiplicity,
};
pub use lowered_source_publication::DesignatedOperands;
pub use package_openings::{PackageOpening, PackageOpeningHandle};
pub use publication::SourceOrigin;
pub use terminal_check_tables::names::{ClauseText, MachineNames, Piece};
pub use terminal_check_tables::program::{
    Branch, Elaboration, MachineSources, Selected, Unpositioned, Unreachable,
};
pub use unserved::{Unserved, refuse, reject};
