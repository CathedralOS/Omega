// Anchor for semantic judgments over placed access views, lifecycle
// transitions, RAM correspondence and origin tracing, and accessor scalar
// boundaries in a `TerminalModule`.
//
// Each submodule owns one slice of the placed-access contract:
// - `access_view_plans` validates the view/accessor type catalog, per-field
//   boundary signatures, and the canonical `access_view_inputs` roster.
// - `access_view_referent` validates referent projection paths and input
//   parameter bindings.
// - `access_lifecycles` validates `View`, `Initialize`, `MoveOut`, and
//   `Relocate` boundary plans and their result sum contracts.
// - `access_ram_correspondence` checks that a placed view matches its ordinary
//   RAM schema and resource profile; `access_ram_origins` traces accessor calls
//   back through descriptor dataflow to their establishing formations.
// - `accessor_scalar_boundaries` derives the concrete byte offset, transfer
//   width, and observation model demanded by a scalar or structural accessor.

#[path = "access_lifecycles/access_lifecycles.rs"]
pub(crate) mod access_lifecycles;
pub(crate) mod access_ram_correspondence;
pub(crate) mod access_ram_origins;
pub(crate) mod access_view_plans;
pub(crate) mod access_view_referent;
pub(crate) mod accessor_scalar_boundaries;
