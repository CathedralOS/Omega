// Semantic judgments for structural references, placed loan regions,
// storage geometry, and representation views.
//
// We split reference semantics into four layers:
// - `declared_results` and `boundary_results` extract and validate the public
//   lifetime slots, debts, and reference-output contracts on machines and
//   callables.
// - `reference_origins` tracks where each returned reference or borrowed view
//   came from, binds callee origins to caller arguments, and intersects
//   shared-referent memberships across candidate origins.
// - `reference_storage_geometry`, `representation_geometry`, `layout_properties`,
//   and `reference_views` decide physical byte offsets, alignment guarantees,
//   total-bit-pattern validity, and view/reborrow compatibility across target
//   realizations.
// - `reference_completion`, `reference_ends`, `fixed_index_symmetry`, and
//   `resident_references` handle loan completion, end-of-loan checks, fixed
//   array index symmetry, and resident access-view plans.

// Scope boundary: this module judges reference legality and geometry over
// Terminal Psi declarations and bodies. It does not allocate machine
// registers, emit target code, or weaken checker obligations — callers in
// `source-to-psi` and `psi-to-code` consume these judgments as read-only
// facts.

pub(crate) mod layout_properties;
pub(crate) mod representation_geometry;

pub(crate) mod boundary_results;
#[path = "declared_results/declared_results.rs"]
mod declared_results;
pub use boundary_results::{
    boundary_descriptor_access, boundary_lifetime_slots, boundary_result_lifetimes,
    boundary_result_lifetimes_match, boundary_result_slots, mutable_result_capture_candidate,
    validate_declared_boundary_reference_outputs, validate_provider_reference_outputs,
    validate_provider_reference_outputs_in,
};
pub(crate) use declared_results::validate_result_lifetime_groups;
pub use declared_results::{
    DeclaredReferenceResult, boundary_result_lifetimes_from_signature, callable_reference_result,
    declared_lifetime_path_is_static, selected_reference_result,
};
pub(crate) use declared_results::{
    callable_reference_result_indexed, public_reference_result, public_reference_result_indexed,
    requirement_reference_result_for_machine, requirement_reference_result_for_machine_indexed,
};

#[path = "reference_completion/reference_completion.rs"]
pub(crate) mod reference_completion;
#[path = "reference_origins/reference_origins.rs"]
pub(crate) mod reference_origins;
pub(crate) mod reference_storage_geometry;
pub(crate) mod reference_views;
pub(crate) mod resident_references;

mod fixed_index_symmetry;
pub mod reference_ends;
