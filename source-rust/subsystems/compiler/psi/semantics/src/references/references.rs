pub(crate) mod layout_properties;
pub(crate) mod representation_geometry;

/*
Semantic judgments for structural reference origins, placed loan regions, reborrow custody, and
reference access capabilities.
*/

mod boundary_results;
#[path = "declared_results/declared_results.rs"]
mod declared_results;
pub(crate) use boundary_results::provider_lifetime_debts;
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
    public_reference_result, requirement_reference_result_for_machine,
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
