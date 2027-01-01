// Reference descriptor metadata transport across control-flow blocks, calls,
// copies, and observations (`ReferenceStorage`, `BorrowedSources`,
// `StoredEffectCatalog`).
//
// Each live reference leaf keyed by `(PlaceId, Vec<StructuralPathSegment>)` in
// `ReferenceStorageMap` tracks its current `carrier_type`, `referent`, possible
// backing origins (`ReferenceRoot`), and optional access-view interpretation
// (`placed`). Submodules split the lifecycle: `establishment` creates new
// descriptors, `lifecycles` releases/discards/relocates them, `calls` validates
// access-view custody and binds call-result descriptors, `stored_calls`
// precomputes and commits callee stored-reference effects, `arrivals` and
// `borrowed_arrivals` merge descriptor state across CFG edges, `copies` copies
// leaves across projections, `observations` falls back to checked storage
// snapshots when a pointee lives outside local homes, `projection` resolves
// referent/window paths, and `package_fields` opens/seals package-witness
// reference fields.
//
// Scope boundary: this module does not re-run source borrow checking or
// lifetime inference. It propagates already-checked Terminal Psi descriptor
// facts so downstream selection and ABI emission know every descriptor's
// backing origins and access-view interpretation.

use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::SortedMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractOperation};
use optimization_unit_semantics::access_references::validate_backing;
use optimization_unit_semantics::descriptor_results::access_results::agree;
use optimization_unit_semantics::descriptor_results::access_results::reconcile;
use optimization_unit_semantics::structural_borrowed_storage_projection_expected;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use target_operations::{ReferenceRoot, TargetAccessInterpretation};
use target_operations::{TargetStructuralArgument, TargetStructuralParameter, TargetUnitOperation};
use terminal_psi::structural_access_covers as access_covers;
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralPathSegment, StructuralTypeShape,
};
use terminal_psi::{StructuralArgument, StructuralOperationResult};
use terminal_semantics::primitive_projection_declaration;
use terminal_semantics::stored_descriptor_paths;

mod borrowed_arrivals;
pub(crate) use borrowed_arrivals::{BorrowedSources, borrowed_source_catalog};
pub(crate) use borrowed_arrivals::{
    capture as capture_borrowed_arrivals, merge as merge_borrowed_arrivals,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReferenceStorage {
    pub(crate) root: ReferenceRoot, // Possible backing storage or external origins for this leaf.
    pub(crate) carrier_type: StructuralTypeId, // Reference carrier type holding the descriptor.
    pub(crate) referent: StructuralTypeId, // Pointed-to structural type.
    pub(crate) placed: Option<target_operations::TargetAccessInterpretation>, // Access-view backing, if placed.
}

pub(crate) type ReferenceStorageMap =
    SortedMap<(PlaceId, Vec<StructuralPathSegment>), ReferenceStorage>;

mod package_fields;
pub(crate) use package_fields::OpenedReferenceField;

pub(crate) struct ReferentProjection {
    pub(crate) carrier_type: StructuralTypeId, // Root structural type containing the descriptor.
    pub(crate) referent: StructuralTypeId, // Referent type exposed after the final `Referent` step.
    pub(crate) carrier_path: Vec<StructuralPathSegment>, // Path from root place to the descriptor cell.
    pub(crate) path: Vec<StructuralPathSegment>, // Residual path inside the referent after dereferencing.
}

mod arrivals;
mod calls;
mod copies;
mod establishment;
mod lifecycles;
mod observations;
mod projection;
mod stored_calls;

pub(crate) use arrivals::merge_arrivals;
pub(crate) use calls::{
    access_call_custody, boundary_result_references, call_results, commit_argument_moves,
    moved_argument_leaves, normalized_source,
};
use calls::{combine_alternatives, combine_candidate_origins};
pub(crate) use copies::copied_leaves;
pub(crate) use establishment::{
    establish, establish_access, establish_fixed_array_view, establish_trusted,
    retain_access_result,
};
pub(crate) use lifecycles::{
    discard_owned, discard_subtree, entry, is_native_window, release, relocate_leaves,
    subtree_leaves, window_descriptors, window_storage,
};
pub(crate) use projection::{
    access_source, contains_reference, direct_storage_type, leaf_paths, leaf_referent, leaf_type,
    reference_call_argument, reference_source_type, referent, referent_projection,
    window_projection,
};
use projection::{
    reference_leaf, reference_leaf_following, source_contract, storage_projection,
    storage_projection_expected,
};
pub(crate) use stored_calls::{commit as commit_stored_effects, stage as stage_stored_effects};
pub(crate) use verified_optimization_input::reference_slots::StoredEffectCatalog;

pub(crate) fn access_formals(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
) -> Result<Vec<(PlaceId, terminal_psi::TerminalAccessViewInput)>, LoweringError> {
    let catalog = types.catalog();
    let inputs = catalog.access_view_inputs();
    if inputs.is_empty() {
        return Ok(Vec::new());
    }
    let mut formals: Vec<(PlaceId, terminal_psi::TerminalAccessViewInput)> = Vec::new();
    for input in inputs
        .iter()
        .filter(|input| input.machine == function.machine)
    {
        let parameter = function
            .structural_parameters
            .get(input.runtime_position as usize)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if formals.iter().any(|(place, _)| *place == parameter.place) {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let (matched, _) = catalog
            .access_parameter_demand(function.machine, input.runtime_position as usize, parameter)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if matched != input {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        formals.push((parameter.place, input.clone()));
    }
    Ok(formals)
}
