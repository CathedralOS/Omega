/*
  Reference descriptor metadata transport across control-flow blocks, calls,
  copies, and observations (`ReferenceStorage`, `BorrowedSources`,
  `StoredEffectCatalog`).

  Propagates current carrier types, referent types, and possible backing origins
  across dominating definitions and post-transfer/post-cleanup control-flow
  edges without re-running source borrow checking.
*/
use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::SortedMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractOperation};
use optimization_unit_semantics::access_references::validate_backing;
use optimization_unit_semantics::descriptor_results::access_results::agree;
use optimization_unit_semantics::descriptor_results::access_results::reconcile;
use optimization_unit_semantics::structural_borrowed_storage_projection;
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
    pub(crate) root: ReferenceRoot,
    pub(crate) carrier_type: StructuralTypeId,
    pub(crate) referent: StructuralTypeId,
    pub(crate) placed: Option<target_operations::TargetAccessInterpretation>,
}

pub(crate) type ReferenceStorageMap =
    SortedMap<(PlaceId, Vec<StructuralPathSegment>), ReferenceStorage>;

mod package_fields;
pub(crate) use package_fields::OpenedReferenceField;

pub(crate) struct ReferentProjection {
    pub(crate) carrier_type: StructuralTypeId,
    pub(crate) referent: StructuralTypeId,
    pub(crate) carrier_path: Vec<StructuralPathSegment>,
    pub(crate) path: Vec<StructuralPathSegment>,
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
use projection::{reference_leaf, reference_leaf_following, source_contract, storage_projection};
pub(crate) use stored_calls::{StoredEffectCatalog, catalog as stored_effect_catalog};
pub(crate) use stored_calls::{commit as commit_stored_effects, stage as stage_stored_effects};

pub(crate) fn access_formals(
    function: &AbstractFunction,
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
