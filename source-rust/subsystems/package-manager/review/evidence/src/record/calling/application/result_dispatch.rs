//! Project the dispatch coordinate of an open or closed calling requirement.
//! Only the outer reference and constraint layers participate in dispatch.

use super::PackagePolicyCallingPlan;
use application_identity::type_identity::{
    normalized_result_dispatch,
    result_dispatch_matches_result_type as canonical_result_dispatch_matches_result_type,
};

impl PackagePolicyCallingPlan {
    pub fn result_dispatch(result_type: Option<&str>) -> String {
        normalized_result_dispatch(result_type)
    }
}

/// Arithmetic and compiler constraints must match exactly. Refinements and
/// aliases can expand the declared portion into several ordered terms.
pub(super) fn result_dispatch_matches_result_type(
    dispatch: &str,
    result_type: Option<&str>,
) -> bool {
    canonical_result_dispatch_matches_result_type(dispatch, result_type)
}
