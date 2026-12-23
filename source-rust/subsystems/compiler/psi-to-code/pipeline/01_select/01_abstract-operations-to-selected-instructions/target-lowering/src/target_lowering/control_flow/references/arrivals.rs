// Merges incoming `ReferenceStorageMap`s across predecessor CFG edges, unioning
// candidate `ReferenceRoot` origins while rejecting carrier or referent type
// mismatches.

use super::*;

pub(crate) fn merge_arrivals(
    function: &optimization_unit::PsiOptimizationFunction,
    left: &mut ReferenceStorageMap,
    right: &ReferenceStorageMap,
) -> Result<(), LoweringError> {
    for (key, incoming) in right {
        let Some(existing) = left.get_mut(key) else {
            left.insert(key.clone(), incoming.clone());
            continue;
        };
        if existing.carrier_type != incoming.carrier_type || existing.referent != incoming.referent
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        if existing.root != incoming.root {
            existing.root = combine_candidate_origins(
                function,
                vec![existing.root.clone(), incoming.root.clone()],
            )?;
        }
    }
    Ok(())
}
