// Captures and merges `Arc`-shared `BorrowedSources` for non-descriptor
// borrowed block parameters across CFG edges, rejecting edges that move owning
// storage still borrowed by an arrival.

use super::*;
use crate::target_lowering::dense_id_map::DenseIdMap;
use optimization_unit_semantics::StructuralStorageProjection;

pub(crate) type BorrowedSources = std::sync::Arc<DenseIdMap<PlaceId, Option<Vec<BorrowedSource>>>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BorrowedSource {
    pub(crate) root: ReferenceRoot, // Normalized backing origin(s) for this arrival.
    pub(crate) projection: StructuralStorageProjection, // Expected storage endpoint at the block parameter.
    pub(crate) access: StructuralAccess, // Borrow mode granted to the block parameter.
    pub(crate) placed: Option<target_operations::TargetAccessInterpretation>, // Access-view interpretation, if any.
}

pub(crate) fn borrowed_source_catalog<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    functions: &[optimization_unit::PsiOptimizationFunction],
    layouts: &calling_conventions::terminal_layout::StructuralLayouts<'_>,
) -> DenseIdMap<semantic_vocabulary::MachineId, BorrowedSources> {
    let scan_slice = |slice: &[optimization_unit::PsiOptimizationFunction]| {
        let mut entries = Vec::new();
        for function in slice {
            let sources: DenseIdMap<_, _> = function
                .block_structural_parameters()
                .filter(|parameter| {
                    parameter.access != StructuralAccess::Owned
                        && !layouts
                            .get(parameter.structural_type)
                            .is_some_and(|declaration| declaration.shape.is_view_descriptor())
                })
                .map(|parameter| (parameter.place, None))
                .collect();
            if !sources.is_empty() {
                entries.push((function.machine, std::sync::Arc::new(sources)));
            }
        }
        entries
    };
    if Workers::workers() <= 1 || functions.len() < 64 {
        scan_slice(functions).into_iter().collect()
    } else {
        let parts = optimization_core::function_ranges::map_ranges::<Workers, _>(
            functions.len(),
            |range| scan_slice(&functions[range]),
        );
        parts.into_iter().flatten().collect()
    }
}

pub(crate) fn capture(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    bindings: &[abstract_operations::AbstractStructuralBinding],
    parameters: &[terminal_psi::StructuralParameterDeclaration],
) -> Result<BorrowedSources, LoweringError> {
    if bindings.is_empty() || live.borrowed_reference_sources.is_empty() {
        return Ok(std::sync::Arc::clone(&live.borrowed_reference_sources));
    }
    let has_owned_binding = bindings
        .iter()
        .any(|binding| binding.argument.access == StructuralAccess::Owned);
    let mut sources = std::sync::Arc::clone(&live.borrowed_reference_sources);
    for (binding, parameter) in bindings.iter().zip(parameters) {
        if !live
            .borrowed_reference_sources
            .contains_key(&parameter.place)
        {
            continue;
        }
        let projection = storage_projection_expected(
            function,
            live,
            types,
            &binding.argument,
            Some(parameter.structural_type),
        )
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if binding.parameter != parameter.place
            || binding.argument.access != parameter.access
            || !projection.matches(
                types.declarations(),
                StructuralStorageProjection::Endpoint(parameter.structural_type),
            )
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let root = normalized_source(function, live, types, &binding.argument)?;
        if has_owned_binding {
            for moved in bindings
                .iter()
                .filter(|binding| binding.argument.access == StructuralAccess::Owned)
            {
                for origin in root.origins() {
                    if !matches!(origin.base,
                    target_operations::TargetReferenceOriginBase::Storage { root }
                    if root == moved.argument.place)
                    {
                        continue;
                    }
                    let (_, path) = copies::storage_cursor(
                        function,
                        types,
                        live,
                        origin,
                        parameter.structural_type,
                    )?;
                    if path
                        .strip_prefix(moved.argument.path.as_slice())
                        .is_some_and(|relative| {
                            !relative.contains(&StructuralPathSegment::Referent)
                        })
                    {
                        return Err(LoweringError::StructuralStateBindingMismatch {
                            machine: function.machine,
                            reason: format!(
                                "borrowed arrival {:?} retains owning storage moved by {:?}",
                                parameter.place, moved.argument
                            )
                            .into(),
                        });
                    }
                }
            }
        }
        std::sync::Arc::make_mut(&mut sources).insert(
            parameter.place,
            Some(vec![BorrowedSource {
                root,
                projection: StructuralStorageProjection::Endpoint(parameter.structural_type),
                access: parameter.access,
                placed: access_source(function, live, types, &binding.argument),
            }]),
        );
    }
    Ok(sources)
}

// Pre-scan before `Arc::make_mut` so steady-state fixed-point merges leave the
// shared map untouched without cloning its backing `DenseIdMap`.
fn needs_merge(left: &BorrowedSources, right: &BorrowedSources) -> bool {
    for (place, sources) in left.iter() {
        let Some(existing) = sources.as_ref() else {
            continue;
        };
        let Some(incoming) = right.get(&place).and_then(Option::as_ref) else {
            return true;
        };
        if incoming.iter().any(|source| !existing.contains(source)) {
            return true;
        }
    }
    false
}

pub(crate) fn merge(left: &mut BorrowedSources, right: &BorrowedSources) {
    if std::sync::Arc::ptr_eq(left, right) || left.is_empty() || !needs_merge(left, right) {
        return;
    }
    for (place, sources) in std::sync::Arc::make_mut(left) {
        let Some(incoming) = right.get(&place).and_then(Option::as_ref) else {
            *sources = None;
            continue;
        };
        let Some(existing) = sources.as_mut() else {
            continue;
        };
        let mut added = false;
        for source in incoming {
            if !existing.contains(source) {
                existing.push(source.clone());
                added = true;
            }
        }
        if added
            && !existing.is_sorted_by(|left, right| {
                (&left.root, left.access) <= (&right.root, right.access)
            })
        {
            existing
                .sort_by(|left, right| (&left.root, left.access).cmp(&(&right.root, right.access)));
        }
    }
}

pub(crate) fn storage_sources(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &BorrowedSource,
) -> Result<Vec<StructuralArgument>, LoweringError> {
    let StructuralStorageProjection::Endpoint(referent) = source.projection else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    source
        .root
        .origins()
        .into_iter()
        .map(|origin| {
            let (place, path) = copies::storage_cursor(function, types, live, origin, referent)?;
            Ok(StructuralArgument {
                place,
                path: path.into(),
                access: source.access,
            })
        })
        .collect()
}

#[cfg(test)]
mod borrowed_arrivals_tests {
    // Captures and merges `Arc`-shared `BorrowedSources` for non-descriptor
    // borrowed block parameters across CFG edges, rejecting edges that move owning
    // storage still borrowed by an arrival.

    use super::*;
    use semantic_vocabulary::StructuralTypeId;

    fn sample_source(place_id: u64, access: StructuralAccess) -> BorrowedSource {
        let place = PlaceId::new(place_id).unwrap();
        BorrowedSource {
            root: ReferenceRoot::incoming_contents(place, Vec::new()),
            projection: StructuralStorageProjection::Endpoint(StructuralTypeId::new(1).unwrap()),
            access,
            placed: None,
        }
    }

    #[test]
    fn merge_skips_arc_clone_when_right_adds_no_new_sources() {
        let place_1 = PlaceId::new(1).unwrap();
        let place_2 = PlaceId::new(2).unwrap();
        let s1 = sample_source(10, StructuralAccess::SharedBorrow);
        let s2 = sample_source(20, StructuralAccess::SharedBorrow);

        let mut left_map = DenseIdMap::new();
        left_map.insert(place_1, Some(vec![s1.clone(), s2.clone()]));
        left_map.insert(place_2, None);
        let mut left = std::sync::Arc::new(left_map);
        let shared_handle = std::sync::Arc::clone(&left);

        // Subset on p1 and Some on p2 (left has None) -> steady state, must NOT clone `left`.
        let mut right_map = DenseIdMap::new();
        right_map.insert(place_1, Some(vec![s1.clone()]));
        right_map.insert(place_2, Some(vec![s2.clone()]));
        let right = std::sync::Arc::new(right_map);

        merge(&mut left, &right);
        assert!(std::sync::Arc::ptr_eq(&left, &shared_handle));

        // Introducing a genuinely new origin clones and inserts in sorted order.
        let s0 = sample_source(5, StructuralAccess::SharedBorrow);
        let mut right_new = DenseIdMap::new();
        right_new.insert(place_1, Some(vec![s0.clone()]));
        let right_new = std::sync::Arc::new(right_new);
        merge(&mut left, &right_new);
        assert!(!std::sync::Arc::ptr_eq(&left, &shared_handle));
        assert_eq!(left.get(&place_1).unwrap().as_ref().unwrap(), &[s0, s1, s2]);

        // Clearing when right omits p1 sets left[p1] to None.
        let right_empty = std::sync::Arc::new(DenseIdMap::new());
        merge(&mut left, &right_empty);
        assert_eq!(left.get(&place_1).unwrap(), &None);
    }
}
