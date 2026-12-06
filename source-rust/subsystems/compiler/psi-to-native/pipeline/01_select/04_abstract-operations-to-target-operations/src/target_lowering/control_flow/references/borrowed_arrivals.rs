use super::*;
use crate::target_lowering::dense_id_map::DenseIdMap;
use optimization_unit_semantics::StructuralStorageProjection;

pub(crate) type BorrowedSources = std::sync::Arc<DenseIdMap<PlaceId, Option<Vec<BorrowedSource>>>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BorrowedSource {
    pub(crate) root: ReferenceRoot,
    pub(crate) projection: StructuralStorageProjection,
    pub(crate) access: StructuralAccess,
    pub(crate) placed: Option<target_operations::TargetAccessInterpretation>,
}

pub(crate) fn borrowed_source_catalog(
    functions: &DenseIdMap<semantic_vocabulary::MachineId, &AbstractFunction>,
    types: &StructuralTypeLookup<'_>,
) -> DenseIdMap<semantic_vocabulary::MachineId, BorrowedSources> {
    functions
        .values()
        .filter_map(|function| {
            let sources: DenseIdMap<_, _> = function
                .block_structural_parameters()
                .filter(|parameter| {
                    parameter.access != StructuralAccess::Owned
                        && !terminal_semantics::descriptor_results::is_descriptor(
                            types.values().copied(),
                            parameter.structural_type,
                        )
                })
                .map(|parameter| (parameter.place, None))
                .collect();
            (!sources.is_empty()).then(|| (function.machine, std::sync::Arc::new(sources)))
        })
        .collect()
}

pub(crate) fn capture(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    bindings: &[abstract_operations::AbstractStructuralBinding],
    parameters: &[terminal_psi::StructuralParameterDeclaration],
) -> Result<BorrowedSources, LoweringError> {
    let mut sources = live.borrowed_reference_sources.as_ref().clone();
    for (binding, parameter) in bindings.iter().zip(parameters) {
        if !sources.contains_key(&parameter.place) {
            continue;
        }
        let projection = storage_projection(function, live, types, &binding.argument)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if binding.parameter != parameter.place
            || binding.argument.access != parameter.access
            || !projection.matches(
                types.values().copied(),
                StructuralStorageProjection::Endpoint(parameter.structural_type),
            )
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let root = normalized_source(function, live, types, &binding.argument)?;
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
                    .is_some_and(|relative| !relative.contains(&StructuralPathSegment::Referent))
                {
                    return Err(LoweringError::StructuralStateBindingMismatch {
                        machine: function.machine,
                        reason: format!(
                            "borrowed arrival {:?} retains owning storage moved by {:?}",
                            parameter.place, moved.argument
                        ),
                    });
                }
            }
        }
        sources.insert(
            parameter.place,
            Some(vec![BorrowedSource {
                root,
                projection: StructuralStorageProjection::Endpoint(parameter.structural_type),
                access: parameter.access,
                placed: access_source(function, live, types, &binding.argument),
            }]),
        );
    }
    Ok(std::sync::Arc::new(sources))
}

pub(crate) fn merge(left: &mut BorrowedSources, right: &BorrowedSources) {
    for (place, sources) in std::sync::Arc::make_mut(left) {
        let Some(incoming) = right.get(&place).and_then(Option::as_ref) else {
            *sources = None;
            continue;
        };
        let Some(existing) = sources.as_mut() else {
            continue;
        };
        for source in incoming {
            if !existing.contains(source) {
                existing.push(source.clone());
            }
        }
        existing.sort_by(|left, right| (&left.root, left.access).cmp(&(&right.root, right.access)));
    }
}

pub(crate) fn storage_sources(
    function: &AbstractFunction,
    live: &LiveDefinitions,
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
                path,
                access: source.access,
            })
        })
        .collect()
}
