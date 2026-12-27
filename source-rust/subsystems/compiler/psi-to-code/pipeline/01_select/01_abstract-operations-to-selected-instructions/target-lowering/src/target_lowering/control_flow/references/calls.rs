// Resolves access-view call custody, normalizes call reference sources, stages
// moved argument leaves, and binds returned reference descriptors for machine,
// callable, and boundary calls.

use super::*;

pub(crate) fn access_call_custody(
    caller: &optimization_unit::PsiOptimizationFunction,
    callee: &AbstractFunction,
    invocation: semantic_vocabulary::InvocationSite,
    arguments: &[StructuralArgument],
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
) -> Result<Vec<target_operations::TargetAccessCallBinding>, LoweringError> {
    use crate::target_lowering::model::AccessCallCustodyError;
    let catalog = types.catalog();
    if catalog.access_view_inputs().is_empty() {
        return Ok(Vec::new());
    }
    let mut bindings = Vec::new();
    for (runtime_position, parameter) in callee.structural_parameters.iter().enumerate() {
        if !catalog.access_view_inputs().iter().any(|input| {
            input.machine == callee.machine
                && usize::try_from(input.runtime_position).ok() == Some(runtime_position)
        }) {
            continue;
        }
        let invalid = |reason| LoweringError::AccessCallCustody {
            caller: caller.machine,
            callee: callee.machine,
            invocation,
            runtime_position,
            reason,
        };
        let (input, plan) = catalog
            .access_parameter_demand(callee.machine, runtime_position, parameter)
            .ok_or_else(|| invalid(AccessCallCustodyError::FormalDemandMismatch))?;
        let argument = arguments
            .get(runtime_position)
            .filter(|argument| argument.access == parameter.access)
            .ok_or_else(|| invalid(AccessCallCustodyError::FormalDemandMismatch))?;
        let association = match access_source(caller, live, types, argument) {
            Some(target_operations::TargetAccessInterpretation::Captured(captured)) => {
                optimization_unit_semantics::access_references::validate_backing(
                    catalog.as_slice(),
                    catalog.access_views(),
                    plan,
                    captured.source_type(),
                    &captured,
                )
                .map_err(|_| invalid(AccessCallCustodyError::CapturedInterpretationMismatch))?;
                target_operations::TargetAccessCallAssociation::Captured {
                    schema: captured.schema(),
                    carrier: captured.carrier(),
                }
            }
            Some(target_operations::TargetAccessInterpretation::Formal(formal)) => {
                if !parameter.access.admits(formal.access)
                    || !live
                        .access_formals
                        .iter()
                        .any(|(_, input)| input == &formal)
                {
                    return Err(invalid(AccessCallCustodyError::FormalDemandMismatch));
                }
                let source_parameter = caller
                    .structural_parameters
                    .get(formal.runtime_position as usize)
                    .ok_or_else(|| invalid(AccessCallCustodyError::FormalDemandMismatch))?;
                let (_, source_plan) = catalog
                    .access_parameter_demand(
                        caller.machine,
                        formal.runtime_position as usize,
                        source_parameter,
                    )
                    .ok_or_else(|| invalid(AccessCallCustodyError::FormalDemandMismatch))?;
                if source_plan != plan {
                    return Err(invalid(
                        AccessCallCustodyError::CapturedInterpretationMismatch,
                    ));
                }
                target_operations::TargetAccessCallAssociation::CallerFormal(formal)
            }
            None => {
                if incoming_access_view_field(caller, live, types, argument, parameter, plan) {
                    target_operations::TargetAccessCallAssociation::Captured {
                        schema: plan.schema,
                        carrier: plan.carrier,
                    }
                } else {
                    return Err(invalid(
                        AccessCallCustodyError::CapturedInterpretationMissing,
                    ));
                }
            }
        };
        bindings.push(target_operations::TargetAccessCallBinding {
            input: input.clone(),
            argument_index: input.runtime_position,
            association,
        });
    }
    Ok(bindings)
}

fn incoming_access_view_field(
    caller: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    argument: &StructuralArgument,
    parameter: &terminal_psi::StructuralParameterDeclaration,
    plan: &terminal_psi::TerminalAccessViewPlan,
) -> bool {
    let Some((StructuralPathSegment::Referent, path)) = argument.path.split_last() else {
        return false;
    };
    let Some(leaf) = reference_leaf(caller, live, types, argument.place, path) else {
        return false;
    };
    let Some(StructuralTypeShape::Reference { referent, access }) =
        types.get(leaf.carrier_type).map(|decl| &decl.shape)
    else {
        return false;
    };
    if *referent != plan.carrier
        || leaf.referent != plan.carrier
        || !parameter.access.admits(*access)
    {
        return false;
    }
    let origins = leaf.root.origins();
    !origins.is_empty()
        && origins.iter().all(|origin| {
            let target_operations::TargetReferenceOriginBase::IncomingContents { root, slot } =
                &origin.base
            else {
                return false;
            };
            origin.path.is_empty()
                && caller
                    .structural_parameter(*root)
                    .and_then(|param| leaf_type(types, param.structural_type, slot))
                    == Some(leaf.carrier_type)
        })
}

pub(crate) fn normalized_source(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Result<ReferenceRoot, LoweringError> {
    let Some(origins) = live.borrowed_reference_sources.get(&source.place) else {
        return normalized_direct_source(function, live, types, source);
    };
    let origins = origins
        .as_ref()
        .filter(|origins| !origins.is_empty())
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let expected = storage_projection(function, live, types, source)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let mut candidates = Vec::with_capacity(origins.len());
    for origin in origins {
        if !source.access.admits(origin.access) {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        if source.path.contains(&StructuralPathSegment::Referent) {
            for resolved in borrowed_arrivals::storage_sources(function, live, types, origin)? {
                let mut resolved = resolved;
                resolved.path.extend_from_slice(&source.path);
                resolved.access = source.access;
                let actual = storage_projection(function, live, types, &resolved);
                if !actual.is_some_and(|actual| actual.matches(types.values().copied(), expected)) {
                    return Err(LoweringError::BorrowedSourceProjectionMismatch {
                        machine: function.machine,
                        source: source.clone(),
                        origin: resolved.clone(),
                        expected,
                        actual,
                        origin_carrier: source_contract(function, live, resolved.place),
                    });
                }
                candidates.push(normalized_direct_source(function, live, types, &resolved)?);
            }
        } else {
            candidates.push(origin.root.projected(&source.path));
        }
    }
    combine_candidate_origins(function, candidates)
}

fn normalized_direct_source(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Result<ReferenceRoot, LoweringError> {
    if let Some(crossing) = source
        .path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
    {
        let carrier_path = &source.path[..crossing];
        let suffix = &source.path[crossing + 1..];
        let leaf = reference_leaf(function, live, types, source.place, carrier_path);
        let Some(leaf) = leaf else {
            let carrier = source_contract(function, live, source.place)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            return match leaf_type(types, carrier, carrier_path).and_then(|leaf| {
                types
                    .get(leaf)
                    .and_then(|declaration| match declaration.shape {
                        StructuralTypeShape::Reference { .. } => None,
                        _ if suffix.is_empty() => Some(()),
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => None,
                    })
            }) {
                Some(()) => Ok(ReferenceRoot::Ingress(
                    source.place,
                    carrier_path.to_vec().into(),
                )),
                None => Err(LoweringError::ReferenceCarrierUnavailable {
                    machine: function.machine,
                    source: source.clone(),
                    carrier,
                    carrier_path: carrier_path.to_vec(),
                }),
            };
        };
        if optimization_unit_semantics::structural_borrowed_storage_projection(
            types.values().copied(),
            leaf.referent,
            suffix,
            source.access,
        )
        .is_none()
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        Ok(leaf.root.projected(suffix))
    } else if source.path.is_empty() {
        Ok(ReferenceRoot::Place(source.place))
    } else if storage_projection(function, live, types, source).is_some() {
        Ok(ReferenceRoot::Ingress(
            source.place,
            source.path.clone().into(),
        ))
    } else {
        Err(LoweringError::unsupported_control_flow(function.machine))
    }
}

use terminal_psi::structural_access_covers as access_covers;

pub(crate) fn moved_argument_leaves(
    live: &LiveDefinitions<'_>,
    arguments: &[StructuralArgument],
) -> ReferenceStorageMap {
    let mut moved = ReferenceStorageMap::new();
    for argument in arguments {
        if argument.access != StructuralAccess::Owned
            || argument.path.contains(&StructuralPathSegment::Referent)
        {
            continue;
        }
        for ((carrier, path), leaf) in live.references.entries_for_first_key(&argument.place) {
            if path
                .strip_prefix(argument.path.as_slice())
                .is_some_and(|relative| !relative.contains(&StructuralPathSegment::Referent))
            {
                moved.insert((*carrier, path.clone()), leaf.clone());
            }
        }
    }
    moved
}

pub(crate) fn commit_argument_moves(live: &mut LiveDefinitions<'_>, moved: &ReferenceStorageMap) {
    for key in moved.keys() {
        live.references.remove(key);
    }
}

pub(crate) fn boundary_result_references(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    result: &StructuralOperationResult,
    live: &mut LiveDefinitions<'_>,
) -> Result<(), LoweringError> {
    if !contains_reference(types, result.structural_type) {
        return Ok(());
    }
    let paths = leaf_paths(types, result.structural_type, 4096)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    for path in paths.iter() {
        let carrier_type = leaf_type(types, result.structural_type, path)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let referent = referent(types, carrier_type)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let leaf = ReferenceStorage {
            root: ReferenceRoot::Alternatives(
                vec![target_operations::TargetReferenceOrigin {
                    base: target_operations::TargetReferenceOriginBase::Invocation {
                        root: result.place,
                        carrier_type: referent,
                    },
                    path: Vec::new().into(),
                    extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                }]
                .into(),
            ),
            carrier_type,
            referent,
            placed: None,
        };
        if live
            .references
            .insert((result.place, path.to_vec()), leaf)
            .is_some()
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    Ok(())
}

pub(crate) fn call_results(
    function: &optimization_unit::PsiOptimizationFunction,
    declaration: abstract_operations::AbstractCallSignature<'_>,
    types: &StructuralTypeLookup<'_>,
    result: &StructuralOperationResult,
    structural_arguments: &[StructuralArgument],
    live: &mut LiveDefinitions<'_>,
    moved: &ReferenceStorageMap,
) -> Result<Vec<target_operations::TargetReferenceResult>, LoweringError> {
    if !contains_reference(types, result.structural_type) {
        return Ok(Vec::new());
    }
    let callee = match &declaration {
        abstract_operations::AbstractCallSignature::Machine(callee) => Some(*callee),
        abstract_operations::AbstractCallSignature::Callable(_) => None,
    };
    let contract = match declaration {
        abstract_operations::AbstractCallSignature::Machine(callee) => {
            let result = callee
                .result
                .structural()
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            terminal_semantics::ReferenceCallContract::Machine {
                parameters: &callee.structural_parameters,
                sources: &result.reference_sources,
            }
        }
        abstract_operations::AbstractCallSignature::Callable(contract) => {
            terminal_semantics::ReferenceCallContract::Callable(
                terminal_semantics::references::callable_reference_result(
                    types.catalog().as_slice(),
                    contract,
                )
                .map_err(|reason| LoweringError::InvalidReferenceResult {
                    machine: function.machine,
                    reason,
                })?,
            )
        }
    };
    let mappings = terminal_semantics::bind_reference_call_results(
        types.declarations(),
        contract,
        structural_arguments,
    )
    .map_err(|reason| LoweringError::InvalidReferenceResult {
        machine: function.machine,
        reason,
    })?;
    if !live
        .references
        .entries_for_first_key(&result.place)
        .is_empty()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let mut established = Vec::new();
    let mut reference_results = Vec::new();
    for mapping in mappings {
        if mapping.sources.is_empty() {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let expected = leaf_referent(types, result.structural_type, &mapping.path)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let result_access = leaf_type(types, result.structural_type, &mapping.path)
            .and_then(|leaf| types.get(leaf))
            .and_then(|declaration| match declaration.shape {
                StructuralTypeShape::Reference { access, .. } => Some(access),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            })
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let mut candidates = Vec::with_capacity(mapping.sources.len());
        let mut public_interpretations = Vec::with_capacity(mapping.sources.len());
        for binding in &mapping.sources {
            let (source, transfers_existing, upgraded) = match &binding.origin {
                terminal_semantics::ReferenceCallOrigin::Parameter {
                    source,
                    transfers_existing,
                    upgraded_mutability,
                } => (source, *transfers_existing, *upgraded_mutability),
                terminal_semantics::ReferenceCallOrigin::Invocation {
                    carrier_type,
                    path: origin_path,
                    access,
                } => {
                    if !access_covers(*access, result_access)
                        || binding.endpoint != expected
                        || binding.extent != semantic_vocabulary::ReferenceOriginExtent::Projected
                    {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                    let root = ReferenceRoot::Alternatives(
                        vec![target_operations::TargetReferenceOrigin {
                            base: target_operations::TargetReferenceOriginBase::Invocation {
                                root: result.place,
                                carrier_type: *carrier_type,
                            },
                            path: origin_path.clone().into(),
                            extent: binding.extent,
                        }]
                        .into(),
                    );
                    candidates.push(ReferenceStorage {
                        root,
                        carrier_type: leaf_type(types, result.structural_type, &mapping.path)
                            .ok_or_else(|| {
                                LoweringError::unsupported_control_flow(function.machine)
                            })?,
                        referent: expected,
                        placed: None,
                    });
                    public_interpretations.push(None);
                    continue;
                }
            };
            if !(access_covers(source.access, result_access)
                || upgraded
                    && source.access == StructuralAccess::SharedBorrow
                    && result_access == StructuralAccess::MutableBorrow)
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let Some(suffix) =
                reference_source_type(function, live, types, source).and_then(|root| {
                    binding.projected_origin_suffix(
                        types.declarations(),
                        root,
                        expected,
                        result_access,
                    )
                })
            else {
                return Err(LoweringError::InvalidReferenceResult {
                    machine: function.machine,
                    reason: "returned reference origin does not resolve to its declared referent storage type",
                });
            };
            let mut leaf = if transfers_existing
                && matches!(source.path.last(), Some(StructuralPathSegment::Referent))
            {
                let Some((StructuralPathSegment::Referent, carrier_path)) =
                    source.path.split_last()
                else {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                };
                let coordinate = (source.place, carrier_path.to_vec());
                let Some(leaf) = moved
                    .get(&coordinate)
                    .map(std::borrow::Cow::Borrowed)
                    .or_else(|| reference_leaf(function, live, types, source.place, carrier_path))
                else {
                    if !carrier_path
                        .iter()
                        .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
                    {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                    continue;
                };
                leaf.into_owned()
            } else {
                ReferenceStorage {
                    root: normalized_source(function, live, types, source)?
                        .projected_family(&suffix, binding.extent),
                    carrier_type: leaf_type(types, result.structural_type, &mapping.path)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?,
                    referent: expected,
                    placed: access_source(function, live, types, source),
                }
            };
            public_interpretations.push(leaf.placed.take().filter(|_| {
                binding.suffix.is_empty()
                    && binding.extent == semantic_vocabulary::ReferenceOriginExtent::Projected
                    && leaf.referent == expected
            }));
            candidates.push(leaf);
        }
        if candidates.is_empty() {
            continue;
        }
        let mut leaf = combine_alternatives(function, candidates)?;
        leaf.carrier_type = leaf_type(types, result.structural_type, &mapping.path)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if types
            .catalog()
            .access_views()
            .iter()
            .any(|plan| plan.carrier == expected)
        {
            let private = callee.and_then(|callee| {
                let slots = live
                    .stored_reference_effects
                    .access_results
                    .get(&callee.machine)?
                    .as_ref()?;
                optimization_unit_semantics::descriptor_results::access_results::resolve(
                    slots,
                    &mapping.path,
                    |formal| {
                        let actual = abstract_operations::call_source(
                            &callee.structural_parameters,
                            structural_arguments,
                            formal,
                        )?;
                        if let Some((StructuralPathSegment::Referent, path)) =
                            actual.path.split_last()
                            && let Some(transferred) = moved.get(&(actual.place, path.to_vec()))
                        {
                            return transferred.placed.clone();
                        }
                        access_source(function, live, types, &actual)
                    },
                    |correspondence| TargetAccessInterpretation::Captured(correspondence.clone()),
                )
            });
            let association = reconcile(agree(public_interpretations), private).ok_or(
                LoweringError::AccessReturnRequiresWholeView {
                    machine: function.machine,
                },
            )?;
            leaf.placed = Some(association);
        }
        reference_results.push(target_operations::TargetReferenceResult {
            path: mapping.path.clone().into(),
            origins: leaf.root.origins().into(),
        });
        established.push(((result.place, mapping.path.clone()), leaf));
    }
    for (key, leaf) in established {
        live.references.insert(key, leaf);
    }
    Ok(reference_results)
}

pub(super) fn combine_alternatives(
    function: &optimization_unit::PsiOptimizationFunction,
    candidates: Vec<ReferenceStorage>,
) -> Result<ReferenceStorage, LoweringError> {
    let mut candidates = candidates.into_iter();
    let mut leaf = candidates
        .next()
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let mut origins = vec![leaf.root.clone()];
    for candidate in candidates {
        if leaf.referent != candidate.referent || leaf.placed != candidate.placed {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        origins.push(candidate.root);
    }
    leaf.root = combine_candidate_origins(function, origins)?;
    Ok(leaf)
}

pub(super) fn combine_candidate_origins(
    function: &optimization_unit::PsiOptimizationFunction,
    candidates: Vec<ReferenceRoot>,
) -> Result<ReferenceRoot, LoweringError> {
    let mut candidates = candidates.into_iter();
    let root = candidates
        .next()
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if candidates.len() == 0 {
        return Ok(root);
    }
    let mut origins = root.origins();
    for candidate in candidates {
        origins.extend(candidate.origins());
    }
    if origins.len() > 1 {
        if !origins.is_sorted() {
            origins.sort_unstable();
        }
        origins.dedup();
    }
    Ok(ReferenceRoot::Alternatives(origins.into()))
}
