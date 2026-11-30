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
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractOperation};
use optimization_unit_semantics::access_references::validate_backing;
use optimization_unit_semantics::descriptor_results::access_results::agree;
use optimization_unit_semantics::descriptor_results::access_results::reconcile;
use optimization_unit_semantics::structural_borrowed_storage_projection;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use std::collections::{BTreeMap, BTreeSet};
use target_operations::{ReferenceRoot, TargetAccessInterpretation};
use target_operations::{TargetStructuralArgument, TargetStructuralParameter, TargetUnitOperation};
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

mod package_fields;
pub(crate) use package_fields::OpenedReferenceField;

pub(crate) struct ReferentProjection {
    pub(crate) carrier_type: StructuralTypeId,
    pub(crate) referent: StructuralTypeId,
    pub(crate) carrier_path: Vec<StructuralPathSegment>,
    pub(crate) path: Vec<StructuralPathSegment>,
}

pub(crate) fn referent_projection(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    carrier: PlaceId,
    path: &[StructuralPathSegment],
    required_access: StructuralAccess,
) -> Option<ReferentProjection> {
    let (root_type, multiplicity, access) =
        if let Some(parameter) = function.arrival_parameter(carrier) {
            if function
                .entry_claims
                .iter()
                .any(|claim| claim.input == carrier)
            {
                return None;
            }
            (
                parameter.structural_type,
                parameter.multiplicity,
                parameter.access,
            )
        } else {
            let home = live.structural_homes.get(&carrier)?;
            if home.operation_result().is_some_and(|(_, result)| {
                !result.qualification_establishments.is_empty() || !result.claims.is_empty()
            }) {
                return None;
            }
            (home.structural_type(), home.multiplicity(), home.access())
        };
    if multiplicity == StructuralMultiplicity::Linear
        || !terminal_semantics::reference_source_projection_accessible(
            types.values().copied(),
            root_type,
            multiplicity,
            access,
            path,
            required_access,
        )
    {
        return None;
    }
    window_projection(function, live, types, carrier, path, required_access)
}

pub(crate) fn window_projection(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    carrier: PlaceId,
    path: &[StructuralPathSegment],
    required_access: StructuralAccess,
) -> Option<ReferentProjection> {
    let crossing = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)?;
    let carrier_path = &path[..crossing];
    let root_type = source_contract(function, live, carrier)?;
    let descriptor = leaf_type(types, root_type, carrier_path)?;
    let StructuralTypeShape::Reference { referent, access } = types.get(descriptor)?.shape else {
        return None;
    };
    if !required_access.admits_referent(access) {
        return None;
    }
    crate::target_lowering::structural_layout::reference_referent_projection(
        root_type,
        &path[..=crossing],
        required_access,
        crate::target_lowering::structural_layout::ReferenceEndpoint::Storage(None),
        types,
    )
    .ok()?;
    let descriptors = window_descriptors(function, types, live, carrier, path).ok()?;
    if descriptors
        .iter()
        .any(|leaf| leaf.carrier_type != descriptor || leaf.referent != referent)
    {
        return None;
    }
    Some(ReferentProjection {
        carrier_type: root_type,
        carrier_path: carrier_path.to_vec(),
        referent,
        path: path[crossing + 1..].to_vec(),
    })
}

pub(crate) fn reference_call_argument(
    argument: &StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &AbstractFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    if argument.access == StructuralAccess::Owned
        || argument.access != declaration.access
        || declaration.multiplicity != StructuralMultiplicity::Unrestricted
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (root_type, source) = if let Some(home) = live.structural_homes.get(&argument.place) {
        // The argument borrows the referent. Loading its pointer from this home
        // does not move the owner or transfer any of its qualifications.
        let source = home.argument_source();
        (home.structural_type(), source)
    } else {
        let parameter = prepared
            .parameter(argument.place)
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
        if parameter.access == StructuralAccess::WriteOnlyBorrow {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        (
            parameter.structural_type,
            parameter.placement.clone().into(),
        )
    };
    let (selected, shape, offset, runs) =
        crate::target_lowering::structural_layout::reference_referent_projection(
            root_type,
            &argument.path,
            argument.access,
            crate::target_lowering::structural_layout::ReferenceEndpoint::BorrowedArgument(
                declaration.structural_type,
            ),
            types,
        )?;
    let indices = super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::scalar_sources::ScalarSources::from(live),
        types,
    )?;
    if selected != declaration.structural_type
        || crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
            crate::target_lowering::structural_signature::ParameterLane::Internal,
            selected,
            shape,
            declaration.access,
            types,
        ) != destination.shape
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(TargetStructuralArgument {
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone(),
        root_structural_type: root_type,
        structural_type: selected,
        shape: destination.shape,
        source_byte_offset: offset,
        fixed_array_length: None,
        element_stride: None,
        indices,
        source,
        destination: destination.placement.clone(),
    })
}

pub(crate) fn contains_reference(types: &StructuralTypeLookup<'_>, root: StructuralTypeId) -> bool {
    terminal_psi::structural_type_contains_reference_by(|id| types.get(id).copied(), root)
}

pub(crate) fn leaf_paths(
    types: &StructuralTypeLookup<'_>,
    root: StructuralTypeId,
    maximum_leaves: usize,
) -> Option<Vec<Vec<StructuralPathSegment>>> {
    let mut output = Vec::new();
    let mut pending = vec![(root, Vec::new())];
    while let Some((current, path)) = pending.pop() {
        if !contains_reference(types, current) {
            continue;
        }
        let Some(declaration) = types.get(current) else {
            continue;
        };
        match &declaration.shape {
            StructuralTypeShape::Reference { .. } => {
                if output.len() == maximum_leaves {
                    return None;
                }
                output.push(path);
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. } => {
                let fields = declaration
                    .shape
                    .direct_fields()
                    .into_iter()
                    .flatten()
                    .map(|field| (None, field))
                    .chain(
                        declaration
                            .shape
                            .sum_cases()
                            .into_iter()
                            .flatten()
                            .flat_map(|case| {
                                case.fields.iter().map(move |field| (Some(case.id), field))
                            }),
                    );
                for (case, field) in fields.rev() {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    if let Some(child) = field.field_type.as_structural() {
                        if !contains_reference(types, child) {
                            continue;
                        }
                        if pending.len().checked_add(output.len())? >= maximum_leaves {
                            return None;
                        }
                        let mut child_path = path.clone();
                        if let Some(case) = case {
                            child_path.push(StructuralPathSegment::Case(case));
                        }
                        child_path.push(StructuralPathSegment::Field(field.identity));
                        pending.push((child, child_path));
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if !contains_reference(types, *element) {
                    continue;
                }
                let length = length.literal()?;
                let count = usize::try_from(length).ok()?;
                if pending
                    .len()
                    .checked_add(output.len())?
                    .checked_add(count)?
                    > maximum_leaves
                {
                    return None;
                }
                for index in (0..length).rev() {
                    let mut child_path = path.clone();
                    child_path.push(StructuralPathSegment::FixedIndex(index));
                    pending.push((*element, child_path));
                }
            }
            _ => {}
        }
    }
    Some(output)
}

pub(crate) fn referent(
    types: &StructuralTypeLookup<'_>,
    structural_type: StructuralTypeId,
) -> Option<StructuralTypeId> {
    match types.get(structural_type)?.shape {
        StructuralTypeShape::Reference {
            referent,
            access:
                StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow,
        } => Some(referent),
        _ => None,
    }
}

pub(crate) fn leaf_referent(
    types: &StructuralTypeLookup<'_>,
    current: StructuralTypeId,
    fields: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    let leaf = leaf_type(types, current, fields)?;
    match &types.get(leaf)?.shape {
        StructuralTypeShape::Reference { .. } => referent(types, leaf),
        _ => Some(leaf),
    }
}

pub(crate) fn leaf_type(
    types: &StructuralTypeLookup<'_>,
    current: StructuralTypeId,
    fields: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    terminal_semantics::runtime_structural_path_tip(types.values().copied(), current, fields)
        .map(|declaration| declaration.id)
        .or_else(|| primitive_projection_declaration(types.values().copied(), current, fields))
}

fn source_contract(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    if let Some(parameter) = function.arrival_parameter(place) {
        return Some(parameter.structural_type);
    }
    if let Some(home) = live.structural_homes.get(&place) {
        return Some(home.structural_type());
    }
    if let Some((_, view)) = live.views.get(&place) {
        return Some(*view);
    }
    live.references
        .get(&(place, Vec::new()))
        .map(|leaf| leaf.carrier_type)
}

fn direct_storage_type(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<StructuralTypeId> {
    let (structural_type, access) =
        if let Some(parameter) = function.arrival_parameter(source.place) {
            (parameter.structural_type, parameter.access)
        } else if let Some(home) = live.structural_homes.get(&source.place) {
            (home.structural_type(), home.access())
        } else {
            let result = live.view_result(function, source.place)?;
            (result.structural_type, StructuralAccess::Owned)
        };
    if !source.access.admits(access) {
        return None;
    }
    if source.access == StructuralAccess::SharedBorrow
        && let Some(observed) = terminal_semantics::borrowed_primitive_projection_declaration(
            types.values().copied(),
            structural_type,
            &source.path,
            None,
        )
    {
        return Some(observed);
    }
    leaf_type(types, structural_type, &source.path)
}

pub(crate) fn reference_source_type(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<StructuralTypeId> {
    if !matches!(
        source.access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    ) {
        return None;
    }
    if source.path.contains(&StructuralPathSegment::Referent) {
        let mut current = source_contract(function, live, source.place)?;
        let mut start = 0;
        for (position, segment) in source.path.iter().enumerate() {
            if *segment != StructuralPathSegment::Referent {
                continue;
            }
            current = leaf_type(types, current, &source.path[start..position])?;
            let StructuralTypeShape::Reference { referent, access } = &types.get(current)?.shape
            else {
                return (position + 1 == source.path.len()).then_some(current);
            };
            let compatible = source.access.admits_referent(*access);
            if !compatible {
                return None;
            }
            current = *referent;
            start = position + 1;
        }
        return leaf_type(types, current, &source.path[start..]);
    }
    direct_storage_type(function, live, types, source)
}

fn storage_projection(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<optimization_unit_semantics::StructuralStorageProjection> {
    let (carrier, path) = if let Some(crossing) = source
        .path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
    {
        let leaf = reference_leaf(
            function,
            live,
            types,
            source.place,
            &source.path[..crossing],
        )?;
        let StructuralTypeShape::Reference { referent, access } =
            types.get(leaf.carrier_type)?.shape
        else {
            return None;
        };
        if referent != leaf.referent || !access_covers(access, source.access) {
            return None;
        }
        (referent, &source.path[crossing + 1..])
    } else {
        (
            source_contract(function, live, source.place)?,
            source.path.as_slice(),
        )
    };
    structural_borrowed_storage_projection(types.values().copied(), carrier, path, source.access)
}

fn reference_leaf<'live>(
    function: &AbstractFunction,
    live: &'live LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<std::borrow::Cow<'live, ReferenceStorage>> {
    reference_leaf_following(function, live, types, place, path, &mut Vec::new())
}

fn reference_leaf_following<'live>(
    function: &AbstractFunction,
    live: &'live LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
    active: &mut Vec<(PlaceId, Vec<StructuralPathSegment>)>,
) -> Option<std::borrow::Cow<'live, ReferenceStorage>> {
    let coordinate = (place, path.to_vec());
    if let Some(resident) = live.references.get(&coordinate) {
        return Some(std::borrow::Cow::Borrowed(resident));
    }
    if active.contains(&coordinate) {
        return None;
    }
    active.push(coordinate);
    let observed = observations::observe(function, live, types, place, path)
        .or_else(|| observations::through_resident(function, live, types, place, path, active));
    active.pop();
    observed.map(std::borrow::Cow::Owned)
}

pub(crate) fn access_source(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Option<target_operations::TargetAccessInterpretation> {
    if source.path.is_empty() {
        if let Some(origins) = live.borrowed_reference_sources.get(&source.place) {
            return agree(origins.as_ref()?.iter().map(|origin| origin.placed.clone()));
        }
        return live
            .access_formals
            .get(&source.place)
            .cloned()
            .map(target_operations::TargetAccessInterpretation::Formal);
    }
    let (StructuralPathSegment::Referent, path) = source.path.split_last()? else {
        return None;
    };
    reference_leaf(function, live, types, source.place, path)?
        .placed
        .clone()
}

pub(crate) fn access_formals(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
) -> Result<BTreeMap<PlaceId, terminal_psi::TerminalAccessViewInput>, LoweringError> {
    let catalog = types.catalog();
    let mut formals = BTreeMap::new();
    for input in catalog
        .access_view_inputs()
        .iter()
        .filter(|input| input.machine == function.machine)
    {
        let parameter = function
            .structural_parameters
            .get(input.runtime_position as usize)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let (matched, _) = catalog
            .access_parameter_demand(function.machine, input.runtime_position as usize, parameter)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        if matched != input || formals.insert(parameter.place, input.clone()).is_some() {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    Ok(formals)
}

pub(crate) fn access_call_custody(
    caller: &AbstractFunction,
    callee: &AbstractFunction,
    invocation: semantic_vocabulary::InvocationSite,
    arguments: &[StructuralArgument],
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
) -> Result<Vec<target_operations::TargetAccessCallBinding>, LoweringError> {
    use crate::target_lowering::model::AccessCallCustodyError;
    let catalog = types.catalog();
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
                    || !live.access_formals.values().any(|input| input == &formal)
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
                return Err(invalid(
                    AccessCallCustodyError::CapturedInterpretationMissing,
                ));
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

pub(crate) fn normalized_source(
    function: &AbstractFunction,
    live: &LiveDefinitions,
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
    function: &AbstractFunction,
    live: &LiveDefinitions,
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
                        _ => None,
                    })
            }) {
                Some(()) => Ok(ReferenceRoot::Ingress(source.place, carrier_path.to_vec())),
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
        Ok(ReferenceRoot::Ingress(source.place, source.path.clone()))
    } else {
        Err(LoweringError::unsupported_control_flow(function.machine))
    }
}

use terminal_psi::structural_access_covers as access_covers;

mod copies;
mod observations;
pub(crate) use copies::copied_leaves;
mod arrivals;
pub(crate) use arrivals::merge_arrivals;
mod stored_calls;
pub(crate) use stored_calls::{StoredEffectCatalog, catalog as stored_effect_catalog};
pub(crate) use stored_calls::{commit as commit_stored_effects, stage as stage_stored_effects};

pub(crate) fn moved_argument_leaves(
    live: &LiveDefinitions,
    arguments: &[StructuralArgument],
) -> BTreeMap<(PlaceId, Vec<StructuralPathSegment>), ReferenceStorage> {
    let mut moved = BTreeMap::new();
    for argument in arguments {
        if argument.access != StructuralAccess::Owned
            || argument.path.contains(&StructuralPathSegment::Referent)
        {
            continue;
        }
        for ((carrier, path), leaf) in &live.references {
            if *carrier == argument.place
                && path
                    .strip_prefix(argument.path.as_slice())
                    .is_some_and(|relative| !relative.contains(&StructuralPathSegment::Referent))
            {
                moved.insert((*carrier, path.clone()), leaf.clone());
            }
        }
    }
    moved
}

pub(crate) fn commit_argument_moves(
    live: &mut LiveDefinitions,
    moved: &BTreeMap<(PlaceId, Vec<StructuralPathSegment>), ReferenceStorage>,
) {
    for key in moved.keys() {
        live.references.remove(key);
    }
}

fn formation_indices(
    function: &AbstractFunction,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
    source: &StructuralArgument,
) -> Result<Vec<target_operations::TargetStructuralRuntimeIndex>, LoweringError> {
    let root = source_contract(function, live, source.place)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let runs = crate::target_lowering::structural_layout::reference_formation_indices(
        root,
        function.arrival_parameter(source.place),
        &source.path,
        types,
    )?;
    super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::scalar_sources::ScalarSources::from(live),
        types,
    )
}

/// Create the descriptor in the same home used by checked RAM borrows. A raw
/// address supplies an external origin. An upgrade inherits the source loan.
pub(crate) fn establish_trusted(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let (psi_operation, result) = match operation {
        AbstractOperation::BorrowAt {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::UpgradeMutability {
            psi_operation,
            result,
            ..
        } => (*psi_operation, result),
        _ => return Err(invalid()),
    };
    let result_shape = &types.get(result.structural_type).ok_or_else(invalid)?.shape;
    if result.multiplicity != StructuralMultiplicity::Affine
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || live.structural_homes.contains_key(&result.place)
        || live.references.contains_key(&(result.place, Vec::new()))
    {
        return Err(invalid());
    }
    let result_home = super::aggregate_results::home(psi_operation, result, types)?;
    let targeted = match operation {
        AbstractOperation::UpgradeMutability { source, .. }
            if result_shape.is_view_descriptor() =>
        {
            let (selected, indices) =
                crate::target_lowering::scalar::descriptor_operands::descriptor_projection(
                    function,
                    types,
                    live.element_view_backings(),
                    source,
                )?;
            let formal = function.arrival_parameter(source.place);
            let formal_access = formal
                .filter(|_| source.path.is_empty())
                .map(|param| param.access);
            let from = &types.get(selected).ok_or_else(invalid)?.shape;
            let occurrence = formal_access
                .filter(|access| *access != StructuralAccess::Owned)
                .or_else(|| {
                    let multiplicity = formal
                        .map(|param| param.multiplicity)
                        .or_else(|| {
                            live.structural_homes
                                .get(&source.place)
                                .map(|home| home.multiplicity())
                        })
                        .or_else(|| {
                            live.view_result(function, source.place)
                                .map(|result| result.multiplicity)
                        })?;
                    terminal_semantics::descriptor_results::descriptor_value_access(
                        types.values().copied(),
                        selected,
                        multiplicity,
                    )
                });
            if source.access != StructuralAccess::SharedBorrow
                || !calling_conventions::terminal_layout::is_native_view_descriptor_at(
                    from,
                    formal_access,
                )
                || !calling_conventions::terminal_layout::is_native_view_descriptor(result_shape)
                || !terminal_semantics::mutability_upgrade_shapes_match(
                    from,
                    occurrence,
                    result_shape,
                )
            {
                return Err(invalid());
            }
            TargetUnitOperation::UpgradeMutability {
                psi_operation,
                result_home: result_home.clone(),
                source: source.clone(),
                indices,
            }
        }
        AbstractOperation::BorrowAt { address, .. } => {
            let StructuralTypeShape::Reference { access, referent } = *result_shape else {
                return Err(invalid());
            };
            if !matches!(
                access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            ) {
                return Err(invalid());
            }
            let scalar = super::scalar_sources::source(*address, function, live)?.scalar_type();
            if !terminal_psi::StorageLocationQuery::Address.admits_result(scalar) {
                return Err(invalid());
            }
            let origins = live
                .stored_reference_effects
                .native_roots
                .get(&(function.machine, psi_operation))
                .cloned()
                .ok_or_else(invalid)?;
            live.references.insert(
                (result.place, Vec::new()),
                ReferenceStorage {
                    root: ReferenceRoot::Alternatives(origins),
                    carrier_type: result.structural_type,
                    referent,
                    placed: None,
                },
            );
            TargetUnitOperation::BorrowAt {
                psi_operation,
                result_home: result_home.clone(),
                address: *address,
            }
        }
        AbstractOperation::UpgradeMutability { source, .. } => {
            let StructuralTypeShape::Reference { referent, .. } = *result_shape else {
                return Err(invalid());
            };
            if source.access != StructuralAccess::SharedBorrow {
                return Err(invalid());
            }
            let from = source_contract(function, live, source.place)
                .and_then(|root| leaf_type(types, root, &source.path))
                .ok_or_else(invalid)?;
            if !terminal_semantics::mutability_upgrade_shapes_match(
                &types.get(from).ok_or_else(invalid)?.shape,
                None,
                result_shape,
            ) {
                return Err(invalid());
            }
            // Retain the descriptor's actual backing and storage codec. The
            // final dereference selects its pointee, including projected loans.
            let mut pointee = source.clone();
            pointee.path.push(StructuralPathSegment::Referent);
            let root = normalized_source(function, live, types, &pointee)?;
            let placed = access_source(function, live, types, &pointee);
            let indices = formation_indices(function, live, types, &pointee)?;
            live.references.insert(
                (result.place, Vec::new()),
                ReferenceStorage {
                    root,
                    carrier_type: result.structural_type,
                    referent,
                    placed,
                },
            );
            TargetUnitOperation::UpgradeMutability {
                psi_operation,
                result_home: result_home.clone(),
                source: pointee,
                indices,
            }
        }
        _ => return Err(invalid()),
    };
    live.structural_homes.insert(result.place, result_home);
    operations.push(targeted);
    provenance.operations.push(psi_operation);
    Ok(())
}

pub(crate) fn establish(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishReference {
        psi_operation,
        result,
        source,
        storage,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let referent = referent(types, result.structural_type)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if result.multiplicity != StructuralMultiplicity::Affine
        || live.structural_homes.contains_key(&result.place)
        || live
            .references
            .keys()
            .any(|(carrier, _)| *carrier == result.place)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let compatible = match storage {
        Some(storage) if storage.stored_scalar.is_none() => {
            source_contract(function, live, source.place).is_some_and(|root| {
                types.storage_region_source_compatible(
                    root,
                    &source.path,
                    result.structural_type,
                    storage.stored_scalar,
                )
            })
        }
        Some(storage) => {
            reference_source_type(function, live, types, source).is_some_and(|actual| {
                terminal_semantics::reference_storage_source_compatible(
                    types.values().copied(),
                    actual,
                    result.structural_type,
                    storage.stored_scalar,
                )
            })
        }
        None => source_contract(function, live, source.place).is_some_and(|root| {
            terminal_semantics::reference_source_projection_compatible(
                types.values().copied(),
                root,
                &source.path,
                result.structural_type,
            )
        }),
    };
    if !compatible {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = formation_indices(function, live, types, source)?;
    let mut root = normalized_source(function, live, types, source)?;
    if let Some(storage) = storage {
        root = root.projected(&[StructuralPathSegment::RepresentationView {
            structural_type: referent,
            stored_scalar: storage.stored_scalar,
        }]);
    }
    live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root,
            carrier_type: result.structural_type,
            referent,
            placed: access_source(function, live, types, source),
        },
    );
    let result_home = super::aggregate_results::home(*psi_operation, result, types)?;
    live.structural_homes
        .insert(result.place, result_home.clone());
    operations.push(TargetUnitOperation::EstablishReference {
        psi_operation: *psi_operation,
        result_home,
        source: source.clone(),
        storage: *storage,
        indices,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

/// `view as @[T; N]` forms a shared or mutable reference whose native value
/// addresses the view's payload, so a write through it lands in that payload.
/// The reference borrows the view, so the view stays the root of its custody.
pub(crate) fn establish_fixed_array_view(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::ElementViewFixedArray {
        psi_operation,
        result,
        source,
        length,
        extent,
        obligation,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let refuse = || LoweringError::UnsupportedFixedArrayViewReference {
        machine: function.machine,
        operation: *psi_operation,
    };
    let referent = referent(types, result.structural_type).ok_or_else(refuse)?;
    let fixed = matches!(
        types.get(referent).map(|declaration| &declaration.shape),
        Some(StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        }) if length == extent
    );
    let view = source_contract(function, live, source.place)
        .and_then(|root| leaf_type(types, root, &source.path))
        .and_then(|leaf| types.get(leaf))
        .is_some_and(|leaf| leaf.shape.is_view_descriptor());
    if !fixed
        || !view
        || !matches!(
            source.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
        || result.multiplicity != StructuralMultiplicity::Affine
        || live.structural_homes.contains_key(&result.place)
        || live
            .references
            .keys()
            .any(|(carrier, _)| *carrier == result.place)
    {
        return Err(refuse());
    }
    let indices = formation_indices(function, live, types, source)?;
    let root = normalized_source(function, live, types, source)?;
    live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root,
            carrier_type: result.structural_type,
            referent,
            placed: None,
        },
    );
    let result_home = super::aggregate_results::home(*psi_operation, result, types)?;
    live.structural_homes
        .insert(result.place, result_home.clone());
    operations.push(TargetUnitOperation::ElementViewFixedArray {
        psi_operation: *psi_operation,
        result_home,
        source: source.clone(),
        indices,
        length: *length,
        extent: *extent,
        obligation: *obligation,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn establish_access(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let AbstractOperation::EstablishAccessReference {
        psi_operation,
        result,
        source,
        correspondence: expected,
    } = operation
    else {
        return Err(invalid());
    };
    let StructuralTypeShape::Reference {
        referent: carrier,
        access,
    } = types.get(result.structural_type).ok_or_else(invalid)?.shape
    else {
        return Err(invalid());
    };
    if !result.is_affine_plain()
        || !matches!(
            access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
        || !matches!(
            source.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
        || !access.admits(source.access)
        || live.structural_homes.contains_key(&result.place)
        || live
            .references
            .keys()
            .any(|(place, _)| *place == result.place)
    {
        return Err(invalid());
    }
    let schema = reference_source_type(function, live, types, source).ok_or_else(invalid)?;
    let catalog = types.catalog();
    let mut selected = catalog
        .access_views()
        .iter()
        .filter(|plan| plan.carrier == carrier);
    let (Some(plan), None) = (selected.next(), selected.next()) else {
        return Err(invalid());
    };
    validate_backing(
        catalog.as_slice(),
        catalog.access_views(),
        plan,
        schema,
        expected,
    )
    .map_err(|_| invalid())?;
    let correspondence = expected.clone();
    let indices = formation_indices(function, live, types, source)?;
    let root = normalized_source(function, live, types, source)?;
    if root.origins().iter().any(|origin| {
        origin.path.iter().any(|segment| {
            matches!(
                segment,
                terminal_psi::ReferenceOriginProjection::Exact(
                    StructuralPathSegment::RepresentationView { .. }
                )
            )
        })
    }) {
        return Err(invalid());
    }
    let result_home = super::aggregate_results::home(*psi_operation, result, types)?;
    live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root,
            carrier_type: result.structural_type,
            referent: carrier,
            placed: Some(TargetAccessInterpretation::Captured(correspondence.clone())),
        },
    );
    live.structural_homes
        .insert(result.place, result_home.clone());
    operations.push(TargetUnitOperation::EstablishAccessReference {
        psi_operation: *psi_operation,
        result_home,
        source: source.clone(),
        correspondence,
        indices,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn retain_access_result(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions,
    result: &StructuralOperationResult,
    source: &StructuralArgument,
    path: Vec<StructuralPathSegment>,
    backing: abstract_operations::AccessReferenceBacking,
) -> Result<(), LoweringError> {
    let root = normalized_source(function, live, types, source)?;
    let carrier_type = leaf_type(types, result.structural_type, &path)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if live
        .references
        .insert(
            (result.place, path),
            ReferenceStorage {
                root,
                carrier_type,
                referent: backing.carrier(),
                placed: Some(TargetAccessInterpretation::Captured(backing)),
            },
        )
        .is_some()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(())
}

pub(crate) fn release(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::ReleaseReference {
        psi_operation,
        source,
        path,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let release_view = source_contract(function, live, *source)
        .and_then(|root| leaf_type(types, root, path))
        .and_then(|leaf| types.get(leaf))
        .is_some_and(|leaf| leaf.shape.is_view_descriptor());
    if release_view {
        // Releasing a projected descriptor leaves its enclosing home and
        // sibling fields in place. Whole views lose their own native home.
        if path.is_empty() {
            live.views.remove(source);
            live.block_views.remove(source);
            live.structural_homes.remove(source);
        }
    } else {
        live.references
            .remove(&(*source, path.clone()))
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    }
    operations.push(TargetUnitOperation::ReleaseReference {
        psi_operation: *psi_operation,
        source: *source,
        path: path.clone(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn discard_owned(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions,
    source: PlaceId,
) -> Result<bool, LoweringError> {
    if live.retired_reference_roots.contains(&source) {
        return Ok(true);
    }
    let discarded = discard_subtree(function, types, live, source, &[])?;
    if discarded {
        live.retired_reference_roots.insert(source);
    }
    Ok(discarded)
}

pub(crate) fn discard_subtree(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions,
    source: PlaceId,
    prefix: &[StructuralPathSegment],
) -> Result<bool, LoweringError> {
    let Some(contract) = source_contract(function, live, source) else {
        return Ok(false);
    };
    let selected = leaf_type(types, contract, prefix)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if !contains_reference(types, selected) {
        return Ok(false);
    }
    live.references.retain(|(carrier, path), _| {
        *carrier != source
            || !path
                .strip_prefix(prefix)
                .is_some_and(|relative| !relative.contains(&StructuralPathSegment::Referent))
    });
    Ok(true)
}

pub(crate) fn window_descriptors(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<Vec<ReferenceStorage>, LoweringError> {
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let crossing = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
        .ok_or_else(invalid)?;
    let regions = copies::storage_regions(function, types, live, place, &path[..crossing])?;
    let budget = live
        .references
        .len()
        .max(1)
        .checked_mul(path.len().max(1))
        .ok_or_else(invalid)?;
    let mut descriptors = Vec::new();
    for (carrier, prefix) in regions {
        let root = source_contract(function, live, carrier).ok_or_else(invalid)?;
        let candidates = stored_descriptor_paths(types.values().copied(), root, &prefix, budget)
            .ok_or_else(invalid)?;
        for candidate in candidates {
            let leaf = live
                .references
                .get(&(carrier, candidate.clone()))
                .cloned()
                .or_else(|| observations::observe(function, live, types, carrier, &candidate))
                .ok_or_else(invalid)?;
            if leaf_type(types, root, &candidate) != Some(leaf.carrier_type) {
                return Err(invalid());
            }
            descriptors.push(leaf);
        }
    }
    if descriptors.is_empty() {
        return Err(invalid());
    }
    Ok(descriptors)
}

/// An asserted native address has no local home to hold its pointee's
/// descriptor metadata. The checked storage observations describe its contents.
pub(crate) fn is_native_window(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> bool {
    path.contains(&StructuralPathSegment::Referent)
        && window_descriptors(function, types, live, place, path).is_ok_and(|descriptors| {
            descriptors.iter().all(|leaf| {
                let origins = leaf.root.origins();
                !origins.is_empty()
                    && origins.iter().all(|origin| {
                        matches!(
                            origin.base,
                            target_operations::TargetReferenceOriginBase::NativeAddress { .. }
                        )
                    })
            })
        })
}

pub(crate) fn window_storage(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<(PlaceId, Vec<StructuralPathSegment>), LoweringError> {
    let mut regions = copies::storage_regions(function, types, live, place, path)?;
    if regions.len() != 1 {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    regions
        .pop()
        .ok_or(LoweringError::unsupported_control_flow(function.machine))
}

pub(crate) fn subtree_leaves(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
    destination: &[StructuralPathSegment],
    nested: StructuralTypeId,
    argument: &StructuralArgument,
    transfers_storage: bool,
    relocations: &mut Vec<(ReferenceStorage, Vec<StructuralPathSegment>)>,
    moved: &mut BTreeSet<(PlaceId, Vec<StructuralPathSegment>)>,
) -> Result<(), LoweringError> {
    if !contains_reference(types, nested) {
        return Ok(());
    }
    let contract = source_contract(function, live, argument.place)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if leaf_type(types, contract, &argument.path) != Some(nested) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    for ((carrier, source_path), descriptor) in &live.references {
        if *carrier != argument.place {
            continue;
        }
        let Some(path) = source_path.strip_prefix(argument.path.as_slice()) else {
            continue;
        };
        if path.contains(&StructuralPathSegment::Referent) {
            continue;
        }
        if transfers_storage {
            moved.insert((*carrier, source_path.clone()));
        }
        let mut destination = destination.to_vec();
        destination.extend(path.iter().cloned());
        relocations.push((descriptor.clone(), destination));
    }
    Ok(())
}

pub(crate) fn relocate_leaves(
    live: &mut LiveDefinitions,
    result_place: Option<PlaceId>,
    relocations: Vec<(ReferenceStorage, Vec<StructuralPathSegment>)>,
    moved: BTreeSet<(PlaceId, Vec<StructuralPathSegment>)>,
) {
    for source in moved {
        live.references.remove(&source);
    }
    let Some(result_place) = result_place else {
        return;
    };
    for (descriptor, destination) in relocations {
        live.references
            .insert((result_place, destination), descriptor);
    }
}

pub(crate) fn boundary_result_references(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    result: &StructuralOperationResult,
    live: &mut LiveDefinitions,
) -> Result<(), LoweringError> {
    if !contains_reference(types, result.structural_type) {
        return Ok(());
    }
    let paths = leaf_paths(types, result.structural_type, 4096)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    for path in paths {
        let carrier_type = leaf_type(types, result.structural_type, &path)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let referent = referent(types, carrier_type)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let leaf = ReferenceStorage {
            root: ReferenceRoot::Alternatives(vec![target_operations::TargetReferenceOrigin {
                base: target_operations::TargetReferenceOriginBase::Invocation {
                    root: result.place,
                    carrier_type: referent,
                },
                path: Vec::new(),
                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
            }]),
            carrier_type,
            referent,
            placed: None,
        };
        if live.references.insert((result.place, path), leaf).is_some() {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    Ok(())
}

pub(crate) fn call_results(
    function: &AbstractFunction,
    declaration: abstract_operations::AbstractCallSignature<'_>,
    types: &StructuralTypeLookup<'_>,
    result: &StructuralOperationResult,
    structural_arguments: &[StructuralArgument],
    live: &mut LiveDefinitions,
    moved: &BTreeMap<(PlaceId, Vec<StructuralPathSegment>), ReferenceStorage>,
) -> Result<Vec<target_operations::TargetReferenceResult>, LoweringError> {
    if !contains_reference(types, result.structural_type) {
        return Ok(Vec::new());
    }
    let callee = match &declaration {
        abstract_operations::AbstractCallSignature::Machine(callee) => Some(*callee),
        abstract_operations::AbstractCallSignature::Requirement(_)
        | abstract_operations::AbstractCallSignature::Callable(_) => None,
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
        abstract_operations::AbstractCallSignature::Requirement(slot) => {
            terminal_semantics::ReferenceCallContract::Requirement(slot)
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
        types.values().copied(),
        contract,
        structural_arguments,
    )
    .map_err(|reason| LoweringError::InvalidReferenceResult {
        machine: function.machine,
        reason,
    })?;
    if live
        .references
        .keys()
        .any(|(carrier, _)| *carrier == result.place)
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
                _ => None,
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
                    let root = ReferenceRoot::Alternatives(vec![
                        target_operations::TargetReferenceOrigin {
                            base: target_operations::TargetReferenceOriginBase::Invocation {
                                root: result.place,
                                carrier_type: *carrier_type,
                            },
                            path: origin_path.clone(),
                            extent: binding.extent,
                        },
                    ]);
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
                        types.values().copied(),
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
            let mut leaf = if transfers_existing {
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
            path: mapping.path.clone(),
            origins: leaf.root.origins(),
        });
        established.push(((result.place, mapping.path.clone()), leaf));
    }
    for (key, leaf) in established {
        live.references.insert(key, leaf);
    }
    Ok(reference_results)
}

fn combine_alternatives(
    function: &AbstractFunction,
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

fn combine_candidate_origins(
    function: &AbstractFunction,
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
    origins.sort();
    origins.dedup();
    Ok(ReferenceRoot::Alternatives(origins))
}

pub(crate) fn entry(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
) -> Result<BTreeMap<(PlaceId, Vec<StructuralPathSegment>), ReferenceStorage>, LoweringError> {
    let mut references = BTreeMap::new();
    for parameter in &function.structural_parameters {
        if !contains_reference(types, parameter.structural_type) {
            continue;
        }
        let paths = leaf_paths(
            types,
            parameter.structural_type,
            4096usize.saturating_sub(references.len()),
        )
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        for path in paths {
            references.insert(
                (parameter.place, path.clone()),
                ReferenceStorage {
                    root: ReferenceRoot::incoming_contents(parameter.place, path.clone()),
                    carrier_type: leaf_type(types, parameter.structural_type, &path)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?,
                    referent: leaf_referent(types, parameter.structural_type, &path)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?,
                    placed: None,
                },
            );
        }
    }
    Ok(references)
}
