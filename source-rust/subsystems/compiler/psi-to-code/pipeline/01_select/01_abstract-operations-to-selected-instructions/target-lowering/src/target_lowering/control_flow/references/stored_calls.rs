// Apply Stage 02's sealed reference-slot effects around each selected call.
use super::*;
use abstract_operations::call_source;
use terminal_semantics::descriptor_results::DescriptorSlotKind;
use verified_optimization_input::reference_slots::Source;
type Location = (PlaceId, Vec<StructuralPathSegment>);
#[cfg(test)]
mod tests;

pub(crate) struct Staged {
    replacements: Vec<(Location, Option<ReferenceStorage>)>, // `None` removes the slot; `Some` replaces its live leaf.
}

pub(crate) fn stage(
    function: &optimization_unit::PsiOptimizationFunction,
    operation: semantic_vocabulary::OperationId,
    callee: Option<&AbstractFunction>,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    arguments: &[StructuralArgument],
) -> Result<Staged, LoweringError> {
    let invalid = |reason| LoweringError::StoredReferenceCall {
        caller: function.machine,
        callee: callee.map(|callee| callee.machine),
        operation,
        reason,
    };
    let mut staged = Staged {
        replacements: Vec::new(),
    };
    let Some(callee) = callee else {
        if arguments.iter().any(|argument| {
            source_contract(function, live, argument.place)
                .and_then(|ty| leaf_type(types, ty, &argument.path))
                .is_some_and(|ty| {
                    DescriptorSlotKind::References
                        .writable_slots(types.catalog(), argument.place, ty, argument.access)
                        .is_none_or(|slots| !slots.is_empty())
                })
        }) {
            return Err(invalid(
                "dynamic call has no stored-reference effect summary",
            ));
        }
        return Ok(staged);
    };
    let Some(effects) = live.stored_reference_effects.machines.get(&callee.machine) else {
        return Ok(staged);
    };
    let effects = effects.as_ref().map_err(|reason| invalid(*reason))?;
    if effects.is_empty() {
        return Ok(staged);
    }
    let actual = |formal: &StructuralArgument| {
        let argument = call_source(&callee.structural_parameters, arguments, formal)
            .ok_or_else(|| invalid("effect formal has no corresponding actual argument"))?;
        window_storage(function, types, live, argument.place, &argument.path)
    };
    let mut destinations = Vec::new();
    for (effect, formal) in effects.iter().flat_map(|effect| {
        effect
            .destinations
            .iter()
            .map(move |formal| (effect, formal))
    }) {
        let destination = actual(formal)?;
        if destinations.contains(&destination) {
            return Err(invalid(
                "stored-reference effects overlap at one destination",
            ));
        }
        destinations.push(destination.clone());
        let carrier_type = source_contract(function, live, destination.0)
            .and_then(|ty| leaf_type(types, ty, &destination.1))
            .ok_or_else(|| invalid("destination has no structural carrier type"))?;
        let referent = referent(types, carrier_type)
            .ok_or_else(|| invalid("destination carrier is not a reference"))?;
        let StructuralTypeShape::Reference {
            access: requested, ..
        } = types
            .get(carrier_type)
            .ok_or_else(|| invalid("destination reference type is unavailable"))?
            .shape
        else {
            return Err(invalid("destination carrier is not a reference"));
        };
        let mut candidates = Vec::new();
        for source in &effect.sources {
            let mut leaf = match source {
                Source::Incoming(formal) => {
                    let position = terminal_psi::structural_parameter_position(
                        &callee.structural_parameters,
                        formal.place,
                    )
                    .ok_or_else(|| invalid("incoming source has no declared parameter"))?;
                    let parameter = &callee.structural_parameters[position];
                    let supplied = arguments
                        .get(position)
                        .ok_or_else(|| invalid("incoming source has no actual argument"))?;
                    let mut path = formal.path.clone();
                    path.push(StructuralPathSegment::Referent);
                    if !access_covers(supplied.access, formal.access)
                        || !structural_storage_queries::address_joins::loan_access_permitted(
                            types.declarations(),
                            parameter.structural_type,
                            &path,
                            formal.access,
                            requested,
                        )
                    {
                        return Err(invalid(
                            "incoming reference exceeds its original access ceiling",
                        ));
                    }
                    let source = actual(formal)?;
                    let Some(leaf) = live.references.get(&source) else {
                        if source
                            .1
                            .iter()
                            .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
                        {
                            continue;
                        }
                        return Err(invalid("incoming reference slot has no live provenance"));
                    };
                    leaf.clone()
                }
                Source::Backing(formal) => {
                    let source = call_source(&callee.structural_parameters, arguments, formal)
                        .ok_or_else(|| {
                            invalid("backing formal has no corresponding actual argument")
                        })?;
                    if reference_source_type(function, live, types, &source) != Some(referent) {
                        return Err(invalid(
                            "backing argument does not have the destination referent type",
                        ));
                    }
                    ReferenceStorage {
                        root: normalized_source(function, live, types, &source)?,
                        carrier_type,
                        referent,
                        placed: super::access_source(function, live, types, &source),
                    }
                }
                Source::Native {
                    machine,
                    operation,
                    carrier,
                } => {
                    let inner = super::referent(types, *carrier)
                        .ok_or_else(|| invalid("stored native borrow has no referent"))?;
                    ReferenceStorage {
                        root: ReferenceRoot::Alternatives(
                            vec![target_operations::TargetReferenceOrigin {
                                base: target_operations::TargetReferenceOriginBase::NativeAddress {
                                    machine: *machine,
                                    operation: *operation,
                                },
                                path: Vec::new().into(),
                                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                            }]
                            .into(),
                        ),
                        carrier_type: *carrier,
                        referent: inner,
                        placed: None,
                    }
                }
                Source::Provider(origin) => {
                    let mut origin = origin.clone();
                    let target_operations::TargetReferenceOriginBase::Provider {
                        referent: promised,
                        access,
                        invocations,
                        ..
                    } = &mut origin.base
                    else {
                        return Err(invalid("provider output has no admitted origin"));
                    };
                    let projected = origin
                        .path
                        .iter()
                        .map(|segment| match segment {
                            terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                                Some(segment.clone())
                            }
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| {
                            invalid("provider output has unresolved referent projection")
                        })?;
                    if leaf_type(types, *promised, &projected) != Some(referent)
                        || !access_covers(*access, requested)
                    {
                        return Err(invalid(
                            "provider promise does not cover the destination reference",
                        ));
                    }
                    let mut next_invocations = Vec::with_capacity(invocations.len() + 1);
                    next_invocations.push((
                        function.machine,
                        terminal_psi::InvocationOwner::Operation(operation),
                    ));
                    next_invocations.extend_from_slice(invocations);
                    *invocations = next_invocations.into();
                    ReferenceStorage {
                        root: ReferenceRoot::Alternatives(vec![origin].into()),
                        carrier_type,
                        referent,
                        placed: None,
                    }
                }
            };
            let StructuralTypeShape::Reference {
                referent: source_referent,
                access: source_access,
            } = types
                .get(leaf.carrier_type)
                .ok_or_else(|| invalid("source reference type is unavailable"))?
                .shape
            else {
                return Err(invalid("source carrier is not a reference"));
            };
            if leaf.referent != referent
                || source_referent != referent
                || !access_covers(source_access, requested)
            {
                return Err(invalid("source and destination reference types disagree"));
            }
            leaf.carrier_type = carrier_type;
            candidates.push(leaf);
        }
        // When a single effect may write to one of multiple destinations, any
        // given slot is only conditionally overwritten and may still hold its
        // pre-call reference after the call returns.
        if effect.destinations.len() > 1 {
            if candidates.is_empty() {
                return Err(invalid("a selected write has no replacement reference"));
            }
            let previous = live.references.get(&destination).ok_or_else(|| {
                invalid("a selected write has no previous reference at a possible destination")
            })?;
            if previous.carrier_type != carrier_type || previous.referent != referent {
                return Err(invalid(
                    "a selected write changes the destination reference type",
                ));
            }
            candidates.push(previous.clone());
        }
        let replacement = if candidates.is_empty() {
            None
        } else {
            Some(combine_alternatives(function, candidates)?)
        };
        staged.replacements.push((destination, replacement));
    }
    Ok(staged)
}

pub(crate) fn commit(live: &mut LiveDefinitions<'_>, staged: Staged) {
    for (destination, replacement) in staged.replacements {
        if let Some(leaf) = replacement {
            live.references.insert(destination, leaf);
        } else {
            live.references.remove(&destination);
        }
    }
}
