// Computes retained post-call loan regions and lifetimes for call arguments that back returned references, views, provider outputs, or callee stored-reference effects.

use super::loan_sources::borrowed_descriptor_shape;
use terminal_psi::{StructuralAccess, StructuralPathSegment, StructuralTypeShape};

/// The storage one call input keeps borrowed after the call returns, and
/// for how long. `path` is the caller's storage path under the input's
/// place: the argument's own path, or the longer exact source a returned
/// reference's published origin binds (`grid.cells` for `pick(@mutable grid,
/// i)` returning `@mutable grid.cells[i].x`). The argument's own loan still
/// covers its whole place for the call; this narrower region is what
/// lifetimes.md, "Returned views", requires to "remain live for the
/// result's use".
pub struct RetainedCallLoan {
    /// The actual returned descriptor descends from a checked mutability upgrade.
    pub upgraded_mutability: bool,
    pub position: usize, // Index into the call's `structural_arguments`.
    pub path: Vec<StructuralPathSegment>, // Caller storage path under `argument.place` (may narrow past `argument.path`).
    pub lifetime: crate::descriptor_lifetimes::DescriptorLifetime,
}

impl RetainedCallLoan {
    /// A checked upgrade of a stored slice lends its payload, including
    /// when the caller supplied the descriptor inside a record or array.
    pub fn upgraded_view_descriptor(
        &self,
        module: &terminal_psi::TerminalModule,
        machine: &terminal_psi::TerminalMachine,
        argument: &terminal_psi::StructuralArgument,
    ) -> Option<crate::descriptor_lifetimes::DescriptorLocation> {
        if !self.upgraded_mutability {
            return None;
        }
        let type_index =
            crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
        self.upgraded_view_descriptor_indexed(&type_index, machine, argument)
    }

    /// Indexed equivalent of [`Self::upgraded_view_descriptor`].
    pub fn upgraded_view_descriptor_indexed(
        &self,
        type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        machine: &terminal_psi::TerminalMachine,
        argument: &terminal_psi::StructuralArgument,
    ) -> Option<crate::descriptor_lifetimes::DescriptorLocation> {
        if !self.upgraded_mutability {
            return None;
        }
        let value_type = machine.structural_place_type(argument.place)?;
        if !crate::runtime_structural_path_tip(type_index, value_type, &self.path)?
            .shape
            .is_view_descriptor()
        {
            return None;
        }
        type_index.descriptor_location(argument.place, value_type, &self.path, None)
    }
}

/// The exact retained region for a bound source beneath `argument`.
/// A loan row captures fields, cases and fixed indices exactly; a
/// runtime selector chosen inside the callee, a referent crossing or a
/// representation step stops the region at the storage enclosing it.
/// Stopping early only widens the retained region, never narrows it.
fn retained_call_path(
    argument: &terminal_psi::StructuralArgument,
    source: &[StructuralPathSegment],
) -> Vec<StructuralPathSegment> {
    let exact = source[argument.path.len()..]
        .iter()
        .take_while(|segment| {
            matches!(
                segment,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::FixedIndex(_)
            )
        })
        .count();
    source[..argument.path.len() + exact].to_vec()
}

fn retain_call_lifetime(
    retained: &mut Vec<RetainedCallLoan>,
    position: usize,
    path: Vec<StructuralPathSegment>,
    upgraded_mutability: bool,
    lifetime: crate::descriptor_lifetimes::DescriptorLifetime,
) {
    if let Some(previous) = retained.iter_mut().find(|previous| {
        previous.position == position
            && previous.path == path
            && previous.upgraded_mutability == upgraded_mutability
    }) {
        let previous = &mut previous.lifetime;
        if previous.returned_origin != lifetime.returned_origin {
            previous.returned_origin = None;
        }
        previous.live.merge_sorted(lifetime.live);
        previous.demanded.merge_with(
            lifetime.demanded,
            crate::descriptor_results::FlatIdSet::merge_sorted,
        );
        previous.surviving.merge_with(
            lifetime.surviving,
            crate::descriptor_results::FlatIdSet::merge_sorted,
        );
        previous.authorized.merge_with(
            lifetime.authorized,
            crate::descriptor_results::FlatIdSet::merge_sorted,
        );
    } else {
        retained.push(RetainedCallLoan {
            upgraded_mutability,
            position,
            path,
            lifetime,
        });
    }
}

#[derive(Clone, Copy)]
pub struct CallLifetimeIndex<'a> {
    pub predecessors: &'a crate::descriptor_lifetimes::FlowPredecessors<'a>,
    pub cutoff: Option<&'a crate::descriptor_lifetimes::DeadTailCutoff>,
    pub at: crate::descriptor_lifetimes::DescriptorPosition, // Pre-resolved call cut `(block, ordinal)` to avoid re-scanning `caller.blocks`.
    pub include_surviving: bool, // True when callers need full `surviving` carrier sets, not just `live`/`authorized`.
}

fn indexed_descriptor_lifetime(
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
    index: Option<CallLifetimeIndex<'_>>,
) -> crate::descriptor_lifetimes::DescriptorLifetime {
    match index {
        Some(index) if index.include_surviving => {
            crate::descriptor_lifetimes::descriptor_location_lifetime_indexed(
                flow,
                index.predecessors,
                index.cutoff,
                at,
                descriptor,
            )
        }
        Some(index) => {
            crate::descriptor_lifetimes::descriptor_location_lifetime_with_contents_indexed(
                flow,
                index.predecessors,
                index.cutoff,
                at,
                descriptor,
                true,
                |_, _| false,
            )
        }
        None => crate::descriptor_lifetimes::descriptor_location_lifetime(flow, at, descriptor),
    }
}

fn retain_result_dependencies(
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    arguments: &[terminal_psi::StructuralArgument],
    mut pending: Vec<&crate::descriptor_results::DescriptorStoredOrigin>,
    lifetime: &crate::descriptor_lifetimes::DescriptorLifetime,
    retained: &mut Vec<RetainedCallLoan>,
) -> Result<(), &'static str> {
    use crate::descriptor_results::DescriptorStoredOrigin;
    if parameters.len() != arguments.len() {
        return Err("returned value differs from its input contract");
    }
    // Keeping an input live grants no authority to use its loan.
    let mut inputs = Vec::new();
    while let Some(origin) = pending.pop() {
        let (position, stored) = match origin {
            DescriptorStoredOrigin::OwnerBacking(query) => {
                pending.push(&query.owner);
                continue;
            }
            DescriptorStoredOrigin::Provider(provider) => {
                pending.extend(
                    provider
                        .lifetime_dependencies
                        .iter()
                        .map(|debt| &debt.origin),
                );
                continue;
            }
            DescriptorStoredOrigin::ProducedContents(contents) => {
                pending.extend(
                    contents
                        .lifetime_dependencies
                        .iter()
                        .map(|debt| &debt.origin),
                );
                continue;
            }
            DescriptorStoredOrigin::Parameter { position, .. } => (*position, false),
            DescriptorStoredOrigin::IncomingSlot { position, .. }
            | DescriptorStoredOrigin::IncomingContents { position, .. } => (*position, true),
            DescriptorStoredOrigin::Literal { .. } | DescriptorStoredOrigin::Empty => {
                continue;
            }
            DescriptorStoredOrigin::Invocation { .. }
            | DescriptorStoredOrigin::AccessFormation { .. }
            | DescriptorStoredOrigin::NativeAddress { .. }
            | DescriptorStoredOrigin::Carried { .. } => {
                return Err("returned value dependency needs its admitted retention resource");
            }
        };
        let formal = parameters
            .get(position)
            .ok_or("returned value dependency names no input formal")?;
        let argument = arguments
            .get(position)
            .ok_or("returned value dependency names no actual argument")?;
        if argument.access != formal.access {
            return Err("returned value dependency changes its input access");
        }
        if argument.access == StructuralAccess::Owned {
            // A moved descriptor carries its original permission;
            // the call did not form a new loan of its storage.
            continue;
        }
        let formal_type = type_index
            .find(formal.structural_type)
            .ok_or("returned value dependency has no typed input formal")?;
        if formal_type.shape.is_view_descriptor() {
            // The view carries its original payload loan through
            // descriptor flow; this is not a loan of its storage.
            continue;
        }
        if stored && !type_index.is_descriptor(formal.structural_type) {
            // A reference held inside an input retains its own
            // original loan through descriptor flow, not a new
            // borrow of the enclosing record's storage.
            continue;
        }
        if !inputs.contains(&position) {
            inputs.push(position);
        }
    }
    for position in inputs {
        let argument = arguments
            .get(position)
            .ok_or("returned value dependency names no actual argument")?;
        retain_call_lifetime(
            retained,
            position,
            argument.path.to_vec(),
            false,
            crate::descriptor_lifetimes::DescriptorLifetime {
                returned_origin: None,
                recurring_authority: None,
                live: lifetime.live.clone(),
                demanded: lifetime.demanded.clone(),
                surviving: lifetime.surviving.clone(),
                authorized: Default::default(),
            },
        );
    }
    Ok(())
}

/// A reference or view returned by a call keeps its input loan until
/// every transported result descriptor ends (lifetimes.md, "Returned
/// views": the source must "remain live for the result's use").
/// Reconstruct the callee's actual origins before using the existing call
/// binding; a result header alone cannot extend a loan or supply an
/// unrelated backing resource.
pub fn reference_call_lifetimes(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
) -> Result<Vec<RetainedCallLoan>, crate::descriptor_results::DescriptorGraphError> {
    reference_call_lifetimes_with_index(module, caller, operation, analysis, None, None)
}

pub fn reference_call_lifetimes_indexed(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    index: CallLifetimeIndex<'_>,
) -> Result<Vec<RetainedCallLoan>, crate::descriptor_results::DescriptorGraphError> {
    reference_call_lifetimes_with_index(module, caller, operation, analysis, Some(index), None)
}

pub(crate) fn reference_call_lifetimes_indexed_with_flags(
    analyses: &crate::ModuleAnalyses<'_>,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    index: CallLifetimeIndex<'_>,
) -> Result<Vec<RetainedCallLoan>, crate::descriptor_results::DescriptorGraphError> {
    reference_call_lifetimes_with_index(
        analyses.module(),
        caller,
        operation,
        analysis,
        Some(index),
        Some(analyses),
    )
}

/// Whether `parameter` gives a callee writable storage that can hold a
/// reference or view descriptor (excluding bare byte views and slices of
/// plain non-borrowing elements).
fn parameter_accepts_stored_references_indexed(
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> bool {
    let mutable_root = matches!(
        parameter.access,
        terminal_psi::exclusive_borrow_pair_pattern!()
    );
    let Some(decl) = type_index.find(parameter.structural_type) else {
        return false;
    };
    match decl.shape {
        StructuralTypeShape::ByteSequence(_) => false,
        StructuralTypeShape::ElementView {
            element,
            access: Some(terminal_psi::exclusive_borrow_pair_pattern!()),
        } => type_index.has_borrowed_storage(element),
        StructuralTypeShape::ElementView {
            element,
            access: None,
        } => mutable_root && type_index.has_borrowed_storage(element),
        StructuralTypeShape::ElementView { .. } => false,
        StructuralTypeShape::Reference {
            referent,
            access: terminal_psi::exclusive_borrow_pair_pattern!(),
        } => type_index.has_borrowed_storage(referent),
        StructuralTypeShape::Reference { .. } => false,
        _ => mutable_root && type_index.has_borrowed_storage(parameter.structural_type),
    }
}

/// Whether `machine` accepts a writable parameter that can store a reference
/// or view descriptor into caller-owned storage across return.
pub fn callee_may_store_references(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> bool {
    if machine.structural_parameters.is_empty() {
        return false;
    }
    let type_index =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    callee_may_store_references_indexed(&type_index, machine)
}

pub(crate) fn callee_may_store_references_indexed(
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
) -> bool {
    machine
        .structural_parameters
        .iter()
        .any(|parameter| parameter_accepts_stored_references_indexed(type_index, parameter))
}

fn retain_stored_effect_loans(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    callee: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    arguments: &[terminal_psi::StructuralArgument],
    at: crate::descriptor_lifetimes::DescriptorPosition,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    index: Option<CallLifetimeIndex<'_>>,
    retained: &mut Vec<RetainedCallLoan>,
) -> Result<(), crate::descriptor_results::DescriptorGraphError> {
    use crate::descriptor_results::DescriptorStoredOrigin;
    let refuse = |detail| {
        crate::descriptor_results::DescriptorGraphError::at_operation(
            module, caller.id, operation, detail,
        )
    };
    if analysis.has_no_active_stored_effects(callee.id) {
        return Ok(());
    }
    let Some(mut active_effects) = analysis.stored_effects(callee.id) else {
        // Any callee body that actually retains a reference in caller storage
        // is independently refused when checked without a complete summary;
        // boundary-wrapping helpers that only invalidate contents keep caller
        // loans conservative via `step.may_escape` in `append_invocation_flow`.
        return Ok(());
    };
    active_effects.retain(|effect| {
        effect.origins.is_empty()
            || !effect
                .origins
                .iter()
                .all(|origin| effect.keeps_incoming(origin))
    });
    if active_effects.is_empty() {
        return Ok(());
    }
    let parameters = callee.structural_parameters.as_slice();
    if parameters.len() != arguments.len() {
        return Err(refuse(
            "stored reference effect differs from its input contract",
        ));
    }
    let flow = analysis.compact_flow_arc(caller.id)?;
    let is_view = |shape: &StructuralTypeShape| {
        matches!(
            shape,
            StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                )
        )
    };
    for effect in &active_effects {
        let destinations = analysis
            .call_stored_effect_destinations(caller.id, at, operation.id, effect)
            .ok_or_else(|| refuse("stored reference effect has no exact caller destination"))?;
        let type_index = analysis.type_index();
        for destination in &destinations {
            let lifetime = indexed_descriptor_lifetime(&flow, at, destination, index);
            if lifetime.live.contains(&at) {
                return Err(refuse(
                    "stored reference loan crosses its own call formation",
                ));
            }
            let copy_lifetime = || crate::descriptor_lifetimes::DescriptorLifetime {
                returned_origin: None,
                recurring_authority: None,
                live: lifetime.live.clone(),
                demanded: lifetime.demanded.clone(),
                surviving: lifetime.surviving.clone(),
                authorized: lifetime.authorized.clone(),
            };
            for origin in &effect.origins {
                match origin {
                    DescriptorStoredOrigin::Parameter {
                        position,
                        projection,
                    } => {
                        let formal = parameters
                            .get(*position)
                            .and_then(|formal| type_index.find(formal.structural_type))
                            .ok_or_else(|| refuse("stored reference input has no typed formal"))?;
                        let argument = arguments.get(*position).ok_or_else(|| {
                            refuse("stored reference input has no actual argument")
                        })?;
                        let is_incoming_view = argument.access != StructuralAccess::Owned
                            && argument.path.is_empty()
                            && formal.shape.is_view_descriptor()
                            && caller.structural_parameters.iter().any(|parameter| {
                                parameter.place == argument.place
                                    && parameter.access != StructuralAccess::Owned
                            });
                        if argument.access == StructuralAccess::Owned
                            || (is_view(&formal.shape) && !is_incoming_view)
                            || projection.path.contains(&StructuralPathSegment::Referent)
                        {
                            continue;
                        }
                        let exact = projection
                            .path
                            .iter()
                            .take_while(|segment| {
                                matches!(
                                    segment,
                                    StructuralPathSegment::Field(_)
                                        | StructuralPathSegment::Case(_)
                                        | StructuralPathSegment::FixedIndex(_)
                                )
                            })
                            .count();
                        let mut actual_path = Vec::with_capacity(argument.path.len() + exact);
                        actual_path.extend_from_slice(&argument.path);
                        actual_path.extend_from_slice(&projection.path[..exact]);
                        retain_call_lifetime(
                            retained,
                            *position,
                            actual_path,
                            projection.upgraded_mutability,
                            copy_lifetime(),
                        );
                    }
                    DescriptorStoredOrigin::IncomingSlot { position, path } => {
                        if !path.is_empty() {
                            continue;
                        }
                        let formal = parameters
                            .get(*position)
                            .and_then(|formal| type_index.find(formal.structural_type))
                            .ok_or_else(|| refuse("stored view input has no typed formal"))?;
                        let argument = arguments
                            .get(*position)
                            .ok_or_else(|| refuse("stored view input has no actual argument"))?;
                        let is_incoming_view = argument.access != StructuralAccess::Owned
                            && argument.path.is_empty()
                            && formal.shape.is_view_descriptor()
                            && caller.structural_parameters.iter().any(|parameter| {
                                parameter.place == argument.place
                                    && parameter.access != StructuralAccess::Owned
                            });
                        if is_incoming_view {
                            retain_call_lifetime(
                                retained,
                                *position,
                                argument.path.to_vec(),
                                false,
                                copy_lifetime(),
                            );
                        }
                    }
                    DescriptorStoredOrigin::IncomingContents {
                        position, steps, ..
                    } => {
                        if !steps.is_empty() {
                            continue;
                        }
                        let formal = parameters
                            .get(*position)
                            .and_then(|formal| type_index.find(formal.structural_type))
                            .ok_or_else(|| refuse("stored view input has no typed formal"))?;
                        let argument = arguments
                            .get(*position)
                            .ok_or_else(|| refuse("stored view input has no actual argument"))?;
                        let is_incoming_view = argument.access != StructuralAccess::Owned
                            && argument.path.is_empty()
                            && formal.shape.is_view_descriptor()
                            && caller.structural_parameters.iter().any(|parameter| {
                                parameter.place == argument.place
                                    && parameter.access != StructuralAccess::Owned
                            });
                        if is_incoming_view {
                            retain_call_lifetime(
                                retained,
                                *position,
                                argument.path.to_vec(),
                                false,
                                copy_lifetime(),
                            );
                        }
                    }
                    DescriptorStoredOrigin::Provider(provider) => {
                        let dependencies: Vec<_> = provider
                            .lifetime_dependencies
                            .iter()
                            .map(|debt| &debt.origin)
                            .collect();
                        if !dependencies.is_empty() {
                            retain_result_dependencies(
                                type_index,
                                parameters,
                                arguments,
                                dependencies,
                                &lifetime,
                                retained,
                            )
                            .map_err(refuse)?;
                        }
                    }
                    DescriptorStoredOrigin::ProducedContents(contents) => {
                        let dependencies: Vec<_> = contents
                            .lifetime_dependencies
                            .iter()
                            .map(|debt| &debt.origin)
                            .collect();
                        if !dependencies.is_empty() {
                            retain_result_dependencies(
                                type_index,
                                parameters,
                                arguments,
                                dependencies,
                                &lifetime,
                                retained,
                            )
                            .map_err(refuse)?;
                        }
                    }
                    DescriptorStoredOrigin::OwnerBacking(query) => {
                        retain_result_dependencies(
                            type_index,
                            parameters,
                            arguments,
                            vec![&query.owner],
                            &lifetime,
                            retained,
                        )
                        .map_err(refuse)?;
                    }
                    DescriptorStoredOrigin::Literal { .. }
                    | DescriptorStoredOrigin::Empty
                    | DescriptorStoredOrigin::Invocation { .. }
                    | DescriptorStoredOrigin::AccessFormation { .. }
                    | DescriptorStoredOrigin::NativeAddress { .. }
                    | DescriptorStoredOrigin::Carried { .. } => {}
                }
            }
        }
    }
    Ok(())
}

fn reference_call_lifetimes_with_index(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    index: Option<CallLifetimeIndex<'_>>,
    analyses: Option<&crate::ModuleAnalyses<'_>>,
) -> Result<Vec<RetainedCallLoan>, crate::descriptor_results::DescriptorGraphError> {
    let refuse = |detail| {
        crate::descriptor_results::DescriptorGraphError::at_operation(
            module, caller.id, operation, detail,
        )
    };
    use super::super::reference_origins::{
        ReferenceCallContract, ReferenceCallOrigin, bind_reference_call_results,
    };
    use crate::descriptor_lifetimes::DescriptorLocation;

    let invocation = operation.declared_invocation();
    let runtime = operation.kind.callable_invocation();
    if invocation.is_none() && runtime.is_none() {
        return Ok(Vec::new());
    }
    let borrowed_result = operation.result.as_structural().filter(|result| {
        analysis
            .type_index()
            .has_borrowed_storage(result.structural_type)
    });
    let stored_effect_callee = invocation.and_then(|call| match call.callee {
        terminal_psi::TargetMachineCallable::Machine(callee) => {
            if let Some(analyses) = analyses {
                let slot = analyses.machine_slots().slot(callee)?;
                return analyses.callee_may_store()[slot].then(|| &module.machines[slot]);
            }
            module.machine(callee).filter(|body| {
                !body.blocks.is_empty()
                    && callee_may_store_references_indexed(analysis.type_index(), body)
            })
        }
        terminal_psi::TargetMachineCallable::Boundary(_) => None,
    });
    if borrowed_result.is_none() && stored_effect_callee.is_none() {
        return Ok(Vec::new());
    }
    if borrowed_result.is_none()
        && let Some(callee) = stored_effect_callee
        && analysis.has_no_active_stored_effects(callee.id)
    {
        return Ok(Vec::new());
    }
    let arguments = operation.kind.structural_arguments();
    let at = if let Some(at) = index.map(|entry| entry.at) {
        at
    } else {
        let mut positions = caller.blocks.iter().flat_map(|block| {
            block
                .operations
                .iter()
                .enumerate()
                .filter_map(move |(ordinal, candidate)| {
                    (candidate.id == operation.id && candidate == operation)
                        .then_some((block.id, ordinal))
                })
        });
        let (block, ordinal) = positions
            .next()
            .ok_or_else(|| refuse("returned reference has no exact caller operation"))?;
        if positions.next().is_some() {
            return Err(refuse(
                "returned reference has ambiguous caller operation coordinates",
            ));
        }
        (
            block,
            u32::try_from(ordinal).map_err(|_| refuse("call ordinal overflows"))?,
        )
    };
    let mut retained = Vec::new();
    let Some(result) = borrowed_result else {
        if let Some(callee) = stored_effect_callee {
            retain_stored_effect_loans(
                module,
                caller,
                callee,
                operation,
                arguments,
                at,
                analysis,
                index,
                &mut retained,
            )?;
            if retained
                .iter()
                .any(|loan| loan.position >= callee.structural_parameters.len())
            {
                return Err(refuse("stored borrow dependency has no input position"));
            }
            if retained.len() > 1
                && !retained.windows(2).all(|pair| {
                    (pair[0].position, pair[0].path.len(), &pair[0].path)
                        <= (pair[1].position, pair[1].path.len(), &pair[1].path)
                })
            {
                retained.sort_by(|left, right| {
                    (left.position, left.path.len(), &left.path).cmp(&(
                        right.position,
                        right.path.len(),
                        &right.path,
                    ))
                });
            }
        }
        return Ok(retained);
    };
    let has_reference_contents = analysis
        .type_index()
        .contains_reference(result.structural_type);
    let result_inventory = crate::reference_inventory_indexed(
        analysis.type_index(),
        result.structural_type,
        usize::MAX,
    )
    .ok_or_else(|| refuse("returned contents have no complete reference inventory"))?;
    // An opaque value packet carries its existing loans. It does not
    // form a new reference to the storage that previously held the value.
    let returns_reference = !result_inventory.references.is_empty();
    let (declared_parameters, slots, actual, public) = if let Some(call) = runtime {
        let contract = module
            .execution
            .callables
            .contract(call.contract)
            .ok_or_else(|| refuse("returned runtime value has no exact public contract"))?;
        let declared =
            super::super::callable_reference_result(&module.types.structural_types, contract)
                .map_err(refuse)?;
        if !contract.result.matches_machine_result(
            &terminal_psi::TerminalMachineResult::Structural(
                terminal_psi::StructuralResultDeclaration {
                    place: result.place,
                    structural_type: result.structural_type,
                    multiplicity: result.multiplicity,
                    qualifications: result.qualifications.clone(),
                    projected_qualifications: result.projected_qualifications.clone(),
                    reference_sources: terminal_psi::ThinList::new(),
                },
            ),
        ) {
            return Err(refuse(
                "returned runtime value changes its public result carrier",
            ));
        }
        let slots = crate::descriptor_results::public_result_slots(
            &module.types.structural_types,
            crate::descriptor_results::DescriptorSlotKind::Views,
            &declared,
            result.place,
        )
        .ok_or_else(|| refuse("returned runtime views have no complete declared frontier"))?;
        (
            contract.structural_parameters.as_slice(),
            Some(slots),
            Vec::new(),
            Some(declared),
        )
    } else {
        let Some(call) = invocation else {
            return Err(refuse(if returns_reference {
                "returned dynamic reference needs its admitted completion resource"
            } else {
                "returned dynamic view needs its declared lifetime contract"
            }));
        };
        match call.callee {
            terminal_psi::TargetMachineCallable::Boundary(boundary) => {
                let declaration = module
                    .boundary_machine(boundary)
                    .ok_or_else(|| refuse("returned boundary borrow has no exact declaration"))?;
                let terminal_psi::BoundaryMachineResult::Structural(expected) = &declaration.result
                else {
                    return Err(refuse("returned borrow has no structural boundary result"));
                };
                if result.qualifications != expected.qualifications
                    || result.projected_qualifications != expected.projected_qualifications
                {
                    return Err(refuse(
                        "returned borrow differs from its boundary result contract",
                    ));
                }
                // An activation returns the inputs selected by its checked case.
                // A provider supplies a separate declaration of its return loans.
                let slots = if declaration.declaration.as_ref().is_some_and(|checked| {
                    crate::calls::owned_activation::transfers_owner(checked.execution)
                }) {
                    None
                } else {
                    Some(
                        crate::boundary_result_slots(
                            &module.types.structural_types,
                            declaration,
                            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                            result,
                        )
                        .map_err(refuse)?,
                    )
                };
                (
                    declaration.structural_parameters.as_slice(),
                    slots,
                    Vec::new(),
                    None,
                )
            }
            terminal_psi::TargetMachineCallable::Machine(callee) => {
                let callee = module
                    .machine(callee)
                    .ok_or_else(|| refuse("returned reference call has no actual callee body"))?;
                let signature = callee.result.structural().ok_or_else(|| {
                    refuse("returned reference call has no structural result contract")
                })?;
                if result.structural_type != signature.structural_type
                    || result.multiplicity != signature.multiplicity
                {
                    return Err(refuse(
                        "returned reference call changes its declared result carrier",
                    ));
                }
                // A rigid call reaches a bodiless requirement: its declared
                // lifetimes are the only origins, and no body can narrow them.
                // It binds through the same public account a selected call reads.
                if let Some(requirement) = super::super::requirement_reference_result_for_machine(
                    &module.types.structural_types,
                    callee,
                )
                .map_err(refuse)?
                {
                    let slots = crate::descriptor_results::public_result_slots(
                        &module.types.structural_types,
                        crate::descriptor_results::DescriptorSlotKind::Views,
                        &requirement,
                        result.place,
                    )
                    .ok_or_else(|| {
                        refuse("returned requirement views have no complete declared frontier")
                    })?;
                    (
                        callee.structural_parameters.as_slice(),
                        Some(slots),
                        Vec::new(),
                        Some(requirement),
                    )
                } else {
                    let contents = match analysis.result_contents(module, callee.id) {
                        Some(contents) => Some(contents),
                        None if !returns_reference
                            && signature.reference_sources.is_empty()
                            && analysis.has_no_normal_body_observation(callee.id) =>
                        {
                            // A view-returning callee whose complete body replay
                            // observed no normal exit never returns a live view,
                            // matching stage 05's reference-source publication.
                            None
                        }
                        None => {
                            // A dependency can fail before its return sources are
                            // exported. Keep that flow's actual machine and site.
                            return Err(analysis.flow_arc(callee.id).err().unwrap_or_else(|| {
                                refuse("returned reference callee has no complete actual source correspondence")
                            }));
                        }
                    };
                    if let Some(mut contents) = contents {
                        let mut actual = if has_reference_contents {
                            super::super::reference_origins::reference_result_contents_indexed(
                                analysis.type_index(),
                                &callee.structural_parameters,
                                signature,
                                &contents,
                            )
                            .map_err(refuse)?
                        } else {
                            Vec::new()
                        };
                        if actual != signature.reference_sources {
                            return Err(refuse(
                                "returned reference header differs from its actual body origins",
                            ));
                        }
                        let public = call
                            .required_contract
                            .filter(|_| returns_reference)
                            .map(|required| {
                                super::super::selected_reference_result(
                                    module, caller.id, callee.id, required,
                                )
                            })
                            .transpose()
                            .map_err(refuse)?;
                        if let Some(public) = &public {
                            public
                                .validate_actual_sources(&callee.structural_parameters, &actual)
                                .map_err(refuse)?;
                        } else if actual.iter().any(|mapping| mapping.sources.len() > 1) {
                            // The declaration covers every call. The loans created
                            // by this invocation follow its actual return paths.
                            contents.slots = analysis
                                .result_slots_at_call(caller.id, at, operation.id)
                                .ok_or_else(|| {
                                    refuse("returned reference lacks its call-specific origins")
                                })?;
                            actual =
                                super::super::reference_origins::reference_result_contents_indexed(
                                    analysis.type_index(),
                                    &callee.structural_parameters,
                                    signature,
                                    &contents,
                                )
                                .map_err(refuse)?;
                        }
                        (
                            callee.structural_parameters.as_slice(),
                            Some(contents.slots),
                            actual,
                            public,
                        )
                    } else {
                        (
                            callee.structural_parameters.as_slice(),
                            Some(Vec::new()),
                            Vec::new(),
                            None,
                        )
                    }
                }
            }
        }
    };
    let parameters = public.as_ref().map_or(declared_parameters, |public| {
        public.contract().structural_parameters.as_slice()
    });
    // An admitted boundary establishes its own result provenance. Its
    // logical input debts below retain loans without claiming that the
    // returned bytes lie inside an input's storage.
    let admitted_boundary = invocation.is_some_and(|call| {
        matches!(
            call.callee,
            terminal_psi::TargetMachineCallable::Boundary(_)
        )
    });
    let bindings = if !returns_reference || admitted_boundary {
        Vec::new()
    } else if let Some(public) = &public {
        super::super::reference_origins::bind_public_reference_call_results(
            analysis.type_index(),
            public,
            arguments,
        )
        .map_err(refuse)?
    } else {
        bind_reference_call_results(
            analysis.type_index(),
            ReferenceCallContract::Machine {
                parameters,
                sources: &actual,
            },
            arguments,
        )
        .map_err(refuse)?
    };
    let flow = analysis.compact_flow_arc(caller.id)?;
    let mut resolved_summary = None;
    let slots = match slots {
        Some(slots) => slots,
        None => {
            let summary = analysis
                .call_summary(caller.id, at, operation.id)
                .ok_or_else(|| refuse("call result has no checked transfer"))?;
            let slots = summary
                .result
                .slots()
                .cloned()
                .ok_or_else(|| refuse("activation result has no checked return slots"))?;
            resolved_summary = Some(summary);
            slots
        }
    };
    let unknown_contents_summary = if !result_inventory.unknown_contents.is_empty() {
        Some(match resolved_summary {
            Some(summary) => summary,
            None => analysis
                .call_summary(caller.id, at, operation.id)
                .ok_or_else(|| refuse("call result has no checked transfer"))?,
        })
    } else {
        None
    };
    let type_index = analysis.type_index();
    let compute_lifetime =
        |descriptor: &DescriptorLocation| indexed_descriptor_lifetime(&flow, at, descriptor, index);
    for (mapping_index, binding) in bindings.into_iter().enumerate() {
        let source_positions = if let Some(public) = &public {
            use terminal_psi::ReferenceResultShape;
            public
                .reference_regions(&binding.path)
                .map(|region| {
                    let region = region.map_err(refuse)?;
                    let terminal_psi::TerminalDynamicReferenceOrigin::Parameter { argument_index } =
                        region.origin
                    else {
                        return Err(refuse(
                            "selected reference input unexpectedly uses provider storage",
                        ));
                    };
                    usize::try_from(argument_index).map(Some).map_err(|_| {
                        refuse("selected reference input ordinal exceeds host positions")
                    })
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            actual
                .get(mapping_index)
                .ok_or_else(|| refuse("returned reference binding lost its body mapping"))?
                .sources
                .iter()
                .map(|origin| {
                    origin
                        .parameter()
                        .map(|formal| {
                            terminal_psi::structural_parameter_position(parameters, formal.place)
                                .ok_or_else(|| refuse("returned reference names no formal input"))
                        })
                        .transpose()
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        if source_positions.len() != binding.sources.len() {
            return Err(refuse(
                "returned reference binding differs from its exact source ordinals",
            ));
        }
        let descriptor = type_index
            .descriptor_location(result.place, result.structural_type, &binding.path, None)
            .ok_or_else(|| refuse("returned reference has no exact result descriptor path"))?;
        let alternatives = binding.sources.len();
        let input_choice = alternatives > 1
            && binding.sources.iter().all(|source| {
                matches!(
                    source.origin,
                    ReferenceCallOrigin::Parameter {
                        transfers_existing: false,
                        ..
                    }
                )
            });
        let mut cached_binding_lifetime: Option<crate::descriptor_lifetimes::DescriptorLifetime> =
            None;
        for (ordinal, (position, bound)) in source_positions
            .into_iter()
            .zip(binding.sources)
            .enumerate()
        {
            let (position, source, transfers_existing, upgraded_mutability) =
                match (position, bound.origin) {
                    (
                        Some(position),
                        ReferenceCallOrigin::Parameter {
                            source,
                            transfers_existing,
                            upgraded_mutability,
                        },
                    ) => (position, source, transfers_existing, upgraded_mutability),
                    // The producing call establishes its own address. Its reconstructed
                    // provider debts below still retain every required input loan.
                    (None, ReferenceCallOrigin::Invocation { .. }) => continue,
                    _ => return Err(refuse("returned reference binding changes its origin")),
                };
            let transfers_element_reference = bound.extent
                == semantic_vocabulary::ReferenceOriginExtent::Projected
                && matches!(
                    bound.suffix.last(),
                    Some(terminal_psi::ReferenceOriginProjection::Exact(
                        StructuralPathSegment::Referent
                    ))
                )
                && caller
                    .structural_place_type(source.place)
                    .is_some_and(|root| {
                        crate::runtime_structural_path_tip(type_index, root, &source.path)
                            .and_then(|tip| {
                                super::super::reference_origins::reference_origin_type(
                                    type_index,
                                    tip.id,
                                    &bound.suffix[..bound.suffix.len() - 1],
                                )
                            })
                            .and_then(|carrier| type_index.unique(carrier))
                            .is_some_and(|row| {
                                matches!(row.shape, StructuralTypeShape::Reference { .. })
                            })
                    });
            if transfers_existing || (!upgraded_mutability && transfers_element_reference) {
                // The existing descriptor flow transports that input
                // occurrence. It does not form a new loan of its backing.
                continue;
            }
            let argument = arguments
                .get(position)
                .ok_or_else(|| refuse("returned reference input has no actual argument"))?;
            if argument.access == StructuralAccess::Owned
                || source.place != argument.place
                || !source.path.starts_with(&argument.path)
            {
                return Err(refuse(
                    "returned reference does not retain an actual input loan",
                ));
            }
            let mut lifetime = cached_binding_lifetime
                .get_or_insert_with(|| compute_lifetime(&descriptor))
                .clone();
            if input_choice {
                lifetime.returned_origin = Some(std::sync::Arc::new(
                    crate::descriptor_lifetimes::ReturnedLoanOrigin {
                        leaf: (at, descriptor.clone()),
                        alternatives,
                        source: ordinal,
                    },
                ));
            }
            if lifetime.live.contains(&at) {
                return Err(refuse(
                    "returned reference loan crosses its own call formation",
                ));
            }
            retain_call_lifetime(
                &mut retained,
                position,
                retained_call_path(argument, &source.path),
                upgraded_mutability,
                lifetime,
            );
        }
    }
    // A view leaf uses actual body slots for a direct call and the
    // declared input union for a runtime callable. A view into a borrowed formal's
    // own storage keeps the argument's loan for the view's use. One that
    // reaches through a reference held by the input points into that
    // reference's original backing, whose own loan the descriptor flow
    // already transports; it is not a borrow of the caller's carrier.
    let is_view = |shape: &StructuralTypeShape| {
        matches!(
            shape,
            StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                )
        )
    };
    if let Some(summary) = &unknown_contents_summary {
        for packet in summary.result.contents() {
            let dependencies = packet
                .origins
                .iter()
                .filter_map(|origin| match origin {
                    crate::descriptor_results::DescriptorStoredOrigin::ProducedContents(
                        contents,
                    ) => Some(&contents.lifetime_dependencies),
                    _ => None,
                })
                .flatten()
                .map(|debt| &debt.origin)
                .collect::<Vec<_>>();
            if dependencies.is_empty() {
                continue;
            }
            let location = DescriptorLocation {
                root: result.place,
                path: packet.path.clone(),
            };
            let lifetime = compute_lifetime(&location);
            if lifetime.live.contains(&at) {
                return Err(refuse("returned contents cross their own call formation"));
            }
            retain_result_dependencies(
                type_index,
                parameters,
                arguments,
                dependencies,
                &lifetime,
                &mut retained,
            )
            .map_err(refuse)?;
        }
    }
    for slot in &slots {
        slot.visit(
            result.structural_type,
            &mut Vec::new(),
            &mut |path, containing_type, slot| {
                type_index
                    .descriptor_path(containing_type, &slot.path)
                    .ok_or_else(|| refuse("returned view slot has no typed result leaf"))?;
                let result_shape =
                    borrowed_descriptor_shape(type_index, containing_type, &slot.path);
                let mut cached_lifetime: Option<crate::descriptor_lifetimes::DescriptorLifetime> =
                    None;
                let ensure_lifetime =
                    |cached: &mut Option<crate::descriptor_lifetimes::DescriptorLifetime>| {
                        if cached.is_none() {
                            let descriptor = DescriptorLocation {
                                root: result.place,
                                path: path.to_vec(),
                            };
                            *cached = Some(compute_lifetime(&descriptor));
                        }
                    };
                if let Some(ref result_shape) = result_shape {
                    for origin in &slot.origins {
                        let upgraded = crate::stored_reference_access(result_shape)
                            == Some(StructuralAccess::MutableBorrow)
                            && matches!(
                                origin,
                                crate::descriptor_results::DescriptorStoredOrigin::Parameter {
                                    projection,
                                    ..
                                } | crate::descriptor_results::DescriptorStoredOrigin::IncomingContents {
                                    projection,
                                    ..
                                } if projection.upgraded_mutability
                            );
                        if upgraded {
                            let (position, input_origin_path) = super::super::reference_origins::descriptor_regions::descriptor_input_origin_path(
                                &module.types.structural_types, parameters, origin,
                            ).map_err(refuse)?;
                            let argument = arguments.get(position).ok_or_else(|| {
                                refuse("upgraded view result has no actual input")
                            })?;
                            let formal = &parameters[position];
                            let mut input_path = Vec::new();
                            for step in input_origin_path {
                                if crate::runtime_structural_path_tip(
                                    type_index,
                                    formal.structural_type,
                                    &input_path,
                                )
                                .is_some_and(|row| row.shape.is_view_descriptor())
                                {
                                    break;
                                }
                                let terminal_psi::ReferenceOriginProjection::Exact(segment) = step
                                else {
                                    break;
                                };
                                input_path.push(segment);
                            }
                            let mut actual_path = argument.path.clone();
                            actual_path.extend(input_path);
                            ensure_lifetime(&mut cached_lifetime);
                            let lifetime = cached_lifetime
                                .as_ref()
                                .expect("lifetime populated")
                                .clone();
                            if lifetime.live.contains(&at) {
                                return Err(refuse(
                                    "upgraded view result loan crosses its own call formation",
                                ));
                            }
                            retain_call_lifetime(
                                &mut retained,
                                position,
                                retained_call_path(argument, &actual_path),
                                true,
                                lifetime,
                            );
                            continue;
                        }
                        let crate::descriptor_results::DescriptorStoredOrigin::Parameter {
                            position,
                            projection,
                        } = origin
                        else {
                            continue;
                        };
                        // A formal that is itself a view hands back the descriptor
                        // it was given, or a window of it: that view's backing is
                        // the original one, not the argument's storage.
                        let formal = parameters
                            .get(*position)
                            .and_then(|formal| type_index.find(formal.structural_type))
                            .ok_or_else(|| refuse("returned view input has no typed formal"))?;
                        if is_view(&formal.shape)
                            || projection
                                .path
                                .contains(&terminal_psi::StructuralPathSegment::Referent)
                        {
                            continue;
                        }
                        let argument = arguments
                            .get(*position)
                            .ok_or_else(|| refuse("returned view input has no actual argument"))?;
                        if argument.access == StructuralAccess::Owned {
                            // An owned input moves into the callee, so a view it
                            // returns is a descriptor the input carried, as when a
                            // view passed by value comes back. The descriptor flow
                            // transports that view's own loan; the call lends none.
                            continue;
                        }
                        ensure_lifetime(&mut cached_lifetime);
                        let lifetime = cached_lifetime
                            .as_ref()
                            .expect("lifetime populated")
                            .clone();
                        if lifetime.live.contains(&at) {
                            return Err(refuse(
                                "returned view loan crosses its own call formation",
                            ));
                        }
                        retain_call_lifetime(
                            &mut retained,
                            *position,
                            argument.path.to_vec(),
                            false,
                            lifetime,
                        );
                    }
                }
                let mut provider_pending = Vec::new();
                for origin in &slot.origins {
                    if let crate::descriptor_results::DescriptorStoredOrigin::Provider(provider) =
                        origin
                    {
                        provider_pending.extend(
                            provider
                                .lifetime_dependencies
                                .iter()
                                .map(|debt| &debt.origin),
                        );
                    }
                }
                if !provider_pending.is_empty() {
                    let provider_eligible = result_shape.is_some()
                        || type_index
                            .descriptor_location_type(containing_type, &slot.path)
                            .and_then(|ty| type_index.find(ty))
                            .is_some_and(|row| {
                                row.shape.is_borrowed_descriptor() || row.has_erased_lifetimes
                            });
                    if provider_eligible {
                        ensure_lifetime(&mut cached_lifetime);
                        let lifetime = cached_lifetime.as_ref().expect("lifetime populated");
                        if lifetime.live.contains(&at) {
                            return Err(refuse(
                                "returned provider dependency crosses its own call formation",
                            ));
                        }
                        retain_result_dependencies(
                            type_index,
                            parameters,
                            arguments,
                            provider_pending,
                            lifetime,
                            &mut retained,
                        )
                        .map_err(refuse)?;
                    }
                }
                Ok::<(), crate::descriptor_results::DescriptorGraphError>(())
            },
        )?;
    }
    if let Some(callee) = stored_effect_callee {
        retain_stored_effect_loans(
            module,
            caller,
            callee,
            operation,
            arguments,
            at,
            analysis,
            index,
            &mut retained,
        )?;
    }
    if retained
        .iter()
        .any(|loan| loan.position >= parameters.len())
    {
        return Err(refuse("returned borrow dependency has no input position"));
    }
    // Consumers walk the call's arguments in order: each input's own
    // region first, then its narrower ones in path order.
    if retained.len() > 1
        && !retained.windows(2).all(|pair| {
            (pair[0].position, pair[0].path.len(), &pair[0].path)
                <= (pair[1].position, pair[1].path.len(), &pair[1].path)
        })
    {
        retained.sort_by(|left, right| {
            (left.position, left.path.len(), &left.path).cmp(&(
                right.position,
                right.path.len(),
                &right.path,
            ))
        });
    }
    Ok(retained)
}
