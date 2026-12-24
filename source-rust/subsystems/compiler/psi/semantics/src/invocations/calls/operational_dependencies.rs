// Separates a specialized machine's own operational effects (suspension, blocking, crashes, divergence) from those of its static and forwarded callbacks.

use crate::static_reach::{crash_flags, direct_machine_crashes};
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId, Termination};
use terminal_psi::{
    CallSite, ClosedForwardedBoundaryCall, ClosedForwardedCall, ClosedReachApplication,
    ClosedReachParameter, ContractDependency, TerminalCallableTermination, TerminalMachine,
    TerminalModule,
};

/// A static callback's declared permissions bound the generic body. Only a
/// fixed contribution remains an equal promise for every selected worker.
pub fn fixed_ceilings(
    contract: &terminal_psi::MachineContract,
    application: Option<&ClosedReachApplication>,
) -> [Option<bool>; 2] {
    let mut bounds = [contract.declared_suspension, contract.declared_blocking];
    if let Some(application) = application {
        for (bound, dependency) in bounds.iter_mut().zip([
            &application.suspension_dependency,
            &application.blocking_dependency,
        ]) {
            if *bound == Some(true) && !dependency.parameters.is_empty() {
                *bound = None;
            }
        }
    }
    bounds
}

/// A binder-only may-crash permission specializes to the union of the
/// selected routes at the actual calls. Continuations already substitute
/// formals and are checked independently against the callee. Only export
/// predicates over entry scalars: temporaries and mutable storage observations
/// need a separate proof relating the call state to the entry state.
pub fn callback_crash_route(
    machine: &TerminalMachine,
    authored: &terminal_psi::CrashRouteBucket,
) -> Option<terminal_psi::CrashRouteBucket> {
    callback_crash_route_with_module(None, machine, authored)
}

/// Module-aware counterpart of [`callback_crash_route`] that also projects
/// substituted crash routes from delegated boundary calls forwarded through
/// `forwarded_boundary_calls`.
pub fn callback_crash_route_in_module(
    module: &TerminalModule,
    machine: &TerminalMachine,
    authored: &terminal_psi::CrashRouteBucket,
) -> Option<terminal_psi::CrashRouteBucket> {
    callback_crash_route_with_module(Some(module), machine, authored)
}

fn callback_crash_route_with_module(
    module: Option<&TerminalModule>,
    machine: &TerminalMachine,
    authored: &terminal_psi::CrashRouteBucket,
) -> Option<terminal_psi::CrashRouteBucket> {
    use terminal_psi::{CrashRouteBucket, CrashRouteGuard};
    let application = machine.closed_reach_application.as_ref()?;
    let axis = match authored.cause {
        semantic_vocabulary::CrashCause::Trap => 0,
        semantic_vocabulary::CrashCause::Abort => 1,
    };
    let dependency = &application.crash_dependencies[axis];
    if dependency.concrete
        || dependency.parameters.is_empty()
        || machine.declared_must_crash
        || authored.alternatives != [CrashRouteGuard::Truth]
        || machine
            .call_formations
            .iter()
            .any(|call| call.tail_callee.is_some())
    {
        return None;
    }
    let mut alternatives = Vec::new();
    for call in machine.module_invocations() {
        for bucket in call.inputs.crash_continuations {
            if bucket.cause != authored.cause {
                continue;
            }
            if bucket.alternatives.contains(&CrashRouteGuard::Truth) {
                return None;
            }
            alternatives.extend_from_slice(&bucket.alternatives);
        }
    }
    if let Some(module) = module {
        for call in machine.boundary_invocations() {
            let Some(boundary) = module.boundary_machine(call.boundary) else {
                continue;
            };
            let Some(bucket) = boundary
                .crash_routes
                .iter()
                .find(|bucket| bucket.cause == authored.cause)
            else {
                continue;
            };
            let mut pairs = Vec::with_capacity(call.arguments.len());
            for (index, &actual) in call.arguments.iter().enumerate() {
                let formal = semantic_vocabulary::ValueId::new((index + 1) as u64)?;
                let scalar_type = *boundary.scalar_parameters.get(index)?;
                pairs.push((
                    formal,
                    semantic_vocabulary::ScalarTerm::Value {
                        id: actual,
                        scalar_type,
                    },
                ));
            }
            for guard in &bucket.alternatives {
                match guard {
                    CrashRouteGuard::Truth => return None,
                    CrashRouteGuard::Predicate(term) => {
                        let substituted = crate::substitution::substitute_proposition_values(
                            term.proposition(),
                            &pairs[..],
                        )
                        .ok()?;
                        alternatives.push(CrashRouteGuard::Predicate(
                            terminal_psi::CrashPredicateTerm::new(substituted),
                        ));
                    }
                }
            }
        }
    }
    if alternatives.is_empty() {
        return None;
    }
    let inputs = semantic_vocabulary::PropositionContext::from_value_types_and_places(
        machine
            .parameters
            .iter()
            .map(|parameter| (parameter.id, parameter.scalar_type)),
        std::iter::empty(),
    )
    .ok()?;
    alternatives.sort_unstable();
    alternatives.dedup();
    for guard in &alternatives {
        if let CrashRouteGuard::Predicate(term) = guard {
            inputs.validate(term.proposition()).ok()?;
        }
    }
    Some(CrashRouteBucket {
        cause: authored.cause,
        alternatives,
    })
}

/// Whether a machine's authored crash routes agree with its published routes.
/// On a closed callback specialization, an authored cause that depends on a
/// static callback binder may be omitted when the selected callbacks do not
/// carry that cause, or retain exactly their substituted guards; `closed_reach::validate_closed_reach_applications`
/// independently verifies the published flags against `crash_dependencies`.
pub fn declared_crash_routes_match(
    contract: &terminal_psi::MachineContract,
    owner: Option<&TerminalMachine>,
) -> bool {
    declared_crash_routes_match_with_module(None, contract, owner)
}

pub fn declared_crash_routes_match_in_module(
    module: &TerminalModule,
    contract: &terminal_psi::MachineContract,
    owner: Option<&TerminalMachine>,
) -> bool {
    declared_crash_routes_match_with_module(Some(module), contract, owner)
}

fn declared_crash_routes_match_with_module(
    module: Option<&TerminalModule>,
    contract: &terminal_psi::MachineContract,
    owner: Option<&TerminalMachine>,
) -> bool {
    let Some(declared) = contract.declared_crash_routes.as_ref() else {
        return true;
    };
    let Some((machine, application)) =
        owner.and_then(|machine| Some((machine, machine.closed_reach_application.as_ref()?)))
    else {
        return declared == &contract.crash_routes;
    };
    [
        semantic_vocabulary::CrashCause::Trap,
        semantic_vocabulary::CrashCause::Abort,
    ]
    .into_iter()
    .enumerate()
    .all(|(axis, cause)| {
        let authored = declared.iter().find(|bucket| bucket.cause == cause);
        let published = contract
            .crash_routes
            .iter()
            .find(|bucket| bucket.cause == cause);
        match (authored, published) {
            (Some(_), None) => !application.crash_dependencies[axis].parameters.is_empty(),
            (Some(bound), Some(actual)) if bound != actual => {
                callback_crash_route_with_module(module, machine, bound).as_ref() == Some(actual)
            }
            (authored, published) => authored == published,
        }
    })
}

fn call_site(site: InvocationSite) -> CallSite {
    match site {
        InvocationSite::Operation(id) => CallSite::Operation(id),
        InvocationSite::ExternalCompletion(id)
        | InvocationSite::InvokeNoNormal(id)
        | InvocationSite::Cleanup { edge: id, .. } => CallSite::Edge(id),
    }
}

fn forwarded_at(
    forwarded_calls: &[ClosedForwardedCall],
    site: CallSite,
    callee: MachineId,
) -> Option<&ClosedForwardedCall> {
    forwarded_calls
        .binary_search_by_key(&site, |call| call.site)
        .ok()
        .map(|position| &forwarded_calls[position])
        .filter(|call| call.callee == callee)
}

fn forwarded_boundary_at(
    forwarded_boundary_calls: &[ClosedForwardedBoundaryCall],
    site: CallSite,
    boundary: BoundaryMachineId,
) -> Option<&ClosedForwardedBoundaryCall> {
    forwarded_boundary_calls
        .binary_search_by_key(&site, |call| call.site)
        .ok()
        .map(|position| &forwarded_boundary_calls[position])
        .filter(|call| call.boundary == boundary)
}

fn axis_term(
    application: &ClosedReachApplication,
    axis: usize,
) -> &ContractDependency<bool, Vec<u32>> {
    match axis {
        0 => &application.suspension_dependency,
        1 => &application.blocking_dependency,
        2 => &application.crash_dependencies[0],
        3 => &application.crash_dependencies[1],
        _ => &application.termination_dependency,
    }
}

fn join_substituted_forwarded(
    target: &mut ContractDependency<bool, Vec<u32>>,
    callee_application: &ClosedReachApplication,
    bindings: &[(u32, u32)],
    axis: usize,
    binder_bounds: &impl Fn(u32) -> Option<[bool; 5]>,
) -> Result<(), &'static str> {
    let callee_term = axis_term(callee_application, axis);
    if callee_term.concrete {
        target.concrete = true;
        target.parameters.clear();
        return Ok(());
    }
    for &callee_binder in &callee_term.parameters {
        if let Ok(position) = bindings.binary_search_by_key(&callee_binder, |&(source, _)| source) {
            let caller_binder = bindings[position].1;
            let bound = binder_bounds(caller_binder)
                .ok_or("forwarded callback lost its caller machine binder")?;
            if bound[axis] {
                target.insert_parameter(caller_binder);
            }
        } else {
            let Some(ClosedReachParameter::Machine(binding)) =
                callee_application.parameter(callee_binder)
            else {
                return Err("forwarded callee dependency is outside its machine telescope");
            };
            let selected = match axis {
                0 => binding.selected_may_suspend,
                1 => binding.selected_may_block,
                2 => binding.selected_crashes[0],
                3 => binding.selected_crashes[1],
                _ => !binding.selected_terminates,
            };
            if selected {
                target.concrete = true;
                target.parameters.clear();
                return Ok(());
            }
        }
    }
    Ok(())
}

fn invocation_may_diverge(
    module: &TerminalModule,
    callee: MachineId,
    required_contract: Option<semantic_vocabulary::ContractId>,
    header: &terminal_psi::MachineContract,
) -> bool {
    if header.termination == Termination::Terminates {
        return false;
    }
    if required_contract.is_none()
        && module
            .execution
            .callables
            .machine_envelope(callee)
            .is_some_and(|envelope| {
                matches!(
                    &envelope.termination,
                    TerminalCallableTermination::Terminates { premises } if premises.is_empty()
                )
            })
    {
        return false;
    }
    true
}

/// Derive fixed and binder-dependent effects before specialization. A direct
/// effect remains fixed even when a selected callback also contributes it.
pub fn direct_with_forwarded<'a>(
    module: &TerminalModule,
    machine: &TerminalMachine,
    forwarded_calls: &[ClosedForwardedCall],
    forwarded_boundary_calls: &[ClosedForwardedBoundaryCall],
    parameter: impl Fn(u32) -> Option<&'a ClosedReachParameter>,
) -> Result<[ContractDependency<bool, Vec<u32>>; 5], &'static str> {
    let binder_bounds = |position| {
        let ClosedReachParameter::Machine(binding) = parameter(position)? else {
            return None;
        };
        Some([
            binding.upper_bound_may_suspend,
            binding.upper_bound_may_block,
            binding.upper_bound_crashes[0],
            binding.upper_bound_crashes[1],
            !binding.upper_bound_terminates,
        ])
    };
    let mut terms: [ContractDependency<bool, Vec<u32>>; 5] = Default::default();
    let own_crashes = direct_machine_crashes(machine);
    let mut fixed = [false, false, own_crashes[0], own_crashes[1], false];
    let mut include = |flags: [bool; 5]| {
        for (effect, contribution) in fixed.iter_mut().zip(flags) {
            *effect |= contribution;
        }
    };
    for call in machine.module_invocations() {
        if let Some(binder) = call.static_reach_binding {
            let bound =
                binder_bounds(binder).ok_or("worker call lost its declared callable binder")?;
            for (term, possible) in terms.iter_mut().zip(bound) {
                if possible {
                    term.insert_parameter(binder);
                }
            }
        } else if call.inputs.required_contract.is_none()
            && let Some(forwarded) =
                forwarded_at(forwarded_calls, call_site(call.site), call.inputs.callee)
        {
            let callee = module
                .machine(call.inputs.callee)
                .ok_or("forwarded call names an absent specialized machine")?;
            let callee_app = callee
                .closed_reach_application
                .as_ref()
                .ok_or("forwarded call target has no closed callback application")?;
            for (axis, term) in terms.iter_mut().enumerate() {
                join_substituted_forwarded(
                    term,
                    callee_app,
                    &forwarded.bindings,
                    axis,
                    &binder_bounds,
                )?;
            }
        } else {
            let header = module
                .invocation_machine_contract(call.inputs.callee, call.inputs.required_contract)
                .ok_or("fixed call has no public operational contract")?;
            let crashes = crash_flags(&header.crash_routes);
            let may_diverge = invocation_may_diverge(
                module,
                call.inputs.callee,
                call.inputs.required_contract,
                header,
            );
            include([
                header.published_may_suspend,
                header.published_may_block,
                crashes[0],
                crashes[1],
                may_diverge,
            ]);
        }
    }
    for formation in &machine.call_formations {
        let Some(callee) = formation.tail_callee else {
            continue;
        };
        if let Some(forwarded) = forwarded_at(forwarded_calls, formation.site, callee) {
            let callee_machine = module
                .machine(callee)
                .ok_or("forwarded tail call names an absent specialized machine")?;
            let callee_app = callee_machine
                .closed_reach_application
                .as_ref()
                .ok_or("forwarded tail call target has no closed callback application")?;
            for (axis, term) in terms.iter_mut().enumerate() {
                join_substituted_forwarded(
                    term,
                    callee_app,
                    &forwarded.bindings,
                    axis,
                    &binder_bounds,
                )?;
            }
        } else {
            let header = module
                .machine(callee)
                .ok_or("tail call has no public operational contract")?;
            let crashes = crash_flags(&header.crash_routes);
            let may_diverge = if callee == machine.id {
                false
            } else {
                invocation_may_diverge(module, callee, None, &header.contract)
            };
            include([
                header.published_may_suspend,
                header.published_may_block,
                crashes[0],
                crashes[1],
                may_diverge,
            ]);
        }
    }
    for call in machine.boundary_invocations() {
        let boundary = module
            .boundary_machine(call.boundary)
            .ok_or("boundary call has no public contract")?;
        let crashes = crash_flags(&boundary.crash_routes);
        let boundary_flags =
            if let Some(header) = module.execution.callables.boundary_envelope(call.boundary) {
                let may_diverge = !matches!(
                    header.termination,
                    TerminalCallableTermination::Terminates { .. }
                );
                [
                    header.suspends,
                    header.blocks,
                    crashes[0],
                    crashes[1],
                    may_diverge,
                ]
            } else if crate::static_reach::is_generated_accessor_boundary(module, call.boundary) {
                [
                    false,
                    false,
                    crashes[0],
                    crashes[1],
                    !boundary.unconditional_termination,
                ]
            } else {
                return Err("boundary call has no public operational contract");
            };
        if let Some(forwarded) = forwarded_boundary_at(
            forwarded_boundary_calls,
            call_site(call.site),
            call.boundary,
        ) && let Some(deps) = boundary
            .declaration
            .as_ref()
            .and_then(|decl| decl.operational_dependencies.as_deref())
        {
            let mut delegated_fixed = [false; 5];
            for (axis, (term, dep)) in terms.iter_mut().zip(deps.iter()).enumerate() {
                if dep.concrete {
                    delegated_fixed[axis] = true;
                    continue;
                }
                for &boundary_arg in &dep.parameters {
                    if let Ok(position) = forwarded
                        .bindings
                        .binary_search_by_key(&boundary_arg, |&(source, _)| source)
                    {
                        let caller_binder = forwarded.bindings[position].1;
                        let bound = binder_bounds(caller_binder)
                            .ok_or("forwarded boundary callback lost its caller machine binder")?;
                        if bound[axis] {
                            term.insert_parameter(caller_binder);
                        }
                    } else if boundary_flags[axis] {
                        delegated_fixed[axis] = true;
                    }
                }
            }
            include(delegated_fixed);
        } else {
            include(boundary_flags);
        }
    }
    for call in machine.callable_invocations() {
        let contract = module
            .execution
            .callables
            .contract(call.inputs.contract)
            .ok_or("runtime call has no public operational contract")?;
        let crashes = crash_flags(&contract.proof.crash_routes);
        let may_diverge = !matches!(
            contract.envelope.termination,
            TerminalCallableTermination::Terminates { .. }
        );
        include([
            contract.envelope.suspends,
            contract.envelope.blocks,
            crashes[0],
            crashes[1],
            may_diverge,
        ]);
    }
    let declared_crashes = machine
        .contract
        .declared_crash_routes
        .as_deref()
        .map(crash_flags);
    let published_crashes = crash_flags(&machine.crash_routes);
    let published = [
        machine.published_may_suspend,
        machine.published_may_block,
        published_crashes[0],
        published_crashes[1],
        false,
    ];
    for axis in 0..5 {
        // An authored crash contract that explicitly omits Trap (axis 2) or
        // Abort (axis 3) caps that axis to `false`, even if a static callback
        // binder's upper bound would otherwise permit it.
        if (axis == 2 || axis == 3) && declared_crashes.is_some_and(|declared| !declared[axis - 2])
        {
            terms[axis] = false.into();
        } else if fixed[axis] || (axis < 4 && !terms[axis].possible() && published[axis]) {
            terms[axis] = true.into();
        }
    }
    Ok(terms)
}

/// Reconstruct a closed body's direct and forwarded worker bounds even if the
/// received summary attempts to erase every projection of a synchronous selection.
pub(super) fn validate_body(
    module: &TerminalModule,
    machine: &TerminalMachine,
    application: &ClosedReachApplication,
) -> Result<(), &'static str> {
    let required = direct_with_forwarded(
        module,
        machine,
        &application.forwarded_calls,
        &application.forwarded_boundary_calls,
        |position| application.parameter(position),
    )?;
    for (published, required) in [
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies[0],
        &application.crash_dependencies[1],
        &application.termination_dependency,
    ]
    .into_iter()
    .zip(required)
    {
        if !published.concrete
            && (required.concrete || !is_sorted_subset(&required.parameters, &published.parameters))
        {
            return Err("closed callback dependency omits an operational effect of its body");
        }
    }
    Ok(())
}

fn is_sorted_subset(mut required: &[u32], mut published: &[u32]) -> bool {
    while let Some((&binder, remaining)) = required.split_first() {
        // With no room to skip a published binder, the suffixes must match.
        if required.len() >= published.len() {
            return required == published;
        }
        if published[0] > binder {
            return false;
        }
        if published[0] == binder {
            required = remaining;
        }
        published = &published[1..];
    }
    true
}

#[test]
fn operational_subset_uses_only_the_published_window() {
    let packed = [9, 0, 1, 3, 5, 7];
    assert!(is_sorted_subset(&[], &packed[6..]));
    assert!(is_sorted_subset(&[0], &packed[1..2]));
    assert!(is_sorted_subset(&[1, 5], &packed[1..5]));
    assert!(!is_sorted_subset(&[1, 5], &packed[1..4]));
    assert!(!is_sorted_subset(&[1, 5], &packed[3..]));
    assert!(!is_sorted_subset(&[1, 5], &packed[2..4]));
    assert!(!is_sorted_subset(&[1, 5], &packed[2..3]));
}

#[test]
fn forwarded_operational_binders_share_the_direct_row() {
    let mut application = ClosedReachApplication {
        template_identity: terminal_psi::TerminalIdentityIndex(1),
        template_base_commitment: [0; 32],
        template_commitment: [0; 32],
        specialization_commitment: [0; 32],
        suspension_dependency: ContractDependency {
            concrete: false,
            parameters: vec![0, 1, 2],
        },
        blocking_dependency: true.into(),
        crash_dependencies: Default::default(),
        termination_dependency: false.into(),
        write_frame_dependency: None,
        parameter_kinds: Vec::new(),
        telescope: Vec::new(),
        capture: None,
        reach_dependency: Default::default(),
        calls: Vec::new(),
        forwarded_calls: Vec::new(),
        forwarded_boundary_calls: Vec::new(),
    };
    let bindings = [(0, 2), (1, 0), (2, 2)];
    let bounds = |_| Some([true; 5]);
    let mut target = ContractDependency {
        concrete: false,
        parameters: Vec::with_capacity(2),
    };
    target.insert_parameter(2);
    let capacity = target.parameters.capacity();
    for _ in 0..32 {
        join_substituted_forwarded(&mut target, &application, &bindings, 0, &bounds).unwrap();
    }
    assert_eq!(target.parameters.capacity(), capacity);
    assert_eq!(target.parameters, [0, 2]);
    join_substituted_forwarded(&mut target, &application, &bindings, 1, &bounds).unwrap();
    assert!(target.concrete && target.parameters.is_empty());

    // An absorbed row still has to validate subsequent binder references.
    application.suspension_dependency.parameters.push(3);
    assert_eq!(
        join_substituted_forwarded(&mut target, &application, &bindings, 0, &bounds),
        Err("forwarded callee dependency is outside its machine telescope")
    );
}
