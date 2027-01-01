// Boundary static-callback operational delegation (`suspends? from A`,
// `blocks? from A`, `terminates? from A`, `crashes? Cause from A`,
// `crashes? Cause from A(arg1, ...)`).
//
// Evaluates delegated axes against selected static callbacks during boundary
// lowering (pre-elaboration) and reconciles final `TerminalModule` boundary
// contracts, `method_arguments`, and `operational_dependencies` once every
// lowered machine contract has settled (post-elaboration).

use std::sync::Arc;

use super::*;

#[derive(Clone, Debug)]
pub(in super::super) struct MappedCrashDelegation {
    pub(in super::super) cause: semantic_vocabulary::CrashCause,
    pub(in super::super) type_param_index: u32,
    /// `Some(terms)` for `crashes? Cause from A(arg1, ...)` when every scalar
    /// parameter of the callback lowered cleanly in the boundary's scalar
    /// parameter scope; `None` for unmapped `from A` or conservative fallback.
    pub(in super::super) mapped_arguments: Option<Arc<[Option<semantic_vocabulary::ScalarTerm>]>>,
}

#[derive(Clone, Debug)]
pub(in super::super) struct BoundaryDelegationEvaluation {
    pub(in super::super) axes_by_type_param:
        [terminal_psi::ContractDependency<bool, Arc<[u32]>>; 5],
    /// Sorted by `type_param_index`: `(type_param_index, raw_type_arg)`.
    pub(in super::super) delegated_callbacks: Arc<[(u32, u32)]>,
    pub(in super::super) type_args: Arc<[u32]>,
    pub(in super::super) fixed_crashes: Arc<[terminal_psi::CrashRouteBucket]>,
    pub(in super::super) mapped_crashes: Arc<[MappedCrashDelegation]>,
}

#[derive(Clone, Debug)]
pub(in super::super) struct DelegatedBoundaryRecord {
    pub(in super::super) boundary_id: semantic_vocabulary::BoundaryMachineId,
    pub(in super::super) evaluation: BoundaryDelegationEvaluation,
}

struct CallbackSnapshot {
    suspends: bool,
    blocks: bool,
    terminates: bool,
    crash_routes: Arc<[terminal_psi::CrashRouteBucket]>,
    formal_values: Option<Arc<[Option<semantic_vocabulary::ValueId>]>>,
    formal_scalars: Option<Arc<[Option<semantic_vocabulary::ScalarType>]>>,
}

fn ast_callback_crashes(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &Machine,
) -> Vec<terminal_psi::CrashRouteBucket> {
    let mut routes = Vec::new();
    for contract in syntax.items.capability_contracts(machine.contracts) {
        if let CapabilityContractKind::Crashes { cause, .. } = contract.kind {
            push_crash_route(&mut routes, cause, terminal_psi::CrashRouteGuard::Truth);
        }
    }
    if let Some(&first_state) = syntax.items.state_handles(machine.states).first() {
        let state = syntax.items.state(first_state);
        for contract in syntax.items.capability_contracts(state.contracts) {
            if let CapabilityContractKind::Crashes { cause, .. } = contract.kind {
                push_crash_route(&mut routes, cause, terminal_psi::CrashRouteGuard::Truth);
            }
        }
    }
    routes
}

fn callback_snapshot(
    context: &SideTableContext<'_>,
    signatures: Option<&arena::IdTable<MachineId, Signature>>,
    raw_argument: u32,
    type_arguments: &[u32],
) -> Option<CallbackSnapshot> {
    let ast_declaration = static_callback(context, raw_argument);
    if let Some(worker_id) = context.callback_machine(raw_argument, type_arguments)
        && let Some(sig) = signatures.and_then(|table| table.get(worker_id))
    {
        let suspends = sig
            .operational
            .suspension
            .unwrap_or_else(|| ast_declaration.is_some_and(|decl| decl.suspends));
        let blocks = sig
            .operational
            .blocking
            .unwrap_or_else(|| ast_declaration.is_some_and(|decl| decl.blocks));
        let terminates = matches!(sig.termination, crate::body::Termination::Promised);
        let crash_routes = match &sig.crashes {
            crate::body::CrashCeiling::Authored(routes) => routes.clone(),
            crate::body::CrashCeiling::DeclaredNone => Vec::new(),
            crate::body::CrashCeiling::Inferred => ast_declaration
                .map(|decl| ast_callback_crashes(context.syntax, decl))
                .unwrap_or_default(),
        };
        let formal_values = sig.formal_values();
        let formal_scalars: Arc<[_]> = sig
            .parameters
            .iter()
            .map(|ty| match ty {
                crate::body::ValueType::Scalar(scalar, _) => Some(*scalar),
                _ => None,
            })
            .collect();
        return Some(CallbackSnapshot {
            suspends,
            blocks,
            terminates,
            crash_routes: Arc::from(crash_routes),
            formal_values: Some(Arc::from(formal_values)),
            formal_scalars: Some(formal_scalars),
        });
    }
    let decl = ast_declaration?;
    Some(CallbackSnapshot {
        suspends: decl.suspends,
        blocks: decl.blocks,
        terminates: decl.terminates_guarantee,
        crash_routes: Arc::from(ast_callback_crashes(context.syntax, decl)),
        formal_values: None,
        formal_scalars: None,
    })
}

fn project_delegated_crash_guards(
    callback_guards: &[terminal_psi::CrashRouteGuard],
    mapped_arguments: Option<&[Option<semantic_vocabulary::ScalarTerm>]>,
    callback_formal_values: Option<&[Option<semantic_vocabulary::ValueId>]>,
    boundary_requires_ctx: Option<&semantic_vocabulary::PropositionContext>,
    out_cause: semantic_vocabulary::CrashCause,
    out_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) {
    use terminal_psi::{CrashPredicateTerm, CrashRouteGuard};

    let pairs: Option<
        Vec<(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::ScalarTerm,
        )>,
    > = mapped_arguments
        .zip(callback_formal_values)
        .and_then(|(args, formals)| {
            if args.len() != formals.len() {
                return None;
            }
            let mut subst = Vec::new();
            for (formal, argument) in formals.iter().zip(args.iter()) {
                if let Some(val_id) = formal {
                    let term = argument.as_ref()?.clone();
                    subst.push((*val_id, term));
                }
            }
            Some(subst)
        });

    for guard in callback_guards {
        match guard {
            CrashRouteGuard::Truth => {
                push_crash_route(out_routes, out_cause, CrashRouteGuard::Truth);
            }
            CrashRouteGuard::Predicate(term) => {
                let Some(subst) = pairs.as_deref() else {
                    push_crash_route(out_routes, out_cause, CrashRouteGuard::Truth);
                    continue;
                };
                let Some(requires_context) = boundary_requires_ctx else {
                    push_crash_route(out_routes, out_cause, CrashRouteGuard::Truth);
                    continue;
                };
                let Ok(substituted) =
                    terminal_semantics::substitution::substitute_proposition_values(
                        term.proposition(),
                        subst,
                    )
                else {
                    push_crash_route(out_routes, out_cause, CrashRouteGuard::Truth);
                    continue;
                };
                if requires_context.validate(&substituted).is_ok() {
                    push_crash_route(
                        out_routes,
                        out_cause,
                        CrashRouteGuard::Predicate(CrashPredicateTerm::new(substituted)),
                    );
                } else {
                    push_crash_route(out_routes, out_cause, CrashRouteGuard::Truth);
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct BoundaryDelegationContext<'a> {
    pub signatures: Option<&'a arena::IdTable<MachineId, Signature>>,
    pub type_param_names: &'a [&'a str],
    pub type_args: &'a [u32],
    pub contracts: &'a [CapabilityContract],
}

pub(super) fn apply_boundary_delegations(
    context: &SideTableContext<'_>,
    delegation: BoundaryDelegationContext<'_>,
    requires_scope: &ClauseScope<'_>,
    signature: &mut Signature,
    authored_crash_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) -> Checked<Option<BoundaryDelegationEvaluation>> {
    let BoundaryDelegationContext {
        signatures,
        type_param_names,
        type_args,
        contracts,
    } = delegation;
    use syntax_trees::item::BoundaryDelegatedAxis;
    use terminal_psi::ContractDependency;

    let has_delegation = contracts.iter().any(|contract| {
        matches!(
            contract.kind,
            CapabilityContractKind::CallbackDelegation { .. }
        )
    });
    if !has_delegation {
        return Ok(None);
    }

    let fixed_crashes = authored_crash_routes.clone();
    let mut delegated_axis_params: [Vec<u32>; 5] = Default::default();
    let mut delegated_callbacks: Vec<(u32, u32)> = Vec::new();
    let mut mapped_crashes: Vec<MappedCrashDelegation> = Vec::new();

    let boundary_scalar_formals: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )> = signature
        .formal_values()
        .into_iter()
        .zip(signature.parameters.iter())
        .filter_map(|(val_id, val_ty)| match (val_id, val_ty) {
            (Some(id), crate::body::ValueType::Scalar(scalar, _)) => Some((id, *scalar)),
            _ => None,
        })
        .collect();
    let boundary_requires_ctx =
        semantic_vocabulary::PropositionContext::from_value_types_and_places(
            boundary_scalar_formals.iter().copied(),
            std::iter::empty(),
        )
        .ok();

    let mut resolve_binder = |contract: &CapabilityContract| -> Option<(u32, u32)> {
        let binder = contract.binding.as_ref()?.as_str(context.syntax);
        let index = type_param_names.iter().position(|&name| name == binder)?;
        let raw_arg = type_args.get(index).copied()?;
        let param_idx = u32::try_from(index).ok()?;
        if !delegated_callbacks
            .iter()
            .any(|&(param_index, _)| param_index == param_idx)
        {
            delegated_callbacks.push((param_idx, raw_arg));
        }
        Some((param_idx, raw_arg))
    };

    for contract in contracts {
        let CapabilityContractKind::CallbackDelegation { axis, mapped } = contract.kind else {
            continue;
        };
        let Some((param_idx, raw_arg)) = resolve_binder(contract) else {
            continue;
        };
        let axis_index = axis.operational_index();
        delegated_axis_params[axis_index].push(param_idx);

        if let BoundaryDelegatedAxis::Crashes(cause) = axis {
            let snapshot = callback_snapshot(context, signatures, raw_arg, type_args);
            let mapped_arguments: Option<Arc<[Option<semantic_vocabulary::ScalarTerm>]>> = if mapped
            {
                let facts = context.syntax.items.proof_facts(contract.facts);
                snapshot.as_ref().and_then(|snap| {
                    let formals = snap.formal_values.as_deref()?;
                    let scalars = snap.formal_scalars.as_deref()?;
                    if facts.len() != formals.len() {
                        return None;
                    }
                    let mut lowered_arguments = Vec::with_capacity(facts.len());
                    for ((fact, formal_val), expected_scalar) in
                        facts.iter().zip(formals.iter()).zip(scalars.iter())
                    {
                        if formal_val.is_some() {
                            let ProofFact::Expression(expr) = fact else {
                                return None;
                            };
                            let (term, _) = propositions::lower_scalar_term(
                                context,
                                requires_scope,
                                *expr,
                                *expected_scalar,
                            )
                            .ok()?;
                            lowered_arguments.push(Some(term));
                        } else {
                            lowered_arguments.push(None);
                        }
                    }
                    Some(Arc::from(lowered_arguments))
                })
            } else {
                None
            };
            if let Some(snap) = snapshot.as_ref()
                && let Some(bucket) = snap
                    .crash_routes
                    .iter()
                    .find(|bucket| bucket.cause == cause)
            {
                project_delegated_crash_guards(
                    &bucket.alternatives,
                    mapped_arguments.as_deref(),
                    snap.formal_values.as_deref(),
                    boundary_requires_ctx.as_ref(),
                    cause,
                    authored_crash_routes,
                );
            }
            mapped_crashes.push(MappedCrashDelegation {
                cause,
                type_param_index: param_idx,
                mapped_arguments,
            });
        }
    }

    for parameters in &mut delegated_axis_params {
        parameters.sort_unstable();
        parameters.dedup();
    }
    delegated_callbacks.sort_unstable_by_key(|&(param_index, _)| param_index);

    let snapshot_for = |param_idx: u32| -> Option<CallbackSnapshot> {
        let raw_arg = delegated_callbacks
            .iter()
            .find_map(|&(param_index, raw)| (param_index == param_idx).then_some(raw))?;
        callback_snapshot(context, signatures, raw_arg, type_args)
    };

    let mut axes_by_type_param: [ContractDependency<bool, Arc<[u32]>>; 5] = Default::default();

    // Axis 0: Suspends
    if !delegated_axis_params[0].is_empty() {
        let any_suspends = delegated_axis_params[0]
            .iter()
            .any(|&param_index| snapshot_for(param_index).is_none_or(|snap| snap.suspends));
        signature.operational.suspension = Some(any_suspends);
        axes_by_type_param[0] = ContractDependency {
            concrete: false,
            parameters: Arc::from(std::mem::take(&mut delegated_axis_params[0])),
        };
    } else {
        axes_by_type_param[0] = ContractDependency {
            concrete: signature.operational.suspension.unwrap_or(false),
            parameters: Arc::from([]),
        };
    }

    // Axis 1: Blocks
    if !delegated_axis_params[1].is_empty() {
        let any_blocks = delegated_axis_params[1]
            .iter()
            .any(|&param_index| snapshot_for(param_index).is_none_or(|snap| snap.blocks));
        signature.operational.blocking = Some(any_blocks);
        axes_by_type_param[1] = ContractDependency {
            concrete: false,
            parameters: Arc::from(std::mem::take(&mut delegated_axis_params[1])),
        };
    } else {
        axes_by_type_param[1] = ContractDependency {
            concrete: signature.operational.blocking.unwrap_or(false),
            parameters: Arc::from([]),
        };
    }

    // Axes 2 (Trap) and 3 (Abort)
    for (axis_index, cause) in [
        (2, semantic_vocabulary::CrashCause::Trap),
        (3, semantic_vocabulary::CrashCause::Abort),
    ] {
        let has_fixed = fixed_crashes.iter().any(|bucket| bucket.cause == cause);
        if has_fixed {
            axes_by_type_param[axis_index] = ContractDependency {
                concrete: true,
                parameters: Arc::from([]),
            };
        } else if !delegated_axis_params[axis_index].is_empty() {
            axes_by_type_param[axis_index] = ContractDependency {
                concrete: false,
                parameters: Arc::from(std::mem::take(&mut delegated_axis_params[axis_index])),
            };
        } else {
            axes_by_type_param[axis_index] = ContractDependency {
                concrete: false,
                parameters: Arc::from([]),
            };
        }
    }

    // Axis 4: Terminates (true = may diverge)
    if !delegated_axis_params[4].is_empty() {
        let all_terminate = delegated_axis_params[4]
            .iter()
            .all(|&param_index| snapshot_for(param_index).is_some_and(|snap| snap.terminates));
        signature.termination = if all_terminate {
            crate::body::Termination::Promised
        } else {
            crate::body::Termination::Silent
        };
        axes_by_type_param[4] = ContractDependency {
            concrete: false,
            parameters: Arc::from(std::mem::take(&mut delegated_axis_params[4])),
        };
    } else {
        axes_by_type_param[4] = ContractDependency {
            concrete: !matches!(signature.termination, crate::body::Termination::Promised),
            parameters: Arc::from([]),
        };
    }

    Ok(Some(BoundaryDelegationEvaluation {
        axes_by_type_param,
        delegated_callbacks: Arc::from(delegated_callbacks),
        type_args: Arc::from(type_args),
        fixed_crashes: Arc::from(fixed_crashes),
        mapped_crashes: Arc::from(mapped_crashes),
    }))
}

pub(in super::super) fn pre_extract_delegated_boundaries(
    context: &SideTableContext<'_>,
) -> Vec<Vec<Option<MachineId>>> {
    context
        .delegated_boundaries
        .iter()
        .map(|record| {
            let eval = &record.evaluation;
            eval.delegated_callbacks
                .iter()
                .map(|&(_, raw_arg)| context.callback_machine(raw_arg, &eval.type_args))
                .collect()
        })
        .collect()
}

/// Reconciles delegated boundaries against finalized `TerminalMachine` contracts
/// and populates `CheckedBoundaryCallable::method_arguments` and
/// `CheckedBoundaryCallable::operational_dependencies`.
pub(in super::super) fn finalize_delegated_boundaries(
    delegated_boundaries: &[DelegatedBoundaryRecord],
    resolved_workers: &[Vec<Option<MachineId>>],
    module: &mut terminal_psi::TerminalModule,
) {
    use semantic_vocabulary::Termination;
    use terminal_psi::{ClosedReachArgument, ContractDependency, TerminalCallableTermination};

    struct ResolvedWorker {
        type_param_index: u32,
        identity: terminal_psi::TerminalIdentityIndex,
        contract: [u8; 32],
        suspends: bool,
        blocks: bool,
        terminates: bool,
        crash_routes: Arc<[terminal_psi::CrashRouteBucket]>,
        formal_values: Arc<[Option<semantic_vocabulary::ValueId>]>,
    }

    for (record, worker_ids) in delegated_boundaries.iter().zip(resolved_workers.iter()) {
        let eval = &record.evaluation;
        let mut workers: Vec<ResolvedWorker> = Vec::with_capacity(eval.delegated_callbacks.len());
        let mut all_resolved = true;
        for (&(param_index, _), &maybe_worker_id) in
            eval.delegated_callbacks.iter().zip(worker_ids.iter())
        {
            let Some(worker_id) = maybe_worker_id else {
                all_resolved = false;
                break;
            };
            let Some(worker) = module.machine(worker_id) else {
                all_resolved = false;
                break;
            };
            let Some(decl) = worker.declaration.as_ref() else {
                all_resolved = false;
                break;
            };
            let mut formal_values = Vec::with_capacity(worker.parameter_order.len());
            let mut next_scalar = 0usize;
            for kind in &worker.parameter_order {
                match kind {
                    terminal_psi::BoundaryParameterKind::Scalar => {
                        let val_id = worker
                            .parameters
                            .get(next_scalar)
                            .map(|parameter| parameter.id);
                        next_scalar += 1;
                        formal_values.push(val_id);
                    }
                    terminal_psi::BoundaryParameterKind::Structural => {
                        formal_values.push(None);
                    }
                }
            }
            workers.push(ResolvedWorker {
                type_param_index: param_index,
                identity: decl.semantic_declaration,
                contract: decl.contract,
                suspends: decl.published_may_suspend,
                blocks: decl.published_may_block,
                terminates: worker.contract.termination == Termination::Terminates,
                crash_routes: Arc::from(worker.crash_routes.as_slice()),
                formal_values: Arc::from(formal_values),
            });
        }
        if !all_resolved {
            continue;
        }
        let Some(boundary_pos) = module
            .interfaces
            .boundary_machines
            .iter()
            .position(|boundary| boundary.id == record.boundary_id)
        else {
            continue;
        };

        let boundary_requires_ctx = module.interfaces.boundary_machines[boundary_pos]
            .scalar_contract_parameters()
            .and_then(|formals| {
                semantic_vocabulary::PropositionContext::from_value_types_and_places(
                    formals.iter().map(|formal| (formal.id, formal.scalar_type)),
                    std::iter::empty(),
                )
                .ok()
            });

        let worker_for = |param_idx: u32| -> Option<&ResolvedWorker> {
            workers
                .iter()
                .find(|worker| worker.type_param_index == param_idx)
        };

        let suspends = eval.axes_by_type_param[0].concrete
            || eval.axes_by_type_param[0]
                .parameters
                .iter()
                .any(|&param_index| worker_for(param_index).is_some_and(|worker| worker.suspends));
        let blocks = eval.axes_by_type_param[1].concrete
            || eval.axes_by_type_param[1]
                .parameters
                .iter()
                .any(|&param_index| worker_for(param_index).is_some_and(|worker| worker.blocks));
        let may_diverge = eval.axes_by_type_param[4].concrete
            || eval.axes_by_type_param[4]
                .parameters
                .iter()
                .any(|&param_index| {
                    worker_for(param_index).is_some_and(|worker| !worker.terminates)
                });

        let mut crash_routes = eval.fixed_crashes.to_vec();
        for mapped in eval.mapped_crashes.iter() {
            let Some(worker) = worker_for(mapped.type_param_index) else {
                continue;
            };
            let Some(bucket) = worker
                .crash_routes
                .iter()
                .find(|bucket| bucket.cause == mapped.cause)
            else {
                continue;
            };
            project_delegated_crash_guards(
                &bucket.alternatives,
                mapped.mapped_arguments.as_deref(),
                Some(&worker.formal_values),
                boundary_requires_ctx.as_ref(),
                mapped.cause,
                &mut crash_routes,
            );
        }
        crash_routes.sort_by_key(|bucket| bucket.cause);

        let boundary = &mut module.interfaces.boundary_machines[boundary_pos];
        boundary.crash_routes = crash_routes;
        boundary.unconditional_termination = !may_diverge;
        if let Some(checked) = boundary.declaration.as_mut() {
            checked.source.published_may_suspend = suspends;
            checked.source.published_may_block = blocks;

            let mut param_to_method_arg: Vec<(u32, u32)> = Vec::with_capacity(workers.len());
            let initially_empty = checked.method_arguments.is_empty();
            for worker in &workers {
                let target_arg = ClosedReachArgument::Machine {
                    identity: worker.identity,
                    contract_commitment: worker.contract,
                };
                let slot = if initially_empty {
                    let slot_index = checked.method_arguments.len();
                    checked.method_arguments.push(target_arg);
                    slot_index
                } else if checked
                    .method_arguments
                    .get(worker.type_param_index as usize)
                    == Some(&target_arg)
                {
                    worker.type_param_index as usize
                } else if let Some(existing) = checked
                    .method_arguments
                    .iter()
                    .position(|arg| arg == &target_arg)
                {
                    existing
                } else {
                    let slot_index = checked.method_arguments.len();
                    checked.method_arguments.push(target_arg);
                    slot_index
                };
                if let Ok(slot_u32) = u32::try_from(slot) {
                    param_to_method_arg.push((worker.type_param_index, slot_u32));
                }
            }

            let mut remapped: [ContractDependency<bool, Vec<u32>>; 5] = Default::default();
            for (axis, source) in eval.axes_by_type_param.iter().enumerate() {
                if source.concrete {
                    remapped[axis] = ContractDependency {
                        concrete: true,
                        parameters: Vec::new(),
                    };
                } else {
                    let mut mapped_params: Vec<u32> = source
                        .parameters
                        .iter()
                        .filter_map(|&param_idx| {
                            param_to_method_arg.iter().find_map(
                                |&(param_index, method_arg_index)| {
                                    (param_index == param_idx).then_some(method_arg_index)
                                },
                            )
                        })
                        .collect();
                    mapped_params.sort_unstable();
                    mapped_params.dedup();
                    remapped[axis] = ContractDependency {
                        concrete: false,
                        parameters: mapped_params,
                    };
                }
            }
            checked.operational_dependencies = Some(Box::new(remapped));
            if checked.source.specialization.is_none() && !checked.method_arguments.is_empty() {
                let callable_name = module
                    .identities
                    .text(checked.source.callable)
                    .unwrap_or("boundary");
                let commitment =
                    application_identity::conformance_identity::MachineApplicationCommitment::new(
                        callable_name,
                    )
                    .and_then(|mut builder| {
                        for arg in &checked.method_arguments {
                            match arg {
                                ClosedReachArgument::Machine { identity, .. } => {
                                    let text = module.identities.text(*identity).unwrap_or("");
                                    builder.machine_argument(text)?;
                                }
                                ClosedReachArgument::Type(id)
                                | ClosedReachArgument::Const(id)
                                | ClosedReachArgument::Proposition(id)
                                | ClosedReachArgument::Conformance { identity: id, .. } => {
                                    let text = module.identities.text(*id).unwrap_or("");
                                    builder.type_argument(text)?;
                                }
                            }
                        }
                        Ok(builder.finish())
                    })
                    .unwrap_or([1; 32]);
                checked.source.specialization = Some(terminal_psi::CheckedMachineSpecialization {
                    capture: None,
                    template: checked.source.machine.clone(),
                    template_entry: checked.source.state.clone(),
                    template_callable: checked.source.callable,
                    template_semantic_declaration: checked.source.semantic_declaration,
                    commitment,
                });
            }
        }

        if let Some(envelope_slot) = module
            .execution
            .callables
            .boundary_envelopes
            .iter_mut()
            .flatten()
            .find(|entry| entry.boundary == record.boundary_id)
        {
            envelope_slot.envelope.suspends = suspends;
            envelope_slot.envelope.blocks = blocks;
            envelope_slot.envelope.termination = if may_diverge {
                TerminalCallableTermination::NotGuaranteed
            } else {
                TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            };
        }
    }
}
