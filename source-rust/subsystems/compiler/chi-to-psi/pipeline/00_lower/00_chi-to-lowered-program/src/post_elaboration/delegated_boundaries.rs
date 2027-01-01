// Reconciles final `TerminalModule` boundary contracts, `method_arguments`, and
// `operational_dependencies` once every lowered machine contract has settled.

use chi_internal::handoff::DelegatedBoundaryRecord;
use semantic_vocabulary::MachineId;
use std::sync::Arc;

fn push_crash_route(
    routes: &mut Vec<terminal_psi::CrashRouteBucket>,
    cause: semantic_vocabulary::CrashCause,
    guard: terminal_psi::CrashRouteGuard,
) {
    if let Some(bucket) = routes.iter_mut().find(|bucket| bucket.cause == cause) {
        if !bucket.alternatives.contains(&guard) {
            bucket.alternatives.push(guard);
        }
    } else {
        routes.push(terminal_psi::CrashRouteBucket {
            cause,
            alternatives: vec![guard],
        });
    }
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

pub(super) fn finalize_delegated_boundaries(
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
