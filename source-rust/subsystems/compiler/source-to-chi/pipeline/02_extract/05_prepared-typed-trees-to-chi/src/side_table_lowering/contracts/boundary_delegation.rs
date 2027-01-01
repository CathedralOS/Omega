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

pub(in super::super) use chi_internal::handoff::{
    BoundaryDelegationEvaluation, DelegatedBoundaryRecord, MappedCrashDelegation,
};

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
