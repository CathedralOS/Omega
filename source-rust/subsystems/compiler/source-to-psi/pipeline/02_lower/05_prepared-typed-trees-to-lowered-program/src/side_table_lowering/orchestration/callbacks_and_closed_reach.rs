// Hosted process-exit primitive, callback plans, closed-reach applications, and specialization identities.

use super::*;

pub(in crate::side_table_lowering) fn attach_side_table_hosted_process_exit_primitive(
    context: &self::context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    use application_identity::type_identity::encoding::{
        CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound,
    };
    use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm, TypeForm};
    use language_core::bundled_files::core_revision;
    use semantic_vocabulary::{
        BoundaryRequirementKind, ExternalCompletionKind, IntegerSign, IntegerType, ScalarType,
    };
    use terminal_psi::{
        BoundaryCompletion, BoundaryMachineResult, CheckedBoundaryExecution,
        NominalDeclarationIdentity, ServiceDeclaration, TerminalCallableTermination,
    };

    let Ok(i32_type) = IntegerType::new(IntegerSign::Signed, 32) else {
        return;
    };
    let expected_scalar = [ScalarType::Integer(i32_type)];
    let Some(primitive_index) = module
        .interfaces
        .boundary_machines
        .iter()
        .position(|boundary| {
            boundary.kind == BoundaryRequirementKind::Machine
                && boundary.structural_parameters.is_empty()
                && boundary.completion
                    == BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
                && boundary.scalar_parameters == expected_scalar
                && matches!(boundary.result, BoundaryMachineResult::Structural(_))
                && identities.text(boundary.identity) == Some("ProcessExitPrimitive")
        })
    else {
        return;
    };
    let Some(canonical_index) = module
        .interfaces
        .boundary_machines
        .iter()
        .position(|boundary| {
            boundary.kind == BoundaryRequirementKind::Trait
                && boundary.structural_parameters.is_empty()
                && boundary.completion
                    == BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
                && boundary.scalar_parameters == expected_scalar
                && matches!(boundary.result, BoundaryMachineResult::Structural(_))
                && identities.text(boundary.identity) == Some("ProcessExit::exit_process")
        })
    else {
        return;
    };
    let canonical_id = module.interfaces.boundary_machines[canonical_index].id;
    let primitive_id = module.interfaces.boundary_machines[primitive_index].id;

    let service_identity = identities.intern("ProcessExit");
    let Some(service_id) = context
        .lowered_requirements
        .iter()
        .find(|row| row.boundary == canonical_id)
        .map(|row| row.service)
    else {
        return;
    };
    if let Some(existing) = module
        .interfaces
        .services
        .iter_mut()
        .find(|service| service.id == service_id)
    {
        existing.identity = service_identity;
    } else {
        module.interfaces.services.push(ServiceDeclaration {
            id: service_id,
            identity: service_identity,
            parents: Vec::new(),
        });
        module
            .interfaces
            .services
            .sort_unstable_by_key(|row| row.id);
    }

    let exact_nominal = |digest: &[u8; 32], declaration: &str| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, digest),
                atom(Label::Path, declaration),
            ],
        )
    };
    let signature_nominal = |declaration| {
        compound(
            NameForm::Nominal,
            [bare(OwnerForm::Toolchain), atom(Label::Path, declaration)],
        )
    };
    let integer = numerics::integer_carrier::FixedInteger::signed(32).to_string();
    let argument = compound(TypeForm::Named, [atom(Label::Name, &integer)]);
    let parameter = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(NameForm::CompilerType, [atom(Label::Atom, &integer)]),
        )],
    );
    let result_type = compound(
        TypeForm::Named,
        [atom(Label::Name, &signature_nominal("Never"))],
    );
    let parameters = compound(
        CoordinateTag::Parameter,
        [
            atom(CoordinateTag::Mutable, "no"),
            atom(CoordinateTag::Const, "no"),
            argument,
        ],
    );
    let callable = |declaration| {
        compound(
            CoordinateTag::NamedCallable,
            [
                atom(CoordinateTag::Path, &signature_nominal(declaration)),
                atom(CoordinateTag::Parameters, &parameters),
                atom(CoordinateTag::ResultDispatch, ""),
            ],
        )
    };
    let primitive_name = "ProcessExitPrimitive";
    let requirement_name = "ProcessExit";
    let requirement_member_name = "ProcessExit::exit_process";
    let primitive_callable_text = callable(primitive_name);
    let requirement_callable_text = callable(requirement_member_name);
    let primitive_owner_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT_NATIVE,
        primitive_name,
    ));
    let primitive_entry_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT_NATIVE,
        "ProcessExitPrimitive::entry",
    ));
    let primitive_semantic_id = identities.intern(&format!(
        "toolchain::{}",
        callable_declaration_path(primitive_name, &primitive_callable_text)
    ));
    let primitive_callable_id = identities.intern(&primitive_callable_text);
    let requirement_owner_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT,
        requirement_name,
    ));
    let requirement_member_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT,
        requirement_member_name,
    ));
    let requirement_semantic_id = identities.intern(&format!(
        "toolchain::{}",
        callable_declaration_path(requirement_member_name, &requirement_callable_text)
    ));
    let requirement_callable_id = identities.intern(&requirement_callable_text);
    let parameter_id = identities.intern(&parameter);
    let result_id = identities.intern(&result_type);

    {
        let canonical = &mut module.interfaces.boundary_machines[canonical_index];
        canonical.owner = NominalDeclarationIdentity::new(requirement_owner_id);
        canonical.identity = requirement_callable_id;
        canonical.owning_service = Some(service_id);
        canonical.attachment = None;
        canonical.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        canonical.unconditional_termination = true;
        canonical.fixed_service_reach = vec![service_id];
        canonical.published_service_ceiling = vec![service_id];
        canonical.published_synchronous_entries.clear();
        canonical.crash_routes.clear();
        if let Some(declaration) = canonical.declaration.as_mut() {
            declaration.execution = CheckedBoundaryExecution::Provider;
            declaration.source.machine = NominalDeclarationIdentity::new(requirement_owner_id);
            declaration.source.state = NominalDeclarationIdentity::new(requirement_member_id);
            declaration.source.semantic_declaration = requirement_semantic_id;
            declaration.source.callable = requirement_callable_id;
            declaration.source.parameter_types = vec![parameter_id];
            declaration.source.result_type = result_id;
            declaration.source.published_may_suspend = false;
            declaration.source.published_may_block = false;
        }
    }
    let canonical_result = module.interfaces.boundary_machines[canonical_index]
        .result
        .clone();
    {
        let primitive = &mut module.interfaces.boundary_machines[primitive_index];
        primitive.owner = NominalDeclarationIdentity::new(primitive_owner_id);
        primitive.identity = primitive_callable_id;
        primitive.owning_service = None;
        primitive.attachment = None;
        primitive.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        primitive.unconditional_termination = true;
        primitive.result = canonical_result;
        primitive.fixed_service_reach = vec![service_id];
        primitive.published_service_ceiling = vec![service_id];
        primitive.published_synchronous_entries.clear();
        primitive.crash_routes.clear();
        if let Some(declaration) = primitive.declaration.as_mut() {
            declaration.execution = CheckedBoundaryExecution::HostedPrimitive {
                operation: language_core::sealed_intrinsics::HostedOperation::ProcessExit,
                requirement: canonical_id,
            };
            declaration.source.machine = NominalDeclarationIdentity::new(primitive_owner_id);
            declaration.source.state = NominalDeclarationIdentity::new(primitive_entry_id);
            declaration.source.semantic_declaration = primitive_semantic_id;
            declaration.source.callable = primitive_callable_id;
            declaration.source.parameter_types = vec![parameter_id];
            declaration.source.result_type = result_id;
            declaration.source.published_may_suspend = false;
            declaration.source.published_may_block = false;
        }
    }
    for envelope_entry in module
        .execution
        .callables
        .boundary_envelopes
        .iter_mut()
        .flatten()
    {
        if envelope_entry.boundary == primitive_id || envelope_entry.boundary == canonical_id {
            envelope_entry.envelope.service_reach = vec![service_id];
            envelope_entry.envelope.invocations.clear();
            envelope_entry.envelope.suspends = false;
            envelope_entry.envelope.blocks = false;
            envelope_entry.envelope.termination = TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }
}

pub(in crate::side_table_lowering) fn prepare_callback_plans(
    context: &context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
) -> std::collections::VecDeque<CallbackPlan> {
    use syntax_trees::item::TypeParameterKind;
    context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let arguments = context.plan_type_args(plan);
            if arguments.is_empty() {
                return None;
            }
            let declaration = context.machine_decl(plan.source)?;
            let parameters = context.syntax.items.type_parameters(
                context.effective_machine_type_parameters(Some(plan.source), declaration),
            );
            let arg_offset = arguments.len().saturating_sub(parameters.len());
            let mut selected = Vec::with_capacity(parameters.len());
            for (index, parameter) in parameters.iter().enumerate() {
                match parameter.kind {
                    TypeParameterKind::Type => selected.push(None),
                    TypeParameterKind::Const { .. } => {
                        let callee = context
                            .callback_machine(*arguments.get(arg_offset + index)?, arguments)?;
                        module.machine(callee)?.declaration.as_ref()?;
                        selected.push(Some(callee));
                    }
                    _ => return None,
                }
            }
            if selected.iter().all(Option::is_none) {
                return None;
            }
            let slot = module.machine_position(plan.machine_id)?;
            let machine = &mut module.machines[slot];
            machine.declaration.as_ref()?;
            // Find the exact binder index for each direct callback call: when
            // multiple binders select the same concrete machine (e.g. `Left = safe, Right = safe`
            // in `run_right` calling `Right(v)`), resolve the written callee name in the
            // machine's source body so `run_right` binds binder 1 rather than always binder 0.
            let mut written_binder_order: Vec<u32> = Vec::new();
            if let Some(state) = context.machine_state(plan.source, plan.state_index) {
                fn collect_callback_calls(
                    syntax: &syntax_trees::SyntaxTrees,
                    parameters: &[syntax_trees::item::TypeParameter],
                    expr_handle: syntax_trees::expression::ExpressionHandle,
                    out: &mut Vec<u32>,
                ) {
                    use syntax_trees::expression::ExpressionNode;
                    if !expr_handle.is_valid() {
                        return;
                    }
                    match syntax.expressions.expression(expr_handle) {
                        ExpressionNode::Call(call) => {
                            if !call.receiver.is_valid()
                                && call.callee.is_valid()
                                && let ExpressionNode::Name { members, .. } =
                                    syntax.expressions.expression(call.callee)
                                && let [ident] =
                                    syntax.expressions.identifier_path_members(*members)
                            {
                                let name = ident.as_str(syntax);
                                if let Some(parameter_position) = parameters
                                    .iter()
                                    .position(|parameter| parameter.name.as_str(syntax) == name)
                                {
                                    out.push(parameter_position as u32);
                                }
                            }
                            for &arg in syntax.expressions.expression_handles(call.arguments) {
                                collect_callback_calls(syntax, parameters, arg, out);
                            }
                        }
                        ExpressionNode::Binary(bin) => {
                            collect_callback_calls(syntax, parameters, bin.left, out);
                            collect_callback_calls(syntax, parameters, bin.right, out);
                        }
                        ExpressionNode::Unary(un) => {
                            collect_callback_calls(syntax, parameters, un.operand, out);
                        }
                        ExpressionNode::Block(block) => {
                            for &stmt in syntax.statements.block_statements(block.statements) {
                                collect_callback_calls_stmt(syntax, parameters, stmt, out);
                            }
                            collect_callback_calls(syntax, parameters, block.tail, out);
                        }
                        _ => {}
                    }
                }
                fn collect_callback_calls_stmt(
                    syntax: &syntax_trees::SyntaxTrees,
                    parameters: &[syntax_trees::item::TypeParameter],
                    stmt_handle: syntax_trees::statement::StatementHandle,
                    out: &mut Vec<u32>,
                ) {
                    use syntax_trees::statement::{StatementNode, TransitionGuardNode};
                    match syntax.statements.statement(stmt_handle) {
                        StatementNode::LocalData(local_handle) => {
                            collect_callback_calls(
                                syntax,
                                parameters,
                                syntax.statements.local_data(*local_handle).initial_value,
                                out,
                            );
                        }
                        StatementNode::Assignment(assign) => {
                            collect_callback_calls(syntax, parameters, assign.value, out);
                        }
                        StatementNode::Call(call) => {
                            collect_callback_calls(syntax, parameters, call.expression, out);
                        }
                        StatementNode::Expression(expr) => {
                            collect_callback_calls(syntax, parameters, *expr, out);
                        }
                        StatementNode::Transition(transition_handle) => {
                            let transition = syntax.statements.transition(*transition_handle);
                            if let TransitionGuardNode::When(expr) = transition.guard {
                                collect_callback_calls(syntax, parameters, expr, out);
                            }
                            if let Some(expr) = syntax
                                .statements
                                .transition_target(transition.target)
                                .expression()
                            {
                                collect_callback_calls(syntax, parameters, expr, out);
                            }
                        }
                        StatementNode::Dispatch(dispatch_handle) => {
                            let dispatch = syntax.statements.dispatch(*dispatch_handle);
                            for &subj in syntax.statements.expression_handles(dispatch.subjects) {
                                collect_callback_calls(syntax, parameters, subj, out);
                            }
                            for arm in dispatch.arms.iter() {
                                if let Some(expr) =
                                    syntax.statements.transition_target(arm.target).expression()
                                {
                                    collect_callback_calls(syntax, parameters, expr, out);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                for &stmt in context.syntax.items.statements(state.statements) {
                    collect_callback_calls_stmt(
                        context.syntax,
                        parameters,
                        stmt,
                        &mut written_binder_order,
                    );
                }
            }
            let mut binder_cursor = 0usize;
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    if let Some(callee) = operation.kind.direct_callee()
                        && selected.contains(&Some(callee))
                    {
                        let matched = written_binder_order.get(binder_cursor).copied().filter(
                            |&binder_index| {
                                selected.get(binder_index as usize) == Some(&Some(callee))
                            },
                        );
                        if let Some(binder) = matched {
                            binder_cursor += 1;
                            operation.static_reach_binding = Some(binder);
                        }
                    }
                }
            }
            Some(CallbackPlan {
                owner: *plan,
                parameters: std::sync::Arc::from(selected),
            })
        })
        .collect()
}

pub(in crate::side_table_lowering) fn attach_side_table_closed_reach_applications(
    mut pending: std::collections::VecDeque<CallbackPlan>,
    context: &self::context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Checked<()> {
    use semantic_vocabulary::ServiceId;
    use terminal_psi::{
        CheckedMachineSpecialization, ClosedReachApplication, ClosedReachCall,
        ClosedReachMachineBinding, ClosedReachParameter, ContractDependency,
        NominalDeclarationIdentity, PublishedWriteFrame,
    };

    // Snapshot per-machine metadata needed when constructing callback bindings.
    struct MachineMeta {
        id: MachineId,
        identity: terminal_psi::TerminalIdentityIndex,
        contract: [u8; 32],
        may_suspend: bool,
        may_block: bool,
        crashes: [bool; 2],
        terminates: bool,
        reach: std::sync::Arc<[ServiceId]>,
        writes: PublishedWriteFrame,
    }
    let metas: Vec<MachineMeta> = module
        .machines
        .iter()
        .filter_map(|machine| {
            let decl = machine.declaration.as_ref()?;
            let mut may_trap = false;
            let mut may_abort = false;
            for route in &machine.crash_routes {
                match route.cause {
                    semantic_vocabulary::CrashCause::Trap => may_trap = true,
                    semantic_vocabulary::CrashCause::Abort => may_abort = true,
                }
            }
            Some(MachineMeta {
                id: machine.id,
                identity: decl.semantic_declaration,
                contract: decl.contract,
                may_suspend: decl.published_may_suspend,
                may_block: decl.published_may_block,
                crashes: [may_trap, may_abort],
                terminates: machine.contract.termination
                    == semantic_vocabulary::Termination::Terminates,
                reach: machine.published_service_ceiling.as_slice().into(),
                writes: machine.contract.published_writes.clone(),
            })
        })
        .collect();

    // A forwarded call needs its callee's completed application. Revisit
    // deferred plans while newly attached applications can help; once settled,
    // also attach idle callback specializations (no direct/forwarded calls) so
    // their template commitments remain published and distinguishable.
    let mut remaining = pending.len();
    let mut allow_idle = false;
    while !pending.is_empty() {
        if remaining == 0 {
            if allow_idle {
                break;
            }
            allow_idle = true;
            remaining = pending.len();
        }
        let Some(callback) = pending.pop_front() else {
            break;
        };
        remaining -= 1;
        let plan = callback.owner;
        let parameters = &callback.parameters;
        let Some(machine_decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let mut parameter_kinds: Vec<u8> = Vec::with_capacity(parameters.len());
        let mut telescope = Vec::with_capacity(parameters.len());
        for (index, &selection) in parameters.iter().enumerate() {
            if let Some(selected_id) = selection {
                let bound = context
                    .syntax
                    .items
                    .type_parameters(
                        context.effective_machine_type_parameters(Some(plan.source), machine_decl),
                    )
                    .get(index)
                    .and_then(|parameter| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            parameter.kind
                        else {
                            return None;
                        };
                        declarations::resolve_callback_bound_signature(context, type_reference)
                    });
                let meta = metas
                    .iter()
                    .find(|entry| entry.id == selected_id)
                    .ok_or_else(|| {
                        Unserved::Machine("selected callback lost its declaration")
                            .at_machine(plan.machine_id)
                    })?;
                parameter_kinds.push(3);
                telescope.push(ClosedReachParameter::Machine(ClosedReachMachineBinding {
                    nominal_requirement: None,
                    requirement_parameter_kinds: Vec::new(),
                    requirement_arguments: Vec::new(),
                    upper_bound: None,
                    // Applied and synthesized callback types may have no standalone
                    // source signature. Retain both effects of the exact selection then.
                    upper_bound_may_suspend: bound
                        .map_or(meta.may_suspend, |signature| signature.suspends),
                    upper_bound_may_block: bound
                        .map_or(meta.may_block, |signature| signature.blocks),
                    upper_bound_crashes: [true, true],
                    upper_bound_terminates: false,
                    selected_may_suspend: meta.may_suspend,
                    selected_may_block: meta.may_block,
                    selected_crashes: meta.crashes,
                    selected_terminates: meta.terminates,
                    selected_identity: meta.identity,
                    selected_contract_commitment: meta.contract,
                    selected_reach: meta.reach.to_vec(),
                    selected_writes: meta.writes.clone(),
                    callee: Some(selected_id),
                    schema: None,
                }));
            } else {
                parameter_kinds.push(0);
                telescope.push(ClosedReachParameter::Type {
                    argument: format!("arg_{index}").into(),
                });
            }
        }
        let Some(machine_index) = module.machine_position(plan.machine_id) else {
            continue;
        };

        // Scan machine operations for calls to callback binders and non-callback callees.
        let mut calls: Vec<ClosedReachCall> = Vec::new();
        let mut called_binders: Vec<u32> = Vec::new();
        let mut concrete_services: Vec<ServiceId> = Vec::new();

        for block in &module.machines[machine_index].blocks {
            for operation in &block.operations {
                let Some(callee_id) = operation.kind.direct_callee() else {
                    continue;
                };
                if let Some(binder) = operation.static_reach_binding {
                    calls.push(ClosedReachCall {
                        site: semantic_vocabulary::InvocationSite::Operation(operation.id),
                        binder,
                        application: None,
                    });
                    if !called_binders.contains(&binder) {
                        called_binders.push(binder);
                    }
                } else if callee_id != plan.machine_id
                    && let Some(meta) = metas.iter().find(|entry| entry.id == callee_id)
                {
                    for &service_id in meta.reach.iter() {
                        if !concrete_services.contains(&service_id) {
                            concrete_services.push(service_id);
                        }
                    }
                }
            }
        }
        let mut forwarded_calls = Vec::new();
        for invocation in module.machines[machine_index].module_invocations() {
            if invocation.static_reach_binding.is_some() {
                continue;
            }
            let callee = invocation.inputs.callee;
            let Some(application) = module
                .machine(callee)
                .and_then(|callee| callee.closed_reach_application.as_ref())
            else {
                continue;
            };
            let mut bindings = Vec::new();
            let Some(target) = context
                .machine_plan(callee)
                .and_then(|candidate| candidate.spec_id)
                .and_then(|spec| context.prepared.specialization(spec))
            else {
                continue;
            };
            let Some(caller) = plan
                .spec_id
                .and_then(|spec| context.prepared.specialization(spec))
            else {
                continue;
            };
            let caller_slots = caller.type_args.as_usize_range();
            let target_slots = target.type_args.as_usize_range();
            let mut callee_binders: Vec<u32> = application.reach_dependency.parameters.clone();
            callee_binders.extend_from_slice(&application.suspension_dependency.parameters);
            callee_binders.extend_from_slice(&application.blocking_dependency.parameters);
            callee_binders.extend_from_slice(&application.crash_dependencies[0].parameters);
            callee_binders.extend_from_slice(&application.crash_dependencies[1].parameters);
            callee_binders.extend_from_slice(&application.termination_dependency.parameters);
            callee_binders.sort_unstable();
            callee_binders.dedup();
            for binder in callee_binders {
                let Some(ClosedReachParameter::Machine(selection)) = application.parameter(binder)
                else {
                    continue;
                };
                // Equal selected machines do not imply that the caller forwarded its binder.
                let Some(destination) = target_slots
                    .end
                    .checked_sub(application.telescope.len())
                    .and_then(|first| first.checked_add(binder as usize))
                else {
                    continue;
                };
                let Some(first) = caller_slots.end.checked_sub(parameters.len()) else {
                    continue;
                };
                let in_reach = application
                    .reach_dependency
                    .parameters
                    .binary_search(&binder)
                    .is_ok();
                for (owner, selected) in parameters.iter().enumerate() {
                    if selected.is_some()
                        && *selected == selection.callee
                        && context
                            .callback_dependencies
                            .forwarded_slot(first + owner, destination)
                    {
                        bindings.push((binder, owner as u32));
                        if in_reach {
                            called_binders.push(owner as u32);
                        }
                        break;
                    }
                }
            }
            if !bindings.is_empty() {
                bindings.sort_unstable_by_key(|&(callee_binder, _)| callee_binder);
                bindings.dedup_by_key(|&mut (callee_binder, _)| callee_binder);
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_calls.push(terminal_psi::ClosedForwardedCall {
                    site,
                    callee,
                    bindings,
                });
            }
        }
        forwarded_calls.sort_unstable_by_key(|call| call.site);

        let mut forwarded_boundary_calls = Vec::new();
        for invocation in module.machines[machine_index].boundary_invocations() {
            let Some(boundary) = module.boundary_machine(invocation.boundary) else {
                continue;
            };
            let Some(checked) = boundary.declaration.as_ref() else {
                continue;
            };
            let Some(deps) = checked.operational_dependencies.as_deref() else {
                continue;
            };
            let mut delegated_args: Vec<u32> = deps
                .iter()
                .flat_map(|dep| dep.parameters.iter().copied())
                .collect();
            delegated_args.sort_unstable();
            delegated_args.dedup();
            let mut bindings = Vec::new();
            for boundary_arg in delegated_args {
                let Some(terminal_psi::ClosedReachArgument::Machine {
                    identity: target_identity,
                    contract_commitment: target_commitment,
                }) = checked.method_arguments.get(boundary_arg as usize)
                else {
                    continue;
                };
                if let Some((owner, _)) = parameters.iter().enumerate().find(|(_, selected)| {
                    selected.is_some_and(|selected_id| {
                        metas.iter().any(|meta| {
                            meta.id == selected_id
                                && meta.identity == *target_identity
                                && meta.contract == *target_commitment
                        })
                    })
                }) {
                    bindings.push((boundary_arg, owner as u32));
                }
            }
            if !bindings.is_empty() {
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_boundary_calls.push(terminal_psi::ClosedForwardedBoundaryCall {
                    site,
                    boundary: invocation.boundary,
                    bindings,
                });
            }
        }
        forwarded_boundary_calls.sort_unstable_by_key(|call| call.site);

        if calls.is_empty()
            && forwarded_calls.is_empty()
            && forwarded_boundary_calls.is_empty()
            && !allow_idle
        {
            pending.push_back(callback);
            continue;
        }
        called_binders.sort_unstable();
        called_binders.dedup();
        concrete_services.sort_unstable();
        concrete_services.dedup();

        // Ensure machine published_service_ceiling equals concrete U selected_reach(called_binders).
        let mut total_reach = concrete_services.clone();
        for &binder in &called_binders {
            if let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize) {
                for &service_id in &binding.selected_reach {
                    if !total_reach.contains(&service_id) {
                        total_reach.push(service_id);
                    }
                }
            }
        }
        total_reach.sort_unstable();
        total_reach.dedup();

        let existing_ceiling = &module.machines[machine_index].published_service_ceiling;
        if total_reach
            .iter()
            .any(|service| !existing_ceiling.contains(service))
        {
            // Preserve the original call for the checker's reach diagnostic.
            for block in &mut module.machines[machine_index].blocks {
                for operation in &mut block.operations {
                    operation.static_reach_binding = None;
                }
            }
            continue;
        }
        // The published ceiling also includes declared services and direct
        // boundary calls. A quiet callback cannot narrow that contract.
        concrete_services.extend(
            existing_ceiling
                .iter()
                .copied()
                .filter(|service| total_reach.binary_search(service).is_err()),
        );
        concrete_services.sort_unstable();

        let machine_name = machine_decl.name.as_str(context.syntax);
        let template_identity = identities.intern(&format!("template::{machine_name}"));
        let template_entry_id = identities.intern(machine_name);
        let template_callable = identities.intern(&format!("callable::{machine_name}"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let base_commitment = decl.contract;
        let invalid_dependency = |detail| {
            terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::ForeignIdentity,
                machine.id.into(),
                detail,
            )
        };
        let [
            suspension_dependency,
            blocking_dependency,
            trap,
            abort,
            termination_dependency,
        ] = terminal_semantics::calls::operational_dependencies::direct_with_forwarded(
            module,
            machine,
            &forwarded_calls,
            &forwarded_boundary_calls,
            |position| telescope.get(position as usize),
        )
        .map_err(invalid_dependency)?;
        let crash_dependencies = [trap, abort];
        let write_frame_dependency = terminal_semantics::closed_reach::body_write_dependency(
            module,
            machine,
            &forwarded_calls,
        )
        .map_err(invalid_dependency)?;

        let service_identities: Vec<(ServiceId, String)> = module
            .interfaces
            .services
            .iter()
            .filter_map(|svc| {
                identities
                    .text(svc.identity)
                    .map(|text| (svc.id, text.to_owned()))
            })
            .collect();
        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |svc_id| {
                service_identities
                    .iter()
                    .find(|(id, _)| *id == svc_id)
                    .map(|(_, text)| text.as_str())
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        // Perturb the template commitment by `machine_id` and set the low bit of the last byte
        // so the specialization commitment is guaranteed non-zero and distinct per instance.
        let mut specialization_commitment = template_commitment;
        let raw_id = plan.machine_id.get().to_le_bytes();
        for byte_index in 0..8 {
            specialization_commitment[byte_index] ^= raw_id[byte_index];
        }
        specialization_commitment[31] |= 0x01;

        if let Some(decl) = module.machines[machine_index].declaration.as_mut() {
            decl.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application = Some(ClosedReachApplication {
            template_identity,
            template_base_commitment: base_commitment,
            template_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
            specialization_commitment,
            parameter_kinds,
            telescope,
            capture: None,
            reach_dependency: ContractDependency {
                concrete: concrete_services,
                parameters: called_binders,
            },
            calls,
            forwarded_calls,
            forwarded_boundary_calls,
        });
        if !allow_idle {
            remaining = pending.len();
        }
    }
    Ok(())
}

// Bodies and contracts observe the same selected place. A type argument
// belongs to the layout query handled by preparation, never to a location.
pub(in crate::side_table_lowering) fn storage_location_operand(
    context: &context::SideTableContext<'_>,
    handle: syntax_trees::expression::ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<(
    terminal_psi::StorageLocationQuery,
    syntax_trees::expression::ExpressionHandle,
)> {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use symbol_resolved_trees::side_table::{CallRouteKind, IntrinsicDeclaration};
    use syntax_trees::expression::ExpressionNode;
    use terminal_psi::StorageLocationQuery;

    let syntax = context.syntax;
    let [operand] = syntax.expressions.expression_handles(call.arguments) else {
        return None;
    };
    if call.receiver.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || (call.callee.is_valid()
            && matches!(
                syntax.expressions.expression(call.callee),
                ExpressionNode::Name {
                    application: Some(_),
                    ..
                }
            ))
    {
        return None;
    }
    let query = match context
        .resolved
        .call_route_for_expression(context.dense_index, handle)
        .map(|route| route.kind)
    {
        Some(CallRouteKind::DataLayout(DataLayoutQueryKind::Alignment)) => {
            StorageLocationQuery::Alignment
        }
        _ => {
            let symbol = context.effective_expression_symbol(None, handle)?;
            if context.resolved.intrinsic(symbol.raw()) != Some(IntrinsicDeclaration::Address) {
                return None;
            }
            StorageLocationQuery::Address
        }
    };
    Some((query, *operand))
}

/// Marker schemas have no methods. Bind them to the exact Core file authenticated
/// at admission so a locally declared service cannot inherit its permissions.
pub(in crate::side_table_lowering) fn core_marker_revision(
    sources: &source_symbol_table::source_inputs::SourceMap,
    source: source_text::SourceId,
    name: &str,
) -> Option<&'static [u8; 32]> {
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};

    let file = sources.bundled_core_file(source)?;
    if file == language_core::bundled_files::BundledFile::CoreProgramLaunch
        && name == "ProgramLaunch"
    {
        return file.core_revision_digest();
    }
    match CoreVocabularyCatalog::classify_bundled(file, name)? {
        CoreVocabulary::UnsafeService
        | CoreVocabulary::UnsafeAtom(_)
        | CoreVocabulary::FilesystemService(_)
        | CoreVocabulary::NetworkService(_)
        | CoreVocabulary::StandardInputService
        | CoreVocabulary::StandardOutputService
        | CoreVocabulary::StandardErrorService
        | CoreVocabulary::ProcessArgumentsService
        | CoreVocabulary::ProcessExitService
        | CoreVocabulary::WaitWakeService
        | CoreVocabulary::MachineControlService
        | CoreVocabulary::PortIoService
        | CoreVocabulary::InterruptControlService
        | CoreVocabulary::InterruptEntryService
        | CoreVocabulary::RootMemoryAccessService => file.core_revision_digest(),
        _ => None,
    }
}

pub(in crate::side_table_lowering) fn attach_static_callback_conformance_questions(
    callback_plans: &std::collections::VecDeque<CallbackPlan>,
    context: &self::context::SideTableContext<'_>,
    elaboration: &mut terminal_check_tables::program::Elaboration,
) {
    use syntax_trees::item::{Item, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

    for plan in callback_plans {
        let Some(declaration) = context.machine_decl(plan.owner.source) else {
            continue;
        };
        let type_parameters = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        for (index, maybe_callee) in plan.parameters.iter().enumerate() {
            let Some(callee) = *maybe_callee else {
                continue;
            };
            let Some(param) = type_parameters.get(index) else {
                continue;
            };
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(sig_handle) = (match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                TypeReferenceNode::Callable { signature } => Some(*signature),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::TypeAlias(alias) => {
                            let target_ref = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            match context.syntax.type_references.type_reference(target_ref) {
                                TypeReferenceNode::Callable { signature } => Some(*signature),
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
                _ => None,
            }) else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(sig_handle);
            // Only emit when the binder's callable signature has no authored requires/ensures
            // clauses so we never omit premises that the binder actually provides.
            if !state_signature.contracts.is_empty() {
                continue;
            }
            let Some(callee_machine) = elaboration.module.machine(callee) else {
                continue;
            };
            let service_reach = if state_signature
                .service_reach_keyword_source_spans
                .is_empty()
                || !state_signature.service_reaches.is_empty()
            {
                terminal_check_tables::contracts::StaticServiceCeiling::Open
            } else {
                terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new())
            };
            let service_reach_restricted =
                matches!(
                    service_reach,
                    terminal_check_tables::contracts::StaticServiceCeiling::Closed(_)
                ) && !callee_machine.published_service_ceiling.is_empty();
            if callee_machine.blocks.is_empty()
                || (callee_machine.contract.requires.is_empty()
                    && callee_machine.contract.crash_routes.is_empty()
                    && !service_reach_restricted)
            {
                continue;
            }
            if service_reach_restricted {
                elaboration.callback_bound_violations.push((
                    plan.owner.machine_id,
                    Some(declaration.name.source_span()),
                    Box::from(
                        "implementation exceeds the static requirement's authored service ceiling",
                    ),
                ));
            }
            let already_queued = elaboration.static_conformances.iter().any(|question| {
                question.provider.is_none()
                    && question.implementation
                        == terminal_check_tables::contracts::StaticImplementation::Machine(callee)
            });
            if already_queued {
                continue;
            }
            let mut proof = callee_machine.contract.clone();
            proof.requires.clear();
            proof.source_checked_requires.clear();
            proof.membership_requires.clear();
            proof.ensures.clear();
            proof.outcome_specific_ensures.clear();
            proof.membership_ensures.clear();
            proof.crash_routes.clear();
            proof.declared_crash_routes = Some(Vec::new());
            let required = terminal_check_tables::contracts::CallableHeader {
                parameter_order: callee_machine.parameter_order.clone(),
                scalar_parameters: callee_machine.parameters.clone(),
                structural_parameters: callee_machine.structural_parameters.clone(),
                result: callee_machine.result.clone(),
                proof,
                crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
            };
            let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
                service_reach,
                invocations: Vec::new(),
                suspends: state_signature.suspends,
                blocks: state_signature.blocks,
                termination: if state_signature.terminates_guarantee {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                },
            };
            let param_name = param.name.as_str(context.syntax);
            let owner_name = declaration.name.as_str(context.syntax);
            let declaration_handle = symbols::SymbolHandle::from_parts(callee.get() as u32, 1);
            let req_handle = symbols::SymbolHandle::from_parts((index as u32) + 1, 1);
            elaboration.static_conformances.push(
                terminal_check_tables::contracts::StaticConformanceQuestion {
                    declaration: declaration_handle,
                    requirement: req_handle,
                    application: format!("{owner_name}::{param_name}").into_boxed_str(),
                    implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                        callee,
                    ),
                    captured_scalars: Vec::new(),
                    required,
                    envelope,
                    provider: None,
                },
            );
        }
    }

    // Also check provider specializations for specialized generic boundary methods
    // (`plan.synthetic_spec.is_some()`), which are not tracked in `callback_plans` because
    // they carry synthetic specs rather than Stage 04 `SpecId`s.
    for plan in &context.machine_plans {
        if plan.state_index != 0 || plan.synthetic_spec.is_none() {
            continue;
        }
        let arguments = context.plan_type_args(plan);
        let Some(declaration) = context.machine_decl(plan.source) else {
            continue;
        };
        let type_parameters = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        for (index, param) in type_parameters.iter().enumerate() {
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(&raw_arg) = arguments.get(index) else {
                continue;
            };
            let Some(callee) = context.callback_machine(raw_arg, arguments) else {
                continue;
            };
            let Some(sig_handle) = (match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                TypeReferenceNode::Callable { signature } => Some(*signature),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::TypeAlias(alias) => {
                            let target_ref = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            match context.syntax.type_references.type_reference(target_ref) {
                                TypeReferenceNode::Callable { signature } => Some(*signature),
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
                _ => None,
            }) else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(sig_handle);
            if !state_signature.contracts.is_empty() {
                continue;
            }
            let Some(callee_machine) = elaboration.module.machine(callee) else {
                continue;
            };
            let service_reach = if state_signature
                .service_reach_keyword_source_spans
                .is_empty()
                || !state_signature.service_reaches.is_empty()
            {
                terminal_check_tables::contracts::StaticServiceCeiling::Open
            } else {
                terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new())
            };
            let service_reach_restricted =
                matches!(
                    service_reach,
                    terminal_check_tables::contracts::StaticServiceCeiling::Closed(_)
                ) && !callee_machine.published_service_ceiling.is_empty();
            if service_reach_restricted {
                elaboration.callback_bound_violations.push((
                    plan.machine_id,
                    Some(declaration.name.source_span()),
                    Box::from(
                        "implementation exceeds the static requirement's authored service ceiling",
                    ),
                ));
            }
        }
    }

    // Polymorphic callback binders (`const V: Visitor` where `Visitor = machine<T>`) pass an
    // unspecialized machine symbol (`encode_spec_symbol`) whose specializations are discovered
    // inside the generic machine body. Check each lowered specialization against the binder.
    for owner_plan in &context.machine_plans {
        if owner_plan.state_index != 0 {
            continue;
        }
        let Some(spec_id) = owner_plan.spec_id else {
            continue;
        };
        let Some(declaration) = context.machine_decl(owner_plan.source) else {
            continue;
        };
        let type_parameters = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        let spec_arguments = context.prepared.specialization_type_args(spec_id);
        for (index, (param, &raw_arg)) in type_parameters
            .iter()
            .zip(spec_arguments.iter())
            .enumerate()
        {
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(poly_sym) = prepared_source::side_table::decode_spec_symbol(raw_arg) else {
                continue;
            };
            let Some(sig_handle) = (match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                TypeReferenceNode::Callable { signature } => Some(*signature),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::TypeAlias(alias) => {
                            let target_ref = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            match context.syntax.type_references.type_reference(target_ref) {
                                TypeReferenceNode::Callable { signature } => Some(*signature),
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
                _ => None,
            }) else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(sig_handle);
            if !state_signature.contracts.is_empty() {
                continue;
            }
            // A direct call elsewhere can specialize the same visitor with
            // different premises. Other binders retain the full check.
            let selected =
                context
                    .prepared
                    .record_visitors
                    .iter()
                    .filter_map(|&(visit, visitor)| {
                        (visit == spec_id
                            && context
                                .prepared
                                .specialization(visitor)?
                                .declaration_symbol_id
                                == poly_sym)
                            .then_some(visitor)
                    });
            let has_selection = selected.clone().next().is_some();
            for target_plan in &context.machine_plans {
                if target_plan.state_index != 0 {
                    continue;
                }
                let matches_sym = target_plan
                    .spec_id
                    .and_then(|sid| context.prepared.specialization(sid))
                    .is_some_and(|entry| entry.declaration_symbol_id == poly_sym);
                if !matches_sym
                    || (has_selection
                        && !selected
                            .clone()
                            .any(|visitor| Some(visitor) == target_plan.spec_id))
                {
                    continue;
                }
                let callee = target_plan.machine_id;
                let Some(callee_machine) = elaboration.module.machine(callee) else {
                    continue;
                };
                let service_reach = if state_signature
                    .service_reach_keyword_source_spans
                    .is_empty()
                    || !state_signature.service_reaches.is_empty()
                {
                    terminal_check_tables::contracts::StaticServiceCeiling::Open
                } else {
                    terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new())
                };
                let service_reach_restricted =
                    matches!(
                        service_reach,
                        terminal_check_tables::contracts::StaticServiceCeiling::Closed(_)
                    ) && !callee_machine.published_service_ceiling.is_empty();
                if callee_machine.blocks.is_empty()
                    || (callee_machine.contract.requires.is_empty()
                        && callee_machine.contract.crash_routes.is_empty()
                        && !service_reach_restricted)
                {
                    continue;
                }
                if service_reach_restricted {
                    elaboration.callback_bound_violations.push((
                        owner_plan.machine_id,
                        Some(declaration.name.source_span()),
                        Box::from(
                            "implementation exceeds the static requirement's authored service ceiling",
                        ),
                    ));
                }
                let already_queued = elaboration.static_conformances.iter().any(|question| {
                    question.provider.is_none()
                        && question.implementation
                            == terminal_check_tables::contracts::StaticImplementation::Machine(
                                callee,
                            )
                });
                if already_queued {
                    continue;
                }
                let mut proof = callee_machine.contract.clone();
                proof.requires.clear();
                proof.source_checked_requires.clear();
                proof.membership_requires.clear();
                proof.ensures.clear();
                proof.outcome_specific_ensures.clear();
                proof.membership_ensures.clear();
                proof.crash_routes.clear();
                proof.declared_crash_routes = Some(Vec::new());
                let required = terminal_check_tables::contracts::CallableHeader {
                    parameter_order: callee_machine.parameter_order.clone(),
                    scalar_parameters: callee_machine.parameters.clone(),
                    structural_parameters: callee_machine.structural_parameters.clone(),
                    result: callee_machine.result.clone(),
                    proof,
                    crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
                };
                let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
                    service_reach,
                    invocations: Vec::new(),
                    suspends: state_signature.suspends,
                    blocks: state_signature.blocks,
                    termination: if state_signature.terminates_guarantee {
                        terminal_psi::TerminalCallableTermination::Terminates {
                            premises: Vec::new(),
                        }
                    } else {
                        terminal_psi::TerminalCallableTermination::NotGuaranteed
                    },
                };
                let param_name = param.name.as_str(context.syntax);
                let owner_name = declaration.name.as_str(context.syntax);
                let declaration_handle = symbols::SymbolHandle::from_parts(callee.get() as u32, 1);
                let req_handle = symbols::SymbolHandle::from_parts((index as u32) + 1, 1);
                elaboration.static_conformances.push(
                    terminal_check_tables::contracts::StaticConformanceQuestion {
                        declaration: declaration_handle,
                        requirement: req_handle,
                        application: format!("{owner_name}::{param_name}").into_boxed_str(),
                        implementation:
                            terminal_check_tables::contracts::StaticImplementation::Machine(callee),
                        captured_scalars: Vec::new(),
                        required,
                        envelope,
                        provider: None,
                    },
                );
            }
        }
    }
}

pub(in crate::side_table_lowering) fn attach_boundary_slot_specialization_identities(
    context: &self::context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    use semantic_vocabulary::ServiceId;
    use syntax_trees::item::Item;
    use terminal_psi::{
        CheckedMachineSpecialization, ClosedReachApplication, ClosedReachParameter,
        ContractDependency, NominalDeclarationIdentity,
    };

    for plan in &context.machine_plans {
        if plan.state_index != 0 {
            continue;
        }
        let Some(spec_id) = plan.spec_id else {
            continue;
        };
        let spec_arguments = context.prepared.specialization_type_args(spec_id);
        if spec_arguments.is_empty() {
            continue;
        }
        let has_boundary_slot_argument = spec_arguments.iter().any(|&raw_arg| {
            prepared_source::side_table::decode_spec_symbol(raw_arg)
                .and_then(|sym| context.item_for_symbol(sym))
                .is_some_and(|item| {
                    matches!(
                        context.syntax.items.item(item),
                        Item::Trait(trait_def) if trait_def.is_boundary
                    )
                })
        });
        if !has_boundary_slot_argument {
            continue;
        }
        let Some(machine_index) = module.machine_position(plan.machine_id) else {
            continue;
        };
        if module.machines[machine_index]
            .declaration
            .as_ref()
            .is_none_or(|decl| decl.specialization.is_some())
            || module.machines[machine_index]
                .closed_reach_application
                .is_some()
        {
            continue;
        }
        let Some(machine_decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let template_name = machine_decl.name.as_str(context.syntax);
        let template_identity = identities.intern(template_name);
        let template_entry_id = identities.intern(&format!("{template_name}::entry"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let template_callable = decl.callable;
        let Some(callable_text) = identities.text(template_callable).map(str::to_owned) else {
            continue;
        };

        let type_parameters = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        let mut parameter_kinds = Vec::with_capacity(type_parameters.len());
        let mut telescope: Vec<ClosedReachParameter> = Vec::with_capacity(type_parameters.len());
        let Ok(mut app_commitment) =
            application_identity::conformance_identity::MachineApplicationCommitment::new(
                &callable_text,
            )
        else {
            continue;
        };
        let mut built_ok = true;
        for (param, &raw_arg) in type_parameters.iter().zip(spec_arguments.iter()) {
            match param.kind {
                syntax_trees::item::TypeParameterKind::Type => {
                    let argument_text =
                        if let Some(ty) = typed_trees::side_table::TypeId::new(raw_arg) {
                            if let Some(name) = context.typed.type_pool.scalar_name(ty) {
                                name.to_owned()
                            } else if let Some(row) = context.typed.type_pool.row(ty)
                                && row.kind == typed_trees::side_table::TypeKind::Data
                                && let Some(item) = context.item_for_symbol(row.data_first)
                                && let Item::Data(data_def) = context.syntax.items.item(item)
                            {
                                data_def.name.as_str(context.syntax).to_owned()
                            } else {
                                format!("type#{raw_arg}")
                            }
                        } else {
                            format!("type#{raw_arg}")
                        };
                    if app_commitment.type_argument(&argument_text).is_err() {
                        built_ok = false;
                        break;
                    }
                    parameter_kinds.push(0u8);
                    telescope.push(ClosedReachParameter::Type {
                        argument: argument_text.into(),
                    });
                }
                syntax_trees::item::TypeParameterKind::Const { .. } => {
                    let argument_name = if let Some(sym) =
                        prepared_source::side_table::decode_spec_symbol(raw_arg)
                        && let Some(item) = context.item_for_symbol(sym)
                        && let Item::Trait(trait_def) = context.syntax.items.item(item)
                    {
                        format!("boundary_trait::{}", trait_def.name.as_str(context.syntax))
                    } else {
                        format!("const#{raw_arg}")
                    };
                    let Some(const_value) =
                        application_identity::const_value::CanonicalConstValue::from_decoded(
                            &application_identity::const_value::DecodedCanonicalConstValue::Record {
                                type_name: argument_name.as_str().into(),
                                fields: Vec::new(),
                            },
                            argument_name,
                        )
                    else {
                        built_ok = false;
                        break;
                    };
                    if app_commitment.const_argument(&const_value).is_err() {
                        built_ok = false;
                        break;
                    }
                    parameter_kinds.push(1u8);
                    telescope.push(ClosedReachParameter::Const {
                        argument: const_value,
                    });
                }
                _ => {
                    built_ok = false;
                    break;
                }
            }
        }
        if !built_ok || telescope.len() != type_parameters.len() {
            continue;
        }
        let specialization_commitment = app_commitment.finish();

        let mut base_hasher = wire::crypto::blake3::Hasher::new();
        base_hasher.update(b"omega.boundary_slot_template.v1\0");
        base_hasher.update(template_name.as_bytes());
        let mut base_commitment: [u8; 32] = *base_hasher.finalize().as_bytes();
        base_commitment[31] |= 0x01;

        let published_may_suspend = decl.published_may_suspend;
        let published_may_block = decl.published_may_block;
        let published_crashes =
            terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
        let published_may_diverge =
            machine.contract.termination != semantic_vocabulary::Termination::Terminates;
        let concrete_services = machine.published_service_ceiling.clone();
        let suspension_dependency = ContractDependency {
            concrete: published_may_suspend,
            parameters: Vec::new(),
        };
        let blocking_dependency = ContractDependency {
            concrete: published_may_block,
            parameters: Vec::new(),
        };
        let crash_dependencies = [
            ContractDependency {
                concrete: published_crashes[0],
                parameters: Vec::new(),
            },
            ContractDependency {
                concrete: published_crashes[1],
                parameters: Vec::new(),
            },
        ];
        let termination_dependency = ContractDependency {
            concrete: published_may_diverge,
            parameters: Vec::new(),
        };
        let Ok(write_frame_dependency) =
            terminal_semantics::closed_reach::body_write_dependency(module, machine, &[])
        else {
            continue;
        };
        let service_identities: Vec<(ServiceId, String)> = module
            .interfaces
            .services
            .iter()
            .filter_map(|svc| {
                identities
                    .text(svc.identity)
                    .map(|text| (svc.id, text.to_owned()))
            })
            .collect();
        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |svc_id| {
                service_identities
                    .iter()
                    .find(|(id, _)| *id == svc_id)
                    .map(|(_, text)| text.as_str())
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        if let Some(decl_mut) = module.machines[machine_index].declaration.as_mut() {
            decl_mut.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application = Some(ClosedReachApplication {
            template_identity,
            template_base_commitment: base_commitment,
            template_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
            specialization_commitment,
            parameter_kinds,
            telescope,
            capture: None,
            reach_dependency: ContractDependency {
                concrete: concrete_services,
                parameters: Vec::new(),
            },
            calls: Vec::new(),
            forwarded_calls: Vec::new(),
            forwarded_boundary_calls: Vec::new(),
        });
    }
}
