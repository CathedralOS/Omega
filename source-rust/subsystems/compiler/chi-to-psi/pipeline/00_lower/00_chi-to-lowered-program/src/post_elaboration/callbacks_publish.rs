// Hosted process-exit primitive and closed-reach callback plan preparation.

use super::*;

pub(super) fn attach_side_table_hosted_process_exit_primitive(
    detached: &DetachedSideTableContext,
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
    let Some(service_id) = detached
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

pub(super) fn prepare_callback_plans(
    candidates: &[CallbackPlan],
    written_callback_binders: &[(MachineId, std::sync::Arc<[u32]>)],
    module: &mut terminal_psi::TerminalModule,
) -> std::collections::VecDeque<CallbackPlan> {
    candidates
        .iter()
        .filter_map(|candidate| {
            for maybe_callee in candidate.parameters.iter() {
                if let Some(callee) = *maybe_callee {
                    module.machine(callee)?.declaration.as_ref()?;
                }
            }
            let slot = module.machine_position(candidate.owner_machine)?;
            let machine = &mut module.machines[slot];
            machine.declaration.as_ref()?;
            // Find the exact binder index for each direct callback call: when
            // multiple binders select the same concrete machine (e.g. `Left = safe, Right = safe`
            // in `run_right` calling `Right(v)`), use the written callee order pre-extracted
            // before frontend body arenas were released.
            let written_binder_order: &[u32] = written_callback_binders
                .binary_search_by_key(&candidate.owner_machine, |(machine_id, _)| *machine_id)
                .ok()
                .map_or(&[], |index| written_callback_binders[index].1.as_ref());
            let mut binder_cursor = 0usize;
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    if let Some(callee) = operation.kind.direct_callee()
                        && candidate.parameters.contains(&Some(callee))
                    {
                        let matched = written_binder_order.get(binder_cursor).copied().filter(
                            |&binder_index| {
                                candidate.parameters.get(binder_index as usize)
                                    == Some(&Some(callee))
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
                owner_machine: candidate.owner_machine,
                parameters: std::sync::Arc::clone(&candidate.parameters),
            })
        })
        .collect()
}
