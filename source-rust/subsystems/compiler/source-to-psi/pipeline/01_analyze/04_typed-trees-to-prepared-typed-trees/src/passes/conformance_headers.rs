use crate::source_state::{TypedTrees, signature, trait_definition::AppliedTraitScope};

/// Prepare closed requirement headers for a single concrete conformance right
/// after it is synthesized, so static-record operands referencing it during
/// specialization can immediately resolve its applied member signatures.
pub(crate) fn prepare_for_conformance(
    program: &mut TypedTrees,
    symbol: symbols::SymbolHandle,
) -> Result<(), &'static str> {
    let mut requests = Vec::new();
    if let Some(conformance) = program.conformance_by_symbol(symbol)
        && conformance.type_parameters.is_empty()
        && conformance.lifetime_parameters.is_empty()
        && !conformance.rows.is_empty()
        && let Some(root) = AppliedTraitScope::from_conformance(program, conformance)
    {
        let root_keeps_declared = root.keeps_declared_signatures(program);
        if !(root_keeps_declared
            && root.declaration.refines.is_none()
            && root.declaration.requires.is_empty())
        {
            for row in &conformance.rows {
                if root_keeps_declared && row.declaring_trait == root.declaration.symbol {
                    continue;
                }
                let Some(receiver) = root.declaring_scope(program, row.declaring_trait) else {
                    continue;
                };
                if let Some((owner, required)) = program.trait_machine_signature(row.requirement)
                    && owner.symbol == receiver.declaration.symbol
                    && required.type_parameters.is_empty()
                    && !receiver.keeps_declared_signatures(program)
                    && program.require_receiving_trait_operands(&receiver).is_ok()
                    && program
                        .closed_requirement_in_scope(&receiver, required.symbol)
                        .is_none()
                {
                    requests.push((
                        receiver.environment(),
                        receiver.argument_owner,
                        required.symbol,
                    ));
                }
            }
        }
    }
    instantiate_requests(program, requests)
}

/// A concrete conformance supplies its required header even when no
/// source call enters the member. Close the same requirement as an
/// explicit call using the row's declaring (possibly inherited) scope.
pub(crate) fn prepare(
    program: &mut TypedTrees,
    demanded: Option<&crate::source_state::references::DeclarationSelection>,
    original_machines: usize,
    original_conformances: usize,
) -> Result<(), String> {
    let mut requests = Vec::new();
    let mut request = |receiver: AppliedTraitScope<'_>, required: &signature::StateSignature| {
        if !required.type_parameters.is_empty()
            || receiver.keeps_declared_signatures(program)
            || program.require_receiving_trait_operands(&receiver).is_err()
            || program
                .closed_requirement_in_scope(&receiver, required.symbol)
                .is_some()
        {
            return;
        }
        requests.push((
            receiver.environment(),
            receiver.argument_owner,
            required.symbol,
        ));
    };
    let mut roots = Vec::new();
    for (position, conformance) in program.conformances().iter().enumerate() {
        if position < original_conformances
            && demanded.is_some_and(|d| {
                !d.contains(conformance.symbol)
                    && !conformance
                        .rows
                        .iter()
                        .any(|row| d.contains(row.realization_machine))
            })
        {
            continue;
        }
        let Some(root) = AppliedTraitScope::from_conformance(program, conformance) else {
            continue;
        };
        if conformance.type_parameters.is_empty()
            && conformance.lifetime_parameters.is_empty()
            && !conformance.rows.is_empty()
        {
            let root_keeps_declared = root.keeps_declared_signatures(program);
            if !(root_keeps_declared
                && root.declaration.refines.is_none()
                && root.declaration.requires.is_empty())
            {
                for row in &conformance.rows {
                    if root_keeps_declared && row.declaring_trait == root.declaration.symbol {
                        continue;
                    }
                    let Some(receiver) = root.declaring_scope(program, row.declaring_trait) else {
                        continue;
                    };
                    if let Some((owner, required)) =
                        program.trait_machine_signature(row.requirement)
                        && owner.symbol == receiver.declaration.symbol
                    {
                        request(receiver, required);
                    }
                }
            }
        }
        for parameter in program.trait_type_parameters(root.declaration) {
            if let Some(bound) = root.bound_scope(program, parameter.symbol)
                && bound.declaration.refines.is_some()
            {
                roots.push(bound);
            }
        }
    }
    for (position, machine) in program.machines().iter().enumerate() {
        if position < original_machines && demanded.is_some_and(|d| !d.contains(machine.symbol)) {
            continue;
        }
        for edge in program.machine_trait_conformances(machine) {
            if edge.arguments.is_empty() && edge.trait_lifetime_arguments.is_empty() {
                continue;
            }
            if let Some((owner, required)) =
                program.trait_machine_signature(edge.requirement_symbol)
                && owner.symbol == edge.symbol
                && let Some(receiver) =
                    AppliedTraitScope::from_machine_conformance(program, machine, edge)
            {
                request(receiver, required);
            }
        }
        for formal in program.machine_type_parameters(machine) {
            if let crate::source_state::data::TypeParameterKind::Const { type_reference } =
                formal.kind
                && let Some(bound) = program
                    .static_record_schema(type_reference, program.symbols.get(formal.symbol).parent)
                && bound.declaration.refines.is_some()
            {
                roots.push(bound);
            }
        }
    }
    for receipt in program.machine_specializations.iter() {
        for (_, bound) in program.refined_record_arguments(receipt)? {
            roots.push(bound);
        }
    }
    if !roots.is_empty() {
        for bound in &roots {
            bound.try_visit(program, &mut |scope| {
                for required in program.trait_machine_signatures(scope.declaration) {
                    if scope.refines_requirement(program, required)
                        && required.type_parameters.is_empty()
                        && program.require_receiving_trait_operands(scope).is_ok()
                        && program
                            .closed_requirement_in_scope(scope, required.symbol)
                            .is_none()
                    {
                        requests.push((scope.environment(), scope.argument_owner, required.symbol));
                    }
                }
                Ok(())
            })?;
        }
        let signatures = program.applied_callable_signature_requests(roots);
        signatures.apply(program)?;
    }
    instantiate_requests(program, requests).map_err(String::from)
}

fn instantiate_requests(
    program: &mut TypedTrees,
    requests: Vec<(
        crate::source_state::trait_definition::TraitApplicationEnvironment,
        symbols::SymbolHandle,
        symbols::SymbolHandle,
    )>,
) -> Result<(), &'static str> {
    if requests.is_empty() {
        return Ok(());
    }
    for (environment, supplying_owner, required) in requests {
        let receiver = environment
            .scope(program)
            .ok_or("conformance lost its declaring receiver")?;
        if program
            .closed_requirement_in_scope(&receiver, required)
            .is_some()
        {
            continue;
        }
        let name = program
            .trait_machine_signature(required)
            .map(|(_, signature)| signature.name.clone())
            .unwrap_or_else(|| {
                crate::source_state::name::Identifier::generated(program.symbols.name(required))
            });
        let operands = program.materialize_trait_application_arguments(&environment)?;
        let application =
            program
                .expression_table
                .retain_static_machine_application(required, name, &[]);
        let row = program
            .expression_table
            .static_machine_application_mut(application);
        row.lexical_owner = supplying_owner;
        row.binding_declaration = required;
        program
            .expression_table
            .set_static_machine_application_lifetimes(application, required, &[]);
        program.instantiate_requirement_application(
            &environment,
            required,
            &operands,
            application,
        )?;
    }
    Ok(())
}
