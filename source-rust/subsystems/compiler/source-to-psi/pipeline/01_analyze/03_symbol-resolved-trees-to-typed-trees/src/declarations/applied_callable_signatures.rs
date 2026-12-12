//! Close the callable signatures needed by the declarations and refined calls in this typing.

use crate::source_state::{
    TypedTrees,
    references::{ProgramApplicationOccurrences, collect_program_application_occurrences},
    trait_definition::{AppliedTraitScope, TraitApplicationArguments, TraitApplicationEnvironment},
};

pub(crate) fn prepare(program: &mut TypedTrees) -> Result<(), &'static str> {
    let occurrences = collect_program_application_occurrences(program);
    let roots = if occurrences.invocation_applications.is_empty() {
        program.applied_trait_roots_from(occurrences)
    } else {
        let (invocation_scopes, added_types) = refinement_invocation_scopes(program, &occurrences)?;
        // Reuse the occurrence walk when collecting the scopes changed
        // nothing it could have seen; otherwise walk the changed program.
        let mut roots = if added_types {
            program.applied_trait_roots()
        } else {
            program.applied_trait_roots_from(occurrences)
        };
        roots.extend(
            invocation_scopes
                .iter()
                .filter_map(|scope| scope.scope(program)),
        );
        roots
    };
    if roots.is_empty() {
        return Ok(());
    }
    let pending = program.applied_callable_signature_requests(roots);
    pending.apply(program)
}

/// Return the refined scopes and whether forming them added operand types.
fn refinement_invocation_scopes(
    program: &mut TypedTrees,
    occurrences: &ProgramApplicationOccurrences,
) -> Result<(Vec<TraitApplicationEnvironment>, bool), &'static str> {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    if !program
        .traits()
        .iter()
        .any(|declaration| !declaration.refinement_clauses.is_empty())
    {
        return Ok((Vec::new(), false));
    }
    let mut scopes = Vec::new();
    let mut arguments = Vec::new();
    let mut changed = false;
    for &invocation in &occurrences.invocation_applications {
        let (binding_declaration, lexical_owner) = {
            let record = program
                .expression_table
                .static_machine_application(invocation);
            (record.binding_declaration, record.lexical_owner)
        };
        if !binding_declaration.is_valid()
            || program.symbols.get(binding_declaration).kind != symbols::SymbolKind::Machine
        {
            continue;
        }
        let has_refined_bounds =
            program
                .machine_by_symbol(binding_declaration)
                .is_some_and(|machine| {
                    !machine.conformance_bounds.is_empty()
                        && machine.conformance_bounds.iter().any(|bound| {
                            program
                                .trait_definition_by_symbol(bound.trait_symbol)
                                .is_some_and(|declaration| {
                                    !declaration.refinement_clauses.is_empty()
                                })
                        })
                });
        if !has_refined_bounds {
            continue;
        }
        let needs_type_retention = program
            .expression_table
            .static_machine_application_bindings(invocation)
            .iter()
            .any(|binding| {
                matches!(
                    &binding.value,
                    StaticMachineBindingValue::Machine(argument)
                        if !argument.type_reference.is_valid()
                )
            });
        arguments.clear();
        if needs_type_retention {
            let mut bindings = program
                .expression_table
                .static_machine_application_bindings(invocation)
                .to_vec();
            arguments.reserve(bindings.len());
            let mut retained_types = false;
            for binding in &mut bindings {
                let actual = match &mut binding.value {
                    StaticMachineBindingValue::Type(reference)
                    | StaticMachineBindingValue::Const(reference) => *reference,
                    StaticMachineBindingValue::Machine(argument) => {
                        if !argument.type_reference.is_valid() {
                            argument.type_reference = program
                                .static_operand_type_reference_in_scope(argument, lexical_owner)?;
                            retained_types = true;
                        }
                        argument.type_reference
                    }
                    StaticMachineBindingValue::Conformance(argument) => {
                        if !argument.type_reference.is_valid() {
                            return Err(
                                "refinement invocation lost its retained implementation operand",
                            );
                        }
                        argument.type_reference
                    }
                    StaticMachineBindingValue::Proof(_) => {
                        return Err(
                            "internal compiler error: refinement call is missing its recorded logical evidence",
                        );
                    }
                    StaticMachineBindingValue::RuntimeValue { .. } => {
                        return Err(
                            "refinement postcondition invocation has an unresolved value argument",
                        );
                    }
                };
                arguments.push((binding.parameter, actual));
            }
            if retained_types {
                changed = true;
                program
                    .expression_table
                    .set_static_machine_application_bindings(invocation, &bindings);
            }
        } else {
            let bindings = program
                .expression_table
                .static_machine_application_bindings(invocation);
            arguments.reserve(bindings.len());
            for binding in bindings {
                let actual = match &binding.value {
                    StaticMachineBindingValue::Type(reference)
                    | StaticMachineBindingValue::Const(reference) => *reference,
                    StaticMachineBindingValue::Machine(argument) => argument.type_reference,
                    StaticMachineBindingValue::Conformance(argument) => {
                        if !argument.type_reference.is_valid() {
                            return Err(
                                "refinement invocation lost its retained implementation operand",
                            );
                        }
                        argument.type_reference
                    }
                    StaticMachineBindingValue::Proof(_) => {
                        return Err(
                            "internal compiler error: refinement call is missing its recorded logical evidence",
                        );
                    }
                    StaticMachineBindingValue::RuntimeValue { .. } => {
                        return Err(
                            "refinement postcondition invocation has an unresolved value argument",
                        );
                    }
                };
                arguments.push((binding.parameter, actual));
            }
        }
        let lifetimes = program
            .static_application_lifetimes_for_declaration(invocation, binding_declaration)?;
        let Some(machine) = program.machine_by_symbol(binding_declaration) else {
            continue;
        };
        for bound in &machine.conformance_bounds {
            let Some(declaration) = program.trait_definition_by_symbol(bound.trait_symbol) else {
                continue;
            };
            if declaration.refinement_clauses.is_empty() {
                continue;
            }
            let scope = AppliedTraitScope::new(
                program,
                declaration,
                TraitApplicationArguments {
                    lexical_owner: binding_declaration,
                    enclosing_data_applications: &[],
                    arguments: &bound.arguments,
                    lifetimes: &bound.lifetime_arguments,
                },
            )
            .and_then(|scope| {
                scope.under_invocation(
                    program,
                    binding_declaration,
                    lexical_owner,
                    &arguments,
                    &lifetimes,
                )
            })
            .ok_or("refinement invocation lost its complete bound scope")?;
            scopes.push(scope.environment());
        }
    }
    Ok((scopes, changed))
}
