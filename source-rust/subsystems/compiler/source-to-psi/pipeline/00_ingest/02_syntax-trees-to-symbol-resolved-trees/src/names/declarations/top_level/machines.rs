use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use diagnostics::Diagnostic;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::expressions::assign_expression_table_symbols;
use crate::names::lookup::top_level_symbol_for_source;
use crate::names::scopes::{LexicalRequirements, MachineScope};
use crate::names::top_level::{SignatureSymbolTables, TraitParameterSlots, next_child_of_kind};
use crate::names::type_references::{
    SLOT_FLAG_IMPLEMENTATION, SLOT_FLAG_MACHINE_IDENTITY, SLOT_FLAG_PROPOSITION,
    assign_packed_trait_slot_arguments, assign_type_reference_argument_symbols_with_constraints,
    assign_type_reference_symbol_with_locals_and_constraints,
};
use crate::source_resolved::data::TypeParameterKind;
use source_declarations::MachineSupplyMode;

pub(in crate::names) fn assign_machine_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    trait_slots: &TraitParameterSlots,
    machines_start: usize,
) -> Vec<Diagnostic> {
    if machines_start >= program.machines.len() {
        return Vec::new();
    }
    let top_level_requirement_symbols: arena::HandleSet<symbols::Symbol> = program
        .machines
        .iter()
        .filter_map(|machine| {
            matches!(machine.supply_mode, MachineSupplyMode::TopLevelRequirement)
                .then_some(machine.symbol)
        })
        .collect();
    let mut diagnostics = Vec::new();
    program.machines.for_each_mut_from(machines_start, |machine| {
        machine.attached_data_symbol = machine
            .attached_data
            .as_ref()
            .map(|attached| top_level_symbol_for_source(symbols, SymbolKind::Data, attached))
            .unwrap_or_else(SymbolHandle::invalid);
        // Under `no-data-code-attachment` (machines.md, "Static declarations and
        // explicit state"), a data declaration cannot own a machine. Sealed core
        // bodyless compiler primitives (e.g. `Activation::try_claim`,
        // `Nat::Descending`, `X86StaticInterruptScope::run`) and package
        // `::provider_defaults` policy declarations are the only retained
        // exceptions.
        if machine.attached_data_symbol.is_valid()
            && symbols.symbol_source_is_selected(machine.symbol)
        {
            let toolchain_bodyless = !machine.body_is_present
                && symbols
                    .source_file(machine.name.source_span())
                    .is_some_and(|file| file.origin == source_admission::SourceOrigin::Toolchain);
            let provider_defaults = machine.name.as_str().ends_with("::provider_defaults");
            if !toolchain_bodyless && !provider_defaults {
                diagnostics.push(
                    Diagnostic::error(
                        "a data declaration cannot own a machine; declare an ordinary static machine",
                    )
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::DataOwnedMachine)
                    .with_source_span(machine.name.source_span()),
                );
            }
        }
    });
    let attached_machines = crate::names::scopes::attached_machines(program);
    let binder_roles = crate::names::scopes::BinderRoles::of(program, symbols);
    {
        let parameters = &mut program.tables.declarations.data_type_parameters;
        program
            .roots
            .machines
            .for_each_mut_from(machines_start, |machine| {
            let mut children = symbols
                .child_handles(machine.symbol)
                .into_iter()
                .flatten()
                .filter(|symbol| symbols.get(*symbol).kind != SymbolKind::Machine);
            for parameter in parameters.span_mut_or_empty(machine.type_parameters) {
                let kind = match parameter.kind {
                    TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
                    _ => SymbolKind::TypeParameter,
                };
                let declaration = next_child_of_kind(&mut children, symbols, kind);
                if parameter.symbol.is_valid() && parameter.symbol != declaration {
                    diagnostics.push(
                        Diagnostic::error(
                            "internal compiler error: recorded machine binder does not match its declaration",
                        )
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ),
                    );
                } else {
                    parameter.symbol = declaration;
                }
            }
            for bound in &mut machine.conformance_bounds {
                bound.binder =
                    next_child_of_kind(&mut children, symbols, SymbolKind::ConformanceParameter);
            }
        });
    }
    let conformance_scopes = match crate::names::scopes::DeclarationTypeScopes::of(program) {
        Ok(scopes) => scopes,
        Err(errors) => {
            diagnostics.extend(errors);
            return diagnostics;
        }
    };
    let tables = &mut program.tables;
    let type_constraints = &tables.types.constraints;
    let declarations = &mut tables.declarations;
    let expression_table = &mut tables.bodies.expressions;
    let data_type_parameters = &mut declarations.data_type_parameters;
    let data_members = &declarations.data_members;
    let machine_owned_data = &mut declarations.machine_owned_data;
    let machine_trait_conformances = &mut declarations.machine_trait_conformances;
    let machine_state_handles = &declarations.machine_state_handles;
    let machine_states = &mut declarations.machine_states;
    let state_parameters = &mut declarations.state_parameters;
    let child_type_references = &mut declarations.child_type_references;
    let crate::source_resolved::SymbolResolvedRoots {
        data_definitions,
        type_aliases,
        conformances,
        traits,
        machines,
        ..
    } = &mut program.roots;

    machines.for_each_mut_from(machines_start, |machine| {
        let machine_symbol = machine.symbol;
        let mut machine_children = symbols.child_handles(machine_symbol).into_iter().flatten()
            .filter(|symbol| symbols.get(*symbol).kind != SymbolKind::Machine)
            .skip(machine.type_parameters.len() + machine.conformance_bounds.len());

        let mut local_type_parameters = crate::names::scopes::declaration_type_scope(
            data_type_parameters.span_or_empty(machine.type_parameters),
            conformance_scopes.parameters(machine.symbol),
        );

        let owner = data_definitions.by_symbol_with_first_generic(machine.attached_data_symbol);
        if machine.attached_data_application.is_none() {
        machine.attached_data_application = owner
            .and_then(|(_, generic)| generic)
            .and_then(|definition| {
                let arguments = data_type_parameters
                    .span_or_empty(definition.type_parameters)
                    .iter()
                    .filter(|parameter| !matches!(parameter.kind, crate::source_resolved::data::TypeParameterKind::SomeType))
                    .map(|owner_parameter| {
                        let parameter = local_type_parameters
                            .iter()
                            .find(|parameter| {
                                parameter.name.as_str() == owner_parameter.name.as_str()
                                    && parameter.kind == owner_parameter.kind
                            })?;
                        Some(crate::source_resolved::types::TypeReference::Named {
 supplied_operand_owner: Default::default(),
                            symbol: parameter.symbol,
                            name: parameter.name.clone(),
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(crate::source_resolved::types::TypeReference::Generic(
                    crate::source_resolved::types::GenericTypeReference::new(
                        crate::source_resolved::types::GenericTypeReferenceStorage {
                            supplied_operand_owner: Default::default(),
                            base_symbol: definition.symbol,
                            base_name: machine
                                .attached_data
                                .clone()
                                .unwrap_or_else(|| definition.name.clone()),
                            lifetime_arguments: definition.lifetime_parameters.clone(),
                            arguments: child_type_references.insert_many(arguments),
                            ..Default::default()
                        },
                    ),
                ))
            });
        }

        if let Some((owner, _)) = owner
            && !owner.type_parameters.is_empty()
        {
            local_type_parameters = crate::names::scopes::declaration_type_scope(
                &local_type_parameters,
                data_type_parameters.span_or_empty(owner.type_parameters),
            );
        }

        if !machine.conformance_bounds.is_empty() {
            local_type_parameters.extend(crate::names::scopes::evidence_type_parameters(
                &machine.conformance_bounds,
            ));
        }

        SignatureSymbolTables {
            symbols,
            data_type_parameters,
            state_parameters,
            child_type_references,
            type_constraints,
            trait_slots,
        }
        .resolve_type_parameter_kind_symbols(
            machine.type_parameters,
            &mut local_type_parameters,
        );

        let expression_scope = MachineScope {
            attached_machines: &attached_machines,
            binder_roles: &binder_roles,
            symbol: machine_symbol,
            lexical_requirements: LexicalRequirements::none(),
            type_parameters: &local_type_parameters,
            attached_data_symbol: machine.attached_data_symbol,
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            inherited_data_members: None,
            data_definitions,
            type_aliases,
            conformances,
            traits,
            operand_owners: &tables.types.operand_lifetime_owners,
            data_members,
            data_type_parameters,
            data_payload_fields: &declarations.data_payload_fields,
            type_constraints,
        };

        for equation in declarations
            .declared_type_equations
            .span_mut_or_empty(machine.declared_type_equations)
        {
            for reference in [&mut equation.parameter, &mut equation.definition] {
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    reference,
                );
            }
        }

        for owned_data in machine_owned_data.span_mut_or_empty(machine.owned_data) {
            owned_data.symbol =
                next_child_of_kind(&mut machine_children, symbols, SymbolKind::Field);
            assign_type_reference_symbol_with_locals_and_constraints(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                &mut owned_data.type_reference,
            );
            if owned_data.initial_value.is_valid() {
                assign_expression_table_symbols(
                    symbols,
                    &expression_scope,
                    &[],
                    SymbolHandle::invalid(),
                    expression_table,
                    child_type_references,
                    owned_data.initial_value,
                );
            }
        }

        if !machine.trait_default_origin.trait_source.is_empty() {
            machine.trait_default_origin.declaring_trait = top_level_symbol_for_source(
                symbols,
                SymbolKind::Trait,
                &machine.trait_default_origin.trait_source,
            );
        }

        for conformance in machine_trait_conformances.span_mut_or_empty(machine.satisfies) {
            let exact_requirement = conformance.requirement.as_ref().map(|requirement| {
                let path = format!("{}::{}", conformance.name.as_str(), requirement.as_str());
                let symbol = symbols
                    .find_top_level_by_name_and_kinds_from_source(
                        &path,
                        &[SymbolKind::Machine],
                        requirement.source_span(),
                    )
                    .unwrap_or_else(SymbolHandle::invalid);
                let requirement_family = !top_level_requirement_symbols.is_empty()
                    && !matches!(
                        symbols.lookup_signature_free_top_level_from_source_matching(
                            &path,
                            &[SymbolKind::Machine],
                            requirement.source_span(),
                            |candidate| top_level_requirement_symbols.contains(&candidate),
                        ),
                        crate::source_symbols::SymbolLookup::NotFound
                    );
                (path, symbol, requirement, requirement_family)
            });
            let target_is_trait = match exact_requirement {
                Some((_, _, _, true)) => {
                    conformance.symbol = SymbolHandle::invalid();
                    false
                }
                Some((path, symbol, requirement, false)) if symbol.is_valid() => {
                    if top_level_requirement_symbols.contains(&symbol) {
                        conformance.symbol = symbol;
                    } else {
                        conformance.symbol = SymbolHandle::invalid();
                        diagnostics.push(
                            Diagnostic::error(format!(
                                "machine satisfaction target `{path}` is an ordinary machine, not an explicit top-level `boundary requirement`"
                            ))
                            .with_source_span(requirement.source_span())
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidSatisfactionTarget,
                            ),
                        );
                    }
                    false
                }
                Some((path, _, requirement, false)) => {
                    conformance.symbol = top_level_symbol_for_source(
                        symbols,
                        SymbolKind::Trait,
                        &conformance.name,
                    );
                    let names_operator = !matches!(
                        symbols.lookup_signature_free_top_level_from_source_matching(
                            &path,
                            &[SymbolKind::Operator],
                            requirement.source_span(),
                            |_| true,
                        ),
                        crate::source_symbols::SymbolLookup::NotFound
                    );
                    if trait_slots.refinements.contains(&conformance.symbol) {
                        diagnostics.push(
                            Diagnostic::error(format!(
                                "cannot satisfy transparent refinement `{path}` directly; satisfy its base trait instead"
                            ))
                            .with_source_span(requirement.source_span())
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidSatisfactionTarget,
                            ),
                        );
                        conformance.symbol = SymbolHandle::invalid();
                    } else if !names_operator
                        && symbols
                            .find_child_by_name_and_kind(
                                conformance.symbol,
                                requirement.as_str(),
                                SymbolKind::State,
                            )
                            .is_none()
                    {
                        diagnostics.push(
                            Diagnostic::error(format!(
                                "machine satisfaction target `{path}` does not resolve to an exact trait requirement or top-level `boundary requirement`"
                            ))
                            .with_source_span(requirement.source_span())
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidSatisfactionTarget,
                            ),
                        );
                        conformance.symbol = SymbolHandle::invalid();
                    }
                    conformance.symbol.is_valid()
                }
                None => {
                    conformance.symbol = SymbolHandle::invalid();
                    false
                }
            };
            if !conformance.arguments.is_empty() {
                assign_type_reference_argument_symbols_with_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    conformance.arguments,
                );
                assign_packed_trait_slot_arguments(
                    symbols,
                    child_type_references,
                    &local_type_parameters,
                    conformance.symbol,
                    conformance.arguments,
                    &trait_slots.slots,
                    SLOT_FLAG_IMPLEMENTATION,
                );
                crate::names::type_references::assign_type_argument_value_expression_symbols(
                    symbols,
                    &expression_scope,
                    conformance.symbol,
                    expression_table,
                    child_type_references,
                    conformance.arguments,
                );
            }
            if conformance.via_expression.is_valid() {
                assign_expression_table_symbols(
                    symbols,
                    &expression_scope,
                    &[],
                    SymbolHandle::invalid(),
                    expression_table,
                    child_type_references,
                    conformance.via_expression,
                );
            }
            if target_is_trait && !conformance.arguments.is_empty() {
                assign_packed_trait_slot_arguments(
                    symbols,
                    child_type_references,
                    &local_type_parameters,
                    conformance.symbol,
                    conformance.arguments,
                    &trait_slots.slots,
                    SLOT_FLAG_PROPOSITION | SLOT_FLAG_MACHINE_IDENTITY,
                );
            }
        }

        if !machine.conformance_bounds.is_empty() {
            crate::names::top_level::assign_conformance_bound_symbols(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                &mut machine.conformance_bounds,
                trait_slots,
            );
        }

        for state in machine_state_handles
            .span_or_empty(machine.states)
            .iter()
            .copied()
        {
            let state = machine_states.get_mut(state);
            let declaration = next_child_of_kind(&mut machine_children, symbols, SymbolKind::State);
            if !state.symbol.is_valid() {
                state.symbol = declaration;
            }
            let state_symbol = state.symbol;
            let mut state_children = symbols.child_handles(state_symbol).into_iter().flatten();

            for parameter in state_parameters.span_mut_or_empty(state.parameters) {
                let declaration =
                    next_child_of_kind(&mut state_children, symbols, SymbolKind::Parameter);
                if !parameter.symbol.is_valid() {
                    parameter.symbol = declaration;
                }
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    &mut parameter.type_reference,
                );
            }

            if let Some(return_type) = &mut state.return_type {
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    return_type,
                );
            }
        }
    });

    if machines.iter().skip(machines_start).any(|machine| {
        machine
            .generic_data_origin
            .template_source
            .is_source_backed()
    }) {
        let span_key =
            |span: source_text::SourceSpan| (span.source_id.0, span.span.start, span.span.end);
        let mut templates = machines
            .iter()
            .filter(|template| {
                !template
                    .generic_data_origin
                    .template_source
                    .is_source_backed()
            })
            .map(|template| (span_key(template.name.source_span()), template.symbol))
            .collect::<Vec<_>>();
        if templates.len() > 1 && !templates.is_sorted_by_key(|(key, _)| *key) {
            templates.sort_by_key(|(key, _)| *key);
        }
        machines.for_each_mut_from(machines_start, |machine| {
            let origin = &machine.generic_data_origin;
            if !origin.template_source.is_source_backed() {
                return;
            }
            let key = span_key(origin.template_source.source_span());
            let position = templates.partition_point(|(candidate, _)| *candidate < key);
            let first = templates
                .get(position)
                .filter(|(candidate, _)| *candidate == key);
            let duplicate = templates
                .get(position + 1)
                .is_some_and(|(candidate, _)| *candidate == key);
            match (first, duplicate) {
                (Some(&(_, template)), false) => {
                    machine.generic_data_origin.template = template;
                    machine.generic_data_origin.closed_owner = machine.attached_data_symbol;
                }
                _ => {
                    diagnostics.push(
                        Diagnostic::error(
                            "internal compiler error: generic-data method does not map to a unique template declaration",
                        )
                        .with_source_span(origin.template_source.source_span())
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ),
                    );
                }
            }
        });
    }
    diagnostics
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_resolved::types::{GenericTypeReference, TypeReference};

    fn resolved_machine() -> SymbolResolvedTrees {
        crate::resolve(crate::tests::source_request(
            "data Plain {} data Owner<T> {}
             machine probe<T>(value: T) -> T { value }",
        ))
        .unwrap()
        .into_trees()
    }

    fn attach_to_owner(program: &mut SymbolResolvedTrees) -> SymbolHandle {
        let owner = &program.data_definitions[1];
        let symbol = owner.symbol;
        let name = owner.name.clone();
        program.roots.machines.for_each_mut(|machine| {
            machine.attached_data = Some(name.clone());
        });
        symbol
    }

    fn assign(program: &mut SymbolResolvedTrees) {
        let symbols = program.symbols.clone();
        let trait_slots = crate::names::top_level::trait_parameter_tables(program, &symbols);
        // The fixture attaches a machine after parsing, so assignment can also
        // emit the ordinary data-owned machine refusal.
        let _ = assign_machine_symbols(program, &symbols, &trait_slots, 0);
    }

    fn assert_generic_application(
        program: &SymbolResolvedTrees,
        owner: SymbolHandle,
    ) -> &GenericTypeReference {
        let machine = &program.machines[0];
        assert_eq!(machine.attached_data_symbol, owner);
        let Some(TypeReference::Generic(application)) = &machine.attached_data_application else {
            panic!("expected an implicit generic owner application");
        };
        assert_eq!(application.base_symbol, owner);
        let [TypeReference::Named { symbol, .. }] =
            program.child_type_references(application.arguments)
        else {
            panic!("expected the machine binder as the owner argument");
        };
        assert_eq!(*symbol, program.machine_type_parameters(machine)[0].symbol);
        application
    }

    #[test]
    fn attached_generic_machine_gets_an_implicit_owner_application() {
        let mut program = resolved_machine();
        let owner = attach_to_owner(&mut program);
        assign(&mut program);
        assert_generic_application(&program, owner);
    }

    #[test]
    fn unattached_machine_has_no_owner_application() {
        let mut program = resolved_machine();
        assign(&mut program);
        let machine = &program.machines[0];
        assert!(!machine.attached_data_symbol.is_valid());
        assert!(machine.attached_data_application.is_none());
    }

    #[test]
    fn duplicate_owner_uses_the_first_generic_for_the_application() {
        let mut program = resolved_machine();
        let owner = attach_to_owner(&mut program);
        program.roots.data_definitions.set_symbol(0, owner);
        let mut later_generic = program.data_definitions[1].clone();
        let lifetime = later_generic.name.clone();
        later_generic.lifetime_parameters.push(lifetime);
        program.roots.data_definitions.push(later_generic);

        assign(&mut program);

        let application = assert_generic_application(&program, owner);
        let (first, generic) = program
            .data_definitions
            .by_symbol_with_first_generic(owner)
            .unwrap();
        assert!(first.type_parameters.is_empty());
        assert!(std::ptr::eq(generic.unwrap(), &program.data_definitions[1]));
        assert!(application.lifetime_arguments.is_empty());
    }

    #[test]
    fn invalid_data_declaration_is_not_an_owner() {
        let mut program = resolved_machine();
        program
            .roots
            .data_definitions
            .set_symbol(1, SymbolHandle::invalid());
        assign(&mut program);
        let machine = &program.machines[0];
        assert!(!machine.attached_data_symbol.is_valid());
        assert!(
            program
                .data_definitions
                .by_symbol_with_first_generic(machine.attached_data_symbol)
                .is_none()
        );
        assert!(machine.attached_data_application.is_none());
    }
}
