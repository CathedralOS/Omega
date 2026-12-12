use super::{Served, Stop, unserved};
use crate::{
    TypedTrees,
    data::TypeParameterKind,
    trait_definition::{AppliedTraitScope, TraitApplicationArguments},
    types::TypeReferenceHandle,
};
use symbols::SymbolHandle;

/// The receiving trait application a nominal callback is judged against.
pub(super) struct Receiving<'arguments> {
    pub(super) parameter: SymbolHandle,
    pub(super) requirement: SymbolHandle,
    pub(super) receiving_trait: SymbolHandle,
    pub(super) arguments: &'arguments [TypeReferenceHandle],
}

/// A nominal parameter selects its requirement on the exact receiving trait
/// application. A machine with the same signature can satisfy another trait.
/// The receiving application is read as this call instantiates it, so
/// `ElementStep<Element>` asks for `ElementStep<Command>` when the same call
/// binds `Element` to `Command`.
pub(super) fn require_nominal_selection(
    program: &TypedTrees,
    receiving: Receiving<'_>,
    chosen: SymbolHandle,
    explicit_binding: Option<&crate::source_state::callable_values::ExplicitRequirementBinding>,
    supplying_owner: SymbolHandle,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
    explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
    callback_lifetimes: &[crate::source_state::name::Identifier],
) -> Served<()> {
    let Receiving {
        parameter,
        requirement,
        receiving_trait: receiving,
        arguments,
    } = receiving;
    let required = receiving_scope(program, parameter, receiving, arguments)?
        .under_invocation(
            program,
            program.symbols.get(parameter).parent,
            supplying_owner,
            bindings,
            explicit_lifetimes,
        )
        .ok_or(unserved(
            "a nominal callback binder needs its call's static arguments",
        ))?;
    let matches = |scope: &AppliedTraitScope<'_>| -> Served<bool> {
        if scope.declaration.symbol != required.declaration.symbol {
            return Ok(false);
        }
        if scope.same_application(program, &required) {
            return Ok(true);
        }
        let trait_params = program.trait_type_parameters(required.declaration);
        if trait_params.is_empty() {
            return Ok(false);
        }
        // While an ordinary const machine runs, other declarations still
        // carry their written indices. A mismatch there becomes final only
        // after the indices in both applications have their values.
        for applied in [scope, &required] {
            for parameter in trait_params {
                let argument = applied.parameter_argument(program, parameter.symbol);
                if program
                    .type_reference_table
                    .contains_type_reference(argument)
                    && crate::source_state::references::type_reference_inputs(program, argument)
                        .types
                        .iter()
                        .any(|&input| program.unevaluated_const_argument(input).is_some())
                {
                    return Err(unserved(
                        "the nominal callback's trait application awaits its const argument",
                    ));
                }
            }
        }
        Ok(false)
    };
    if let Some(binding) = explicit_binding {
        let Some(declaration) = program.trait_definition_by_symbol(binding.trait_symbol) else {
            return Err(unserved(
                "an explicit requirement binding lost its trait declaration",
            ));
        };
        let Some(scope) = AppliedTraitScope::new(
            program,
            declaration,
            TraitApplicationArguments {
                lexical_owner: supplying_owner,
                enclosing_data_applications: &[],
                arguments: &binding.trait_arguments,
                lifetimes: &[],
            },
        ) else {
            return Err(unserved(
                "an explicit requirement binding needs its complete trait application",
            ));
        };
        if binding.requirement_symbol == requirement && matches(&scope)? {
            return Ok(());
        }
        return Err(Stop::Rejected(format!(
            "callback `{}` is bound to `{}`, not `{}`",
            program.symbols.name(chosen),
            program
                .symbols
                .display_path(binding.requirement_symbol, "::"),
            program.symbols.display_path(requirement, "::"),
        )));
    }
    let chosen_symbol = program.symbols.get(chosen);
    if chosen_symbol.kind == symbols::SymbolKind::MachineParameter {
        let owner = chosen_symbol.parent;
        let formals = program.declaration_type_parameters(owner);
        let formal = formals.iter().find(|formal| formal.symbol == chosen);
        let Some(TypeParameterKind::Machine {
            contract:
                crate::source_state::data::MachineParameterContract::Nominal {
                    receiving_trait,
                    receiving_arguments,
                    requirement: supplied,
                    ..
                },
        }) = formal.map(|formal| &formal.kind)
        else {
            return Err(Stop::Rejected(format!(
                "forwarded callback `{}` has no binding to the required trait",
                program.symbols.name(chosen),
            )));
        };
        let scope = receiving_scope(program, chosen, *receiving_trait, receiving_arguments)?;
        if *supplied != requirement || !matches(&scope)? {
            return Err(Stop::Rejected(format!(
                "forwarded callback `{}` has another requirement binding",
                program.symbols.name(chosen),
            )));
        }
        return Ok(());
    }
    let callback = program
        .machine_by_symbol(chosen)
        .or_else(|| {
            program
                .unique_machine_by_entry_state_symbol(chosen)
                .map(|(machine, _)| machine)
        })
        .ok_or(unserved("a nominal callback lost its selected machine"))?;
    let selected_entry = program
        .machine_states(callback)
        .first()
        .ok_or(unserved("a nominal callback has no entry state"))?;
    let owned = program
        .owned_conformance_realization(callback.symbol)
        .filter(|(_, row)| {
            row.requirement == requirement && row.realization_state == selected_entry.symbol
        })
        .and_then(|(conformance, _)| {
            if conformance.lifetime_parameters.is_empty() && callback_lifetimes.is_empty() {
                AppliedTraitScope::from_conformance(program, conformance)
            } else {
                AppliedTraitScope::from_conformance_application(
                    program,
                    conformance,
                    TraitApplicationArguments {
                        lexical_owner: supplying_owner,
                        enclosing_data_applications: &[],
                        arguments: &[],
                        lifetimes: callback_lifetimes,
                    },
                )
            }
        });
    let direct = program
        .machine_trait_conformances(callback)
        .iter()
        .filter(|row| row.requirement_symbol == requirement)
        .filter_map(|row| {
            if callback.lifetime_parameters.is_empty() && callback_lifetimes.is_empty() {
                AppliedTraitScope::from_machine_conformance(program, callback, row)
            } else {
                AppliedTraitScope::from_machine_conformance_application(
                    program,
                    callback,
                    row,
                    supplying_owner,
                    callback_lifetimes,
                )
            }
        });
    let mut exact = 0;
    for scope in owned.into_iter().chain(direct) {
        if matches(&scope)? {
            exact += 1;
        }
    }
    if exact != 1 {
        return Err(Stop::Rejected(format!(
            "callback `{}` must satisfy the exact requirement of `{}` on its selected trait application",
            program.symbols.name(callback.symbol),
            program.symbols.name(parameter),
        )));
    }
    Ok(())
}

fn receiving_scope<'program>(
    program: &'program TypedTrees,
    parameter: SymbolHandle,
    receiving: SymbolHandle,
    arguments: &[TypeReferenceHandle],
) -> Served<AppliedTraitScope<'program>> {
    let declaration = program
        .trait_definition_by_symbol(receiving)
        .ok_or(unserved(
            "a nominal callback binder lost its receiving trait",
        ))?;
    AppliedTraitScope::new(
        program,
        declaration,
        TraitApplicationArguments {
            lexical_owner: program.symbols.get(parameter).parent,
            enclosing_data_applications: &[],
            arguments,
            lifetimes: &[],
        },
    )
    .ok_or(unserved(
        "a nominal callback binder needs its complete receiving application",
    ))
}
