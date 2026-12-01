use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use diagnostics::Diagnostic;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::lookup::top_level_symbol_for_source;
use crate::names::top_level::{
    SignatureSymbolTables, assign_callable_signature_symbols, next_child_of_kind,
    trait_parameter_tables,
};
use crate::names::type_references::{
    assign_trait_bound_slot_argument_symbols,
    assign_type_reference_argument_symbols_with_constraints,
};

pub(in crate::names) fn assign_trait_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let (refinement_symbols, trait_proposition_slots, trait_machine_identity_slots) =
        trait_parameter_tables(program);
    let type_constraints = &program.tables.types.constraints;
    let declarations = &mut program.tables.declarations;
    let data_type_parameters = &mut declarations.data_type_parameters;
    let trait_requirements = &mut declarations.trait_requirements;
    let trait_machine_signatures = &mut declarations.trait_machine_signatures;
    let trait_fields = &mut declarations.trait_fields;
    let mathematical_types = &mut declarations.mathematical_types;
    let state_parameters = &mut declarations.state_parameters;
    let child_type_references = &mut declarations.child_type_references;
    program.roots.traits.for_each_mut(|trait_definition| {
        let trait_symbol = trait_definition.symbol;
        let mut trait_children = symbols.child_handles(trait_symbol).into_iter().flatten();

        for type_parameter in
            data_type_parameters.span_mut_or_empty(trait_definition.type_parameters)
        {
            let kind = match type_parameter.kind {
                crate::source_resolved::data::TypeParameterKind::Implementation => {
                    SymbolKind::ConformanceParameter
                }
                crate::source_resolved::data::TypeParameterKind::Proposition { .. } => {
                    SymbolKind::PropositionParameter
                }
                crate::source_resolved::data::TypeParameterKind::Machine { .. } => {
                    SymbolKind::MachineParameter
                }
                _ => SymbolKind::TypeParameter,
            };
            type_parameter.symbol = next_child_of_kind(&mut trait_children, symbols, kind);
        }
        let mut local_type_parameters = data_type_parameters
            .span_or_empty(trait_definition.type_parameters)
            .to_vec();

        let trait_name = trait_definition.name.clone();
        if let Some(base) = &mut trait_definition.refines {
            base.symbol =
                top_level_symbol_for_source(symbols, SymbolKind::Trait, &base.name);
            if refinement_symbols.contains(&base.symbol) {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "transparent refinement `{}` refines `{}`, which is itself a refinement; refine the nominal base directly",
                        trait_name.as_str(),
                        base.name.as_str(),
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidTraitRefinement),
                );
            }
            assign_type_reference_argument_symbols_with_constraints(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                base.arguments,
);
            assign_trait_bound_slot_argument_symbols(
                symbols, child_type_references, &local_type_parameters, base.symbol, base.arguments,
                &trait_proposition_slots, &trait_machine_identity_slots,
            );
        }

        for bound in &mut trait_definition.conformance_bounds {
            bound.binder = local_type_parameters.iter()
                .find(|parameter| parameter.name == bound.binder_name
                    && parameter.kind == crate::source_resolved::data::TypeParameterKind::Implementation)
                .map_or(SymbolHandle::invalid(), |parameter| parameter.symbol);
        }

        SignatureSymbolTables {
            symbols,
            data_type_parameters,
            state_parameters,
            child_type_references,
            type_constraints,
        trait_proposition_slots: &trait_proposition_slots,
trait_machine_identity_slots: &trait_machine_identity_slots,
}
        .resolve_type_parameter_kind_symbols(
            trait_definition.type_parameters,
            &mut local_type_parameters,
            crate::names::top_level::MachineParameterArm::ResolveWithAuthoredTraitArguments,
            true,
        );

        crate::names::top_level::assign_conformance_bound_symbols(
            symbols,
            child_type_references,
            type_constraints,
            &local_type_parameters,
            &mut trait_definition.conformance_bounds,
            &trait_proposition_slots,
            &trait_machine_identity_slots,
        );

        for requirement in trait_requirements.span_mut_or_empty(trait_definition.requires) {
            requirement.symbol =
                top_level_symbol_for_source(symbols, SymbolKind::Trait, &requirement.name);
            if refinement_symbols.contains(&requirement.symbol) {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "trait requirement `{}` is a transparent refinement — refinements bound evidence, they are not conformance targets",
                        requirement.name.as_str(),
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidTraitRefinement),
                );
            }
            assign_type_reference_argument_symbols_with_constraints(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                requirement.arguments,
            );
            assign_trait_bound_slot_argument_symbols(
                symbols,
                child_type_references,
                &local_type_parameters,
                requirement.symbol,
                requirement.arguments,
                &trait_proposition_slots,
                &trait_machine_identity_slots,
            );
        }

        for machine in trait_machine_signatures.span_mut_or_empty(trait_definition.machines).iter_mut()
            .chain(trait_definition.refinement_clauses.iter_mut().map(|clause| &mut clause.signature)) {
            machine.symbol = next_child_of_kind(&mut trait_children, symbols, SymbolKind::State);
            let machine_symbol = machine.symbol;
            assign_callable_signature_symbols(
                &mut SignatureSymbolTables {
                    symbols,
                    data_type_parameters,
                    state_parameters,
                    child_type_references,
                    type_constraints,
                trait_proposition_slots: &trait_proposition_slots,
trait_machine_identity_slots: &trait_machine_identity_slots,
},
                machine,
                machine_symbol,
                &local_type_parameters,
);
        }
        for field in trait_fields.span_mut_or_empty(trait_definition.fields) {
            field.symbol = next_child_of_kind(&mut trait_children, symbols, SymbolKind::Field);
            if field.mathematical_type.is_none() {
                crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    &mut field.type_reference,
                );
            }
        }
        trait_definition.predicate_subject_symbol = if trait_definition.requires_facts.is_empty() {
            SymbolHandle::invalid()
        } else {
            next_child_of_kind(&mut trait_children, symbols, SymbolKind::Parameter)
        };
        for field in trait_fields.span_or_empty(trait_definition.fields) {
            if let Some(root) = field.mathematical_type {
                for handle in crate::names::mathematical::local_arrow_binders_in_type(
                    root,
                    mathematical_types,
                ) {
                    let local_symbol =
                        next_child_of_kind(&mut trait_children, symbols, SymbolKind::Local);
                    if let crate::source_resolved::mathematical::MathematicalType::Arrow {
                        binder: Some((_, symbol)),
                        ..
                    } = mathematical_types.get_mut(handle)
                    {
                        *symbol = local_symbol;
                    }
                }
            }
        }
    });
    diagnostics
}
