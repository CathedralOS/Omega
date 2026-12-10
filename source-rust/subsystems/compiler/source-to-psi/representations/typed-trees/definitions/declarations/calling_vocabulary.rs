use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::trait_definition::TraitDefinition;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

pub fn standard_calling_vocabularies(
    program: &TypedTrees,
) -> Vec<(&TraitDefinition, &TraitDefinition)> {
    let mut per_file: Vec<(usize, Option<&TraitDefinition>, Option<&TraitDefinition>)> = Vec::new();
    for definition in program.traits().iter() {
        if definition.is_boundary || definition.refines.is_some() {
            continue;
        }
        let is_calling = match definition.name.as_str() {
            "Calling" => true,
            "CallingPolicy" => false,
            _ => continue,
        };
        let Some(file) = program
            .symbols
            .symbol_source_span(definition.symbol)
            .and_then(|span| program.symbols.source_file(span))
        else {
            continue;
        };
        let entry = match per_file.binary_search_by_key(&file.source_id.0, |&(id, _, _)| id) {
            Ok(index) => &mut per_file[index],
            Err(index) => {
                per_file.insert(index, (file.source_id.0, None, None));
                &mut per_file[index]
            }
        };
        if is_calling {
            entry.1 = Some(definition);
        } else {
            entry.2 = Some(definition);
        }
    }
    per_file
        .into_iter()
        .filter_map(|(_, calling, policy)| match (calling, policy) {
            (Some(calling), Some(policy)) => {
                has_calling_interface(program, calling, policy).then_some((calling, policy))
            }
            _ => None,
        })
        .collect()
}

fn has_calling_interface(
    program: &TypedTrees,
    calling: &TraitDefinition,
    policy: &TraitDefinition,
) -> bool {
    let Some([parameter]) = program.trait_type_parameters(calling).as_array() else {
        return false;
    };
    let valid_policy_binder = match parameter.kind {
        TypeParameterKind::Implementation => matches!(
            calling.conformance_bounds.as_slice(),
            [bound]
                if bound.binder == parameter.symbol
                    && bound.trait_symbol == policy.symbol
                    && bound.lifetime_arguments.is_empty()
                    && bound.arguments.is_empty()
        ),
        TypeParameterKind::Const { type_reference } => {
            calling.conformance_bounds.is_empty()
                && matches!(
                    program.type_reference_table.type_reference(
                        program
                            .type_reference_table
                            .unconstrained_type_reference(type_reference)
                    ),
                    TypeReferenceNode::Named { symbol, .. } if *symbol == policy.symbol
                )
        }
        _ => false,
    };
    if !valid_policy_binder
        || !program.trait_machine_signatures(calling).is_empty()
        || !program.trait_type_parameters(policy).is_empty()
    {
        return false;
    }
    let mut plans = program
        .trait_machine_signatures(policy)
        .iter()
        .filter(|signature| signature.name.as_str() == "plan");
    let Some(plan) = plans.next() else {
        return false;
    };
    if plans.next().is_some() {
        return false;
    }
    let Some([signature]) = program.state_signature_parameters(plan).as_array() else {
        return false;
    };
    program.state_signature_type_parameters(plan).is_empty()
        && plan.native_callback_parameters.is_empty()
        && !signature.is_const
        && signature.relevance == language_core::BindingRelevance::Relevant
        && is_calling_interface_data(
            program,
            policy.symbol,
            signature.type_reference,
            "BoundarySignature",
        )
        && is_calling_interface_data(
            program,
            policy.symbol,
            plan.return_type,
            "BoundaryPlanResult",
        )
}

fn is_calling_interface_data(
    program: &TypedTrees,
    owner: SymbolHandle,
    type_reference: TypeReferenceHandle,
    name: &str,
) -> bool {
    let TypeReferenceNode::Named { symbol, .. } =
        program.type_reference_table.type_reference(type_reference)
    else {
        return false;
    };
    let Some(definition) = program.unique_data_definition_by_symbol(*symbol) else {
        return false;
    };
    let declaring_source = |symbol| {
        program
            .symbols
            .symbol_source_span(symbol)
            .and_then(|span| program.symbols.source_file(span))
            .map(|source| source.source_id)
    };
    definition.name.as_str() == name
        && declaring_source(owner).is_some_and(|owner| declaring_source(*symbol) == Some(owner))
}
