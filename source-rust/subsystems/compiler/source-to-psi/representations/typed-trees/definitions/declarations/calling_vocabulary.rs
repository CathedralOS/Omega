use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::trait_definition::TraitDefinition;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use source_text::SourceId;

pub fn standard_calling_vocabularies(
    program: &TypedTrees,
) -> Vec<(&TraitDefinition, &TraitDefinition)> {
    let mut per_file: Vec<(SourceId, Option<&TraitDefinition>, Option<&TraitDefinition>)> =
        Vec::new();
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
        let index = match per_file
            .last()
            .map(|&(id, _, _)| id.0.cmp(&file.source_id.0))
        {
            Some(std::cmp::Ordering::Equal) => per_file.len() - 1,
            None | Some(std::cmp::Ordering::Less) => {
                per_file.push((file.source_id, None, None));
                per_file.len() - 1
            }
            Some(std::cmp::Ordering::Greater) => {
                match per_file[..per_file.len() - 1]
                    .binary_search_by_key(&file.source_id.0, |&(id, _, _)| id.0)
                {
                    Ok(index) => index,
                    Err(index) => {
                        per_file.insert(index, (file.source_id, None, None));
                        index
                    }
                }
            }
        };
        let entry = &mut per_file[index];
        if is_calling {
            entry.1 = Some(definition);
        } else {
            entry.2 = Some(definition);
        }
    }
    if per_file.is_empty() {
        return Vec::new();
    }
    per_file
        .into_iter()
        .filter_map(|(source_id, calling, policy)| match (calling, policy) {
            (Some(calling), Some(policy)) => {
                has_calling_interface(program, source_id, calling, policy)
                    .then_some((calling, policy))
            }
            _ => None,
        })
        .collect()
}

fn has_calling_interface(
    program: &TypedTrees,
    source_id: SourceId,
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
            source_id,
            signature.type_reference,
            "BoundarySignature",
        )
        && is_calling_interface_data(program, source_id, plan.return_type, "BoundaryPlanResult")
}

fn is_calling_interface_data(
    program: &TypedTrees,
    owner_source_id: SourceId,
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
    definition.name.as_str() == name
        && program
            .symbols
            .symbol_source_span(*symbol)
            .and_then(|span| program.symbols.source_file(span))
            .is_some_and(|source| source.source_id == owner_source_id)
}
