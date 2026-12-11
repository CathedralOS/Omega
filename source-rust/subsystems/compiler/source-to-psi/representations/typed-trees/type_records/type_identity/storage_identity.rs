use crate::source_state::TypedTrees;
use crate::source_state::data::{TypeParameter, TypeParameterKind};
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

pub(crate) fn independent_value_index(
    program: &TypedTrees,
    owner: SymbolHandle,
    parameter: &TypeParameter,
) -> bool {
    if !matches!(parameter.kind, TypeParameterKind::Value { .. }) {
        return false;
    }
    let Some(data) = program.unique_data_definition_by_symbol(owner) else {
        return false;
    };
    if data.supply_mode != language_core::DataSupplyMode::CheckedShape || data.quotient.is_some() {
        return false;
    }
    program
        .data_member_fields(program.data_members(data))
        .all(|field| independent_type(program, field.type_reference, parameter.symbol, 0))
}

fn independent_type(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
    parameter: SymbolHandle,
    mut depth: usize,
) -> bool {
    loop {
        if depth > 128 || !program.contains_type_reference(reference) {
            return false;
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => {
                if *symbol == parameter {
                    return false;
                }
                let Some(origin) = program
                    .data_definition_by_symbol(*symbol)
                    .and_then(|data| data.generic_instance)
                else {
                    return true;
                };
                reference = origin;
                depth += 1;
            }
            TypeReferenceNode::Reference { referee, .. } => {
                reference = *referee;
                depth += 1;
            }
            TypeReferenceNode::Slice { element_type }
            | TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::Literal(_),
            } => {
                reference = *element_type;
                depth += 1;
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                return program
                    .type_reference_handles(*arguments)
                    .iter()
                    .all(|argument| independent_type(program, *argument, parameter, depth + 1));
            }
            TypeReferenceNode::Unit => return true,
            _ => return false,
        }
    }
}
