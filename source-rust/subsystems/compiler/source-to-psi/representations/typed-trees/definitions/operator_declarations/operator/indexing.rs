use super::{
    OperatorSpelling, SpelledOperator, TypeReferenceHandle, TypeReferenceNode, TypedTrees,
    resolve_spelling,
};
use crate::source_state::declarations::operator;
use operator::spellings::{OperandType, operator_matches_operands_with_indexed_collection};
use symbols::SymbolHandle;

pub fn builtin_index_read_is_spelled(
    program: &TypedTrees,
    machine_symbol: SymbolHandle,
    expression: crate::source_state::expression::ExpressionHandle,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    resolve_indexed_spelling_for_operands(
        program,
        OperatorSpelling::Index,
        operand_types,
        program.expression_table.source_span(expression),
    )
    .is_empty()
        && super::spellings::has_builtin_spelled_expression_meaning(
            program,
            machine_symbol,
            expression,
            OperatorSpelling::Index,
            operand_types,
        )
}

pub fn resolve_indexed_spelling_for_operands<'program>(
    program: &'program TypedTrees,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
    use_site: source_text::SourceSpan,
) -> Vec<SpelledOperator<'program>> {
    if !matches!(spelling, OperatorSpelling::Index | OperatorSpelling::Range) {
        return Vec::new();
    }
    let operand_types = operand_types
        .iter()
        .copied()
        .map(OperandType::from_reference)
        .collect::<Vec<_>>();
    resolve_spelling(program, spelling, None, use_site)
        .into_iter()
        .filter(|candidate| {
            !super::spellings::is_sealed_collection_operator(program, candidate.operator)
                && operator_matches_operands_with_indexed_collection(
                    program,
                    candidate.operator,
                    &operand_types,
                    true,
                )
        })
        .collect()
}

pub(crate) fn shared_collection_elements(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
) -> Option<(TypeReferenceHandle, TypeReferenceHandle)> {
    let expected = unconstrained_type_reference(program, expected)?;
    let TypeReferenceNode::Reference {
        referee,
        access: language_core::ReferenceAccess::Shared,
        ..
    } = program.type_reference_table.type_reference(expected)
    else {
        return None;
    };
    let expected = unconstrained_type_reference(program, *referee)?;
    let TypeReferenceNode::Slice {
        element_type: expected_element,
    } = program.type_reference_table.type_reference(expected)
    else {
        return None;
    };

    let mut actual = unconstrained_type_reference(program, actual)?;
    if let TypeReferenceNode::Reference { referee, .. } =
        program.type_reference_table.type_reference(actual)
    {
        actual = unconstrained_type_reference(program, *referee)?;
    }
    match program.type_reference_table.type_reference(actual) {
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => Some((*element_type, *expected_element)),
        _ => None,
    }
}

pub(crate) fn borrowed_collection_types(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
) -> Option<(TypeReferenceHandle, TypeReferenceHandle)> {
    let expected = unconstrained_type_reference(program, expected)?;
    let TypeReferenceNode::Reference {
        referee, access, ..
    } = program.type_reference_table.type_reference(expected)
    else {
        return None;
    };
    if !matches!(
        access,
        language_core::ReferenceAccess::Shared | language_core::ReferenceAccess::Mutable
    ) {
        return None;
    }
    let expected = *referee;
    // Only unwrap the borrow. The operator's referent can require a domain
    // on the collection, including when the caller lends an owned array.
    let carrier = unconstrained_type_reference(program, actual)?;
    let actual = match program.type_reference_table.type_reference(carrier) {
        TypeReferenceNode::Reference {
            referee,
            access: actual_access,
            ..
        } => {
            if *actual_access != *access
                && *actual_access != language_core::ReferenceAccess::Mutable
            {
                return None;
            }
            *referee
        }
        _ => actual,
    };
    Some((actual, expected))
}

pub fn unconstrained_type_reference(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
) -> Option<TypeReferenceHandle> {
    for _ in 0..program.type_reference_table.type_reference_count() {
        if !program.contains_type_reference(reference) {
            return None;
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
            _ => return Some(reference),
        }
    }
    None
}
