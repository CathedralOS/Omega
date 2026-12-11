use super::{
    OperatorSpelling, SpelledOperator, TypeReferenceHandle, TypeReferenceNode, TypedTrees,
};
use crate::source_state::declarations::operator;
use operator::spellings::{
    OperandType, operator_matches_operands_with_indexed_collection, spelled_candidates,
};
use symbols::SymbolHandle;

const STACK_OPERAND_CAPACITY: usize = 4;

fn with_operand_types<R>(
    operand_types: &[Option<TypeReferenceHandle>],
    f: impl FnOnce(&[OperandType]) -> R,
) -> R {
    if operand_types.len() <= STACK_OPERAND_CAPACITY {
        let mut stack = [OperandType::Unknown; STACK_OPERAND_CAPACITY];
        for (slot, reference) in stack.iter_mut().zip(operand_types.iter().copied()) {
            *slot = OperandType::from_reference(reference);
        }
        f(&stack[..operand_types.len()])
    } else {
        let heap = operand_types
            .iter()
            .copied()
            .map(OperandType::from_reference)
            .collect::<Vec<_>>();
        f(&heap)
    }
}

fn has_indexed_spelling_for_operands(
    program: &TypedTrees,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
    use_site: source_text::SourceSpan,
) -> bool {
    if !matches!(spelling, OperatorSpelling::Index | OperatorSpelling::Range) {
        return false;
    }
    let mut candidates = spelled_candidates(program, spelling, None, use_site)
        .filter(|candidate| {
            !super::spellings::is_sealed_collection_operator(program, candidate.operator)
        })
        .peekable();
    if candidates.peek().is_none() {
        return false;
    }
    with_operand_types(operand_types, |operands| {
        candidates.any(|candidate| {
            operator_matches_operands_with_indexed_collection(
                program,
                candidate.operator,
                operands,
                true,
            )
        })
    })
}

pub fn builtin_index_read_is_spelled(
    program: &TypedTrees,
    machine_symbol: SymbolHandle,
    expression: crate::source_state::expression::ExpressionHandle,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    !has_indexed_spelling_for_operands(
        program,
        OperatorSpelling::Index,
        operand_types,
        program.expression_table.source_span(expression),
    ) && super::spellings::has_builtin_spelled_expression_meaning(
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
    let mut candidates = spelled_candidates(program, spelling, None, use_site)
        .filter(|candidate| {
            !super::spellings::is_sealed_collection_operator(program, candidate.operator)
        })
        .peekable();
    if candidates.peek().is_none() {
        return Vec::new();
    }
    with_operand_types(operand_types, |operands| {
        candidates
            .filter(|candidate| {
                operator_matches_operands_with_indexed_collection(
                    program,
                    candidate.operator,
                    operands,
                    true,
                )
            })
            .collect()
    })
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
