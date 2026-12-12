use crate::source_state::types::{
    TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode, TypeReferenceTable,
};
use numerics::arithmetic::ArithmeticDomain;
use symbols::BuiltinTypeAtom;

pub(crate) fn retain_arithmetic_result_type(
    source_symbols: &crate::source_symbols::SymbolTable,
    types: &mut TypeReferenceTable,
    reference: TypeReferenceHandle,
    cast_domain: Option<ArithmeticDomain>,
) {
    if !types.contains_type_reference(reference) {
        return;
    }
    let mut current = reference;
    let mut domain = None;
    let carrier = match types.type_reference(reference) {
        TypeReferenceNode::Named { symbol, .. } => *symbol,
        TypeReferenceNode::Constrained { .. } => {
            let mut visited_inline = [reference; 8];
            let mut visited_inline_len = 0usize;
            let mut visited_overflow = Vec::new();
            loop {
                if !types.contains_type_reference(current)
                    || visited_inline[..visited_inline_len].contains(&current)
                    || visited_overflow.contains(&current)
                {
                    return;
                }
                if visited_inline_len < visited_inline.len() {
                    visited_inline[visited_inline_len] = current;
                    visited_inline_len += 1;
                } else {
                    visited_overflow.push(current);
                }
                match types.type_reference(current) {
                    TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } => {
                        let Some(constraints) = types.constraint_span(*constraints) else {
                            return;
                        };
                        for constraint in constraints {
                            match constraint {
                                TypeConstraintNode::ArithmeticDomain(policy)
                                    if domain.is_none() =>
                                {
                                    domain = Some(*policy);
                                }
                                _ => return,
                            }
                        }
                        current = *base_type;
                    }
                    TypeReferenceNode::Named { symbol, .. } => break *symbol,
                    _ => return,
                }
            }
        }
        _ => return,
    };
    if !matches!(
        source_symbols.builtin_type_atom(carrier),
        Some(BuiltinTypeAtom::Integer(_) | BuiltinTypeAtom::F32 | BuiltinTypeAtom::F64)
    ) {
        return;
    }
    if let Some(cast_policy) = cast_domain
        && cast_policy != ArithmeticDomain::Exact
        && domain.is_none()
        && reference != current
        && types
            .find_policy_qualified_type_reference(reference, cast_policy)
            .is_none()
    {
        let constraints =
            types.insert_constraints([TypeConstraintNode::ArithmeticDomain(cast_policy)]);
        types.insert(TypeReferenceNode::Constrained {
            base_type: reference,
            constraints,
        });
    }
    let domain = cast_domain.unwrap_or(domain.unwrap_or(ArithmeticDomain::Exact));
    if types
        .find_arithmetic_result_type_reference(carrier, domain)
        .is_some()
    {
        return;
    }
    if domain != ArithmeticDomain::Exact {
        let constraints = types.insert_constraints([TypeConstraintNode::ArithmeticDomain(domain)]);
        types.insert(TypeReferenceNode::Constrained {
            base_type: current,
            constraints,
        });
    }
}
