use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameter;
use crate::source_state::declarations::operator::OperatorConstBinding;
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use application_identity::const_value::CanonicalConstIdentity;
use application_identity::const_value::CanonicalConstValue;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Clone, Copy)]
pub(super) enum OperatorTypeScope<'scope, 'program> {
    /// An authored direct declaration may still have an unresolved name.
    Declaration,
    /// An already inferred argument is in the caller's type scope.
    Resolved,
    Trait(&'scope crate::source_state::trait_definition::AppliedTraitScope<'program>),
}

pub(crate) fn type_reference_matches(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
    bindable_owner: Option<SymbolHandle>,
    type_parameters: arena::RootRows<'_, TypeParameter>,
    bindings: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
    const_bindings: &mut Vec<OperatorConstBinding>,
) -> bool {
    type_reference_matches_with_policy(
        program,
        actual,
        expected,
        bindable_owner,
        type_parameters,
        bindings,
        const_bindings,
        OperatorTypeScope::Declaration,
    )
}

pub(super) fn type_reference_matches_with_policy(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
    bindable_owner: Option<SymbolHandle>,
    type_parameters: arena::RootRows<'_, TypeParameter>,
    bindings: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
    const_bindings: &mut Vec<OperatorConstBinding>,
    scope: OperatorTypeScope<'_, '_>,
) -> bool {
    if let OperatorTypeScope::Trait(application) = scope
        && program.contains_type_reference(actual)
        && program.contains_type_reference(expected)
        && program.normalized_type_identity(actual) == application.type_identity(program, expected)
    {
        return true;
    }
    let original_types = bindings.len();
    let original_constants = const_bindings.len();
    let matched = carrier_type_reference_matches(
        program,
        actual,
        expected,
        bindable_owner,
        type_parameters,
        bindings,
        const_bindings,
        scope,
    ) && domain_arguments_match(
        program,
        actual,
        expected,
        type_parameters,
        bindings,
        const_bindings,
        scope,
    ) && super::spellings::qualifications_match(
        program,
        actual,
        expected,
        bindings,
        const_bindings,
    );
    if !matched {
        bindings.truncate(original_types);
        const_bindings.truncate(original_constants);
    }
    matched
}

// A domain index is an argument to its declaration. Infer an operator's
// binders from those arguments under the same rules used for the carrier.
// The complete qualification comparison still checks all surviving domains.
pub(super) fn domain_arguments_match(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
    parameters: arena::RootRows<'_, TypeParameter>,
    bindings: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
    constants: &mut Vec<OperatorConstBinding>,
    scope: OperatorTypeScope<'_, '_>,
) -> bool {
    if parameters.is_empty() {
        return true;
    }
    let scope = match scope {
        OperatorTypeScope::Declaration => OperatorTypeScope::Resolved,
        scope => scope,
    };
    let formals = super::spellings::declared_domain_constraints(program, expected);
    if formals.is_empty() {
        return true;
    }
    let mut supplied = None;
    for formal in formals {
        if formal.subject != crate::source_state::types::DomainConstraintSubject::Declared {
            continue;
        }
        let supplied = supplied
            .get_or_insert_with(|| super::spellings::declared_domain_constraints(program, actual));
        let mut candidates = supplied
            .iter()
            .filter(|domain| domain.symbol == formal.symbol);
        let Some(actual) = candidates.next() else {
            continue;
        };
        // A repeated domain contributes no unique index binding. Its
        // complete qualification must still agree after substitution.
        if candidates.next().is_some() {
            continue;
        }
        let formal_arguments = program
            .domain_arguments_for_instance(formal.symbol, formal.semantic_id)
            .unwrap_or(&formal.arguments);
        let actual_arguments = program
            .domain_arguments_for_instance(actual.symbol, actual.semantic_id)
            .unwrap_or(&actual.arguments);
        if formal_arguments.len() != actual_arguments.len() {
            return false;
        }
        for (&expected, &actual) in formal_arguments.iter().zip(actual_arguments) {
            if expected_type_parameter(program, expected, parameters, false).is_some()
                && !type_reference_matches_with_policy(
                    program, actual, expected, None, parameters, bindings, constants, scope,
                )
            {
                return false;
            }
        }
    }
    true
}

fn carrier_type_reference_matches(
    program: &TypedTrees,
    mut actual: TypeReferenceHandle,
    mut expected: TypeReferenceHandle,
    bindable_owner: Option<SymbolHandle>,
    type_parameters: arena::RootRows<'_, TypeParameter>,
    bindings: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
    const_bindings: &mut Vec<OperatorConstBinding>,
    scope: OperatorTypeScope<'_, '_>,
) -> bool {
    let allow_name_fallback = matches!(scope, OperatorTypeScope::Declaration);
    macro_rules! match_reference {
        ($actual:expr, $expected:expr $(,)?) => {
            type_reference_matches_with_policy(
                program,
                $actual,
                $expected,
                bindable_owner,
                type_parameters,
                bindings,
                const_bindings,
                scope,
            )
        };
    }
    // Constraints and references describe the same qualified value
    // position. Its complete set is checked by the outer matcher;
    // compound children ask that matcher for their own positions.
    macro_rules! match_carrier_reference {
        ($actual:expr, $expected:expr $(,)?) => {
            carrier_type_reference_matches(
                program,
                $actual,
                $expected,
                bindable_owner,
                type_parameters,
                bindings,
                const_bindings,
                scope,
            )
        };
    }
    loop {
        if !program.contains_type_reference(actual) {
            return false;
        }
        match program.type_reference_table.type_reference(actual) {
            TypeReferenceNode::Constrained { base_type, .. } => actual = *base_type,
            _ => break,
        }
    }
    loop {
        if !program.contains_type_reference(expected) {
            return false;
        }
        match program.type_reference_table.type_reference(expected) {
            TypeReferenceNode::Constrained { base_type, .. } => expected = *base_type,
            _ => break,
        }
    }
    if !type_parameters.is_empty() || bindable_owner.is_some() {
        let expected_param = if type_parameters.is_empty() {
            None
        } else {
            expected_type_parameter(program, expected, type_parameters, allow_name_fallback)
        };
        if let Some(parameter) = expected_param
            && let crate::source_state::data::TypeParameterKind::Const { type_reference } =
                parameter.kind
        {
            if let Some(value) =
                closed_const_identity_from_type_reference(program, actual, type_reference)
            {
                return bind_operator_const(const_bindings, parameter.symbol, value, Some(actual));
            }
            if !allow_name_fallback {
                return false;
            }
        }
        let bindable_symbol = expected_param
            .map(|parameter| parameter.symbol)
            .or_else(|| {
                let owner = bindable_owner?;
                match program.type_reference_table.type_reference(expected) {
                    TypeReferenceNode::Named { symbol, .. }
                    | TypeReferenceNode::Generic {
                        base_symbol: symbol,
                        ..
                    } if symbol.is_valid() && *symbol == owner => Some(*symbol),
                    _ => None,
                }
            });
        if let Some(bindable_symbol) = bindable_symbol {
            if let Some((_, bound_actual)) = bindings
                .iter()
                .find(|(symbol, _)| *symbol == bindable_symbol)
            {
                return type_reference_matches_with_policy(
                    program,
                    actual,
                    *bound_actual,
                    None,
                    Default::default(),
                    &mut Vec::new(),
                    &mut Vec::new(),
                    if allow_name_fallback {
                        scope
                    } else {
                        OperatorTypeScope::Resolved
                    },
                );
            }
            bindings.push((bindable_symbol, actual));
            return true;
        }
    }

    match (
        program.type_reference_table.type_reference(actual),
        program.type_reference_table.type_reference(expected),
    ) {
        (
            TypeReferenceNode::Reference {
                referee: actual_referee,
                access: actual_access,
                lifetime: _,
            },
            TypeReferenceNode::Reference {
                referee: expected_referee,
                access: expected_access,
                lifetime: _,
            },
        ) => {
            actual_access == expected_access
                && match_carrier_reference!(*actual_referee, *expected_referee)
        }
        (
            TypeReferenceNode::FixedArray {
                element_type: actual_element,
                length: actual_length,
            },
            TypeReferenceNode::FixedArray {
                element_type: expected_element,
                length: expected_length,
            },
        ) => {
            fixed_array_lengths_match(
                program,
                actual_length,
                program.closed_fixed_array_length(actual),
                expected_length,
                program.closed_fixed_array_length(expected),
                type_parameters,
                const_bindings,
                allow_name_fallback,
            ) && match_reference!(*actual_element, *expected_element)
        }
        (
            TypeReferenceNode::Slice {
                element_type: actual_element,
            },
            TypeReferenceNode::Slice {
                element_type: expected_element,
            },
        ) => match_reference!(*actual_element, *expected_element),
        (
            TypeReferenceNode::Named {
                symbol: actual_symbol,
                ..
            },
            TypeReferenceNode::Generic { .. },
        ) if actual_symbol.is_valid() => program
            .data_definition_by_symbol(*actual_symbol)
            .and_then(|definition| definition.generic_instance)
            .is_some_and(|origin| match_reference!(origin, expected)),
        (
            TypeReferenceNode::Named {
                symbol: actual_symbol,
                name: actual_name,
            },
            TypeReferenceNode::Named {
                symbol: expected_symbol,
                name: expected_name,
            },
        ) => nominal_type_identity_matches(
            *actual_symbol,
            actual_name.as_str(),
            *expected_symbol,
            expected_name.as_str(),
            allow_name_fallback,
        ),
        (
            TypeReferenceNode::Generic {
                base_symbol: actual_symbol,
                base_name: actual_name,
                arguments: actual_arguments,
                ..
            },
            TypeReferenceNode::Generic {
                base_symbol: expected_symbol,
                base_name: expected_name,
                arguments: expected_arguments,
                ..
            },
        ) => {
            actual_arguments.len() == expected_arguments.len()
                && nominal_type_identity_matches(
                    *actual_symbol,
                    actual_name.as_str(),
                    *expected_symbol,
                    expected_name.as_str(),
                    allow_name_fallback,
                )
                && type_reference_spans_match(
                    program,
                    *actual_arguments,
                    *expected_arguments,
                    bindable_owner,
                    type_parameters,
                    bindings,
                    const_bindings,
                    scope,
                )
        }
        (TypeReferenceNode::Unit, TypeReferenceNode::Unit) => true,
        _ => false,
    }
}

fn type_reference_spans_match(
    program: &TypedTrees,
    actual: HandleSpan<TypeReferenceHandle>,
    expected: HandleSpan<TypeReferenceHandle>,
    bindable_owner: Option<SymbolHandle>,
    type_parameters: arena::RootRows<'_, TypeParameter>,
    bindings: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
    const_bindings: &mut Vec<OperatorConstBinding>,
    scope: OperatorTypeScope<'_, '_>,
) -> bool {
    let actual = program.type_reference_table.type_reference_handles(actual);
    let expected = program.type_reference_handles(expected);
    actual.len() == expected.len()
        && actual.iter().zip(expected).all(|(actual, expected)| {
            type_reference_matches_with_policy(
                program,
                *actual,
                *expected,
                bindable_owner,
                type_parameters,
                bindings,
                const_bindings,
                scope,
            )
        })
}

fn find_type_parameter<'a>(
    type_parameters: arena::RootRows<'a, TypeParameter>,
    symbol: &SymbolHandle,
    name: &crate::source_state::name::Identifier,
    allow_name_fallback: bool,
) -> Option<&'a TypeParameter> {
    type_parameters.iter().find(|parameter| {
        (symbol.is_valid() && parameter.symbol == *symbol)
            || (!symbol.is_valid() && allow_name_fallback && parameter.name == *name)
    })
}

fn fixed_array_lengths_match(
    program: &TypedTrees,
    actual: &FixedArrayLength,
    actual_value: Option<usize>,
    expected: &FixedArrayLength,
    expected_value: Option<usize>,
    type_parameters: arena::RootRows<'_, TypeParameter>,
    const_bindings: &mut Vec<OperatorConstBinding>,
    allow_name_fallback: bool,
) -> bool {
    if let (Some(actual), Some(expected)) = (actual_value, expected_value) {
        return actual == expected;
    }
    let FixedArrayLength::ConstParameter { symbol, name } = expected else {
        return actual == expected;
    };
    let Some(parameter) = find_type_parameter(type_parameters, symbol, name, allow_name_fallback)
    else {
        return actual == expected;
    };
    let crate::source_state::data::TypeParameterKind::Const { type_reference } = parameter.kind
    else {
        return false;
    };
    let Some(value) = actual_value else {
        return allow_name_fallback && actual == expected;
    };
    let Ok(value) = i128::try_from(value) else {
        return false;
    };
    let Some(primitive) = program.primitive_type_reference(type_reference) else {
        return false;
    };
    bind_operator_const(
        const_bindings,
        parameter.symbol,
        CanonicalConstIdentity::integer(
            match primitive.landed_landing() {
                Some(carrier) => carrier,
                None => return false,
            },
            value,
        ),
        None,
    )
}

pub fn closed_const_identity_from_type_reference(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    declared_carrier: TypeReferenceHandle,
) -> Option<CanonicalConstIdentity> {
    use crate::source_state::expression::ExpressionNode;
    match program.type_reference_node(actual) {
        TypeReferenceNode::Named { name, .. } => {
            if let Some(value) = CanonicalConstValue::from_atom(name.as_str()) {
                return Some(value.identity());
            }
            let primitive = program.primitive_type_reference(declared_carrier)?;
            Some(CanonicalConstIdentity::integer(
                primitive.landed_landing()?,
                bignum::BigInt::from_decimal_str(name.as_str())?,
            ))
        }
        TypeReferenceNode::ConstExpression(expression) => {
            let primitive = program.primitive_type_reference(declared_carrier)?;
            match program.expression_table.expression(*expression) {
                ExpressionNode::Integer(literal) => {
                    let carrier = primitive.landed_landing()?;
                    if literal
                        .landing()
                        .is_some_and(|landing| landing.landed_type != carrier)
                    {
                        return None;
                    }
                    let value = literal.value_bignum()?;
                    if !carrier.admits(&value) {
                        return None;
                    }
                    Some(CanonicalConstIdentity::integer(carrier, value))
                }
                ExpressionNode::Boolean(value)
                    if primitive == crate::source_state::types::PrimitiveType::Bool =>
                {
                    Some(CanonicalConstValue::boolean(*value).identity())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn bind_operator_const(
    bindings: &mut Vec<OperatorConstBinding>,
    symbol: SymbolHandle,
    value: CanonicalConstIdentity,
    argument: Option<TypeReferenceHandle>,
) -> bool {
    if let Some(existing) = bindings.iter_mut().find(|binding| binding.symbol == symbol) {
        if existing.value != value {
            return false;
        }
        existing.argument = existing.argument.or(argument);
        return true;
    }
    bindings.push(OperatorConstBinding {
        symbol,
        value,
        argument,
    });
    true
}

fn nominal_type_identity_matches(
    actual_symbol: SymbolHandle,
    actual_name: &str,
    expected_symbol: SymbolHandle,
    expected_name: &str,
    allow_name_fallback: bool,
) -> bool {
    if actual_symbol.is_valid() || expected_symbol.is_valid() {
        return actual_symbol.is_valid() && actual_symbol == expected_symbol;
    }
    if allow_name_fallback {
        return actual_name == expected_name;
    }
    false
}

fn expected_type_parameter<'a>(
    program: &TypedTrees,
    expected: TypeReferenceHandle,
    type_parameters: arena::RootRows<'a, TypeParameter>,
    allow_name_fallback: bool,
) -> Option<&'a TypeParameter> {
    match program.type_reference_table.type_reference(expected) {
        TypeReferenceNode::Named { symbol, name }
        | TypeReferenceNode::Generic {
            base_symbol: symbol,
            base_name: name,
            ..
        } => find_type_parameter(type_parameters, symbol, name, allow_name_fallback),
        _ => None,
    }
}
