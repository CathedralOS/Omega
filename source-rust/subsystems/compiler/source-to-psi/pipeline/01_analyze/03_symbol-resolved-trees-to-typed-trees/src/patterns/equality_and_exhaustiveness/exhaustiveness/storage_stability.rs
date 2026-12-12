//! Storage-effect, shared-read stability, and coverage-binding analysis for dispatch guards.

use symbols::SymbolHandle;

use super::DispatchScope;
use super::subjects::{
    builtin_index_element_type, coverage_member_symbol, declared_field_in, declared_member_field,
    field_declared_type, live_symbol, subject_declared_type,
};
use crate::expressions::call_results::declared_call_return;
use crate::source_resolved as resolved;
use resolved::SymbolResolvedTrees;
use resolved::data::DataDefinition;
use resolved::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use resolved::types::TypeReference;

pub(super) fn guard_may_change_storage(scope: &DispatchScope<'_>, root: ExpressionHandle) -> bool {
    let program = scope.program;
    let expressions = &program.tables.bodies.expressions;
    let mut current = Some(root);
    let mut pending = Vec::new();
    while let Some(expression) = current.take().or_else(|| pending.pop()) {
        match expressions.expression(expression) {
            ExpressionNode::Call(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Match(_)
            | ExpressionNode::Block(_) => {
                return true;
            }
            ExpressionNode::ArrayLiteral(elements) => {
                pending.extend(expressions.expression_handles(*elements));
            }
            ExpressionNode::StructLiteral(literal) => {
                pending.extend(
                    expressions
                        .struct_fields(literal.fields)
                        .iter()
                        .map(|field| field.value),
                );
            }
            ExpressionNode::Binary(binary) => {
                if binary.operator.is_comparison() {
                    if !builtin_operand(scope, binary.left) || !builtin_operand(scope, binary.right)
                    {
                        return true;
                    }
                } else if !builtin_binary_subject(scope, binary) {
                    return true;
                }
                current = Some(binary.left);
                pending.push(binary.right);
            }
            ExpressionNode::RequirementBinding(binding) => current = Some(binding.machine),
            ExpressionNode::Unary(unary) => current = Some(unary.operand),
            ExpressionNode::Cast(cast) => {
                if builtin_conversion_type(program, cast).is_none() {
                    return true;
                }
                current = Some(cast.value);
            }
            ExpressionNode::Member(member) => {
                if !live_symbol(program, coverage_member_symbol(scope, member)) {
                    return true;
                }
                current = Some(member.receiver);
            }
            ExpressionNode::Indexed(indexed) => {
                if builtin_index_element_type(scope, indexed).is_none() {
                    return true;
                }
                current = Some(indexed.collection);
                pending.push(indexed.index);
            }
            ExpressionNode::Membership(membership) => current = Some(membership.value),
            ExpressionNode::Borrow(borrow) => current = Some(borrow.target),
            ExpressionNode::Range(range) => {
                if range.start.is_valid() {
                    current = Some(range.start);
                    if range.end.is_valid() {
                        pending.push(range.end);
                    }
                } else if range.end.is_valid() {
                    current = Some(range.end);
                }
            }
            // Saved subjects were evaluated by their capture, not by this guard.
            ExpressionNode::SavedSubject(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Name(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
    false
}

/// Prepare binding evidence once for this scope. Storage versions can then
/// retain copied scalars without rescanning declarations per guard.
#[derive(PartialEq, Eq)]
pub(super) struct CoverageBinding {
    pub(super) symbol: (u32, u32),
    primitive: bool,
    pub(super) snapshot: bool,
    pub(super) shared: bool,
}

#[cfg(test)]
pub(super) fn coverage_bindings(scope: &DispatchScope<'_>) -> Vec<CoverageBinding> {
    coverage_bindings_with_pending(scope).0
}

pub(super) fn coverage_bindings_with_pending(
    scope: &DispatchScope<'_>,
) -> (Vec<CoverageBinding>, usize) {
    let program = scope.program;
    let parameters = program.state_parameters(scope.state.parameters);
    let binding = |symbol, reference: &TypeReference, mutable: bool| {
        let immutable_live = !mutable && live_symbol(program, symbol);
        CoverageBinding {
            symbol: symbol_key(symbol),
            primitive: comparison_primitive_type(program, reference).is_some(),
            snapshot: immutable_live && scalar_value_type(program, reference).is_some(),
            shared: immutable_live && shared_read_type(program, reference, false),
        }
    };
    let mut unresolved_inferred_locals = 0usize;
    let mut bindings = parameters
        .iter()
        .map(|parameter| {
            binding(
                parameter.symbol,
                &parameter.type_reference,
                parameter.is_mutable,
            )
        })
        .chain(
            program
                .state_locals(scope.state)
                .map(|(local, declared_type)| {
                    let inferred = if local.is_operand_capture || local.type_is_inferred {
                        let resolved = subject_declared_type(scope, local.initial_value);
                        if resolved.is_none() {
                            unresolved_inferred_locals += 1;
                        }
                        resolved
                    } else {
                        None
                    };
                    binding(
                        local.symbol,
                        inferred.as_deref().unwrap_or(declared_type),
                        local.is_mutable,
                    )
                }),
        )
        .chain(
            program
                .machine_type_parameters(scope.machine)
                .iter()
                .filter_map(|parameter| match &parameter.kind {
                    resolved::data::TypeParameterKind::Const { type_reference }
                    | resolved::data::TypeParameterKind::Value { type_reference } => {
                        Some(binding(parameter.symbol, type_reference, false))
                    }
                    _ => None,
                }),
        )
        .collect::<Vec<_>>();
    if bindings.len() > 1 {
        if !bindings.is_sorted_by_key(|binding| binding.symbol) {
            bindings.sort_unstable_by_key(|binding| binding.symbol);
        }
        if bindings
            .windows(2)
            .all(|pair| pair[0].symbol != pair[1].symbol)
        {
            return (bindings, unresolved_inferred_locals);
        }
        let mut read = 0usize;
        let mut write = 0usize;
        while read < bindings.len() {
            let symbol = bindings[read].symbol;
            let mut run_end = read + 1;
            while run_end < bindings.len() && bindings[run_end].symbol == symbol {
                run_end += 1;
            }
            if run_end == read + 1 {
                if write != read {
                    bindings.swap(write, read);
                }
                write += 1;
            }
            read = run_end;
        }
        bindings.truncate(write);
    }
    (bindings, unresolved_inferred_locals)
}

pub(super) fn comparison_primitive_type<'program>(
    program: &'program SymbolResolvedTrees,
    mut reference: &'program TypeReference,
) -> Option<symbols::PrimitiveType> {
    loop {
        match reference {
            TypeReference::Reference(reference_) => {
                reference = program.child_type_reference(reference_.referee)
            }
            _ => return reference.primitive_type(&program.symbols),
        }
    }
}

pub(super) fn builtin_operand(scope: &DispatchScope<'_>, expression: ExpressionHandle) -> bool {
    let program = scope.program;
    let bindings = &scope.bindings;
    let expressions = &program.tables.bodies.expressions;
    match expressions.expression(expression) {
        ExpressionNode::Boolean(_) | ExpressionNode::Integer(_) | ExpressionNode::Float(_) => true,
        ExpressionNode::Name(path) => {
            !path.static_application.is_valid()
                && if !bindings.is_empty()
                    && let Ok(position) = bindings
                        .binary_search_by_key(&symbol_key(path.symbol), |binding| binding.symbol)
                {
                    (!path.head_symbol.is_valid() || path.head_symbol == path.symbol)
                        && bindings[position].primitive
                } else {
                    live_symbol(program, path.symbol)
                        && program.symbols.get(path.symbol).kind == symbols::SymbolKind::Const
                        && program
                            .const_declaration(path.symbol)
                            .and_then(|declaration| declaration.declared_type.as_ref())
                            .is_some_and(|declared_type| {
                                declared_type.primitive_type(&program.symbols).is_some()
                            })
                }
        }
        ExpressionNode::SavedSubject(saved) => {
            builtin_operand(scope, expressions.match_subject(saved.capture).subject)
        }
        // Only a saved subject uses this signature query: the call has
        // already run once before its capture, never while testing a guard.
        ExpressionNode::Call(call) => declared_call_return(program, call.target_symbol)
            .is_some_and(|reference| reference.primitive_type(&program.symbols).is_some()),
        ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
            subject_declared_type(scope, expression)
                .is_some_and(|reference| comparison_primitive_type(program, &reference).is_some())
        }
        ExpressionNode::Cast(cast) => builtin_conversion_type(program, cast).is_some(),
        ExpressionNode::Unary(unary) => builtin_operand(scope, unary.operand),
        ExpressionNode::Binary(binary) => {
            builtin_binary_subject(scope, binary)
                && builtin_operand(scope, binary.left)
                && builtin_operand(scope, binary.right)
        }
        _ => false,
    }
}

pub(super) fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

pub(super) fn scalar_value_type<'program>(
    program: &'program SymbolResolvedTrees,
    mut reference: &'program TypeReference,
) -> Option<symbols::PrimitiveType> {
    loop {
        match reference {
            TypeReference::Constrained(constrained) => {
                reference = program.child_type_reference(constrained.base_type)
            }
            TypeReference::AliasUse { expansion, .. } => reference = expansion,
            _ => return reference.primitive_type(&program.symbols),
        }
    }
}

/// Copies and ordinary reads protected by an existing shared loan remain
/// unchanged across calls. Exclusive and unknown storage retains its epoch.
pub(super) fn unchanged_subject(scope: &DispatchScope<'_>, expression: ExpressionHandle) -> bool {
    let program = scope.program;
    let bindings = &scope.bindings;
    match program.tables.bodies.expressions.expression(expression) {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::String(_) => true,
        ExpressionNode::SavedSubject(saved) => {
            saved.capture.is_valid()
                && subject_declared_type(
                    scope,
                    program
                        .tables
                        .bodies
                        .expressions
                        .match_subject(saved.capture)
                        .subject,
                )
                .is_some_and(|reference| scalar_value_type(program, &reference).is_some())
                || shared_subject(scope, expression)
        }
        ExpressionNode::Name(path) => {
            !path.static_application.is_valid()
                && if !bindings.is_empty()
                    && let Ok(position) = bindings
                        .binary_search_by_key(&symbol_key(path.symbol), |binding| binding.symbol)
                {
                    (!path.head_symbol.is_valid() || path.head_symbol == path.symbol)
                        && (bindings[position].snapshot || bindings[position].shared)
                } else {
                    live_symbol(program, path.symbol)
                        && program.symbols.get(path.symbol).kind == symbols::SymbolKind::Const
                        && program
                            .const_declaration(path.symbol)
                            .and_then(|declaration| declaration.declared_type.as_ref())
                            .is_some_and(|declared_type| {
                                scalar_value_type(program, declared_type).is_some()
                            })
                }
        }
        ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => shared_subject(scope, expression),
        ExpressionNode::Cast(cast) => {
            builtin_conversion_type(program, cast).is_some() && unchanged_subject(scope, cast.value)
        }
        ExpressionNode::Unary(unary) => unchanged_subject(scope, unary.operand),
        ExpressionNode::Binary(binary) => {
            builtin_binary_subject(scope, binary)
                && unchanged_subject(scope, binary.left)
                && unchanged_subject(scope, binary.right)
        }
        _ => false,
    }
}

/// Follow the selected storage path, not every field reachable from its
/// root. A stored exclusive reference cancels the outer shared guarantee;
/// it does not invalidate an unrelated ordinary sibling field.
pub(super) fn shared_subject(scope: &DispatchScope<'_>, expression: ExpressionHandle) -> bool {
    let program = scope.program;
    match program.tables.bodies.expressions.expression(expression) {
        ExpressionNode::Name(path) => {
            !path.static_application.is_valid()
                && (!path.head_symbol.is_valid() || path.head_symbol == path.symbol)
                && !scope.bindings.is_empty()
                && scope
                    .bindings
                    .binary_search_by_key(&symbol_key(path.symbol), |binding| binding.symbol)
                    .ok()
                    .is_some_and(|position| scope.bindings[position].shared)
        }
        ExpressionNode::Member(member) => {
            shared_subject(scope, member.receiver)
                && live_symbol(program, coverage_member_symbol(scope, member))
                && selected_member_type(scope, member)
                    .is_some_and(|reference| shared_read_type(program, reference, true))
        }
        ExpressionNode::Indexed(indexed) => {
            shared_subject(scope, indexed.collection)
                && unchanged_subject(scope, indexed.index)
                && builtin_index_element_type(scope, indexed)
                    .is_some_and(|reference| shared_read_type(program, reference, true))
        }
        ExpressionNode::SavedSubject(saved) => {
            saved.capture.is_valid()
                && shared_subject(
                    scope,
                    program
                        .tables
                        .bodies
                        .expressions
                        .match_subject(saved.capture)
                        .subject,
                )
        }
        // Forming a fresh borrow or reevaluating a call is not a loan that
        // remains live between two alternatives. Opaque access stays unknown.
        _ => false,
    }
}

/// Reference access belongs to the resolved type. Preserve a shared path
/// through ordinary inline storage, but never across an exclusive reference
/// or an opaque/atomic/external storage carrier without stability evidence.
pub(super) fn shared_read_type<'program>(
    program: &'program SymbolResolvedTrees,
    mut reference: &'program TypeReference,
    mut shared: bool,
) -> bool {
    loop {
        match reference {
            TypeReference::Reference(borrow) => {
                if borrow.access.is_exclusive() {
                    return false;
                }
                shared = true;
                reference = program.child_type_reference(borrow.referee);
            }
            TypeReference::Constrained(constrained) => {
                reference = program.child_type_reference(constrained.base_type);
            }
            TypeReference::AliasUse { expansion, .. } => reference = expansion,
            TypeReference::Named { symbol, .. } if shared && live_symbol(program, *symbol) => {
                if reference.primitive_type(&program.symbols).is_some() {
                    return true;
                }
                return ordinary_data_owner(program, *symbol).is_some();
            }
            TypeReference::Generic(application) if shared => {
                return ordinary_data_owner(program, application.base_symbol).is_some();
            }
            TypeReference::FixedArray(_) | TypeReference::Slice(_) => return shared,
            _ => return false,
        }
    }
}

pub(super) fn ordinary_data_owner(
    program: &SymbolResolvedTrees,
    symbol: SymbolHandle,
) -> Option<&DataDefinition> {
    if !live_symbol(program, symbol) {
        return None;
    }
    let data = program.data_definitions.by_symbol(symbol)?;
    (data.symbol == symbol
        && data.supply_mode == language_core::DataSupplyMode::CheckedShape
        && data.quotient.is_none())
    .then_some(data)
}

pub(super) fn selected_member_type<'program>(
    scope: &DispatchScope<'program>,
    member: &resolved::expression::TableMemberExpression,
) -> Option<&'program TypeReference> {
    let program = scope.program;
    let field = field_declared_type(scope, member.member_symbol)
        .or_else(|| nominal_member_field(scope, member).map(|field| &field.type_reference))?;
    let TypeReference::Named { symbol, .. } = field else {
        return Some(field);
    };
    let Some(receiver) = subject_declared_type(scope, member.receiver) else {
        return Some(field);
    };
    let mut carrier = receiver.as_ref();
    loop {
        match carrier {
            TypeReference::Reference(borrow) => {
                carrier = program.child_type_reference(borrow.referee)
            }
            TypeReference::Constrained(qualified) => {
                carrier = program.child_type_reference(qualified.base_type)
            }
            TypeReference::AliasUse { expansion, .. } => carrier = expansion,
            TypeReference::Generic(application) => {
                let Some(owner) = ordinary_data_owner(program, application.base_symbol) else {
                    return Some(field);
                };
                let parameters = program.data_type_parameters(owner.type_parameters);
                let arguments = program.child_type_references(application.arguments);
                // A field declared as T has the type supplied for that
                // exact parameter in this receiver's application.
                if let Some(index) = parameters
                    .iter()
                    .position(|parameter| parameter.symbol == *symbol)
                {
                    if parameters.len() != arguments.len() {
                        return None;
                    }
                    return arguments.get(index);
                }
                return Some(field);
            }
            _ => return Some(field),
        }
    }
}

pub(super) fn nominal_member_field<'program>(
    scope: &DispatchScope<'program>,
    member: &resolved::expression::TableMemberExpression,
) -> Option<&'program resolved::data::DataField> {
    let receiver = subject_declared_type(scope, member.receiver)?;
    let mut carrier = receiver.as_ref();
    loop {
        match carrier {
            TypeReference::Reference(borrow) => {
                carrier = scope.program.child_type_reference(borrow.referee)
            }
            TypeReference::Constrained(qualified) => {
                carrier = scope.program.child_type_reference(qualified.base_type)
            }
            TypeReference::AliasUse { expansion, .. } => carrier = expansion,
            TypeReference::Generic(application) => {
                // The base owns fixed fields regardless of unused arguments.
                // A field depending on unresolved T supplies no access proof;
                // do not recover polarity through the looser case lookup.
                let owner = ordinary_data_owner(scope.program, application.base_symbol)?;
                return declared_field_in(scope.program, owner, member);
            }
            _ => return declared_member_field(scope, member),
        }
    }
}

pub(super) fn builtin_binary_subject(
    scope: &DispatchScope<'_>,
    binary: &resolved::expression::TableBinaryExpression,
) -> bool {
    // A qualified operand may select an authored operation during typing;
    // an unqualified builtin operand cannot acquire a foreign operator.
    // Explicit policy/logical/bitwise operations also have builtin meaning.
    binary.policy != numerics::arithmetic::ArithmeticDomain::Exact
        || matches!(
            binary.operator,
            BinaryOperator::And
                | BinaryOperator::Or
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
        )
        || builtin_operand(scope, binary.left) && builtin_operand(scope, binary.right)
}

pub(super) fn builtin_conversion_type(
    program: &SymbolResolvedTrees,
    cast: &resolved::expression::TableCastExpression,
) -> Option<symbols::PrimitiveType> {
    if cast.form != language_core::cast_form::CastForm::Value
        || !cast.semantic_domain.is_empty()
        || cast.semantic_domain_symbol.is_valid()
        || !cast.semantic_domain_arguments.is_empty()
    {
        return None;
    }
    let types = &program.tables.declarations.child_type_references;
    types
        .is_valid(cast.target_type)
        .then(|| types.get(cast.target_type).primitive_type(&program.symbols))
        .flatten()
}
