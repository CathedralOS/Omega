/*
    Mathematical `let`/`boundary let` declarations: name resolution inside
    their signature surfaces and transparent bodies.

    Every declaration contributes its binder/parameter children as the local
    scope. `Ordinary` mathematical type arms resolve through the shared type
    pass with the binders as local type parameters — so `u: core::Level` binds
    inside `A: core::Type<u>` — and a value binder named where applied data
    takes a value binds there too, so `Length` binds inside `Vector<Length,
    Total>`. `Application` argument expressions and
    `Definition` bodies share the proposition walk and the common callable
    declaration resolver. Arrow binders are retained as
    authored names only; the typed-tree telescope owns their scoping.
*/

use crate::source_resolved::data::{TypeParameter, TypeParameterKind};
use crate::source_resolved::expression::{ExpressionNode, ExpressionTable};
use crate::source_resolved::mathematical::{MathematicalBody, MathematicalType};
use crate::source_resolved::types::{TypeReference, TypeReferenceArena};
use crate::source_symbols::SymbolTable;
use language_core::BuiltinFunction;
use symbols::FixedCoreDeclaration;

use super::propositions::assign_expression_symbols;
use super::type_references::{
    assign_type_reference_symbol_with_locals_and_constraints, bind_binder_value_arguments,
};

/// The selected foundation sort puts its argument in the level grammar. The
/// same words outside that argument keep their ordinary declaration lookup.
pub(super) fn bind_sort_level(
    symbols: &SymbolTable,
    types: &TypeReferenceArena,
    expressions: &mut ExpressionTable,
    binders: &[TypeParameter],
    reference: &TypeReference,
) -> bool {
    let TypeReference::Generic(sort) = reference else {
        return false;
    };
    if !matches!(
        symbols.fixed_core_declaration_for_symbol(sort.base_symbol),
        Some(FixedCoreDeclaration::Type | FixedCoreDeclaration::Strict)
    ) {
        return false;
    }
    let [TypeReference::ConstExpression(argument)] = types.span_or_empty(sort.arguments) else {
        return false;
    };
    let mut pending = vec![argument.expression];
    while let Some(handle) = pending.pop() {
        match expressions.expression(handle) {
            ExpressionNode::Name(path) if !path.static_application.is_valid() => {
                let [name] = expressions.name_path_members(path.members) else {
                    continue;
                };
                let Some(binder) = binders
                    .iter()
                    .rev()
                    .find(|b| b.name.as_str() == name.as_str())
                else {
                    continue;
                };
                let symbol = binder.symbol;
                let members = path.member_symbols;
                expressions.set_name_path_member_symbol_at_offset(members, 0, symbol);
                if let ExpressionNode::Name(path) = expressions.expression_mut(handle) {
                    path.head_symbol = symbol;
                    path.symbol = symbol;
                }
            }
            ExpressionNode::Call(call)
                if !call.receiver.is_valid()
                    && call.target_is_static
                    && call.machine_arguments.is_empty()
                    && call.evidence_arguments.is_empty()
                    && call.operational_acknowledgement == Default::default() =>
            {
                let function = match call.target.as_str() {
                    "max" => BuiltinFunction::LevelMaximum,
                    "succ" => BuiltinFunction::LevelSuccessor,
                    _ => continue,
                };
                if call.callee.is_valid() {
                    let ExpressionNode::Name(path) = expressions.expression(call.callee) else {
                        continue;
                    };
                    if path.static_application.is_valid()
                        || expressions.name_path_members(path.members).len() != 1
                    {
                        continue;
                    }
                }
                pending.extend_from_slice(expressions.expression_handles(call.arguments));
                let symbol = symbols
                    .builtin_function_symbol(function)
                    .expect("the builtin catalog contains universe operations");
                if let ExpressionNode::Call(call) = expressions.expression_mut(handle) {
                    call.target_symbol = symbol;
                }
            }
            _ => {}
        }
    }
    true
}

pub(super) fn assign_mathematical_expression_symbols(
    program: &mut crate::source_resolved::SymbolResolvedTrees,
    symbols: &SymbolTable,
) {
    let data_type_parameters = &mut program.tables.declarations.data_type_parameters;
    let mathematical_parameters = &program.tables.declarations.mathematical_parameters;
    let mathematical_types = &mut program.tables.declarations.mathematical_types;
    let child_type_references = &mut program.tables.declarations.child_type_references;
    let type_constraints = &program.tables.types.constraints;
    let expressions = &mut program.tables.bodies.expressions;
    let definitions = &program.roots.mathematical_definitions;
    // The parameters of each data declaration that takes a value. A
    // definition's type that applies one names the definition's own value
    // binders where those parameters stand.
    let indexed_data = program
        .roots
        .data_definitions
        .iter()
        .filter_map(|data| {
            let parameters = data_type_parameters.span_or_empty(data.type_parameters);
            parameters
                .iter()
                .any(|parameter| {
                    matches!(
                        parameter.kind,
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                    )
                })
                .then(|| (data.symbol, parameters.to_vec()))
        })
        .collect::<Vec<_>>();
    let declared = |symbol| {
        indexed_data
            .iter()
            .find(|(data, _)| *data == symbol)
            .map(|(_, parameters)| parameters.clone())
    };

    for definition in definitions {
        let mut local_type_parameters = Vec::with_capacity(definition.binders.len());
        for binder in data_type_parameters.span_mut_or_empty(definition.binders) {
            if let TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } = &mut binder.kind
            {
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    type_reference,
                );
                bind_binder_value_arguments(
                    symbols,
                    expressions,
                    &declared,
                    child_type_references,
                    &local_type_parameters,
                    type_reference,
                );
            }
            local_type_parameters.push(binder.clone());
        }

        let mut worklist = vec![definition.result];
        for parameter in mathematical_parameters.span_or_empty(definition.parameters) {
            worklist.push(parameter.ty);
        }
        while let Some(handle) = worklist.pop() {
            let mut node = mathematical_types.get(handle).clone();
            match &mut node {
                MathematicalType::Ordinary(reference) => {
                    assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &local_type_parameters,
                        reference,
                    );
                    bind_binder_value_arguments(
                        symbols,
                        expressions,
                        &declared,
                        child_type_references,
                        &local_type_parameters,
                        reference,
                    );
                }
                MathematicalType::Arrow {
                    domain, codomain, ..
                } => {
                    worklist.push(*domain);
                    worklist.push(*codomain);
                }
                MathematicalType::Application { callee, arguments } => {
                    worklist.push(*callee);
                    for argument in expressions.expression_handles(*arguments).to_vec() {
                        assign_expression_symbols(
                            expressions,
                            child_type_references,
                            type_constraints,
                            symbols,
                            definition.symbol,
                            &local_type_parameters,
                            argument,
                        );
                    }
                }
            }
            *mathematical_types.get_mut(handle) = node;
        }

        let mut body_type_parameters = local_type_parameters.clone();
        for parameter in mathematical_parameters.span_or_empty(definition.parameters) {
            body_type_parameters.push(crate::source_resolved::data::TypeParameter {
                symbol: parameter.symbol,
                name: parameter.name.clone(),
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            });
        }

        let (arrow_binders, term) = match definition.body {
            MathematicalBody::Definition(term) => (arena::HandleSpan::empty(), term),
            MathematicalBody::DependentArrow { binders, body } => (binders, body),
            MathematicalBody::Assumption => continue,
        };
        let mut arrow_worklist: Vec<_> = mathematical_parameters
            .span_or_empty(arrow_binders)
            .iter()
            .map(|parameter| parameter.ty)
            .collect();
        while let Some(handle) = arrow_worklist.pop() {
            let mut node = mathematical_types.get(handle).clone();
            match &mut node {
                MathematicalType::Ordinary(reference) => {
                    assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &body_type_parameters,
                        reference,
                    );
                    bind_binder_value_arguments(
                        symbols,
                        expressions,
                        &declared,
                        child_type_references,
                        &body_type_parameters,
                        reference,
                    );
                }
                MathematicalType::Arrow {
                    domain, codomain, ..
                } => {
                    arrow_worklist.push(*domain);
                    arrow_worklist.push(*codomain);
                }
                MathematicalType::Application { callee, arguments } => {
                    arrow_worklist.push(*callee);
                    for argument in expressions.expression_handles(*arguments).to_vec() {
                        assign_expression_symbols(
                            expressions,
                            child_type_references,
                            type_constraints,
                            symbols,
                            definition.symbol,
                            &body_type_parameters,
                            argument,
                        );
                    }
                }
            }
            *mathematical_types.get_mut(handle) = node;
        }
        assign_expression_symbols(
            expressions,
            child_type_references,
            type_constraints,
            symbols,
            definition.symbol,
            &body_type_parameters,
            term,
        );
    }
}
