use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use arena::Arena;
use symbols::{SymbolHandle, SymbolKind};

use crate::resolution::names::top_level::next_child_of_kind;
use crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints;
use crate::source_resolved::data::TypeParameterKind;

pub(in crate::resolution::names) fn assign_root_operator_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
) {
    let type_constraints = &program.tables.types.constraints;
    let declarations = &mut program.tables.declarations;
    let data_type_parameters = &mut declarations.data_type_parameters;
    let state_parameters = &mut declarations.state_parameters;
    let child_type_references = &mut declarations.child_type_references;
    program.roots.operators.for_each_mut(|operator| {
        assign_operator_children(
            symbols,
            data_type_parameters,
            state_parameters,
            child_type_references,
            type_constraints,
            operator,
        );
    });
}

pub(in crate::resolution::names) fn assign_operator_symbols(
    symbols: &SymbolTable,
    siblings: &mut impl Iterator<Item = SymbolHandle>,
    data_type_parameters: &mut Arena<crate::source_resolved::data::TypeParameter>,
    state_parameters: &mut Arena<crate::source_resolved::signature::StateParameter>,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<crate::source_resolved::types::TypeConstraint>,
    operator: &mut crate::source_resolved::operator::OperatorDefinition,
) {
    let declaration = next_child_of_kind(siblings, symbols, SymbolKind::Operator);
    if !operator.symbol.is_valid() {
        operator.symbol = declaration;
    }
    assign_operator_children(
        symbols,
        data_type_parameters,
        state_parameters,
        child_type_references,
        type_constraints,
        operator,
    );
}

fn assign_operator_children(
    symbols: &SymbolTable,
    data_type_parameters: &mut Arena<crate::source_resolved::data::TypeParameter>,
    state_parameters: &mut Arena<crate::source_resolved::signature::StateParameter>,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<crate::source_resolved::types::TypeConstraint>,
    operator: &mut crate::source_resolved::operator::OperatorDefinition,
) {
    let mut operator_children = symbols.child_handles(operator.symbol).into_iter().flatten();

    for type_parameter in data_type_parameters.span_mut_or_empty(operator.type_parameters) {
        type_parameter.symbol =
            next_child_of_kind(&mut operator_children, symbols, SymbolKind::TypeParameter);
    }
    let local_type_parameters = data_type_parameters
        .span_or_empty(operator.type_parameters)
        .to_vec();
    for index in 0..operator.type_parameters.len() {
        let kind = data_type_parameters.span_or_empty(operator.type_parameters)[index]
            .kind
            .clone();
        let mut resolved_kind = kind;
        let type_reference = match &mut resolved_kind {
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => type_reference,
            _ => continue,
        };
        assign_type_reference_symbol_with_locals_and_constraints(
            symbols,
            child_type_references,
            type_constraints,
            &local_type_parameters,
            type_reference,
        );
        data_type_parameters.span_mut_or_empty(operator.type_parameters)[index].kind =
            resolved_kind;
    }
    for parameter in state_parameters.span_mut_or_empty(operator.parameters) {
        parameter.symbol =
            next_child_of_kind(&mut operator_children, symbols, SymbolKind::Parameter);
        assign_type_reference_symbol_with_locals_and_constraints(
            symbols,
            child_type_references,
            type_constraints,
            &local_type_parameters,
            &mut parameter.type_reference,
        );
    }
    if let Some(return_type) = &mut operator.return_type {
        assign_type_reference_symbol_with_locals_and_constraints(
            symbols,
            child_type_references,
            type_constraints,
            &local_type_parameters,
            return_type,
        );
    }
}
