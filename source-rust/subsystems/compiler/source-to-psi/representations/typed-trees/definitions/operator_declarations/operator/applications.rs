use application_identity::const_value::CanonicalConstIdentity;
use symbols::{SymbolHandle, SymbolKind};

use crate::source_state::TypedTrees;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

use super::{OperatorConstBinding, OperatorDefinition};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ClosedOperatorApplicationArgument {
    Type {
        binder_symbol: SymbolHandle,
        type_reference: TypeReferenceHandle,
    },
    Const {
        binder_symbol: SymbolHandle,
        declared_carrier: TypeReferenceHandle,
        value: CanonicalConstIdentity,
    },
}

/// An ordinary call infers the declaration's lifetimes from its actual loans.
/// Its explicit specialization arguments contain only types and constants.
pub fn operator_call_arguments(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    operand_types: &[Option<TypeReferenceHandle>],
) -> Option<Vec<ClosedOperatorApplicationArgument>> {
    let indexed_collection = matches!(
        operator.spelling,
        Some(super::OperatorSpelling::Index | super::OperatorSpelling::Range)
    );
    closed_application_for_operands(program, operator, operand_types, indexed_collection)
}

fn closed_application_for_operands(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    operand_types: &[Option<TypeReferenceHandle>],
    indexed_collection: bool,
) -> Option<Vec<ClosedOperatorApplicationArgument>> {
    let type_parameters = program.operator_type_parameters(operator);
    if type_parameters.iter().any(|parameter| {
        !matches!(
            parameter.kind,
            crate::source_state::data::TypeParameterKind::Type
                | crate::source_state::data::TypeParameterKind::Const { .. }
        )
    }) {
        return None;
    }
    let operands = operand_types
        .iter()
        .copied()
        .map(super::OperandType::from_reference)
        .collect::<Vec<_>>();
    let super::spellings::OperatorOperandBindings {
        types: bindings,
        constants: const_bindings,
    } = super::spellings::operand_bindings_with_indexed_collection(
        program,
        operator,
        &operands,
        indexed_collection,
    )?;
    closed_operand_arguments(program, type_parameters, &bindings, &const_bindings)
}

pub(super) fn closed_operand_arguments(
    program: &TypedTrees,
    type_parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
    const_bindings: &[OperatorConstBinding],
) -> Option<Vec<ClosedOperatorApplicationArgument>> {
    let application = type_parameters
        .iter()
        .map(|parameter| match parameter.kind {
            crate::source_state::data::TypeParameterKind::Type => bindings
                .iter()
                .find_map(|(symbol, argument)| {
                    (*symbol == parameter.symbol).then_some(
                        ClosedOperatorApplicationArgument::Type {
                            binder_symbol: parameter.symbol,
                            type_reference: *argument,
                        },
                    )
                })
                .filter(|argument| match argument {
                    ClosedOperatorApplicationArgument::Type { type_reference, .. } => {
                        closed_boundary_application_type(program, *type_reference)
                    }
                    ClosedOperatorApplicationArgument::Const { .. } => false,
                }),
            crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference } => {
                const_bindings
                    .iter()
                    .find_map(|OperatorConstBinding { symbol, value, .. }| {
                        (*symbol == parameter.symbol).then_some(
                            ClosedOperatorApplicationArgument::Const {
                                binder_symbol: parameter.symbol,
                                declared_carrier: type_reference,
                                value: value.clone(),
                            },
                        )
                    })
                    .filter(|_| closed_boundary_application_type(program, type_reference))
            }
            crate::source_state::data::TypeParameterKind::Proof { .. }
            | crate::source_state::data::TypeParameterKind::Machine { .. }
            | crate::source_state::data::TypeParameterKind::Implementation
            | crate::source_state::data::TypeParameterKind::Proposition { .. } => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(application)
}

fn closed_boundary_application_type(
    program: &TypedTrees,
    type_reference: TypeReferenceHandle,
) -> bool {
    if !type_reference.is_valid() {
        return false;
    }
    match program.type_reference_table.type_reference(type_reference) {
        TypeReferenceNode::Reference {
            referee, lifetime, ..
        } => lifetime.is_none() && closed_boundary_application_type(program, *referee),
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Callable { .. } => false,
        TypeReferenceNode::FixedArray { element_type, .. } => {
            program.closed_fixed_array_length(type_reference).is_some()
                && closed_boundary_application_type(program, *element_type)
        }
        TypeReferenceNode::Slice { element_type } => {
            closed_boundary_application_type(program, *element_type)
        }
        TypeReferenceNode::Generic {
            base_symbol,
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            lifetime_arguments.is_empty()
                && closed_boundary_application_nominal(program, *base_symbol, base_name.as_str())
                && program
                    .type_reference_handles(*arguments)
                    .iter()
                    .all(|argument| closed_boundary_application_type(program, *argument))
        }
        TypeReferenceNode::Named { symbol, name } => {
            closed_boundary_application_nominal(program, *symbol, name.as_str())
        }
        TypeReferenceNode::Unit => true,
    }
}

fn closed_boundary_application_nominal(
    program: &TypedTrees,
    symbol: SymbolHandle,
    name: &str,
) -> bool {
    if application_identity::const_value::CanonicalConstValue::from_atom(name).is_some()
        || name.parse::<i128>().is_ok()
    {
        return true;
    }
    symbol.is_valid()
        && matches!(
            program.symbols.get(symbol).kind,
            SymbolKind::BuiltinType | SymbolKind::Data
        )
}
