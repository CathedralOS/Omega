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

const STACK_OPERAND_CAPACITY: usize = 4;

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
    let super::spellings::OperatorOperandBindings {
        types: bindings,
        constants: const_bindings,
    } = if operand_types.len() <= STACK_OPERAND_CAPACITY {
        let mut operands = [super::OperandType::Unknown; STACK_OPERAND_CAPACITY];
        for (slot, reference) in operands.iter_mut().zip(operand_types.iter().copied()) {
            *slot = super::OperandType::from_reference(reference);
        }
        super::spellings::operand_bindings_with_indexed_collection(
            program,
            operator,
            &operands[..operand_types.len()],
            indexed_collection,
        )?
    } else {
        let operands = operand_types
            .iter()
            .copied()
            .map(super::OperandType::from_reference)
            .collect::<Vec<_>>();
        super::spellings::operand_bindings_with_indexed_collection(
            program,
            operator,
            &operands,
            indexed_collection,
        )?
    };
    closed_operand_arguments(program, type_parameters, &bindings, &const_bindings)
}

pub(super) fn closed_operand_arguments(
    program: &TypedTrees,
    type_parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
    const_bindings: &[OperatorConstBinding],
) -> Option<Vec<ClosedOperatorApplicationArgument>> {
    if type_parameters.is_empty() {
        return Some(Vec::new());
    }
    let mut application = Vec::with_capacity(type_parameters.len());
    for parameter in type_parameters {
        match parameter.kind {
            crate::source_state::data::TypeParameterKind::Type => {
                let (_, argument) = bindings
                    .iter()
                    .find(|(symbol, _)| *symbol == parameter.symbol)?;
                if !closed_boundary_application_type(program, *argument) {
                    return None;
                }
                application.push(ClosedOperatorApplicationArgument::Type {
                    binder_symbol: parameter.symbol,
                    type_reference: *argument,
                });
            }
            crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference } => {
                if !closed_boundary_application_type(program, type_reference) {
                    return None;
                }
                let OperatorConstBinding { value, .. } = const_bindings
                    .iter()
                    .find(|binding| binding.symbol == parameter.symbol)?;
                application.push(ClosedOperatorApplicationArgument::Const {
                    binder_symbol: parameter.symbol,
                    declared_carrier: type_reference,
                    value: value.clone(),
                });
            }
            crate::source_state::data::TypeParameterKind::Proof { .. }
            | crate::source_state::data::TypeParameterKind::Machine { .. }
            | crate::source_state::data::TypeParameterKind::Implementation
            | crate::source_state::data::TypeParameterKind::Proposition { .. } => return None,
        }
    }
    Some(application)
}

fn closed_boundary_application_type(
    program: &TypedTrees,
    mut type_reference: TypeReferenceHandle,
) -> bool {
    loop {
        if !type_reference.is_valid() {
            return false;
        }
        match program.type_reference_table.type_reference(type_reference) {
            TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                if lifetime.is_some() {
                    return false;
                }
                type_reference = *referee;
            }
            TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Callable { .. } => return false,
            TypeReferenceNode::FixedArray { element_type, .. } => {
                if program.closed_fixed_array_length(type_reference).is_none() {
                    return false;
                }
                type_reference = *element_type;
            }
            TypeReferenceNode::Slice { element_type } => {
                type_reference = *element_type;
            }
            TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                return lifetime_arguments.is_empty()
                    && closed_boundary_application_nominal(
                        program,
                        *base_symbol,
                        base_name.as_str(),
                    )
                    && program
                        .type_reference_handles(*arguments)
                        .iter()
                        .all(|argument| closed_boundary_application_type(program, *argument));
            }
            TypeReferenceNode::Named { symbol, name } => {
                return closed_boundary_application_nominal(program, *symbol, name.as_str());
            }
            TypeReferenceNode::Unit => return true,
        }
    }
}

fn closed_boundary_application_nominal(
    program: &TypedTrees,
    symbol: SymbolHandle,
    name: &str,
) -> bool {
    if symbol.is_valid()
        && matches!(
            program.symbols.get(symbol).kind,
            SymbolKind::BuiltinType | SymbolKind::Data
        )
    {
        return true;
    }
    application_identity::const_value::CanonicalConstValue::from_atom(name).is_some()
        || name.parse::<i128>().is_ok()
}
