//! Read and materialize closed `|reflect|::CallableInfo` and `[|reflect|::CallableInfo; N]`
//! static arguments using the same visibility and declaration checks as `|reflect|::callable(..)`.

use crate::TypedTrees;
use crate::data::TypeParameterKind;
use crate::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableStructLiteral,
    TableStructLiteralField,
};
use crate::reflection::CallableDescription;
use crate::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
use symbols::SymbolHandle;

use super::{Operand, Served, Stop, Value, unserved};

/// The core `|reflect|::CallableInfo` declaration if `reference` names it.
pub(super) fn callable_info_symbol(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<SymbolHandle> {
    if !reference.is_valid() || !program.contains_type_reference(reference) {
        return None;
    }
    let symbol = match program.type_reference_node(reference) {
        TypeReferenceNode::Named { symbol, .. } => *symbol,
        TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
        _ => return None,
    };
    (symbol.is_valid()
        && program.core_vocabulary(symbol)
            == Some(CoreVocabulary::Reflection(
                ReflectionDeclaration::CallableInfo,
            )))
    .then_some(symbol)
}

/// The core `|reflect|::CallableInfo` element symbol and expected length if
/// `reference` is `[|reflect|::CallableInfo; N]` with a closed or earlier-bound `N`.
pub(super) fn callable_info_array_shape(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    earlier: &[Operand],
) -> Option<(SymbolHandle, usize)> {
    if !reference.is_valid() || !program.contains_type_reference(reference) {
        return None;
    }
    let TypeReferenceNode::FixedArray {
        element_type,
        length,
    } = program.type_reference_node(reference)
    else {
        return None;
    };
    let symbol = callable_info_symbol(program, *element_type)?;
    let count = match length {
        FixedArrayLength::Literal(count) => *count,
        FixedArrayLength::ConstParameter { symbol: param, .. } => {
            let value = earlier
                .iter()
                .find(|operand| operand.parameter == *param)
                .and_then(|operand| match &operand.closed_value {
                    Some(Value::Integer(literal)) => literal.value_u64(),
                    _ => None,
                })?;
            usize::try_from(value).ok()?
        }
        FixedArrayLength::Expression(length_ref) => {
            if let Some(count) = program.closed_fixed_array_length(reference) {
                count
            } else {
                let param = match program.type_reference_node(*length_ref) {
                    TypeReferenceNode::Named { symbol, .. } => *symbol,
                    TypeReferenceNode::ConstExpression(expr) => {
                        match program.expression_table.expression(*expr) {
                            ExpressionNode::Name(path) => path.symbol,
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                let value = earlier
                    .iter()
                    .find(|operand| operand.parameter == param)
                    .and_then(|operand| match &operand.closed_value {
                        Some(Value::Integer(literal)) => literal.value_u64(),
                        _ => None,
                    })?;
                usize::try_from(value).ok()?
            }
        }
        FixedArrayLength::ConstCall { .. } => return None,
    };
    Some((symbol, count))
}

pub(super) fn read_single(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
    supplying_owner: SymbolHandle,
) -> Served<CallableDescription> {
    let expression = const_expression(program, argument).ok_or_else(|| {
        Stop::Rejected(
            "a `CallableInfo` const argument must be a checked `|reflect|::callable(..)` description"
                .into(),
        )
    })?;
    read_callable_expression(program, expression, supplying_owner)
}

pub(super) fn read_array(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
    expected_len: usize,
    supplying_owner: SymbolHandle,
) -> Served<Vec<CallableDescription>> {
    let expression = const_expression(program, argument).ok_or_else(|| {
        Stop::Rejected(
            "a `[CallableInfo; N]` const argument must be an array literal of `|reflect|::callable(..)` descriptions"
                .into(),
        )
    })?;
    let ExpressionNode::ArrayLiteral(elements) = program.expression_table.expression(expression)
    else {
        return Err(Stop::Rejected(
            "a `[CallableInfo; N]` const argument must be an array literal of `|reflect|::callable(..)` descriptions"
                .into(),
        ));
    };
    let handles = program.expression_table.expression_handles(*elements);
    if handles.len() != expected_len {
        return Err(Stop::Rejected(format!(
            "callable route list has {} entries, but its declared length is {expected_len}",
            handles.len()
        )));
    }
    let mut descriptions = Vec::with_capacity(handles.len());
    for &element in handles {
        descriptions.push(read_callable_expression(program, element, supplying_owner)?);
    }
    Ok(descriptions)
}

fn const_expression(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
) -> Option<ExpressionHandle> {
    if !argument.type_reference.is_valid()
        || !program.contains_type_reference(argument.type_reference)
    {
        return None;
    }
    match program.type_reference_node(argument.type_reference) {
        TypeReferenceNode::ConstExpression(expression)
            if program.expression_table.expression_is_valid(*expression) =>
        {
            Some(*expression)
        }
        _ => None,
    }
}

fn read_callable_expression(
    program: &TypedTrees,
    expression: ExpressionHandle,
    supplying_owner: SymbolHandle,
) -> Served<CallableDescription> {
    let ExpressionNode::Call(call) = program.expression_table.expression(expression) else {
        return Err(Stop::Rejected(
            "a `CallableInfo` const argument must be a checked `|reflect|::callable(..)` description"
                .into(),
        ));
    };
    let query = program
        .machine_by_symbol(call.target_symbol)
        .or_else(|| program.machine_holding_state(call.target_symbol));
    if !query.is_some_and(|query| {
        program.core_vocabulary(query.symbol)
            == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
    }) {
        return Err(Stop::Rejected(
            "a `CallableInfo` const argument must be a checked `|reflect|::callable(..)` description"
                .into(),
        ));
    }
    if !call.machine_arguments.is_empty() {
        return Err(Stop::Rejected(
            "callable description accepts no static query arguments".into(),
        ));
    }
    let [operand] = program.expression_table.expression_handles(call.arguments) else {
        return Err(Stop::Rejected(
            "callable description requires exactly one declaration path".into(),
        ));
    };
    let selected = program
        .declaration_operand_from_expression(*operand)
        .map_err(|reason| Stop::Rejected(reason.to_owned()))?;
    let author_span = program
        .symbols
        .symbol_provenance_source_span(supplying_owner)
        .ok_or_else(|| unserved("callable description requires its retained lexical author"))?;
    if !selected.symbol.is_valid()
        || !program
            .symbols
            .source_reference_may_select_symbol(author_span, selected.symbol)
    {
        return Err(Stop::Rejected(
            "callable description is outside its author's declaration scope".into(),
        ));
    }
    crate::source_state::reflection::construction::callable_description_identity(
        program,
        &selected,
        supplying_owner,
    )
    .map_err(Stop::Rejected)
}

pub(super) fn identity(description: &CallableDescription) -> String {
    let mut out = String::from(if description.0 {
        "callable:req:"
    } else {
        "callable:mach:"
    });
    for bytes in &description.1 {
        out.push_str(&format!("{}:", bytes.len()));
        for byte in bytes {
            out.push_str(&format!("{byte:02x}"));
        }
        out.push(';');
    }
    out
}

pub(super) fn array_identity(descriptions: &[CallableDescription]) -> String {
    let mut out = format!("callable_array:{}:[", descriptions.len());
    for (index, description) in descriptions.iter().enumerate() {
        if index != 0 {
            out.push(',');
        }
        out.push_str(&identity(description));
    }
    out.push(']');
    out
}

pub(super) fn materialize(
    program: &mut TypedTrees,
    data_symbol: SymbolHandle,
    description: &CallableDescription,
) -> Served<ExpressionNode> {
    let definition = program
        .data_definition_by_symbol(data_symbol)
        .ok_or(Stop::Defect("CallableInfo lost its data declaration"))?
        .clone();
    let variant_name = if description.0 {
        "Requirement"
    } else {
        "Machine"
    };
    let variant = program
        .data_members(&definition)
        .iter()
        .filter_map(|member| member.as_variant())
        .find(|case| case.name.as_str() == variant_name)
        .ok_or(Stop::Defect("CallableInfo lost its declared variant"))?
        .clone();
    let payload = program.data_payload_fields(&variant).to_vec();
    let names = [
        "declaration_identity",
        "callable_identity",
        "source_revision",
    ];
    if payload.len() != names.len() {
        return Err(Stop::Defect(
            "CallableInfo variant lost its identity fields",
        ));
    }
    let mut fields = Vec::with_capacity(names.len());
    for (declared, (expected, bytes)) in payload.iter().zip(names.into_iter().zip(&description.1)) {
        if declared.name.as_str() != expected || !declared.symbol.is_valid() {
            return Err(Stop::Defect(
                "CallableInfo variant field differs from its declared identity field",
            ));
        }
        let value = program
            .expression_table
            .insert(ExpressionNode::String(bytes.clone().into()));
        fields.push(TableStructLiteralField {
            name: declared.name.clone(),
            field_symbol: declared.symbol,
            value,
        });
    }
    let fields = program.expression_table.insert_struct_fields(fields);
    Ok(ExpressionNode::StructLiteral(TableStructLiteral {
        type_name: definition.name,
        type_symbol: definition.symbol,
        case_name: Some(variant.name),
        case_symbol: Some(variant.symbol),
        fields,
        ..TableStructLiteral::default()
    }))
}

pub(super) fn materialize_array(
    program: &mut TypedTrees,
    data_symbol: SymbolHandle,
    descriptions: &[CallableDescription],
) -> Served<ExpressionNode> {
    let mut elements = Vec::with_capacity(descriptions.len());
    for description in descriptions {
        let node = materialize(program, data_symbol, description)?;
        elements.push(program.expression_table.insert(node));
    }
    Ok(ExpressionNode::ArrayLiteral(
        program.expression_table.insert_expression_handles(elements),
    ))
}

/// Whether `parameter` expects a `CallableInfo` or `[CallableInfo; N]` const argument.
pub(super) fn is_callable_info_const_parameter(
    program: &TypedTrees,
    kind: &TypeParameterKind,
    earlier: &[Operand],
) -> bool {
    let TypeParameterKind::Const { type_reference } = kind else {
        return false;
    };
    callable_info_symbol(program, *type_reference).is_some()
        || callable_info_array_shape(program, *type_reference, earlier).is_some()
}
