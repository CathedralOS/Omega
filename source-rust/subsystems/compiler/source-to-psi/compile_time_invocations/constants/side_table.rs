//! Side-table constant evaluation and validation over frozen
//! `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable, &PreparedSideTable)`.
//!
//! Reads evaluated compile-time constants from [`prepared_source::side_table::PreparedSideTable`]
//! without touching legacy `TypedTrees`, validates unrestricted constant types,
//! and converts folded scalars into [`build_model::values::BuildTimeValue`] and
//! canonical encodings.

use diagnostics::{Diagnostic, DriverRefusalKind};
use numeric_literals::EvaluatedConstant;
use prepared_source::side_table::{PreparedConstValue, PreparedSideTable};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_interpreter::TerminalScalarValue;
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::side_table::{
    SideTableContext, SideTableExecutionRequest, settle_side_table_demands,
};

/// One compile-time constant evaluated directly from additive side-tables.
#[derive(Debug, Clone, PartialEq)]
pub struct SideTableEvaluatedConstant {
    pub symbol_id: u32,
    pub name: String,
    pub value: PreparedConstValue,
    pub build_time_value: Option<BuildTimeValue>,
    pub canonical_encoding: Option<String>,
}

/// Evaluates and validates all `Item::Const` declarations directly from additive
/// side-tables without reading `TypedTrees`.
///
/// Fails closed if `prepared` contains constant refusals, if any constant has a
/// reference type, or if any resolved constant has no folded value.
pub fn evaluate_constants_from_side_tables(
    context: &SideTableContext<'_>,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let mut results = Vec::new();

    for &item_handle in &context.syntax.roots.items {
        let Item::Const(constant) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let symbol_id = symbol.raw();
        let name = constant.name.as_str(context.syntax).to_owned();

        // Reject reference-typed constants (constants must carry unrestricted values).
        if let Some(item_slot) = context.dense_index.item_slot(item_handle)
            && let Some(declared_type) = context.typed.item_type(item_slot)
            && !type_is_unrestricted_const_carrier(context, declared_type)
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "constant `{name}` must have an unrestricted value type"
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            );
            continue;
        }

        let Some(value) = context.prepared.symbol_const_value(symbol_id) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "constant `{name}` has no evaluated side-table value"
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            );
            continue;
        };

        let build_time_value = prepared_const_to_build_time_value(context.prepared, value);
        let canonical_encoding = canonical_const_encoding(context.prepared, value);
        results.push(SideTableEvaluatedConstant {
            symbol_id,
            name,
            value,
            build_time_value,
            canonical_encoding,
        });
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    results.sort_unstable_by_key(|entry| entry.symbol_id);
    Ok(results)
}

/// Settles any unevaluated `Item::Const` declarations whose initializers are
/// direct calls to prepared pure compile-time helper machines (with constant
/// scalar arguments), installs their evaluated results into `prepared`, and
/// returns the complete validated [`SideTableEvaluatedConstant`] roster.
pub fn prepare_constants_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    let mut requests = Vec::new();
    for &item_handle in &syntax.roots.items {
        let Item::Const(constant) = syntax.items.item(item_handle) else {
            continue;
        };
        let Some(symbol) = resolved.item_symbol(dense_index, item_handle) else {
            continue;
        };
        let symbol_id = symbol.raw();
        if prepared.symbol_const_value(symbol_id).is_some() {
            continue;
        }
        let initializer = constant.value();
        if !initializer.is_valid() {
            continue;
        }
        let ExpressionNode::Call(call) = syntax.expressions.expression(initializer) else {
            continue;
        };
        let callee_symbol = resolved
            .expression_symbol(dense_index, initializer)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| resolved.expression_symbol(dense_index, call.callee))
                    .flatten()
            })
            .map(|sym| sym.raw());
        let Some(callee_symbol_id) = callee_symbol else {
            continue;
        };
        let entry_specialization =
            prepared
                .find_specialization(callee_symbol_id, &[])
                .or_else(|| {
                    let explicit_static_args = if !call.machine_arguments.is_empty() {
                        &call.machine_arguments[..]
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = syntax.expressions.expression(call.callee)
                    {
                        &application.arguments[..]
                    } else {
                        &[]
                    };
                    if explicit_static_args.is_empty() {
                        return None;
                    }
                    let mut matched = None;
                    for raw_index in 0..prepared.specialization_count() {
                        let spec_id =
                            prepared_source::side_table::SpecId::from_zero_based(raw_index);
                        let Some(header) = prepared.specialization(spec_id) else {
                            continue;
                        };
                        if header.declaration_symbol_id == callee_symbol_id
                            && prepared.specialization_type_args(spec_id).len()
                                == explicit_static_args.len()
                        {
                            if matched.is_some() {
                                return None;
                            }
                            matched = Some(spec_id);
                        }
                    }
                    matched
                });
        let Some(entry_specialization) = entry_specialization else {
            continue;
        };
        let mut scalar_arguments = Vec::new();
        let mut all_scalar_args_const = true;
        for &arg_expr in syntax.expressions.expression_handles(call.arguments) {
            let Some(arg_slot) = dense_index.expression_slot(arg_expr) else {
                all_scalar_args_const = false;
                break;
            };
            let Some(const_val) = prepared.expression_const_value(arg_slot) else {
                all_scalar_args_const = false;
                break;
            };
            match const_val {
                PreparedConstValue::Int(v) => {
                    let Some(scalar) = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Signed,
                        64,
                    )
                    .ok()
                    .and_then(|ty| {
                        TerminalScalarValue::from_integer_big(ty, bignum::BigInt::from(v))
                    }) else {
                        all_scalar_args_const = false;
                        break;
                    };
                    scalar_arguments.push(scalar);
                }
                PreparedConstValue::Uint(v) => {
                    let Some(scalar) = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .ok()
                    .and_then(|ty| {
                        TerminalScalarValue::from_integer_big(ty, bignum::BigInt::from(v))
                    }) else {
                        all_scalar_args_const = false;
                        break;
                    };
                    scalar_arguments.push(scalar);
                }
                PreparedConstValue::Bool(v) => {
                    scalar_arguments.push(TerminalScalarValue::Boolean(v));
                }
                _ => {
                    all_scalar_args_const = false;
                    break;
                }
            }
        }
        if all_scalar_args_const {
            requests.push(SideTableExecutionRequest::Constant {
                symbol_id,
                entry_specialization,
                scalar_arguments,
                prerequisites: Vec::new(),
            });
        }
    }

    if !requests.is_empty() {
        settle_side_table_demands(syntax, dense_index, resolved, typed, prepared, &requests)?;
    }

    let context = SideTableContext {
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
    };
    evaluate_constants_from_side_tables(&context)
}

/// Resolves the concrete element count of a fixed-size array [`TypeId`] using
/// `TypedSideTable::type_pool` and `PreparedSideTable` without touching `TypedTrees`.
pub fn resolve_array_extent_from_side_tables(
    context: &SideTableContext<'_>,
    array_type: TypeId,
) -> Option<u64> {
    match context.typed.type_pool.array_extent(array_type) {
        FixedArrayExtent::Literal(length) => Some(length),
        FixedArrayExtent::ConstParameter { symbol_slot } => {
            match context.prepared.symbol_const_value(symbol_slot)? {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            }
        }
        FixedArrayExtent::Expression {
            type_reference_slot,
            ..
        } => {
            let value = context
                .prepared
                .expression_const_value(type_reference_slot)?;
            match value {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            }
        }
        FixedArrayExtent::Missing => None,
    }
}

/// Converts a compact [`PreparedConstValue`] into a [`BuildTimeValue`] when
/// representable as a scalar or text value.
pub fn prepared_const_to_build_time_value(
    prepared: &PreparedSideTable,
    value: PreparedConstValue,
) -> Option<BuildTimeValue> {
    match value {
        PreparedConstValue::Uint(unsigned_value) => {
            Some(BuildTimeValue::Int(unsigned_value as i64))
        }
        PreparedConstValue::Int(signed_value) => Some(BuildTimeValue::Int(signed_value)),
        PreparedConstValue::Bool(flag) => Some(BuildTimeValue::Bool(flag)),
        PreparedConstValue::FloatBits(bits) => Some(BuildTimeValue::Int(bits as i64)),
        PreparedConstValue::NullaryCase { symbol_id } => Some(BuildTimeValue::Case {
            variant: format!("symbol:{symbol_id}"),
            payload: Vec::new(),
        }),
        PreparedConstValue::EvaluatedRef { index } => {
            match prepared.evaluated_constants.get(index as usize)? {
                EvaluatedConstant::Encoded(encoded) => {
                    if let Some(text) = encoded.strip_prefix("string:") {
                        Some(BuildTimeValue::Text(text.as_bytes().to_vec()))
                    } else {
                        Some(BuildTimeValue::Text(encoded.as_bytes().to_vec()))
                    }
                }
                EvaluatedConstant::UndeterminedNaN(_) => None,
            }
        }
    }
}

fn canonical_const_encoding(
    prepared: &PreparedSideTable,
    value: PreparedConstValue,
) -> Option<String> {
    match value {
        PreparedConstValue::Uint(unsigned_value) => Some(format!("uint:{unsigned_value}")),
        PreparedConstValue::Int(signed_value) => Some(format!("int:{signed_value}")),
        PreparedConstValue::Bool(flag) => Some(format!("bool:{flag}")),
        PreparedConstValue::FloatBits(bits) => Some(format!("float_bits:{bits:016x}")),
        PreparedConstValue::NullaryCase { symbol_id } => Some(format!("case:{symbol_id}")),
        PreparedConstValue::EvaluatedRef { index } => prepared
            .evaluated_constants
            .get(index as usize)
            .and_then(|evaluated| evaluated.encoding().map(str::to_owned)),
    }
}

fn type_is_unrestricted_const_carrier(context: &SideTableContext<'_>, type_id: TypeId) -> bool {
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    !matches!(row.kind, TypeKind::Reference | TypeKind::Slice)
}
