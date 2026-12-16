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
use syntax_trees::item::Item;
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind};

use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::side_table::SideTableContext;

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
