// Evaluates, settles, and validates `Item::Const` declarations and fixed-array extents from Stage 02–04 side-tables.

use diagnostics::{CheckingRefusalKind, Diagnostic, DriverRefusalKind, RefusalKind};
use prepared_source::side_table::PreparedPayload;
use prepared_source::side_table::{PreparedConstValue, PreparedSideTable};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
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
    pub build_time_value: Option<BuildTimeValue>, // `None` for receipts or deferred layouts that have no build-time value projection.
    pub canonical_encoding: Option<String>, // `None` for `EvaluatedRef` entries without a stored receipt encoding.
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

/// Settles unevaluated `Item::Const` declarations whose initializers contain
/// calls to prepared pure compile-time helper machines, installs
/// their evaluated results into `prepared`, and
/// returns the complete validated [`SideTableEvaluatedConstant`] roster.
/// Target and provider selections available while settling provider-dependent
/// `const` initializers directly from additive side-tables.
#[derive(Debug, Clone, Copy, Default)]
pub struct ConstantProviderInputs<'a> {
    pub targets: &'a [&'a str],
    pub explicit: &'a [crate::compile_product::provider_declarations::SideTableProviderSelection],
    pub defaults: &'a [crate::compile_product::provider_declarations::SideTableProviderSelection],
}

pub fn prepare_constants_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    prepare_constants_from_side_tables_with_providers(
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
        ConstantProviderInputs::default(),
    )
}

pub fn prepare_constants_from_side_tables_with_providers(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    provider_inputs: ConstantProviderInputs<'_>,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    let mut settled_calls = false;
    let mut pending_values = false;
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
        // The initializer is the checked caller. Seed its compilation from
        // a prepared callee, and let lowering root all of its applications.
        let entry_specialization = prepared.initializer_callees(symbol_id).next();
        let name = constant.name.as_str(syntax);
        let provider_plan = collect_constant_provider_plan(
            name,
            syntax,
            dense_index,
            resolved,
            prepared,
            constant.value(),
            symbol_id,
            provider_inputs,
        )?;
        if let Some((provider_conformance_symbols, prepared_provider_selections)) = provider_plan {
            let context = SideTableContext {
                syntax,
                dense_index,
                resolved,
                typed,
                prepared,
            };
            let evaluated = match crate::compile_time_invocations::calls::side_table::execute_initializer_with_providers(
                &context,
                entry_specialization,
                item_handle,
                &provider_conformance_symbols,
                &prepared_provider_selections,
            ) {
                Ok(value) => value,
                Err(mut diagnostics) => {
                    for diagnostic in &mut diagnostics {
                        diagnostic
                            .source_span
                            .get_or_insert(constant.name.source_span());
                        let context = match diagnostic.refusal_kind {
                            Some(RefusalKind::Checking(
                                CheckingRefusalKind::UnprovedCrashCoverage,
                            )) => {
                                "constant evaluation requires proof that no crash route can occur before execution: "
                            }
                            _ => "",
                        };
                        diagnostic
                            .message
                            .insert_str(0, &format!("constant `{name}` evaluation: {context}"));
                    }
                    return Err(diagnostics);
                }
            };
            let value_id = crate::compile_time_invocations::build_time_value_to_prepared_const(
                prepared, &evaluated,
            )
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "evaluated compile-time constant has no side-table constant encoding",
                    )
                    .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
                ]
            })?;
            prepared.record_symbol_const(symbol_id, value_id);
            prepared.set_const_eval_state(
                symbol_id,
                prepared_source::side_table::ConstEvalState::Evaluated,
            );
            settled_calls = true;
            continue;
        }
        if entry_specialization.is_none()
            && !matches!(
                syntax.expressions.expression(constant.value()),
                syntax_trees::expression::ExpressionNode::ArrayLiteral(_)
                    | syntax_trees::expression::ExpressionNode::StructLiteral(_)
                    | syntax_trees::expression::ExpressionNode::Cast(_)
                    | syntax_trees::expression::ExpressionNode::Call(_)
            )
        {
            pending_values = true;
            continue;
        }
        let request = SideTableExecutionRequest::Initializer {
            symbol_id,
            item_handle,
            entry_specialization,
        };
        // Publish each checked value before lowering the next initializer.
        // A later table can index this one without executing its builder at
        // every lookup and charging that work again to the later invocation.
        if let Err(mut diagnostics) =
            settle_side_table_demands(syntax, dense_index, resolved, typed, prepared, &[request])
        {
            for diagnostic in &mut diagnostics {
                diagnostic
                    .source_span
                    .get_or_insert(constant.name.source_span());
                let name = constant.name.as_str(syntax);
                let context = match diagnostic.refusal_kind {
                    Some(RefusalKind::Checking(CheckingRefusalKind::UnprovedCrashCoverage)) => {
                        "constant evaluation requires proof that no crash route can occur before execution: "
                    }
                    _ => "",
                };
                diagnostic
                    .message
                    .insert_str(0, &format!("constant `{name}` evaluation: {context}"));
            }
            return Err(diagnostics);
        }
        settled_calls = true;
    }
    if settled_calls && pending_values {
        typed_trees_to_prepared_typed_trees::complete_dependent_constants(
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
        );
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
            expression_slot, ..
        } => {
            let value = context.prepared.expression_const_value(expression_slot)?;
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
        // `BuildTimeValue::Int` is an untyped 64-bit bit-carrier across the
        // build boundary, so `Uint` and `FloatBits` preserve their raw bits here.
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
            let project = |value| prepared_const_to_build_time_value(prepared, value);
            let fields = |entries: &[(String, PreparedConstValue)]| {
                entries
                    .iter()
                    .map(|(name, value)| Some((name.clone(), project(*value)?)))
                    .collect::<Option<Vec<_>>>()
            };
            match prepared.payload(index)? {
                PreparedPayload::Bytes(bytes) => Some(BuildTimeValue::Text(bytes.to_vec())),
                PreparedPayload::Record {
                    name,
                    fields: entries,
                    ..
                } => Some(BuildTimeValue::Struct {
                    type_name: name.clone(),
                    fields: fields(entries)?,
                }),
                PreparedPayload::Case {
                    variant,
                    fields: entries,
                } => Some(BuildTimeValue::Case {
                    variant: variant.clone(),
                    payload: fields(entries)?,
                }),
                PreparedPayload::Array(elements) => Some(BuildTimeValue::Array(
                    elements
                        .iter()
                        .copied()
                        .map(project)
                        .collect::<Option<_>>()?,
                )),
                PreparedPayload::Word(word) => Some(BuildTimeValue::Int(*word)),
                PreparedPayload::Signed(number) => {
                    Some(BuildTimeValue::Int(i64::try_from(*number).ok()?))
                }
                PreparedPayload::Unsigned(number) => {
                    Some(BuildTimeValue::Int(i64::try_from(*number).ok()?))
                }
                PreparedPayload::Receipt | PreparedPayload::DeferredLayout { .. } => None,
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
            .receipt(index)
            .and_then(|evaluated| evaluated.encoding().map(str::to_owned)),
    }
}

fn type_is_unrestricted_const_carrier(context: &SideTableContext<'_>, type_id: TypeId) -> bool {
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    !matches!(row.kind, TypeKind::Reference | TypeKind::Slice)
}

type ConstantProviderPlan = (
    Vec<(u32, bool)>,
    Vec<prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection>,
);

struct BoundaryMemberLookup {
    member_symbol: u32,
    trait_symbol: u32,
    trait_handle: syntax_trees::item::ItemHandle,
    trait_name: String,
    method_name: String,
}

fn collect_constant_provider_plan(
    constant_name: &str,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &PreparedSideTable,
    initializer_expression: syntax_trees::expression::ExpressionHandle,
    constant_symbol: u32,
    provider_inputs: ConstantProviderInputs<'_>,
) -> Result<Option<ConstantProviderPlan>, Vec<Diagnostic>> {
    use prepared_typed_trees_to_lowered_program::side_table_lowering::{
        DeclaredBoundaryMethod, PreparedProviderSelection,
    };
    use semantic_vocabulary::source_selections::CompositionMode;
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::ConformanceMember;
    use syntax_trees::visit::{visit_expression_tree, visit_machine_expressions};

    let mut boundary_members: Vec<BoundaryMemberLookup> = Vec::new();
    for &handle in &syntax.roots.items {
        let Item::Trait(definition) = syntax.items.item(handle) else {
            continue;
        };
        if !definition.is_boundary {
            continue;
        }
        let Some(trait_symbol) = resolved.item_symbol(dense_index, handle) else {
            continue;
        };
        let trait_name = definition.name.as_str(syntax).to_owned();
        for &sig_handle in syntax.items.state_signatures(definition.machines) {
            let Some(member_symbol) = resolved.boundary_member(sig_handle) else {
                continue;
            };
            let method_name = syntax
                .items
                .state_signature(sig_handle)
                .name
                .as_str(syntax)
                .to_owned();
            boundary_members.push(BoundaryMemberLookup {
                member_symbol: member_symbol.raw(),
                trait_symbol: trait_symbol.raw(),
                trait_handle: handle,
                trait_name: trait_name.clone(),
                method_name,
            });
        }
    }
    if boundary_members.is_empty() {
        return Ok(None);
    }
    boundary_members.sort_unstable_by_key(|row| row.member_symbol);

    let find_boundary_call = |expr: syntax_trees::expression::ExpressionHandle| -> Option<usize> {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expr) else {
            return None;
        };
        let callee_symbol = resolved
            .expression_symbol(dense_index, expr)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| resolved.expression_symbol(dense_index, call.callee))
                    .flatten()
            })?
            .raw();
        boundary_members
            .binary_search_by_key(&callee_symbol, |row| row.member_symbol)
            .ok()
    };

    let mut pending_indices: Vec<usize> = Vec::new();
    visit_expression_tree(syntax, initializer_expression, &mut |expr| {
        if let Some(index) = find_boundary_call(expr)
            && !pending_indices.contains(&index)
        {
            pending_indices.push(index);
        }
    });
    for spec_id in prepared.initializer_callees(constant_symbol) {
        let Some(spec) = prepared.specialization(spec_id) else {
            continue;
        };
        let Some(&machine_handle) = syntax.roots.items.iter().find(|&&handle| {
            resolved
                .item_symbol(dense_index, handle)
                .is_some_and(|sym| sym.raw() == spec.declaration_symbol_id)
        }) else {
            continue;
        };
        if let Item::Machine(machine) = syntax.items.item(machine_handle) {
            visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expr| {
                if let Some(index) = find_boundary_call(expr)
                    && !pending_indices.contains(&index)
                {
                    pending_indices.push(index);
                }
            });
        }
    }
    if pending_indices.is_empty() {
        return Ok(None);
    }

    let mut effective_targets: Vec<&str> = provider_inputs.targets.to_vec();
    if effective_targets.is_empty() {
        for row in provider_inputs
            .explicit
            .iter()
            .chain(provider_inputs.defaults.iter())
        {
            if let Some(target) = row.target {
                let name = target.canonical_name();
                if !effective_targets.contains(&name) {
                    effective_targets.push(name);
                }
            }
        }
    }
    if effective_targets.is_empty() {
        effective_targets.push("portable");
    }
    let anchor_target = effective_targets[0];

    let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedProviderSelection> = Vec::new();
    let mut visited_traits: Vec<u32> = Vec::new();
    let mut cursor = 0usize;

    while cursor < pending_indices.len() {
        let lookup = &boundary_members[pending_indices[cursor]];
        cursor += 1;
        if visited_traits.contains(&lookup.trait_symbol) {
            continue;
        }
        visited_traits.push(lookup.trait_symbol);

        let requirement = format!("{}::{}", lookup.trait_name, lookup.method_name);
        let select_for_target = |target_name: &str| {
            provider_inputs
                .explicit
                .iter()
                .chain(provider_inputs.defaults.iter())
                .find(|row| {
                    row.subject.symbol.raw() == lookup.trait_symbol
                        && row
                            .target
                            .is_none_or(|chosen| chosen.canonical_name() == target_name)
                })
        };

        let first = select_for_target(anchor_target);
        if let Some(row) = first
            && row.composition_mode == CompositionMode::Independent
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked implementation; provider `{}` on `{anchor_target}` requires separate component approval",
                    row.provider.path
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        }

        for &other_target in &effective_targets[1..] {
            let other = select_for_target(other_target);
            if let Some(row) = other
                && row.composition_mode == CompositionMode::Independent
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "constant `{constant_name}` requires a checked implementation; provider `{}` on `{other_target}` requires separate component approval",
                        row.provider.path
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
            let agrees = first
                .zip(other)
                .is_some_and(|(left, right)| left.provider.symbol == right.provider.symbol);
            if !agrees {
                return Err(vec![
                    Diagnostic::error(format!(
                        "constant `{constant_name}` requires one checked provider for `{requirement}`: `{anchor_target}` selects `{}` and `{other_target}` selects `{}`",
                        first.map_or("<no unique checked provider>", |row| row.provider.path.as_str()),
                        other.map_or("<no unique checked provider>", |row| row.provider.path.as_str()),
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
        }

        let Some(chosen) = first else {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor_target}` has no unique checked implementation"
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        };

        let conf_symbol = chosen.provider.symbol.raw();
        let Some(&conf_handle) = syntax.roots.items.iter().find(|&&handle| {
            resolved
                .item_symbol(dense_index, handle)
                .is_some_and(|sym| sym.raw() == conf_symbol)
        }) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor_target}` has no unique checked implementation"
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        };
        let Item::Conformance(conformance) = syntax.items.item(conf_handle) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor_target}` has no unique checked implementation"
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        };
        let Item::Trait(trait_def) = syntax.items.item(lookup.trait_handle) else {
            continue;
        };
        let methods = DeclaredBoundaryMethod::for_trait_with_parents(
            syntax,
            dense_index,
            resolved,
            chosen.subject.symbol,
            trait_def,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]
        })?;
        let provider_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(syntax))
            .unwrap_or(&chosen.provider.path)
            .to_owned();
        if !provider_conformance_symbols
            .iter()
            .any(|&(sym, _)| sym == conf_symbol)
        {
            provider_conformance_symbols.push((conf_symbol, true));
        }
        prepared_provider_selections.push(PreparedProviderSelection {
            composition_mode: chosen.composition_mode,
            target_name: anchor_target.to_owned(),
            schema_name: lookup.trait_name.clone(),
            schema_application: None,
            trait_symbol_id: lookup.trait_symbol,
            provider_name,
            provider_application: None,
            conformance_symbol_id: conf_symbol,
            subject_type_args: Vec::new(),
            provider_type_args: Vec::new(),
            provider_type_arg_refs: Vec::new(),
            package: None,
            custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            selected: true,
            trait_is_toolchain: false,
            exported: false,
            methods,
        });

        for member in syntax.items.conformance_members(conformance.members) {
            let ConformanceMember::Machine(machine) = member else {
                continue;
            };
            visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expr| {
                if let Some(index) = find_boundary_call(expr)
                    && !pending_indices.contains(&index)
                {
                    pending_indices.push(index);
                }
            });
        }
    }

    Ok(Some((
        provider_conformance_symbols,
        prepared_provider_selections,
    )))
}
