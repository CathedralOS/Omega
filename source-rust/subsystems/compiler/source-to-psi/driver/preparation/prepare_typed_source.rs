// Reports Stage 04 preparation refusals and settles compile-time constants before lowering.

pub(crate) fn preparation_diagnostics(
    prepared: &prepared_source::side_table::PreparedSideTable,
) -> Vec<Diagnostic> {
    use prepared_source::side_table::PrepareRefusalKind;
    let diagnostics = prepared
        .refusals()
        .iter()
        .enumerate()
        .map(|(index, refusal)| {
            let message = prepared
                .refusal_detail(index)
                .unwrap_or_else(|| preparation_message(refusal.kind));
            let diagnostic = Diagnostic::error(message);
            if refusal.kind == PrepareRefusalKind::ConstOverflow {
                diagnostic
                    .with_refusal_kind(diagnostics::CheckingRefusalKind::UnprovedOperationSafety)
            } else {
                diagnostic
            }
        })
        .collect();
    diagnostics::DiagnosticStage::Preparation.attribute(diagnostics)
}

fn preparation_message(kind: prepared_source::side_table::PrepareRefusalKind) -> &'static str {
    use prepared_source::side_table::PrepareRefusalKind::*;
    match kind {
        NonConstExpression => "expected a constant expression",
        ConstOverflow => "constant arithmetic overflow",
        DivisionByZero => "division by zero in a constant expression",
        UnresolvedCallTarget => "cannot resolve the called machine",
        Capacity => "source preparation exceeded its capacity",
        InvalidHandle => "invalid reference during source preparation",
        ConstCycle => "constant definitions depend on each other in a cycle",
        CallArityMismatch => "the call has the wrong number of arguments",
        StaticArityMismatch => "the call has the wrong number of static arguments",
        CopyConstraint => "the value does not meet the copy requirement",
        ConformanceMismatch => "the selected conformance does not meet the requirement",
        BinderContract => "the argument does not satisfy the binder contract",
        DomainApplication => "invalid domain application",
        TemplateInvalid => "invalid template",
        UnsupportedMeasure => "unsupported termination measure",
        UnresolvedProviderBinding => "cannot resolve the provider binding",
        SpecializationDepthLimit => "specialization exceeded the depth limit",
    }
}

use diagnostics::Diagnostic;

pub use source_completion_accounting::SourcePreparationFailure;

/// Settles explicit compile-time requests and unevaluated `const` helper-machine
/// calls against a Stage 04 [`prepared_source::side_table::PreparedSideTable`].
///
/// Fails closed immediately on any non-`NonConstExpression` Stage 04 refusal.
/// Any `NonConstExpression` refusal is discharged only when its exact
/// `related_symbol_id` receives a settled constant value in `prepared`; any
/// remaining refusal is restored and returned as a preparation error.
pub(crate) fn settle_stage04_side_table_constants(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &mut prepared_source::side_table::PreparedSideTable,
    compile_time_requests: &[crate::compile_time_invocations::side_table::SideTableExecutionRequest],
) -> Result<(), Vec<Diagnostic>> {
    settle_stage04_side_table_constants_with_providers(
        typed,
        prepared,
        compile_time_requests,
        crate::compile_time_invocations::ConstantProviderInputs::default(),
    )
    .map(|_| ())
}

pub(crate) fn settle_stage04_side_table_constants_with_providers(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &mut prepared_source::side_table::PreparedSideTable,
    compile_time_requests: &[crate::compile_time_invocations::side_table::SideTableExecutionRequest],
    provider_inputs: crate::compile_time_invocations::ConstantProviderInputs<'_>,
) -> Result<bool, Vec<Diagnostic>> {
    use prepared_source::side_table::PrepareRefusalKind;

    let has_fatal_refusal = prepared
        .refusals()
        .iter()
        .any(|refusal| refusal.kind != PrepareRefusalKind::NonConstExpression);
    if has_fatal_refusal {
        return Err(preparation_diagnostics(prepared));
    }

    // Stage 04 records `NonConstExpression` for `const` initializers that call
    // helper machines; we lift those out while compile-time evaluation runs and
    // restore any whose symbol still lacks a settled constant afterward.
    let deferred_details: Vec<Option<String>> = (0..prepared.prepare_refusals.len())
        .map(|index| prepared.refusal_detail(index).map(str::to_owned))
        .collect();
    let deferred_non_const = std::mem::take(&mut prepared.prepare_refusals);
    if !compile_time_requests.is_empty() {
        crate::compile_time_invocations::side_table::settle_side_table_demands(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            prepared,
            compile_time_requests,
        )?;
    }
    let const_result = crate::compile_time_invocations::prepare_constants_from_side_tables(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
        prepared,
        provider_inputs,
    );
    for (refusal, detail) in deferred_non_const.into_iter().zip(deferred_details) {
        if refusal.related_symbol_id == 0
            || prepared
                .symbol_const_value(refusal.related_symbol_id)
                .is_none()
        {
            if let Some(detail) = detail {
                prepared.record_detailed_refusal(refusal, detail);
            } else {
                prepared.prepare_refusals.push(refusal);
            }
        }
    }
    let folded_under_providers = const_result?;
    if !prepared.is_ok() {
        let diagnostics = prepared
            .refusals()
            .iter()
            .enumerate()
            .map(|(index, refusal)| {
                let message = prepared.refusal_detail(index).map_or_else(
                    || preparation_message(refusal.kind).to_owned(),
                    str::to_owned,
                );
                let mut diagnostic = Diagnostic::error(message);
                if refusal.span_start < refusal.span_end {
                    let source_id = (refusal.related_symbol_id != 0)
                        .then(|| {
                            typed.ast.roots.items.iter().find_map(|&item| {
                                (typed
                                    .resolved
                                    .item_symbol(&typed.dense_index, item)
                                    .map(|symbol| symbol.raw())
                                    == Some(refusal.related_symbol_id))
                                .then(|| match typed.ast.items.item(item) {
                                    syntax_trees::item::Item::Machine(machine) => {
                                        machine.name.source_span().source_id
                                    }
                                    syntax_trees::item::Item::Const(constant) => {
                                        constant.name.source_span().source_id
                                    }
                                    _ => source_text::SourceId::default(),
                                })
                            })
                        })
                        .flatten()
                        .unwrap_or_default();
                    diagnostic = diagnostic.with_source_span(source_text::SourceSpan::new(
                        source_id,
                        source_text::Span::new(
                            refusal.span_start as usize,
                            refusal.span_end as usize,
                        ),
                    ));
                }
                diagnostic
            })
            .collect();
        return Err(diagnostics::DiagnosticStage::Preparation.attribute(diagnostics));
    }
    Ok(folded_under_providers)
}
