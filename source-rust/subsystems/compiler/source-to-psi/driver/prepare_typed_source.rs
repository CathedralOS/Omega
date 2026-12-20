// Settles Stage 04 compile-time constants, fixed-layout policies, and domain-access plans over additive side-tables before lowering.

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

/// Additive side-table counterpart of [`SourcePreparationRequest`], accepting
/// frozen Stage 03 [`symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram`]
/// and running Stage 04 preparation + compile-time demand settlement without
/// constructing `TypedTrees` or `PreparedTypedTrees`.
#[cfg(test)]
pub struct SideTablePreparationRequest {
    pub typed: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub specialization_requests: Vec<typed_trees_to_prepared_typed_trees::SpecializationRequest>,
    pub compile_time_requests:
        Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

/// Prepared Stage 04 side-table frontier ready for Stage 05 lowering, carrying
/// zero `TypedTrees` or `FrozenTypedTrees`.
pub struct PreparedSideTableSource {
    pub typed: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub prepared: prepared_source::side_table::PreparedSideTable,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

impl PreparedSideTableSource {
    /// Reflects, executes, and validates fixed-layout policies for the specified
    /// `(data_symbol_id, policy_specialization)` bindings directly through
    /// additive side-tables without reading `TypedTrees`.
    pub fn settle_fixed_layouts(
        &mut self,
        target: &layout_plans::LayoutTargetFacts,
        policy_bindings: &[(u32, prepared_source::side_table::SpecId)],
    ) -> Result<usize, Vec<Diagnostic>> {
        let settled = crate::compile_time_invocations::prepare_fixed_layouts_from_side_tables(
            &self.typed.ast,
            &self.typed.dense_index,
            &self.typed.resolved,
            &self.typed.typed,
            &mut self.prepared,
            target,
            policy_bindings,
        )?;
        Ok(settled.len())
    }

    /// Executes and decodes domain access-policy plans for the specified
    /// `(domain_symbol_id, policy_specialization, schema_argument)` bindings
    /// directly through additive side-tables without reading `TypedTrees`.
    pub fn settle_domain_access_plans(
        &mut self,
        policy_bindings: &[(
            u32,
            prepared_source::side_table::SpecId,
            build_model::values::BuildTimeValue,
        )],
    ) -> Result<usize, Vec<Diagnostic>> {
        let settled =
            crate::compile_time_invocations::prepare_domain_access_plans_from_side_tables(
                &self.typed.ast,
                &self.typed.dense_index,
                &self.typed.resolved,
                &self.typed.typed,
                &mut self.prepared,
                policy_bindings,
            )?;
        Ok(settled.len())
    }

    /// Lower this prepared side-table frontier across the Stage 05 cliff and
    /// judge it through Stage 06 without `TypedTrees` or `PreparedTypedTrees`.
    pub fn judge(
        self,
        entry_specialization: Option<prepared_source::side_table::SpecId>,
        policy: lowered_program_to_checked_program::ProofWorkPolicy,
        timings: &mut crate::CompileTimings,
    ) -> Result<
        (
            crate::driver::judge_lowered_source::SourcePublication,
            crate::compile_time_invocations::SourceCompletionAccounting,
        ),
        SourcePreparationFailure,
    > {
        crate::driver::judge_lowered_source::SourcePublication::judge_prepared_side_table_with_timings(
            self,
            entry_specialization,
            policy,
            timings,
        )
    }
}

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
}

pub(crate) fn settle_stage04_side_table_constants_with_providers(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &mut prepared_source::side_table::PreparedSideTable,
    compile_time_requests: &[crate::compile_time_invocations::side_table::SideTableExecutionRequest],
    provider_inputs: crate::compile_time_invocations::ConstantProviderInputs<'_>,
) -> Result<(), Vec<Diagnostic>> {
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
    let const_result =
        crate::compile_time_invocations::prepare_constants_from_side_tables_with_providers(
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
    const_result?;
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
                                    .map(|s| s.raw())
                                    == Some(refusal.related_symbol_id))
                                .then(|| match typed.ast.items.item(item) {
                                    syntax_trees::item::Item::Machine(m) => {
                                        m.name.source_span().source_id
                                    }
                                    syntax_trees::item::Item::Const(c) => {
                                        c.name.source_span().source_id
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
    Ok(())
}

#[cfg(test)]
impl SideTablePreparationRequest {
    pub fn prepare(self) -> Result<PreparedSideTableSource, SourcePreparationFailure> {
        self.prepare_with_timings(&mut crate::CompileTimings::default())
    }

    pub fn prepare_with_timings(
        self,
        timings: &mut crate::CompileTimings,
    ) -> Result<PreparedSideTableSource, SourcePreparationFailure> {
        let Self {
            typed,
            specialization_requests,
            compile_time_requests,
            mut accounting,
        } = self;
        let prepared_result = timings.record_result(
            artifacts::compile_timings::source::PREPARE,
            || -> Result<prepared_source::side_table::PreparedSideTable, Vec<Diagnostic>> {
                let mut prepared =
                    typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_requests(
                        &typed.ast,
                        &typed.dense_index,
                        &typed.resolved,
                        &typed.typed,
                        &specialization_requests,
                    );
                settle_stage04_side_table_constants(&typed, &mut prepared, &compile_time_requests)?;
                Ok(prepared)
            },
        );
        accounting.release_constant_inputs();
        match prepared_result {
            Ok(prepared) => Ok(PreparedSideTableSource {
                typed,
                prepared,
                accounting,
            }),
            Err(diagnostics) => Err(SourcePreparationFailure {
                diagnostics,
                accounting,
            }),
        }
    }
}
