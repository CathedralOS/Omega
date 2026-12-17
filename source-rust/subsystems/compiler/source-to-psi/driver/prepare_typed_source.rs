//! Materialize the constant, representation and layout inputs demanded by a
//! source invocation. Stage 04 can then issue the typed snapshot consumed by
//! lowering. The verdict comes from checking that particular lowering.

#[cfg(feature = "legacy-typed-trees")]
use crate::driver::judge_lowered_source::{FrozenSource, JudgedSource, SettledSource};
use crate::source_state::opaque_representations::OpaqueRepresentationSelection;
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::EntryApplication;
use provider_choice_inputs::ProviderSelection;
use std::sync::Arc;
use typed_trees_to_prepared_typed_trees::{SelectedDeclaration, SelectedProvider};

/// The deployment rows, authored overrides and package defaults for an interpreted invocation.
#[derive(Clone, Copy, Default)]
pub(super) struct InvocationProviders<'a> {
    pub(super) targets: &'a [&'a str],
    pub(super) overrides: &'a [ProviderSelection],
    pub(super) defaults: &'a [ProviderSelection],
}

#[derive(Default)]
pub struct SourceAdmission<'request> {
    pub invocation_sources:
        Option<Arc<dyn crate::compile_time_invocations::InvocationSourceConsent>>,
    pub entry_applications: &'request [EntryApplication],
    /// The representation choices Product policy admission collected from
    /// this Build's executed requests (`collect_opaque_representations`).
    pub representations: &'request [OpaqueRepresentationSelection],
    pub layout_scopes: &'request [crate::compile_time_invocations::FixedLayoutTargetScope],
    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) constant_providers:
        crate::compile_time_invocations::ConstantProviderInputs<'request>,
    pub layout_selection_authority: Option<Arc<declaration_scope::PackageDeclarationScope>>,
    pub(crate) deferred_subject_machines:
        Option<&'request crate::source_state::references::DeclarationSelection>,
}

/// Accepts the pre-Psi04 typed frontier. Preparing an already specialized
/// frontier again is not part of this boundary.
#[cfg(feature = "legacy-typed-trees")]
pub struct SourcePreparationRequest<'request> {
    pub program: crate::source_state::TypedTrees,
    pub admission: SourceAdmission<'request>,
    /// The exact entries, subjects, bindings and supplies later judged.
    pub compilation: lowered_source_publication::Compilation<'request>,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

pub use source_completion_accounting::SourcePreparationFailure;

/// Additive side-table counterpart of [`SourcePreparationRequest`], accepting
/// frozen Stage 03 [`symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram`]
/// and running Stage 04 preparation + compile-time demand settlement without
/// constructing `TypedTrees` or `PreparedTypedTrees`.
#[allow(dead_code)]
pub struct SideTablePreparationRequest {
    pub typed: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub specialization_requests: Vec<typed_trees_to_prepared_typed_trees::SpecializationRequest>,
    pub compile_time_requests:
        Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

/// Prepared Stage 04 side-table frontier ready for Stage 05 lowering, carrying
/// zero `TypedTrees` or `FrozenTypedTrees`.
#[allow(dead_code)]
pub struct PreparedSideTableSource {
    pub typed: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub prepared: prepared_source::side_table::PreparedSideTable,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

#[allow(dead_code)]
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
    use prepared_source::side_table::PrepareRefusalKind;

    let has_fatal_refusal = prepared
        .refusals()
        .iter()
        .any(|refusal| refusal.kind != PrepareRefusalKind::NonConstExpression);
    if has_fatal_refusal {
        let diagnostics = prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect();
        return Err(diagnostics::DiagnosticStage::Preparation.attribute(diagnostics));
    }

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
    );
    for refusal in deferred_non_const {
        if refusal.related_symbol_id == 0
            || prepared
                .symbol_const_value(refusal.related_symbol_id)
                .is_none()
        {
            prepared.prepare_refusals.push(refusal);
        }
    }
    const_result?;
    if !prepared.is_ok() {
        let diagnostics = prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect();
        return Err(diagnostics::DiagnosticStage::Preparation.attribute(diagnostics));
    }
    Ok(())
}

#[allow(dead_code)]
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

    /// Prepare Stage 04 side-table outputs and judge the resulting lowered
    /// program through Stage 06 in one step without `TypedTrees`.
    pub fn prepare_and_judge(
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
        self.prepare_with_timings(timings)?
            .judge(entry_specialization, policy, timings)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl<'request> SourcePreparationRequest<'request> {
    /// Complete preparation and let the lowered-form checker judge this exact
    /// request. Build execution receives the accepted program and actual costs.
    pub(super) fn judge_with_timings(
        self,
        publication: terminal_codec::TerminalPublication,
        providers: InvocationProviders<'_>,
        timings: &mut crate::CompileTimings,
    ) -> Result<JudgedSource, SourcePreparationFailure> {
        let compilation = self.compilation;
        let demand = self.value_demand();
        let typed_nodes = timings.is_enabled().then(|| {
            (self.program.expression_table.expression_count()
                + self.program.statement_table.statement_count()
                + self.program.type_reference_table.type_reference_count()) as u64
        });
        let mut details = if timings.is_enabled() {
            crate::CompileTimings::enabled()
        } else {
            crate::CompileTimings::default()
        };
        let frozen = timings.record_result_counted(
            artifacts::compile_timings::source::PREPARE,
            || {
                let settled = self.settle(providers, &demand, &mut details)?;
                details.record_result(
                    artifacts::compile_timings::StageMeta::new(
                        "preparation / freeze",
                        "SettledSource",
                        "PreparedTypedTrees",
                    ),
                    || settled.freeze_for(Some(&demand)),
                )
            },
            |result| {
                let input = typed_nodes.unwrap_or(0);
                match result {
                    Ok(frozen) => artifacts::compile_timings::BoundaryCounts::new(
                        input,
                        "typed_nodes",
                        frozen.program.trees().machines().len() as u64,
                        "prepared_bodies",
                    ),
                    Err(_) => {
                        artifacts::compile_timings::BoundaryCounts::input(input, "typed_nodes")
                    }
                }
            },
        )?;
        timings.extend(&details);
        frozen.judge_with_timings(compilation, publication, providers, timings)
    }

    #[cfg(test)]
    pub(crate) fn prepare(self) -> Result<FrozenSource, SourcePreparationFailure> {
        self.prepare_with_timings(&mut Default::default())
    }

    pub(crate) fn prepare_with_timings(
        self,
        timings: &mut crate::CompileTimings,
    ) -> Result<FrozenSource, SourcePreparationFailure> {
        let demand = self.value_demand();
        let settled = self.settle(Default::default(), &demand, timings)?;
        timings.record_result(
            artifacts::compile_timings::StageMeta::new(
                "preparation / freeze",
                "SettledSource",
                "PreparedTypedTrees",
            ),
            || settled.freeze_for(Some(&demand)),
        )
    }

    fn value_demand(&self) -> crate::compile_time_invocations::ValueDemand<'request> {
        crate::compile_time_invocations::ValueDemand {
            compilation: self.compilation,
            deferred_subject_machines: self.admission.deferred_subject_machines,
            layout_scopes: self.admission.layout_scopes,
            constant_providers: self.admission.constant_providers,
            authority: self.admission.layout_selection_authority.clone(),
            source_consent: self.admission.invocation_sources.clone(),
        }
    }

    fn settle(
        self,
        providers: InvocationProviders<'_>,
        demand: &crate::compile_time_invocations::ValueDemand<'request>,
        timings: &mut crate::CompileTimings,
    ) -> Result<SettledSource, SourcePreparationFailure> {
        let mut accounting = self.accounting;
        let result = (|| -> Result<_, Vec<Diagnostic>> {
            let mut program = self.program;
            program.opaque_representation_selections = self.admission.representations.to_vec();
            // Layouts, access plans, const arguments and constants can each
            // need another, so they are evaluated in the order their reads
            // require rather than kind by kind.
            let evaluated = crate::compile_time_invocations::evaluate_demanded_values_with_timings(
                &mut program,
                demand,
                &mut accounting,
                timings,
            )?;
            crate::compile_time_invocations::validate_constant_evaluations(
                &program,
                &accounting,
                &evaluated.constant_reaches,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(format!("constant materialization receipt join: {reason}"))
                        .with_refusal_kind(DriverRefusalKind::AccountingValidationFailed),
                ]
            })?;
            Ok((program, evaluated.inputs, evaluated.demanded))
        })();
        accounting.release_constant_inputs();
        match result {
            Ok((program, values, mut demanded)) => {
                let provider_count: usize = self
                    .admission
                    .layout_scopes
                    .iter()
                    .map(|scope| scope.provider_declarations.len())
                    .sum::<usize>()
                    + providers.overrides.len()
                    + providers.defaults.len();
                let mut selected_declarations =
                    Vec::with_capacity(provider_count + self.admission.entry_applications.len());
                for selection in self
                    .admission
                    .layout_scopes
                    .iter()
                    .flat_map(|scope| scope.provider_declarations.iter())
                    .chain(providers.overrides)
                    .chain(providers.defaults)
                {
                    let provider = &selection.provider_type;
                    demanded.include(provider.symbol);
                    selected_declarations.push(SelectedDeclaration::Provider(SelectedProvider {
                        declaration: provider.symbol,
                        application: provider.applied.then(|| {
                            provider_choice_inputs::source_application(provider.application)
                        }),
                    }));
                }
                selected_declarations.extend(
                    self.admission
                        .entry_applications
                        .iter()
                        .copied()
                        .map(SelectedDeclaration::MachineApplication),
                );
                Ok(SettledSource {
                    program,
                    accounting,
                    selected_declarations,
                    values,
                    demanded: Some(demanded),
                })
            }
            Err(diagnostics) => Err(SourcePreparationFailure {
                diagnostics,
                accounting,
            }),
        }
    }
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::{SourceAdmission, SourcePreparationRequest};

    #[test]
    fn preparation_returns_source_without_a_checked_product() {
        let prepared = SourcePreparationRequest {
            program: crate::source_state::TypedTrees::default(),
            accounting: Default::default(),
            compilation: lowered_source_publication::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            admission: SourceAdmission::default(),
        }
        .prepare()
        .expect("empty typed source requires no legacy evidence");
        assert!(prepared.program.trees().machines().is_empty());
    }

    /// Product policy admission already collected these choices from the
    /// executed Build; preparation installs exactly those choices.
    #[test]
    fn preparation_installs_the_admitted_representation_choices() {
        use crate::source_state::opaque_representations::{
            OpaqueRepresentationApplicationOrigin, OpaqueRepresentationCopyDisposition,
            OpaqueRepresentationLifecycleDisposition, OpaqueRepresentationSelection,
        };
        let admitted = [OpaqueRepresentationSelection::from_validated_application(
            symbols::SymbolHandle::invalid(),
            symbols::SymbolHandle::invalid(),
            Default::default(),
            crate::source_state::ClosedConformanceApplication::default(),
            OpaqueRepresentationLifecycleDisposition::Inert,
            OpaqueRepresentationCopyDisposition::PlacementOnly,
            OpaqueRepresentationApplicationOrigin::NamedConformance,
            symbols::SymbolHandle::invalid(),
            source_text::SourceSpan::default(),
        )];
        let prepared = SourcePreparationRequest {
            program: crate::source_state::TypedTrees::default(),
            accounting: Default::default(),
            compilation: lowered_source_publication::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            admission: SourceAdmission {
                representations: &admitted,
                ..SourceAdmission::default()
            },
        }
        .prepare()
        .expect("admitted representation choices prepare");
        assert_eq!(
            prepared.program.trees().opaque_representation_selections,
            admitted
        );
    }

    #[test]
    fn side_table_preparation_request_prepares_without_typed_trees() {
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_cached_bundled_core_files(
                &[],
                &[(
                    "main.omg",
                    "const LIMIT: u64 = 7;\nmachine main() -> u64 reaches none { LIMIT }",
                )],
            )
            .expect("inline source parses");
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok(), "Stage 03 typing should succeed");

        let prepared = super::SideTablePreparationRequest {
            typed,
            specialization_requests: Vec::new(),
            compile_time_requests: Vec::new(),
            accounting: Default::default(),
        }
        .prepare()
        .expect("Stage 04 side-table preparation should succeed without TypedTrees");
        assert!(prepared.prepared.is_ok());
        assert!(!prepared.prepared.specs.is_empty());
    }

    #[test]
    fn side_table_preparation_auto_settles_const_helper_calls_and_refuses_unsettled_const() {
        let prepare_inline = |source: &str| {
            let request =
                crate::driver::side_table_pipeline::SideTablePipelineRequest::from_cached_bundled_core_files(
                    &[],
                    &[("main.omg", source)],
                )
                .expect("inline source parses");
            let resolved =
                syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
            assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
            let typed =
                symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
            assert!(typed.is_ok(), "Stage 03 typing should succeed");
            super::SideTablePreparationRequest {
                typed,
                specialization_requests: Vec::new(),
                compile_time_requests: Vec::new(),
                accounting: Default::default(),
            }
            .prepare()
        };

        // Positive: pure helper-machine const initializer settles automatically during Stage 04.
        let mut prepared = prepare_inline(
            "machine compute_limit() -> u64 { 21 +% 21 }\n\
             const LIMIT: u64 = compute_limit();\n\
             machine main() -> u64 reaches none { LIMIT }",
        )
        .expect("const helper call should settle automatically in Stage 04");
        let limit_symbol_id = prepared
            .typed
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find_map(|item_handle| {
                let syntax_trees::item::Item::Const(constant) =
                    prepared.typed.ast.items.item(item_handle)
                else {
                    return None;
                };
                (constant.name.as_str(&prepared.typed.ast) == "LIMIT").then(|| {
                    prepared
                        .typed
                        .resolved
                        .item_symbol(&prepared.typed.dense_index, item_handle)
                        .expect("LIMIT symbol resolves")
                        .raw()
                })
            })
            .expect("LIMIT const exists");
        assert_eq!(
            prepared.prepared.symbol_const_value(limit_symbol_id),
            Some(prepared_source::side_table::PreparedConstValue::Int(42))
        );

        // Policy settlement fast paths and fail-closed negative twins on PreparedSideTableSource.
        let target = layout_plans::LayoutTargetFacts {
            profile: "x86_64-unknown-linux".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        assert_eq!(
            prepared
                .settle_fixed_layouts(&target, &[])
                .expect("empty fixed-layout policy bindings succeed"),
            0
        );
        assert!(
            prepared
                .settle_fixed_layouts(
                    &target,
                    &[(
                        u32::MAX,
                        prepared_source::side_table::SpecId::from_zero_based(0)
                    )]
                )
                .is_err(),
            "missing data declaration must fail closed in settle_fixed_layouts"
        );
        assert_eq!(
            prepared
                .settle_domain_access_plans(&[])
                .expect("empty domain-access policy bindings succeed"),
            0
        );
        assert!(
            prepared
                .settle_domain_access_plans(&[(
                    u32::MAX,
                    prepared_source::side_table::SpecId::from_zero_based(0),
                    build_model::values::BuildTimeValue::Unit,
                )])
                .is_err(),
            "missing domain declaration must fail closed in settle_domain_access_plans"
        );

        // Negative twin: non-foldable non-direct-call const initializer must fail closed.
        let failure = match prepare_inline(
            "machine compute(value: u64) -> u64 { value +% 1 }\n\
             const UNSETTLED: u64 = compute(1) + compute(2);\n\
             machine main() -> u64 reaches none { UNSETTLED }",
        ) {
            Ok(_) => panic!("unsettled non-direct-call const must fail closed in Stage 04"),
            Err(failure) => failure,
        };
        assert!(
            failure.diagnostics.iter().any(|diagnostic| diagnostic
                .message
                .contains("has no evaluated side-table value")),
            "expected unevaluated constant diagnostic, got: {:?}",
            failure.diagnostics
        );
    }

    #[test]
    fn side_table_preparation_request_prepare_and_judge_checks_without_typed_trees() {
        let make_request = |source: &str| {
            let request =
                crate::driver::side_table_pipeline::SideTablePipelineRequest::from_cached_bundled_core_files(
                    &[],
                    &[("main.omg", source)],
                )
                .expect("inline source parses");
            let resolved =
                syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
            assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
            let typed =
                symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
            assert!(typed.is_ok(), "Stage 03 typing should succeed");
            super::SideTablePreparationRequest {
                typed,
                specialization_requests: Vec::new(),
                compile_time_requests: Vec::new(),
                accounting: Default::default(),
            }
        };

        let (publication, _accounting) = make_request(
            "machine helper(v: u64) -> u64 requires v < 100u64 { v + 1u64 }\n\
             machine main() -> u64 reaches none { helper(41u64) }",
        )
        .prepare_and_judge(
            None,
            lowered_program_to_checked_program::ProofWorkPolicy::default(),
            &mut crate::CompileTimings::default(),
        )
        .expect("valid side-table request should prepare and judge cleanly");
        assert!(publication.side_table_stats().is_some());

        // Fail-closed negative twin: unproved postcondition must be refused.
        let refusal = match make_request(
            "machine main(v: u64) -> u64 ensures result > 50u64 reaches none { v }",
        )
        .prepare_and_judge(
            None,
            lowered_program_to_checked_program::ProofWorkPolicy::default(),
            &mut crate::CompileTimings::default(),
        ) {
            Ok(_) => panic!("unproved postcondition must fail closed"),
            Err(failure) => failure,
        };
        assert!(!refusal.diagnostics.is_empty());
    }
}
