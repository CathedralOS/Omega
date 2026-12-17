//! The source driver lowers the frozen program, checks that exact input, then
//! gives the publisher the resulting source-bound judgment. It keeps the
//! checker's advisories for whoever reports the compilation.
use crate::driver::prepare_typed_source;
use artifacts::compile_timings::{BoundaryCounts, CompileTimings, source as stages};
use checked_program_to_psi as production;
#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi::AcceptedTerminalSource;
use diagnostics::{Diagnostic, DiagnosticStage};
use lowered_program_to_checked_program::{
    AcceptedAdvisories, CheckedPublication, ProofWorkPolicy, judge_publication,
    judge_publication_check_only, judge_publication_with_retry_info_eager_advisories,
    with_slow_check_timings,
};
use lowered_source_publication::source_roster::SourceCompilationRoster;
use lowered_source_publication::{
    Compilation as TerminalSourceCompilation, LoweredSourceFreePublication,
    LoweredSourcePublication,
};
use optimization::PsiOptimizationSelections;
#[cfg(feature = "legacy-typed-trees")]
use prepared_source::PreparedTypedTrees;
use prepared_typed_trees_to_lowered_program::{
    CompilationLowering, LoweredRosterClosure, RosterClosureLowering,
    RosterConcreteWitnessLowering, RosterLowering, lower,
};
use typed_trees_to_prepared_typed_trees as preparation;

/// Typed source with its constant inputs materialized. An authored Build settles those
/// inputs using its source consent and sponsorship. A nested call arrives with its
/// arguments already materialized by the caller.
#[cfg(feature = "legacy-typed-trees")]
pub(crate) struct SettledSource {
    pub(crate) program: crate::source_state::TypedTrees,
    pub(crate) values: Vec<prepared_source::ValueInputs>,
    pub(crate) selected_declarations: Vec<preparation::SelectedDeclaration>,
    pub(crate) accounting: crate::compile_time_invocations::SourceCompletionAccounting,
    pub(crate) demanded: Option<crate::source_state::references::DeclarationSelection>,
}

#[cfg(feature = "legacy-typed-trees")]
impl SettledSource {
    pub(crate) fn materialized_call_in_scope(
        program: crate::source_state::TypedTrees,
        demanded: Option<&crate::source_state::references::DeclarationSelection>,
        extra_roots: &[symbols::SymbolHandle],
    ) -> Self {
        let demanded = demanded.map(|selection| {
            let mut scoped = selection.clone();
            for &root in extra_roots {
                scoped.include(root);
            }
            scoped
        });
        Self {
            program,
            values: Vec::new(),
            selected_declarations: Vec::new(),
            accounting: Default::default(),
            demanded,
        }
    }

    pub(crate) fn freeze(
        self,
    ) -> Result<FrozenSource, prepare_typed_source::SourcePreparationFailure> {
        self.freeze_for(None)
    }

    pub(super) fn freeze_for(
        mut self,
        demand: Option<&crate::compile_time_invocations::ValueDemand<'_>>,
    ) -> Result<FrozenSource, prepare_typed_source::SourcePreparationFailure> {
        let original_machines = self.program.machines().len();
        let original_types = self.program.type_reference_table.type_reference_count();
        struct DemandCompletion<'a, 'request> {
            original_machines: usize,
            original_types: usize,
            demand: Option<&'a crate::compile_time_invocations::ValueDemand<'request>>,
            accounting: &'a mut crate::compile_time_invocations::SourceCompletionAccounting,
        }
        impl preparation::SpecializedDemand for DemandCompletion<'_, '_> {
            fn evaluate_const_arguments(
                &mut self,
                program: &mut crate::source_state::TypedTrees,
                entries: &[(prepared_source::EntryApplication, symbols::SymbolHandle)],
            ) -> Result<Vec<prepared_source::ValueInputs>, Vec<Diagnostic>> {
                let Some(demand) = self.demand else {
                    return Ok(Vec::new());
                };
                if self.original_machines == program.machines().len()
                    && self.original_types == program.type_reference_table.type_reference_count()
                {
                    return Ok(Vec::new());
                }
                crate::compile_time_invocations::evaluate_specialized_const_arguments(
                    program,
                    demand,
                    entries,
                    self.accounting,
                )
            }

            fn evaluate_layouts(
                &mut self,
                program: &crate::source_state::TypedTrees,
                entries: &[(prepared_source::EntryApplication, symbols::SymbolHandle)],
            ) -> Result<
                Option<crate::source_state::layout_storage::EvaluatedLayoutTables>,
                Vec<Diagnostic>,
            > {
                let Some(demand) = self.demand else {
                    return Ok(None);
                };
                if self.original_machines == program.machines().len()
                    && self.original_types == program.type_reference_table.type_reference_count()
                {
                    return Ok(None);
                }
                crate::compile_time_invocations::evaluate_specialized_layouts(
                    program,
                    demand,
                    entries,
                    self.accounting,
                )
            }
        }
        let mut complete = demand.map(|demand| DemandCompletion {
            original_machines,
            original_types,
            demand: Some(demand),
            accounting: &mut self.accounting,
        });
        let values = preparation::PreparationValues {
            materialized: &self.values,
            specialized: complete
                .as_mut()
                .map(|completion| completion as &mut dyn preparation::SpecializedDemand),
            demanded: self.demanded.as_ref(),
        };
        match preparation::prepare_typed_trees(self.program, values, &self.selected_declarations)
            .map_err(|rows| DiagnosticStage::Preparation.attribute(rows))
        {
            Ok(program) => Ok(FrozenSource {
                program,
                accounting: self.accounting,
            }),
            Err(diagnostics) => Err(prepare_typed_source::SourcePreparationFailure {
                diagnostics,
                accounting: self.accounting,
            }),
        }
    }

    /// Freeze and judge one exact invocation, retaining the costs of any failed judgment.
    pub(super) fn judge(
        self,
        compilation: TerminalSourceCompilation<'_>,
        publication: terminal_codec::TerminalPublication,
        providers: prepare_typed_source::InvocationProviders<'_>,
    ) -> Result<JudgedSource, prepare_typed_source::SourcePreparationFailure> {
        self.freeze()?.judge(compilation, publication, providers)
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub struct FrozenSource {
    pub program: PreparedTypedTrees,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

#[cfg(feature = "legacy-typed-trees")]
impl FrozenSource {
    /// Judge one exact invocation in this frozen program. The program is a
    /// shared snapshot, so several callers frozen together are each judged
    /// alone, with only their own caller as the entry.
    pub(super) fn judge(
        self,
        compilation: TerminalSourceCompilation<'_>,
        publication: terminal_codec::TerminalPublication,
        providers: prepare_typed_source::InvocationProviders<'_>,
    ) -> Result<JudgedSource, prepare_typed_source::SourcePreparationFailure> {
        self.judge_with_timings(
            compilation,
            publication,
            providers,
            &mut CompileTimings::default(),
        )
    }

    pub(super) fn judge_with_timings(
        self,
        compilation: TerminalSourceCompilation<'_>,
        publication: terminal_codec::TerminalPublication,
        providers: prepare_typed_source::InvocationProviders<'_>,
        timings: &mut CompileTimings,
    ) -> Result<JudgedSource, prepare_typed_source::SourcePreparationFailure> {
        let FrozenSource {
            program,
            accounting,
        } = self;
        let judgment = (|| {
            let (frozen, choices) =
                if providers.overrides.is_empty() && providers.defaults.is_empty() {
                    (None, None)
                } else {
                    let frozen = std::sync::Arc::clone(program.trees());
                    let prepared = crate::compile_product::provider_choices::prepare_in_scope(
                        &frozen,
                        providers.targets,
                        providers.overrides,
                        providers.defaults,
                        &[],
                        compilation.purpose,
                    )?;
                    (Some(frozen), Some(prepared))
                };
            let compilation = match (&frozen, &choices) {
                (Some(frozen), Some(choices)) => TerminalSourceCompilation {
                    selected: &choices.declaration_roots,
                    calling: Some(lowered_source_publication::CallingPolicySelections {
                        source: frozen,
                        applications: &choices.calling_applications,
                        entries: &[],
                    }),
                    providers: Some(
                        lowered_source_publication::provider_selections::ProviderSelections {
                            source: frozen,
                            choices: &choices.selections,
                        },
                    ),
                    ..compilation
                },
                _ => compilation,
            };
            judge_terminal_source_with_timings(program, compilation, publication, timings)
        })();
        match judgment {
            Ok(accepted) => Ok(JudgedSource {
                accepted,
                accounting,
            }),
            Err(diagnostics) => Err(prepare_typed_source::SourcePreparationFailure {
                diagnostics,
                accounting,
            }),
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub struct JudgedSource {
    pub accepted: production::AcceptedTerminalSource,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

#[cfg(feature = "legacy-typed-trees")]
fn judge_selected_source(
    source: PreparedTypedTrees,
    compilation: TerminalSourceCompilation<'_>,
    publication: terminal_codec::TerminalPublication,
    optimizations: PsiOptimizationSelections,
    timings: &mut CompileTimings,
) -> Result<
    (
        CheckedPublication<LoweredSourcePublication>,
        AcceptedAdvisories,
    ),
    Vec<Diagnostic>,
> {
    let prepared_bodies = timings
        .is_enabled()
        .then(|| source.trees().machines().len() as u64);
    #[cfg(feature = "publication-profile")]
    let window = super::profile::start(timings.is_enabled(), "lower");
    let lowered = timings
        .record_result_counted(
            stages::LOWER,
            || {
                lower(CompilationLowering {
                    owner: source,
                    compilation,
                    publication,
                })
            },
            |result| {
                let input = prepared_bodies.unwrap_or(0);
                match result {
                    Ok(lowered) => BoundaryCounts::new(
                        input,
                        "prepared_bodies",
                        lowered.program().lowered_instruction_count(),
                        "lowered_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "prepared_bodies"),
                }
            },
        )
        .map_err(|rows| DiagnosticStage::Lowering.attribute(rows))?;
    #[cfg(feature = "publication-profile")]
    drop(window);
    let lowered_instructions = timings
        .is_enabled()
        .then(|| lowered.program().lowered_instruction_count());
    let slow_check = timings.is_enabled();
    timings
        .record_result_counted(
            stages::CHECK,
            || {
                #[cfg(feature = "publication-profile")]
                let _window = super::profile::start(slow_check, "check");
                with_slow_check_timings(slow_check, || {
                    judge_publication(lowered, optimizations, ProofWorkPolicy::default())
                })
            },
            |result| {
                let input = lowered_instructions.unwrap_or(0);
                match result {
                    Ok((judgment, _)) => BoundaryCounts::new(
                        input,
                        "lowered_instructions",
                        judgment.checked_instruction_count(),
                        "checked_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "lowered_instructions"),
                }
            },
        )
        .map_err(|rows| DiagnosticStage::Checking.attribute(rows))
}

#[cfg(any(test, feature = "test-support"))]
#[cfg(feature = "legacy-typed-trees")]
pub fn judge_terminal_source(
    source: PreparedTypedTrees,
    compilation: TerminalSourceCompilation<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Result<AcceptedTerminalSource, Vec<Diagnostic>> {
    judge_terminal_source_with_timings(
        source,
        compilation,
        publication,
        &mut CompileTimings::default(),
    )
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn judge_terminal_source_with_timings(
    source: PreparedTypedTrees,
    compilation: TerminalSourceCompilation<'_>,
    publication: terminal_codec::TerminalPublication,
    timings: &mut CompileTimings,
) -> Result<AcceptedTerminalSource, Vec<Diagnostic>> {
    // A selected invocation is used and never reported, so its advisories are not read.
    let (judgment, _) = judge_selected_source(
        source,
        compilation,
        publication,
        Default::default(),
        timings,
    )?;
    let checked_instructions = timings
        .is_enabled()
        .then(|| judgment.checked_instruction_count());
    timings.record_result_counted(
        stages::ACCEPT,
        || AcceptedTerminalSource::from_judgment(judgment),
        |result| {
            let input = checked_instructions.unwrap_or(0);
            match result {
                Ok(accepted) => BoundaryCounts::new(
                    input,
                    "checked_instructions",
                    accepted.closure().elaboration().lowered_instruction_count(),
                    "lowered_instructions",
                ),
                Err(_) => BoundaryCounts::input(input, "checked_instructions"),
            }
        },
    )
}

#[derive(Debug)]
enum PublicationKind {
    #[cfg(feature = "legacy-typed-trees")]
    Legacy(checked_program_to_psi::SourcePublication),
    SideTable {
        stats: crate::driver::frontend_stats::FrontendStageStats,
    },
}

/// Source preparation may judge a new roster before the fixed product is published.
#[derive(Debug)]
pub struct SourcePublication {
    kind: PublicationKind,
    advisories: AcceptedAdvisories,
}

impl SourcePublication {
    pub(crate) fn from_side_table(
        advisories: AcceptedAdvisories,
        stats: crate::driver::frontend_stats::FrontendStageStats,
    ) -> Self {
        Self {
            kind: PublicationKind::SideTable { stats },
            advisories,
        }
    }

    pub(crate) fn side_table_stats(
        &self,
    ) -> Option<crate::driver::frontend_stats::FrontendStageStats> {
        match &self.kind {
            PublicationKind::SideTable { stats } => Some(*stats),
            #[cfg(feature = "legacy-typed-trees")]
            PublicationKind::Legacy(_) => None,
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) fn as_legacy(
        &self,
    ) -> Result<&checked_program_to_psi::SourcePublication, Vec<Diagnostic>> {
        match &self.kind {
            PublicationKind::Legacy(publication) => Ok(publication),
            PublicationKind::SideTable { .. } => Err(vec![Diagnostic::error(
                "source-free side-table publication does not retain legacy TypedTrees publication state",
            )]),
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn accepted(&self) -> Result<&AcceptedTerminalSource, Vec<Diagnostic>> {
        self.as_legacy()?.accepted()
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn roster(&self) -> Result<&SourceCompilationRoster, Vec<Diagnostic>> {
        self.as_legacy()?.roster()
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn unpublished_roster(&self) -> Result<&SourceCompilationRoster, Vec<Diagnostic>> {
        self.as_legacy()?.unpublished_roster()
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn optimizations(&self) -> Result<&PsiOptimizationSelections, Vec<Diagnostic>> {
        Ok(self.as_legacy()?.optimizations())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn publish(
        &self,
        optimizations: &PsiOptimizationSelections,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut CompileTimings,
    ) -> Result<crate::PublishedPsi, Vec<Diagnostic>> {
        self.as_legacy()?.publish(optimizations, authority, timings)
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn review_package(
        &self,
        optimizations: &PsiOptimizationSelections,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut CompileTimings,
    ) -> Result<crate::PublishedPsi, Vec<Diagnostic>> {
        self.as_legacy()?
            .review_package(optimizations, authority, timings)
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare_provider_demand(
        &self,
        target: Option<&str>,
        explicit_providers: &[provider_choice_inputs::ProviderSelection],
        native_supplies: &[provider_choice_inputs::NativeBuildSupply],
        review_package: bool,
        reach_policy: &semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<
        checked_program_to_psi::SourceProviderFacts<checked_program_to_psi::SourceProviderDemand>,
        Vec<Diagnostic>,
    > {
        self.as_legacy()?.prepare_provider_demand(
            target,
            explicit_providers,
            native_supplies,
            review_package,
            reach_policy,
            numeric_support,
        )
    }
    #[cfg(feature = "legacy-typed-trees")]
    pub fn lower_product(
        source: PreparedTypedTrees,
        roster: SourceCompilationRoster,
        timings: &mut CompileTimings,
    ) -> Result<LoweredSourcePublication, Vec<Diagnostic>> {
        #[cfg(feature = "publication-profile")]
        let _window = super::profile::start(timings.is_enabled(), "lower_roster");
        let prepared_bodies = timings
            .is_enabled()
            .then(|| source.trees().machines().len() as u64);
        timings
            .record_result_counted(
                stages::LOWER,
                || {
                    lower(RosterLowering {
                        owner: source,
                        roster,
                    })
                },
                |result| {
                    let input = prepared_bodies.unwrap_or(0);
                    match result {
                        Ok(lowered) => BoundaryCounts::new(
                            input,
                            "prepared_bodies",
                            lowered.program().lowered_instruction_count(),
                            "lowered_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(input, "prepared_bodies"),
                    }
                },
            )
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows))
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn lower_product_concrete_witnesses(
        source: PreparedTypedTrees,
        roster: SourceCompilationRoster,
        concrete_witnesses: Vec<usize>,
        timings: &mut CompileTimings,
    ) -> Result<LoweredSourcePublication, Vec<Diagnostic>> {
        #[cfg(feature = "publication-profile")]
        let _window = super::profile::start(timings.is_enabled(), "lower_witnesses");
        let prepared_bodies = timings
            .is_enabled()
            .then(|| source.trees().machines().len() as u64);
        timings
            .record_result_counted(
                stages::LOWER,
                || {
                    lower(RosterConcreteWitnessLowering {
                        owner: source,
                        roster,
                        concrete_witnesses,
                    })
                },
                |result| {
                    let input = prepared_bodies.unwrap_or(0);
                    match result {
                        Ok(lowered) => BoundaryCounts::new(
                            input,
                            "prepared_bodies",
                            lowered.program().lowered_instruction_count(),
                            "lowered_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(input, "prepared_bodies"),
                    }
                },
            )
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows))
    }

    /// Lower only the closure of `roster`, for provider settlement to read
    /// before the driver decides to keep it (`complete_lowering`).
    #[cfg(feature = "legacy-typed-trees")]
    pub fn lower_closure<'source>(
        source: &'source PreparedTypedTrees,
        roster: SourceCompilationRoster,
        timings: &mut CompileTimings,
    ) -> Result<LoweredRosterClosure<'source>, Vec<Diagnostic>> {
        #[cfg(feature = "publication-profile")]
        let _window = super::profile::start(timings.is_enabled(), "lower_closure");
        let prepared_bodies = timings
            .is_enabled()
            .then(|| source.trees().machines().len() as u64);
        timings
            .record_result_counted(
                stages::LOWER,
                || {
                    lower(RosterClosureLowering {
                        owner: source,
                        roster,
                    })
                },
                |result| {
                    let input = prepared_bodies.unwrap_or(0);
                    match result {
                        Ok(closure) => BoundaryCounts::new(
                            input,
                            "prepared_bodies",
                            closure
                                .closure()
                                .map_or(0, |elaboration| elaboration.lowered_instruction_count()),
                            "lowered_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(input, "prepared_bodies"),
                    }
                },
            )
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows))
    }

    /// Finish lowering the closure settlement kept, as `lower_product` would.
    pub fn complete_lowering(
        closure: LoweredRosterClosure<'_>,
        timings: &mut CompileTimings,
    ) -> LoweredSourcePublication {
        #[cfg(feature = "publication-profile")]
        let _window = super::profile::start(timings.is_enabled(), "lower_remaining");
        let closure_instructions = timings.is_enabled().then(|| {
            closure
                .closure()
                .map_or(0, |elaboration| elaboration.lowered_instruction_count())
        });
        timings
            .record_result_counted(
                stages::LOWER,
                || Ok::<_, std::convert::Infallible>(closure.complete_with_mutable_stubs()),
                |result| match (closure_instructions, result) {
                    (Some(prior), Ok(lowered)) => {
                        let extra = lowered
                            .program()
                            .lowered_instruction_count()
                            .saturating_sub(prior);
                        BoundaryCounts::output(extra, "lowered_instructions")
                    }
                    _ => BoundaryCounts::none(),
                },
            )
            .unwrap_or_else(|never| match never {})
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn judge_lowered(
        lowered: LoweredSourcePublication,
        optimizations: PsiOptimizationSelections,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::judge_lowered_with_policy(lowered, optimizations, ProofWorkPolicy::default(), timings)
    }

    /// Judge a source-free [`LoweredSourceFreePublication`] directly through Stage 06
    /// without retaining `PreparedTypedTrees` or `FrozenTypedTrees`.
    #[allow(dead_code)]
    pub fn judge_lowered_source_free(
        lowered: LoweredSourceFreePublication,
        optimizations: PsiOptimizationSelections,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            CheckedPublication<LoweredSourceFreePublication>,
            AcceptedAdvisories,
        ),
        Vec<Diagnostic>,
    > {
        Self::judge_lowered_source_free_with_policy(
            lowered,
            optimizations,
            ProofWorkPolicy::default(),
            timings,
        )
    }

    /// Judge a source-free [`LoweredSourceFreePublication`] through Stage 06 with
    /// an explicit [`ProofWorkPolicy`], recording Stage 06 instruction counts.
    #[allow(dead_code)]
    pub fn judge_lowered_source_free_with_policy(
        lowered: LoweredSourceFreePublication,
        optimizations: PsiOptimizationSelections,
        policy: ProofWorkPolicy,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            CheckedPublication<LoweredSourceFreePublication>,
            AcceptedAdvisories,
        ),
        Vec<Diagnostic>,
    > {
        let lowered_instructions = timings
            .is_enabled()
            .then(|| lowered.program().lowered_instruction_count());
        let slow_check = timings.is_enabled();
        timings
            .record_result_counted(
                stages::CHECK,
                || {
                    #[cfg(feature = "publication-profile")]
                    let _window = super::profile::start(slow_check, "check_source_free");
                    with_slow_check_timings(slow_check, || {
                        judge_publication(lowered, optimizations, policy)
                    })
                },
                |result| {
                    let input = lowered_instructions.unwrap_or(0);
                    match result {
                        Ok((judgment, _)) => BoundaryCounts::new(
                            input,
                            "lowered_instructions",
                            judgment.checked_instruction_count(),
                            "checked_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(input, "lowered_instructions"),
                    }
                },
            )
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows))
    }

    /// Lower a prepared Stage 04 side-table frontier across the Stage 05 translation
    /// cliff and judge it through Stage 06 without `TypedTrees` or `PreparedTypedTrees`.
    #[allow(dead_code)]
    pub fn judge_prepared_side_table_with_timings(
        source: prepare_typed_source::PreparedSideTableSource,
        entry_specialization: Option<prepared_source::side_table::SpecId>,
        policy: ProofWorkPolicy,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            Self,
            crate::compile_time_invocations::SourceCompletionAccounting,
        ),
        prepare_typed_source::SourcePreparationFailure,
    > {
        let prepare_typed_source::PreparedSideTableSource {
            typed,
            prepared,
            accounting,
        } = source;
        let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();
        stats.record_syntax(&typed.ast);
        stats.record_resolved_side_table(&typed.resolved);
        stats.record_typed_side_table(&typed.typed);
        stats.record_prepared_side_table(&prepared);

        let lowered = timings
            .record_result(stages::LOWER, || {
                prepared_typed_trees_to_lowered_program::lower_from_side_tables(
                    prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                        syntax: &typed.ast,
                        dense_index: &typed.dense_index,
                        resolved: &typed.resolved,
                        typed: &typed.typed,
                        prepared: &prepared,
                        entry_specialization,
                    },
                )
                .map_err(|refusal| {
                    vec![Diagnostic::error(format!(
                        "side-table lowering refused ({:?})",
                        refusal.reason
                    ))]
                })
            })
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows));

        let elaboration = match lowered {
            Ok(elaboration) => elaboration,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        stats.record_lowered_elaboration(&elaboration);

        // Drop all frontend AST and side-table memory at the Stage 05 translation cliff.
        drop(prepared);
        drop(typed);

        let program = terminal_check_tables::TerminalCompilation::Prepared(
            terminal_check_tables::PreparedCompilation {
                root_purpose: terminal_check_tables::RootPurpose::Execution,
                synchronization_providers: Vec::new(),
                closure: Ok(elaboration),
                further: Vec::new(),
                arrivals: Vec::new(),
                forms: Vec::new(),
                witnesses: Vec::new(),
                specializations: arena::IdTable::default(),
                selection_witnesses: Vec::new(),
                mathematics: Default::default(),
            },
        );
        match Self::judge_lowered_check_only(program, policy, timings) {
            Ok(advisories) => Ok((Self::from_side_table(advisories, stats), accounting)),
            Err(diagnostics) => Err(prepare_typed_source::SourcePreparationFailure {
                diagnostics,
                accounting,
            }),
        }
    }

    /// Lower a prepared Stage 04 side-table frontier across the Stage 05 translation
    /// cliff, judge it through Stage 06, and seal it via Stage 07's source-free
    /// publisher without retaining `TypedTrees` or `PreparedTypedTrees`.
    #[allow(dead_code)]
    pub fn judge_and_publish_prepared_side_table(
        source: prepare_typed_source::PreparedSideTableSource,
        entry_specialization: Option<prepared_source::side_table::SpecId>,
        optimizations: PsiOptimizationSelections,
        policy: ProofWorkPolicy,
        publication_kind: terminal_codec::TerminalPublication,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            production::ProducedTerminalProgram,
            Self,
            crate::compile_time_invocations::SourceCompletionAccounting,
        ),
        prepare_typed_source::SourcePreparationFailure,
    > {
        let prepare_typed_source::PreparedSideTableSource {
            typed,
            prepared,
            accounting,
        } = source;
        let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();
        stats.record_syntax(&typed.ast);
        stats.record_resolved_side_table(&typed.resolved);
        stats.record_typed_side_table(&typed.typed);
        stats.record_prepared_side_table(&prepared);

        let lowered = timings
            .record_result(stages::LOWER, || {
                prepared_typed_trees_to_lowered_program::lower_from_side_tables(
                    prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                        syntax: &typed.ast,
                        dense_index: &typed.dense_index,
                        resolved: &typed.resolved,
                        typed: &typed.typed,
                        prepared: &prepared,
                        entry_specialization,
                    },
                )
                .map_err(|refusal| {
                    vec![Diagnostic::error(format!(
                        "side-table lowering refused ({:?})",
                        refusal.reason
                    ))]
                })
            })
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows));

        let elaboration = match lowered {
            Ok(elaboration) => elaboration,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        stats.record_lowered_elaboration(&elaboration);

        let declaration_forms = if matches!(
            publication_kind,
            terminal_codec::TerminalPublication::Portable
        ) {
            match prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms(
                prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared,
                    entry_specialization,
                },
                semantic_vocabulary::IntegerType::supported_address_representation(),
            ) {
                Ok(forms) => forms,
                Err(refusal) => {
                    return Err(prepare_typed_source::SourcePreparationFailure {
                        diagnostics: DiagnosticStage::Lowering.attribute(vec![
                            diagnostics::Diagnostic::error(format!(
                                "side-table declaration-form lowering refused ({:?}) at {:?}: {}",
                                refusal.reason, refusal.site, refusal.detail
                            )),
                        ]),
                        accounting,
                    });
                }
            }
        } else {
            Vec::new()
        };

        // Drop all frontend AST and side-table memory at the Stage 05 translation cliff.
        drop(prepared);
        drop(typed);

        let compilation =
            crate::driver::side_table_pipeline::SideTableLoweredCompilation::from_elaboration_with_forms(
                elaboration,
                declaration_forms,
            );
        let checked = timings
            .record_result(stages::CHECK, || {
                judge_publication(compilation, optimizations, policy)
            })
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows));
        let (checked_program, advisories) = match checked {
            Ok(pair) => pair,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        let produced = match production::publish_checked_program(
            checked_program.program(),
            publication_kind,
            timings,
        ) {
            Ok(produced) => produced,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        Ok((
            produced,
            Self::from_side_table(advisories, stats),
            accounting,
        ))
    }

    pub fn judge_lowered_check_only(
        program: terminal_check_tables::TerminalCompilation,
        policy: ProofWorkPolicy,
        timings: &mut CompileTimings,
    ) -> Result<AcceptedAdvisories, Vec<Diagnostic>> {
        let lowered_instructions = timings
            .is_enabled()
            .then(|| program.lowered_instruction_count());
        let slow_check = timings.is_enabled();
        let (_, advisories) = timings
            .record_result_counted(
                stages::CHECK,
                || {
                    #[cfg(feature = "publication-profile")]
                    let _window = super::profile::start(slow_check, "check_only");
                    with_slow_check_timings(slow_check, || {
                        judge_publication_check_only(program, policy)
                    })
                },
                |result| {
                    let input = lowered_instructions.unwrap_or(0);
                    match result {
                        Ok((checked_instructions, _)) => BoundaryCounts::new(
                            input,
                            "lowered_instructions",
                            *checked_instructions,
                            "checked_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(input, "lowered_instructions"),
                    }
                },
            )
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows))?;
        Ok(advisories)
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn judge_lowered_with_policy(
        lowered: LoweredSourcePublication,
        optimizations: PsiOptimizationSelections,
        policy: ProofWorkPolicy,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let source = lowered.source();
        let retry = source
            .roster
            .as_ref()
            .filter(|_| source.correspondence.used_mutable_stubs)
            .map(|roster| (source.owner.clone(), roster.clone(), optimizations.clone()));
        let lowered_instructions = timings
            .is_enabled()
            .then(|| lowered.program().lowered_instruction_count());
        let slow_check = timings.is_enabled();
        let initial = timings.record_result_counted(
            stages::CHECK,
            || {
                #[cfg(feature = "publication-profile")]
                let _window = super::profile::start(slow_check, "check");
                with_slow_check_timings(slow_check, || {
                    judge_publication_with_retry_info_eager_advisories(
                        lowered,
                        optimizations,
                        policy,
                    )
                })
            },
            |result| {
                let input = lowered_instructions.unwrap_or(0);
                match result {
                    Ok((judgment, _)) => BoundaryCounts::new(
                        input,
                        "lowered_instructions",
                        judgment.checked_instruction_count(),
                        "checked_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "lowered_instructions"),
                }
            },
        );
        // Conservative mutable stubs affect only conformance witnesses. Never
        // re-lower concrete witnesses when the root closure, generic forms,
        // arrivals, or mathematical laws failed; retry only the witnesses that
        // actually failed.
        let result = match initial {
            Ok(accepted) => Ok(accepted),
            Err(rejection) => match (rejection.failing_witnesses, retry) {
                (Some(failing_witnesses), Some((source, roster, selections))) => {
                    let precise = Self::lower_product_concrete_witnesses(
                        source,
                        roster,
                        failing_witnesses,
                        timings,
                    )?;
                    let precise_instructions = timings
                        .is_enabled()
                        .then(|| precise.program().lowered_instruction_count());
                    timings.record_result_counted(
                        stages::CHECK,
                        || {
                            #[cfg(feature = "publication-profile")]
                            let _window = super::profile::start(slow_check, "check_witnesses");
                            with_slow_check_timings(slow_check, || {
                                judge_publication(precise, selections, policy)
                            })
                        },
                        |result| {
                            let input = precise_instructions.unwrap_or(0);
                            match result {
                                Ok((judgment, _)) => BoundaryCounts::new(
                                    input,
                                    "lowered_instructions",
                                    judgment.checked_instruction_count(),
                                    "checked_instructions",
                                ),
                                Err(_) => BoundaryCounts::input(input, "lowered_instructions"),
                            }
                        },
                    )
                }
                _ => Err(rejection.diagnostics),
            },
        };
        let (judgment, advisories) =
            result.map_err(|rows| DiagnosticStage::Checking.attribute(rows))?;
        let checked_instructions = timings
            .is_enabled()
            .then(|| judgment.checked_instruction_count());
        let publication = timings.record_result_counted(
            stages::ACCEPT,
            || checked_program_to_psi::SourcePublication::from_judgment(judgment),
            |result| {
                let input = checked_instructions.unwrap_or(0);
                match result {
                    Ok(publication) => BoundaryCounts::new(
                        input,
                        "checked_instructions",
                        publication.accepted().map_or(0, |accepted| {
                            accepted.closure().elaboration().lowered_instruction_count()
                        }),
                        "lowered_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "checked_instructions"),
                }
            },
        )?;
        Ok(Self {
            kind: PublicationKind::Legacy(publication),
            advisories,
        })
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn judge(
        source: PreparedTypedTrees,
        roster: SourceCompilationRoster,
        optimizations: PsiOptimizationSelections,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let lowered = Self::lower_product(source, roster, timings)?;
        Self::judge_lowered(lowered, optimizations, timings)
    }

    /// What the checker says about the accepted source without refusing it:
    /// warnings and their notes, in the order the parts were judged. The
    /// checker computes them on the first read.
    pub fn advisories(&self) -> &[Diagnostic] {
        self.advisories.get()
    }

    /// Check the package selections against the module the source judgment owns,
    /// then return the source judgment's advisories.
    pub fn check(
        &self,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut CompileTimings,
    ) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
        #[cfg(feature = "legacy-typed-trees")]
        if let PublicationKind::Legacy(publication) = &self.kind {
            publication.check_selections(authority, timings)?;
        }
        timings.record_result(stages::ADVISORIES, || Ok(self.advisories().to_vec()))
    }
}

#[cfg(test)]
#[cfg(feature = "legacy-typed-trees")]
fn judge_authored_product_with_roster(
    source: &str,
    entry: &str,
    include_subject: bool,
    select_as_entry: bool,
) -> Result<AcceptedTerminalSource, Vec<Diagnostic>> {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x46; 32]).unwrap();
    let library = crate::test_support::fixture_repository::root().join("source/library");
    let typed = crate::test_support::schema_customer_source::source_with_core(
        &library,
        source,
        package,
        &[],
    )
    .unwrap();
    let entry = typed
        .machines()
        .iter()
        .find(|machine| {
            machine.name.as_str() == entry
                && typed.symbols.symbol_package_identity(machine.symbol) == Some(package)
        })
        .expect("the authored package entry")
        .symbol;
    let prepared = preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let subjects_with_package = [Some(package)];
    let subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>] = if include_subject {
        &subjects_with_package
    } else {
        &[]
    };
    let entries = if select_as_entry { &[entry][..] } else { &[] };
    let selected = if select_as_entry { &[] } else { &[entry][..] };
    judge_terminal_source(
        prepared,
        TerminalSourceCompilation {
            entries,
            subjects,
            purpose: source_provenance::DependencyScope::Product,
            declaration_metadata: &[],
            selected,
            bindings: &[],
            calling: None,
            providers: None,
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
}

#[cfg(test)]
#[cfg(feature = "legacy-typed-trees")]
fn judge_authored_product(
    source: &str,
    entry: &str,
) -> Result<AcceptedTerminalSource, Vec<Diagnostic>> {
    judge_authored_product_with_roster(source, entry, true, true)
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn a_machine_index_selects_an_opaque_owner_without_giving_a_field_record_runtime_layout() {
    let declarations = r"
        use {omega}/language/core/concurrency/activation.omg;
        use {omega}/language/core/concurrency/task.omg;
        data Worker = machine(x: u8) -> u8 reaches none;
        machine identity(x: u8) -> u8 reaches none { x }
    ";
    let owner = "|activation|::ReadyActivation<'storage, u8, u8, identity, |task|::ActivationStorage::Fixed>";
    let opaque =
        format!("{declarations} machine preserve<'storage>(x: {owner}) -> {owner} {{ move x }}");
    judge_authored_product(&opaque, "preserve")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
    judge_authored_product_with_roster(&opaque, "preserve", false, false)
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));

    let record = format!(
        "{declarations} data Owner<const F: Worker> {{ value: u8; }}
         machine observe(x: Owner<identity>) -> u8 {{ x.value }}"
    );
    let Err(refused) = judge_authored_product(&record, "observe") else {
        panic!("a finite field record cannot declare a machine binder");
    };
    assert!(
        diagnostics::join_messages(&refused).contains("mathematical declaration of `observe`"),
        "{refused:?}"
    );

    // Even with an empty subject roster, selecting `observe` must refuse
    // executable storage for a finite record indexed by a machine binder.
    for select_as_entry in [false, true] {
        let Err(refused) =
            judge_authored_product_with_roster(&record, "observe", false, select_as_entry)
        else {
            panic!(
                "empty-roster selection (select_as_entry={select_as_entry}) must refuse machine-indexed finite record"
            );
        };
        assert!(
            diagnostics::join_messages(&refused)
                .contains("finite-layout data cannot take a static machine binder"),
            "{refused:?}"
        );
    }
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn a_returned_worker_slice_keeps_the_length_its_caller_supplied() {
    let source = include_str!("../tests/fixtures/access/run/returned_worker_extent/main.omg");
    judge_authored_product(source, "main")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));

    let unguarded_helper = source.replace(" requires bytes.length >= 65536u64", "");
    let Err(rows) = judge_authored_product(&unguarded_helper, "main") else {
        panic!("write_back indexed without a length contract");
    };
    let reason = diagnostics::join_messages(&rows);
    assert!(
        reason.contains("cannot prove operation safety in machine `write_back`"),
        "{reason}"
    );
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn a_trait_requirement_keeps_the_record_that_supplied_its_type_arguments() {
    let source = r"
        data Optional<Item> { case None; case Some(value: Item); }
        trait Transport<Endpoint, Item> {
            machine take(endpoint: @Endpoint) -> Optional<Item> reaches none;
        }
        data Emitter<Endpoint, Item, const Ops: Transport<Endpoint, Item>> { tag: u8; }
        machine main() reaches none { }
    ";
    let judged = judge_authored_product(source, "main")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
    let published = judged
        .produce(Default::default(), &mut CompileTimings::default())
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
    assert!(published.source_selections().is_some());
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn a_cast_of_an_integer_field_publishes_its_exact_core_conversion() {
    let source = r"
use {omega}/language/core/float/float_operations.omg;
data Reading { samples: [i32; 2]; }
machine main(reading: @Reading) -> f64 { reading.samples[1] as f64 }
";
    let judged = judge_authored_product(source, "main")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
    let published = judged
        .produce(Default::default(), &mut CompileTimings::default())
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));

    assert!(published.source_selections().is_some());

    let Err(refused) = judge_authored_product(&source.replace("i32", "i64"), "main") else {
        panic!("an arbitrary 64-bit integer need not be exactly representable in f64");
    };
    assert!(
        diagnostics::join_messages(&refused).contains("exactly representable"),
        "{refused:?}"
    );
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn a_float_meaning_wrapper_must_hold_before_call_arguments_are_supplied() {
    let judge = |body: &str, other: &str, entry: &str| {
        // Both implementations compute the same result at the sole call.
        // Only the first establishes observe's guarantee for every input.
        let source = r"
use {omega}/language/core/float/float_meaning.omg;
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/proof/foundation.omg as proof;
            machine observe(value: f32, other: f32) -> |float_meaning|::FloatMeaning
            ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(result, |float_operations|::F32::meaning(value))
            ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(|float_operations|::F32::meaning(other), |float_operations|::F32::meaning(OTHER_VALUE))
            { |float_operations|::F32::meaning(WRAPPER_BODY) }
            machine main(value: f32) -> f32
            ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(observe(2.0f32, 2.0f32), |float_operations|::F32::meaning(2.0f32))
            { value }
        "
        .replace("WRAPPER_BODY", body)
        .replace("OTHER_VALUE", other);
        judge_authored_product(&source, entry)
    };
    judge("value", "other", "main")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
    for (body, other) in [("2.0f32", "other"), ("value", "value")] {
        let Err(refused) = judge(body, other, "main") else {
            panic!("false wrapper guarantee");
        };
        assert!(
            diagnostics::join_messages(&refused)
                .contains("float meaning wrapper does not establish its result identity"),
            "{refused:?}"
        );
    }
    // The same valid declaration cannot be chosen as an executable entry.
    let Err(runtime) = judge("value", "other", "observe") else {
        panic!("runtime proof result");
    };
    assert!(
        diagnostics::join_messages(&runtime).contains("proof-only FloatMeaning has no runtime ABI"),
        "{runtime:?}"
    );
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn a_float_meaning_equation_keeps_the_precision_of_its_materialized_format() {
    let source = r"
use {omega}/language/core/float/float_meaning.omg;
use {omega}/language/core/float/float_format.omg;
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/proof/foundation.omg as proof;
        machine main(value: f64) -> f64
        ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
            |float_operations|::F64::meaning(result),
            |float_operations|::FloatSemantics::square_root(|float_format|::FloatFormat::PRECISION, |float_operations|::F64::meaning(value)))
        { |float_operations|::F64::square_root(value) }
    ";
    judge_authored_product(&source.replace("PRECISION", "BINARY64"), "main")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
    let Err(wrong) = judge_authored_product(&source.replace("PRECISION", "BINARY32"), "main")
    else {
        panic!("a binary32 rounding contract for a binary64 operation");
    };
    assert!(
        diagnostics::join_messages(&wrong)
            .contains("float meaning equality mixes permanent formats"),
        "{wrong:?}"
    );
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn an_open_schema_retains_the_subjects_type_parameters_even_when_a_field_does_not_use_them() {
    use typed_trees::reflection::{SchemaNode, SemanticSchemaGraph, construction};
    use typed_trees::{expression::ExpressionNode, references::StaticArgumentCall};

    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x47; 32]).unwrap();
    let library = crate::test_support::fixture_repository::root().join("source/library");
    let typed = crate::test_support::schema_customer_source::source_with_core(&library, r"
use {omega}/language/core/types/reflect.omg;
data Ledger<T, Tag> { balance: T; previous: T; }
machine describe<Marker, Balance>() -> |reflect|::TypeSchema { |reflect|::schema::<Ledger<Balance, Marker>>() }
machine other<Balance, Marker>() {}
", package, &[]).unwrap();
    let describe = typed
        .machines()
        .iter()
        .find(|machine| {
            machine.name.as_str() == "describe"
                && typed.symbols.symbol_package_identity(machine.symbol) == Some(package)
        })
        .unwrap();
    let call = typed
        .expression_table
        .iter_expressions()
        .find_map(|(handle, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            let query = StaticArgumentCall::Expression(handle, call);
            (typed
                .machine_by_own_or_state_symbol(query.lexical_owner(&typed))
                .is_some_and(|owner| owner.symbol == describe.symbol)
                && construction::selected_declaration_query(&typed, call.target_symbol)
                    .is_some_and(|(_, query)| {
                        query == language_core::core_vocabulary::ReflectionDeclaration::Schema
                    }))
            .then_some(query)
        })
        .unwrap();
    let [argument] = call.arguments(&typed) else {
        panic!("one selected schema subject")
    };
    let graph = construction::construct_semantic_schema_graph_for_type(
        &typed,
        argument.type_reference,
        construction::SchemaQuery::Authored(call.lexical_owner(&typed)),
    )
    .unwrap();
    let graph = SemanticSchemaGraph::from_runtime_image(&graph.runtime_image()).unwrap();
    let parameters = &graph.declaration().parameter_references;
    assert_eq!(parameters.len(), 2);
    for (&handle, position) in parameters.iter().zip([1, 0]) {
        let formal = typed
            .machine_type_parameters(describe)
            .get(position)
            .unwrap();
        let owner = typed.symbols.get(formal.symbol).parent;
        assert_eq!(
            typed.machine_by_own_or_state_symbol(owner).unwrap().symbol,
            describe.symbol
        );
        let SchemaNode::ParameterReference(reference) = graph.node(handle) else {
            panic!("a retained type parameter")
        };
        assert_eq!(reference.name, formal.name.as_str());
        assert_eq!(
            reference.parameter_identity,
            typed
                .normalized_hermetic_symbol_identity(formal.symbol)
                .unwrap()
        );
        assert_eq!(
            reference.declaring_owner,
            typed.normalized_hermetic_symbol_identity(owner).unwrap()
        );
        assert_eq!(
            reference.declaring_source_revision,
            construction::declaration_source_revision(&typed, owner).unwrap()
        );
        assert_eq!(
            typed.machine_type_parameters(describe)[reference.declaration_position as usize].symbol,
            formal.symbol
        );
    }
    let fields = graph.governed_fields().unwrap();
    assert_eq!(fields.len(), 2);
    for (_, field) in fields {
        assert_eq!(field.nominal_references, [parameters[0]]);
    }
    let other = typed
        .machines()
        .iter()
        .find(|machine| {
            machine.name.as_str() == "other"
                && typed.symbols.symbol_package_identity(machine.symbol) == Some(package)
        })
        .unwrap();
    let error = construction::construct_semantic_schema_graph_for_type(
        &typed,
        argument.type_reference,
        construction::SchemaQuery::Authored(other.symbol),
    )
    .expect_err("another owner has no bindings for this occurrence");
    assert!(
        error.contains("outside its author's type binders"),
        "{error}"
    );
    let error = construction::construct_semantic_schema_graph_for_type(
        &typed,
        argument.type_reference,
        graph.authority().clone(),
    )
    .expect_err("a closed policy cannot replay a dependent subject");
    assert!(error.contains("closed schema"), "{error}");
}

#[test]
#[cfg(feature = "legacy-typed-trees")]
fn an_open_schema_is_checked_in_its_helper_and_at_two_applications() {
    let project = crate::test_support::fixture_repository::root()
        .join("source-rust/application/tests/fixtures/reflection/run/field_enumeration/main.omg");
    let source = std::fs::read_to_string(project).unwrap();
    judge_authored_product(&source, "main")
        .unwrap_or_else(|rows| panic!("{}", diagnostics::join_messages(&rows)));
}

#[test]
fn judge_prepared_side_table_checks_positive_and_refuses_invalid_without_typed_trees() {
    let prepare = |source: &str| {
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_cached_bundled_core_files(
                &[],
                &[("main.omg", source)],
            )
            .expect("inline source parses");
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok(), "Stage 03 typing should succeed");
        prepare_typed_source::SideTablePreparationRequest {
            typed,
            specialization_requests: Vec::new(),
            compile_time_requests: Vec::new(),
            accounting: Default::default(),
        }
        .prepare()
        .expect("Stage 04 side-table preparation should succeed")
    };

    let positive = prepare("machine main(x: u64) -> u64 requires x > 0 reaches none { x }");
    let (publication, _accounting) = SourcePublication::judge_prepared_side_table_with_timings(
        positive,
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .expect("valid side-table program should pass Stage 05 + Stage 06");
    assert!(publication.side_table_stats().is_some());

    let invalid = prepare("machine main(x: u64) -> u64 ensures result > 10 reaches none { x }");
    let refusal = SourcePublication::judge_prepared_side_table_with_timings(
        invalid,
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .expect_err("unproved postcondition must fail closed in Stage 06");
    assert!(!refusal.diagnostics.is_empty());
}

#[test]
fn judge_and_publish_prepared_side_table_seals_valid_and_refuses_invalid() {
    let prepare = |source: &str| {
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_cached_bundled_core_files(
                &[],
                &[("main.omg", source)],
            )
            .expect("inline source parses");
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok(), "Stage 03 typing should succeed");
        prepare_typed_source::SideTablePreparationRequest {
            typed,
            specialization_requests: Vec::new(),
            compile_time_requests: Vec::new(),
            accounting: Default::default(),
        }
        .prepare()
        .expect("Stage 04 side-table preparation should succeed")
    };

    let positive = prepare("machine main() -> u64 reaches none { 42u64 }");
    let (produced, publication, _accounting) =
        SourcePublication::judge_and_publish_prepared_side_table(
            positive,
            None,
            PsiOptimizationSelections::default(),
            ProofWorkPolicy::default(),
            terminal_codec::TerminalPublication::Portable,
            &mut CompileTimings::default(),
        )
        .expect("valid side-table program should publish sealed Psi");
    let sealed = produced
        .into_portable_publication()
        .expect("portable Psi seal");
    assert!(sealed.semantic_bytes().starts_with(b"PSITERM\0"));
    assert!(publication.side_table_stats().is_some());

    let invalid = prepare("machine main(x: u64) -> u64 ensures result > 10 reaches none { x }");
    let refusal = SourcePublication::judge_and_publish_prepared_side_table(
        invalid,
        None,
        PsiOptimizationSelections::default(),
        ProofWorkPolicy::default(),
        terminal_codec::TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
    .expect_err("invalid side-table program must fail closed before publication");
    assert!(!refusal.diagnostics.is_empty());
}
