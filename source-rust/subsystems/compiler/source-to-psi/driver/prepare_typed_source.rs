//! Materialize the constant, representation and layout inputs demanded by a
//! source invocation. Stage 04 can then issue the typed snapshot consumed by
//! lowering. The verdict comes from checking that particular lowering.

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
    pub(crate) constant_providers:
        crate::compile_time_invocations::ConstantProviderInputs<'request>,
    pub layout_selection_authority: Option<Arc<declaration_scope::PackageDeclarationScope>>,
    pub(crate) deferred_subject_machines:
        Option<&'request crate::source_state::references::DeclarationSelection>,
}

/// Accepts the pre-Psi04 typed frontier. Preparing an already specialized
/// frontier again is not part of this boundary.
pub struct SourcePreparationRequest<'request> {
    pub program: crate::source_state::TypedTrees,
    pub admission: SourceAdmission<'request>,
    /// The exact entries, subjects, bindings and supplies later judged.
    pub compilation: lowered_source_publication::Compilation<'request>,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

pub use source_completion_accounting::SourcePreparationFailure;

impl<'request> SourcePreparationRequest<'request> {
    /// Complete preparation and let the lowered-form checker judge this exact
    /// request. Build execution receives the accepted program and actual costs.
    #[allow(dead_code)]
    pub(super) fn judge(
        self,
        publication: terminal_codec::TerminalPublication,
        providers: InvocationProviders<'_>,
    ) -> Result<JudgedSource, SourcePreparationFailure> {
        self.judge_with_timings(publication, providers, &mut Default::default())
    }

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

#[cfg(test)]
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
}
