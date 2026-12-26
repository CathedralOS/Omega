//! Settle physical supply for the logical choices closed by source settlement.

// Support module for `bind_target_program`: settles physical target supply for unscoped and published executions, verifies chosen bodies match closed logical bindings, resolves installation reach, and lazily shares `ModuleAnalyses`.

use crate::SelectedExecution;
use crate::target_supply::{
    RealizedTargetSupply, TargetSupplyExecutionInputs, TargetSupplyRealizationError,
    TargetSupplyRealizationRequest, assess_target_supply_with_analyses,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::MachineId;
use terminal_psi::TerminalModule;
use terminal_semantics::{
    ModuleAnalyses, callable_values::CallableBoundaryImplementation,
    logical_providers::ClosedLogicalProviders,
};

#[derive(Debug)]
pub enum NativeProgramPlanningError {
    Supply(TargetSupplyRealizationError),
    Admission(Vec<Diagnostic>),
}

/// An incomplete selection retains its checked providers for Build-row obligations.
pub(super) enum TargetPlanningRefusal {
    Invalid(NativeProgramPlanningError),
    Incomplete {
        target: target::TargetProfile,
        missing: Vec<semantic_vocabulary::BoundaryMachineId>,
        rows: std::sync::Arc<crate::SelectedProviderRealization>,
        review: Option<std::sync::Arc<crate::package_review::PackageTargetReview>>,
    },
}

impl From<NativeProgramPlanningError> for TargetPlanningRefusal {
    fn from(error: NativeProgramPlanningError) -> Self {
        Self::Invalid(error)
    }
}

/// Unscoped programs must close without any boundary supply.
pub fn plan_unscoped_execution(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    roots: &[MachineId],
) -> Result<SelectedExecution, Vec<Diagnostic>> {
    let realization = RealizedTargetSupply::unscoped(artifact, roots).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ]
    })?;
    SelectedExecution::from_realization(artifact.module(), None, realization)
}

/// Deferred `ModuleAnalyses` so callers that never read scalar or
/// installation reach never build whole-module call and callable-value tables.
pub(crate) enum CallAnalysesAccess<'a, 'b> {
    Ready(Result<&'b ModuleAnalyses<'a>, &'b str>),
    Deferred {
        module: &'a TerminalModule,
        slot: &'b std::sync::OnceLock<Result<ModuleAnalyses<'a>, std::sync::Arc<str>>>,
    },
}

impl<'a, 'b> From<Result<&'b ModuleAnalyses<'a>, &'b str>> for CallAnalysesAccess<'a, 'b> {
    fn from(ready: Result<&'b ModuleAnalyses<'a>, &'b str>) -> Self {
        Self::Ready(ready)
    }
}

impl<'a, 'b> CallAnalysesAccess<'a, 'b> {
    pub(crate) fn deferred(
        module: &'a TerminalModule,
        slot: &'b std::sync::OnceLock<Result<ModuleAnalyses<'a>, std::sync::Arc<str>>>,
    ) -> Self {
        Self::Deferred { module, slot }
    }

    pub(crate) fn for_module(&self, module: &TerminalModule) -> bool {
        match self {
            Self::Ready(Ok(analyses)) => std::ptr::eq(analyses.module(), module),
            Self::Ready(Err(_)) => false,
            Self::Deferred {
                module: expected, ..
            } => std::ptr::eq(*expected, module),
        }
    }

    pub(crate) fn get(&self) -> Result<&'b ModuleAnalyses<'a>, &'b str> {
        match self {
            Self::Ready(ready) => *ready,
            Self::Deferred { module, slot } => slot
                .get_or_init(|| {
                    terminal_semantics::synchronous_calls::call_analyses(module)
                        .map_err(std::sync::Arc::from)
                })
                .as_ref()
                .map_err(|error| error.as_ref()),
        }
    }
}

/// Select the concrete providers from a portable handoff. Package review reads
/// its own completed inventory; its refusals never enlarge execution demand.
pub(super) fn plan_published_target_execution(
    origins: host_provider_inputs::ProviderExecutionOrigins,
    target: target::TargetProfile,
    logical: &ClosedLogicalProviders,
    bindings: &[CallableBoundaryImplementation],
    review: Option<provider_demand::PackageReviewRequirements>,
    has_bound_applications: bool,
    components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )>,
    shared_analyses: Option<&CallAnalysesAccess<'_, '_>>,
) -> Result<SelectedExecution, TargetPlanningRefusal> {
    let artifact = std::sync::Arc::clone(origins.artifact());
    match shared_analyses {
        Some(shared) if shared.for_module(artifact.semantic_module()) => {
            plan_published_target_execution_in(
                artifact,
                origins,
                target,
                logical,
                bindings,
                review,
                has_bound_applications,
                components,
                shared,
            )
        }
        _ => {
            let analyses_slot = std::sync::OnceLock::new();
            let analyses = CallAnalysesAccess::deferred(artifact.semantic_module(), &analyses_slot);
            plan_published_target_execution_in(
                std::sync::Arc::clone(&artifact),
                origins,
                target,
                logical,
                bindings,
                review,
                has_bound_applications,
                components,
                &analyses,
            )
        }
    }
}

fn plan_published_target_execution_in(
    artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    origins: host_provider_inputs::ProviderExecutionOrigins,
    target: target::TargetProfile,
    logical: &ClosedLogicalProviders,
    bindings: &[CallableBoundaryImplementation],
    review: Option<provider_demand::PackageReviewRequirements>,
    has_bound_applications: bool,
    mut components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )>,
    analyses: &CallAnalysesAccess<'_, '_>,
) -> Result<SelectedExecution, TargetPlanningRefusal> {
    // An inspection or package review can select providers without an executable entry.
    // Keep the capture result until an execution product asks to bind the entry.
    let folded_entry = crate::folded_entry::FoldedEntryReach::capture(
        artifact.view(),
        analyses,
        target.target_name(),
        bindings,
        has_bound_applications,
    );
    let (mut inputs, mut review) = crate::provider_execution_inputs::plan_inputs_and_review(
        origins,
        target,
        logical.requirements(),
        review,
        analyses,
    )
    .map_err(NativeProgramPlanningError::Admission)?;
    if !components.is_empty() {
        if !components.is_sorted_by_key(|(package, _)| *package) {
            components.sort_unstable_by_key(|(package, _)| *package);
        }
        inputs.components = Some(crate::target_supply::PublishedComponentSuppliers {
            receiver: std::sync::Arc::clone(&artifact),
            suppliers: components,
        });
    }
    let selected = plan_identified_target_execution(
        artifact.semantic_module(),
        analyses,
        artifact.view().identity(),
        target,
        logical,
        bindings,
        inputs,
    )
    .map_err(|mut refusal| {
        if let TargetPlanningRefusal::Incomplete {
            rows,
            review: inventory,
            ..
        } = &mut refusal
        {
            *inventory = review.take().map(|prepared| {
                std::sync::Arc::new(prepared.finish(artifact.semantic_module(), target, rows))
            });
        }
        refusal
    })?
    .with_folded_entry_reach(folded_entry);
    Ok(match review {
        Some(review) => selected.with_package_review(artifact.semantic_module(), review),
        None => selected,
    })
}

/// Admit the complete target supply before issuing a selected execution. A
/// native provider must implement precisely the bodies named by logical reach.
///
/// A caller that holds only the module pays for one identity hash here; the
/// published path passes its artifact's sealed identity instead.
#[cfg(feature = "test-support")]
pub fn plan_target_execution(
    module: &TerminalModule,
    target: target::TargetProfile,
    logical: &ClosedLogicalProviders,
    bindings: &[CallableBoundaryImplementation],
    inputs: TargetSupplyExecutionInputs,
) -> Result<SelectedExecution, NativeProgramPlanningError> {
    let program = terminal_codec::terminal_psi_identity(module).map_err(|error| {
        NativeProgramPlanningError::Supply(
            format!("native planning lost its canonical input identity: {error:?}").into(),
        )
    })?;
    let analyses_slot = std::sync::OnceLock::new();
    let analyses = CallAnalysesAccess::deferred(module, &analyses_slot);
    plan_identified_target_execution(
        module, &analyses, program, target, logical, bindings, inputs,
    )
    .map_err(|error| match error {
        TargetPlanningRefusal::Invalid(error) => error,
        TargetPlanningRefusal::Incomplete { missing, .. } => {
            NativeProgramPlanningError::Supply(TargetSupplyRealizationError::MissingSupplies {
                target: target.target_name().into(),
                boundaries: missing,
            })
        }
    })
}

/// `program` is the identity of `module`, and `analyses` are its call
/// analyses or the refusal that building them produced.
fn plan_identified_target_execution(
    module: &TerminalModule,
    analyses: &CallAnalysesAccess<'_, '_>,
    program: terminal_psi::TerminalPsiIdentity,
    target: target::TargetProfile,
    logical: &ClosedLogicalProviders,
    bindings: &[CallableBoundaryImplementation],
    inputs: TargetSupplyExecutionInputs,
) -> Result<SelectedExecution, TargetPlanningRefusal> {
    use NativeProgramPlanningError::{Admission, Supply};
    let coverage = assess_target_supply_with_analyses(
        TargetSupplyRealizationRequest::for_identified_module(module, program, logical, inputs),
        Some(analyses),
    )
    .map_err(Supply)?;
    let selected = selected_boundary_implementations(module, coverage.rows()).map_err(Admission)?;
    if selected
        .windows(2)
        .any(|pair| pair[0].boundary == pair[1].boundary)
    {
        return Err(Admission(vec![
            Diagnostic::error(
                "chosen provider has competing exact bodies for one boundary application",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ])
        .into());
    }
    if selected != bindings {
        return Err(Admission(vec![
            Diagnostic::error("native planning changed a closed logical provider body")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ])
        .into());
    }
    let realization = match coverage {
        crate::target_supply::TargetSupplyCoverage::Complete(realized) => realized,
        crate::target_supply::TargetSupplyCoverage::Incomplete { rows, missing } => {
            return Err(TargetPlanningRefusal::Incomplete {
                target,
                missing,
                rows: std::sync::Arc::new(rows),
                review: None,
            });
        }
    };
    let realization = realization
        .resolve_installation_reach(
            module,
            analyses,
            program,
            &module.installation_reach_requirements(),
        )
        .map_err(|reason| {
            Admission(vec![Diagnostic::error(reason).with_refusal_kind(
                diagnostics::NativeRefusalKind::TargetBindingInvalid,
            )])
        })?;
    SelectedExecution::from_realization(module, Some(target), realization)
        .map_err(|errors| Admission(errors).into())
}

/// Resolve executable checked bodies supplied by this compilation. Independent calls
/// reach the imported requirement, whose actual implementation belongs to its supplier.
pub(super) fn selected_boundary_implementations(
    module: &terminal_psi::TerminalModule,
    realization: &crate::SelectedProviderRealization,
) -> Result<Vec<CallableBoundaryImplementation>, Vec<Diagnostic>> {
    let mut bindings = Vec::new();
    for (declaration, mode) in realization
        .provider_declarations()
        .iter()
        .zip(realization.composition_modes())
    {
        if mode == semantic_vocabulary::source_selections::CompositionMode::Independent {
            continue;
        }
        if !declaration.rows.iter().any(|row| {
            matches!(
                row.binding,
                build_providers::plans::ProviderBinding::CheckedAdapter { .. }
            )
        }) {
            continue;
        }
        let selected =
            target_provider_admission::selected_provider_candidate_rows(declaration, module)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::NativeRefusalKind::TargetBindingInvalid,
                        ),
                    ]
                })?;
        for row in selected {
            for position in row.candidate_positions {
                let candidate = module
                    .interfaces
                    .provider_candidates
                    .get(position)
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "chosen provider lost its authenticated candidate coordinate",
                            )
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::TargetBindingInvalid,
                            ),
                        ]
                    })?;
                bindings.push(CallableBoundaryImplementation {
                    boundary: candidate.boundary,
                    machine: candidate.candidate,
                });
            }
        }
    }
    for leaf in realization.direct_boundary_leaves() {
        let Some(target::CanonicalFloatRealization::CheckedMachine { machine, .. }) =
            leaf.target_realization
        else {
            continue;
        };
        let boundary = leaf.bound_calling_declaration(module).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]
        })?;
        let (_, candidate) =
            terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                module,
                boundary.id,
                machine,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
                ]
            })?;
        bindings.push(CallableBoundaryImplementation {
            boundary: candidate.boundary,
            machine: candidate.candidate,
        });
    }
    if bindings.len() > 1 {
        if !bindings.is_sorted() {
            bindings.sort_unstable();
        }
        bindings.dedup();
    }
    Ok(bindings)
}
