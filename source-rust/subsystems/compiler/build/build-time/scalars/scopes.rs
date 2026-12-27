// Prepares and extends invocation-local scalar evaluation completions across target scopes.
use crate::scalars::receipts::CanonicalScalarEvaluationReceipt;
use crate::scalars::{NoImportRealizations, TargetImportRealizations};
use psi_scalar_applications::{ScalarApplicationClosure, ScalarApplicationObservations};
use semantic_vocabulary::ScalarApplicationId;
use terminal_interpreter::TerminalExecutionResult;

pub struct ScalarScopeEvaluation<R = NoImportRealizations> {
    pub application_roots: Option<Vec<terminal_psi::ProofDeclarationId>>,
    /// No deployment means ordinary Psi evaluation, not host selection.
    /// Layout facts must be absent as well; target-only operations then refuse
    /// at their actual demand rather than suppressing pure conditions.
    pub targets: Option<psi_target_layouts::TerminalTargetContext>,
    pub providers: psi_provider_selections::AdmittedProviderSelections,
    pub address_model: Result<Option<semantic_vocabulary::ScalarAddressModel>, Box<str>>,
    pub carrier_layout: Option<semantic_vocabulary::TargetCarrierLayout>,
    pub layout_target: Option<psi_target_layouts::LayoutTargetFacts>,
    /// `None` leaves every bodyless import unavailable to evaluation.
    pub import_realizations: Option<R>,
}

/// A completed Product scope and the actual target execution inputs that
/// produced it. This owner is invocation-local; saved artifacts carry no cache.
/// Native completion may add roots and demands, but cannot swap its providers,
/// import adapters, physical layout, address model or sponsored work account.
pub struct ScalarApplicationCompletion<R = NoImportRealizations> {
    artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    primary: Option<Box<str>>, // Primary deployment target; only this scope receives `requested` demands.
    completed: psi_scalar_applications::AdmittedScalarApplications,
    scopes: Vec<ScalarScopeEvaluation<R>>, // Retained per-scope inputs reused verbatim by `extend`.
    sponsor: Option<build_model::accounting::EvaluationInvocationAccount>,
}

impl<R: TargetImportRealizations> ScalarApplicationCompletion<R> {
    pub fn artifact(&self) -> &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact> {
        &self.artifact
    }

    pub fn primary_target(&self) -> Option<&str> {
        self.primary.as_deref()
    }

    pub fn admitted(&self) -> &psi_scalar_applications::AdmittedScalarApplications {
        &self.completed
    }

    pub fn into_admitted(self) -> psi_scalar_applications::AdmittedScalarApplications {
        self.completed
    }

    pub fn extend(
        self,
        deployment_scopes: Option<&[String]>,
        roots: &[(String, Vec<terminal_psi::ProofDeclarationId>)],
        requested: &[ScalarApplicationId],
        accounting: &mut impl Extend<CanonicalScalarEvaluationReceipt>,
    ) -> Result<psi_scalar_applications::AdmittedScalarApplications, String> {
        if roots.iter().any(|(target, _)| {
            !self.scopes.iter().any(|scope| {
                scope
                    .targets
                    .as_ref()
                    .is_some_and(|selected| selected.target() == target)
            })
        }) {
            return Err("internal compiler error: scalar completion extension names a different source target".into());
        }
        let mut scopes = self.scopes.into_iter().map(Some).collect::<Vec<_>>();
        complete_scopes(
            ScopeCompletionRequest {
                artifact: &self.artifact,
                primary: self.primary.as_deref(),
                deployment_scopes,
                requested,
                sponsor: self.sponsor.as_ref(),
                previous: Some(&self.completed),
            },
            accounting,
            None,
            &mut |target| {
                let position = scopes
                    .iter()
                    .position(|scope| {
                        scope.as_ref().is_some_and(|scope| {
                            scope.targets.as_ref().map(|selected| selected.target()) == target
                        })
                    })
                    .ok_or("scalar completion extension has no retained target inputs")?;
                let mut selected = scopes[position].take().expect("selected retained scope");
                if let Some((_, declarations)) = roots
                    .iter()
                    .find(|(scope, _)| Some(scope.as_str()) == target)
                {
                    selected.application_roots = Some(declarations.clone());
                }
                Ok(selected)
            },
        )
    }
}

pub fn prepare_scalar_applications<'scope, R: TargetImportRealizations>(
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    primary: impl Into<Option<&'scope str>>,
    deployment_scopes: Option<&[String]>,
    requested: &[ScalarApplicationId],
    sponsor: Option<&build_model::accounting::EvaluationInvocationAccount>,
    accounting: &mut impl Extend<CanonicalScalarEvaluationReceipt>,
    mut select: impl FnMut(Option<&str>) -> Result<ScalarScopeEvaluation<R>, String>,
) -> Result<ScalarApplicationCompletion<R>, String> {
    let primary = primary.into();
    let mut scopes = Vec::new();
    let completed = complete_scopes(
        ScopeCompletionRequest {
            artifact,
            primary,
            deployment_scopes,
            requested,
            sponsor,
            previous: None,
        },
        accounting,
        Some(&mut scopes),
        &mut select,
    )?;
    Ok(ScalarApplicationCompletion {
        artifact: std::sync::Arc::clone(artifact),
        primary: primary.map(Box::from),
        completed,
        scopes,
        sponsor: sponsor.cloned(),
    })
}

#[derive(Clone, Copy)]
struct ScopeCompletionRequest<'a> {
    artifact: &'a std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    primary: Option<&'a str>,
    deployment_scopes: Option<&'a [String]>,
    requested: &'a [ScalarApplicationId],
    sponsor: Option<&'a build_model::accounting::EvaluationInvocationAccount>,
    previous: Option<&'a psi_scalar_applications::AdmittedScalarApplications>,
}

fn complete_scopes<R: TargetImportRealizations>(
    request: ScopeCompletionRequest<'_>,
    accounting: &mut impl Extend<CanonicalScalarEvaluationReceipt>,
    mut completed_scopes: Option<&mut Vec<ScalarScopeEvaluation<R>>>,
    select: &mut impl FnMut(Option<&str>) -> Result<ScalarScopeEvaluation<R>, String>,
) -> Result<psi_scalar_applications::AdmittedScalarApplications, String> {
    let ScopeCompletionRequest {
        artifact,
        primary,
        deployment_scopes,
        requested,
        sponsor,
        previous,
    } = request;
    let mut closure = ScalarApplicationClosure::new(artifact.view(), primary);
    if let Some(scopes) = deployment_scopes {
        closure = closure.with_deployment_scopes(scopes);
    }
    let scopes = closure
        .scopes()
        .map(|scope| scope.map(str::to_owned))
        .collect::<Vec<_>>();
    if let Some(retained) = completed_scopes.as_deref_mut() {
        retained.reserve(scopes.len());
    }
    for scope in scopes {
        let scope = scope.as_deref();
        let selected = select(scope)?;
        if selected.targets.as_ref().map(|targets| targets.target()) != scope {
            return Err(
                "internal compiler error: scalar evaluation selected a different source scope"
                    .into(),
            );
        }
        let mut observations = ScalarApplicationObservations::new(
            artifact.view(),
            selected.targets.as_ref(),
            &selected.providers,
            selected.layout_target.as_ref(),
        )?
        .with_target_carriers(selected.carrier_layout)?
        .with_application_roots(selected.application_roots.as_deref())?;
        if let Some(previous) = previous {
            let address_model = selected.address_model.clone().map_err(String::from);
            observations = observations.with_completed_scope(previous, &address_model)?;
        }
        let demand = if scope == primary { requested } else { &[] };
        let (conditions, executions) = crate::scalars::evaluate_accounted_scope(
            &mut observations,
            primary,
            demand,
            selected
                .address_model
                .as_ref()
                .ok()
                .and_then(Option::as_ref),
            selected.import_realizations.as_ref(),
            sponsor,
            crate::scalars::receipts::PURE_PSI_WORK_BUDGET,
        );
        if !executions.is_empty() {
            let input = crate::scalars::receipts::CanonicalScalarScope::capture(
                artifact,
                scope,
                &selected.providers,
                selected.carrier_layout,
            )?;
            accounting.extend(executions.into_iter().map(|execution| {
                let outcome = match execution.outcome {
                    Ok(value) => {
                        crate::scalars::receipts::PureTerminalEvaluationOutcome::Returned {
                            value: TerminalExecutionResult::Scalar(value),
                        }
                    }
                    Err(reason) => {
                        crate::scalars::receipts::PureTerminalEvaluationOutcome::Failed { reason }
                    }
                };
                CanonicalScalarEvaluationReceipt::new(
                    std::sync::Arc::clone(&input),
                    execution.application,
                    execution.values,
                    execution.captures,
                    outcome,
                    execution.usage,
                )
            }));
        }
        let conditions = conditions?;
        if let Some(retained) = completed_scopes.as_deref_mut() {
            closure.close_scope(
                observations,
                conditions,
                selected.address_model.clone().map_err(String::from),
            )?;
            retained.push(selected);
        } else {
            closure.close_scope(
                observations,
                conditions,
                selected.address_model.map_err(String::from),
            )?;
        }
    }
    closure.finish()
}
