/*
We bind Build-selected target provider plans to canonical Terminal candidate
rosters, closing checked specialization projections, synchronous invocation
cycles, and folded-constant dependencies so publication and receiving
admission enforce the same complete source-to-instance association.
*/

mod composition;
mod selections;
mod synchronous_invocations;
#[cfg(test)]
mod tests;

use build_providers::plans::ProviderPlan;

use composition::validate_synchronous_calls_with_analyses;
pub use composition::{
    IndependentProviderModule, ProviderRealizationInventory, derive_provider_realization_inventory,
    matching_folded_constant_dependencies, validate_provider_composition,
    validate_provider_composition_with_analyses, validate_selected_service_schemas,
};
pub use selections::{
    SelectedCheckedInvocationCandidate, SelectedCheckedInvocationRow, SelectedProviderCandidateRow,
    close_checked_provider_specializations, selected_checked_adapter_header,
    selected_checked_invocation_rows, selected_provider_candidate_rows,
};
use selections::{checked_candidate_roster, selected_checked_candidates};
pub use synchronous_invocations::SynchronousEntryIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTargetProviderProposal {
    pub target: String,
    pub terminal_psi: terminal_psi::TerminalPsiIdentity,
    pub optimization_selection: optimization_selections::OptimizationSelectionIdentity,
    pub application_roots: Option<Vec<terminal_psi::ProofDeclarationId>>,
    pub application_required: bool,
    pub selection: Result<TerminalTargetProviderSelection, Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTargetProviderSelection {
    pub plans: Vec<ProviderPlan>,
    pub checked_candidates: Vec<psi_provider_selections::ProviderInstallationSelection>,
}

// A retained provider plan belongs to a deployment already selected by its
// caller. Missing identity is not a request to select the compiler's host.
fn selected_plan_target(plan: &build_providers::plans::ProviderPlan) -> Result<&str, String> {
    if plan.target.is_empty() {
        return Err("selected provider plan has no deployment target".into());
    }
    Ok(&plan.target)
}

impl TerminalTargetProviderSelection {
    pub fn from_plans(
        plans: Vec<ProviderPlan>,
        artifact: terminal_codec::TerminalArtifactView<'_>,
    ) -> Result<Self, String> {
        validate_selected_service_schemas(&plans, artifact.module())?;
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(plans.clone())?;
        let checked_candidates = checked_candidate_roster(&plans, artifact.module())?;
        Ok(Self {
            plans,
            checked_candidates,
        })
    }

    pub fn admit(
        &self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
        target: &str,
    ) -> Result<psi_provider_selections::AdmittedProviderSelections, String> {
        self.admit_with_analyses(artifact, target, None)
    }

    pub fn admit_with_analyses(
        &self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
        target: &str,
        analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
    ) -> Result<psi_provider_selections::AdmittedProviderSelections, String> {
        validate_selected_service_schemas(&self.plans, artifact.module())?;
        let selected = build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(
            self.plans.clone(),
        )?;
        let expected = checked_candidate_roster(&self.plans, artifact.module())?;
        if self.checked_candidates.len() != expected.len() {
            return Err(
                "checked installations differ from the complete canonical selected-provider roster"
                    .into(),
            );
        }
        if self.checked_candidates != expected {
            let mut supplied = self.checked_candidates.iter().collect::<Vec<_>>();
            if supplied.len() > 1 && !supplied.is_sorted() {
                supplied.sort_unstable();
            }
            if !supplied.into_iter().eq(&expected) {
                return Err(
                    "checked installations differ from the complete canonical selected-provider roster"
                        .into(),
                );
            }
        }
        admit_checked_roster(artifact, target, &selected, &expected, analyses)
    }
}

pub fn admit_selected_checked_providers(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    target: &str,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
) -> Result<psi_provider_selections::AdmittedProviderSelections, String> {
    admit_selected_checked_providers_with_analyses(artifact, target, selected, None)
}

pub fn admit_selected_checked_providers_with_analyses(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    target: &str,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<psi_provider_selections::AdmittedProviderSelections, String> {
    let mut supplied = Vec::new();
    for matched in selected_checked_candidates(selected.plans(), artifact.module())? {
        supplied.extend(matched.installations());
    }
    if supplied.len() > 1 {
        if !supplied.is_sorted() {
            supplied.sort_unstable();
        }
        supplied.dedup();
    }
    admit_checked_roster(artifact, target, selected, &supplied, analyses)
}

fn admit_checked_roster(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    target: &str,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    supplied: &[psi_provider_selections::ProviderInstallationSelection],
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<psi_provider_selections::AdmittedProviderSelections, String> {
    for plan in selected.plans() {
        if selected_plan_target(plan)? != target {
            return Err("selected provider plan belongs to another deployment target".into());
        }
    }
    let dependencies =
        matching_folded_constant_dependencies(artifact, target, selected.plans().iter())?;
    let installation = psi_provider_selections::admit_provider_installation(artifact, supplied)
        .map_err(|error| format!("catalog admission rejected: {error:?}"))?;
    validate_synchronous_calls_with_analyses(artifact, selected, analyses)?;
    if artifact.module().scalars.folded_constants.target.is_some() {
        installation.admit_folded_constant_closure(artifact, target, &dependencies)
    } else {
        Ok(installation)
    }
}
