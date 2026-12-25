// We bind Build-selected target provider plans to canonical Terminal candidate
// rosters so publication and receiving admission enforce the same complete
// source-to-instance association. Admission checks selected service schemas,
// builds the canonical checked candidate roster (rejecting missing or duplicate
// realizations), verifies unordered roster equality against supplied candidates,
// matches folded-constant dependencies, admits the catalog installation, and
// validates whole-plan synchronous composition (acyclicity and `invokes` entry
// ceilings).

// Every retained provider plan belongs to a deployment target already selected
// by its caller; an empty `plan.target` is rejected rather than defaulting to
// the compiler's host.

// Checked candidate/header projection lives in `selections.rs`, realization
// inventories and folded-constant matching live in `composition.rs`, whole-plan
// synchronous cycle and ceiling checks live in `synchronous_invocations.rs`,
// and integration tests live in `tests.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod composition;
mod selections;
mod synchronous_invocations;
#[cfg(test)]
mod tests;

use build_providers::plans::ProviderPlan;

#[cfg(test)]
pub use composition::validate_provider_composition;
use composition::validate_synchronous_calls_with_analyses;
pub use composition::{
    IndependentProviderModule, ProviderRealizationInventory, matching_folded_constant_dependencies,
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
    pub target: std::sync::Arc<str>, // Canonical deployment target name selected by caller.
    pub terminal_psi: terminal_psi::TerminalPsiIdentity, // Semantic identity of the Terminal artifact.
    pub optimization_selection: optimization_selections::OptimizationSelectionIdentity,
    pub application_roots: Option<Vec<terminal_psi::ProofDeclarationId>>, // Root proof declarations when application-scoped.
    pub application_required: bool,
    pub selection: Result<TerminalTargetProviderSelection, Vec<std::sync::Arc<str>>>, // Validated selection or accumulated refusal reasons.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTargetProviderSelection {
    pub plans: Vec<ProviderPlan>, // Selected provider plans for `target`.
    pub checked_candidates: Vec<psi_provider_selections::ProviderInstallationSelection>, // Canonical checked roster; order-insensitive at admit.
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
        if !rosters_match_unordered(&self.checked_candidates, &expected) {
            return Err(
                "checked installations differ from the complete canonical selected-provider roster"
                    .into(),
            );
        }
        admit_checked_roster(artifact, target, &selected, &expected, analyses)
    }
}

fn rosters_match_unordered(
    supplied: &[psi_provider_selections::ProviderInstallationSelection],
    expected_sorted_unique: &[psi_provider_selections::ProviderInstallationSelection],
) -> bool {
    if supplied.len() != expected_sorted_unique.len() {
        return false;
    }
    if supplied == expected_sorted_unique {
        return true;
    }
    if supplied.len() <= 1 || supplied.is_sorted() {
        return false;
    }
    // For <= 64 items, a single `u64` bitmask over binary-searched positions
    // verifies unordered equality with zero heap allocation; larger rosters
    // fall back to sorting a borrowed pointer vector.
    if expected_sorted_unique.len() <= 64 {
        let mut seen_mask = 0u64;
        for item in supplied {
            let Ok(position) = expected_sorted_unique.binary_search(item) else {
                return false;
            };
            let bit = 1u64 << position;
            if (seen_mask & bit) != 0 {
                return false;
            }
            seen_mask |= bit;
        }
        return true;
    }
    let mut sorted_supplied = supplied.iter().collect::<Vec<_>>();
    sorted_supplied.sort_unstable();
    sorted_supplied.into_iter().eq(expected_sorted_unique)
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

#[cfg(test)]
mod roster_match_tests {
    use super::rosters_match_unordered;
    use psi_provider_selections::ProviderInstallationSelection;
    use semantic_vocabulary::{BoundaryMachineId, MachineId};

    fn inst(id: u64) -> ProviderInstallationSelection {
        ProviderInstallationSelection {
            boundary: BoundaryMachineId::new(id).unwrap(),
            candidate: MachineId::new(id).unwrap(),
            provider_identity: format!("Provider_{id:03}").into(),
            provider_declaration: "map::Provider".into(),
        }
    }

    #[test]
    fn rosters_match_unordered_handles_inline_and_large_sets() {
        let expected_small: Vec<_> = (1..=12).map(inst).collect();
        let reversed_small: Vec<_> = expected_small.iter().rev().cloned().collect();
        assert!(rosters_match_unordered(&expected_small, &expected_small));
        assert!(rosters_match_unordered(&reversed_small, &expected_small));

        let mut dup_small = reversed_small.clone();
        dup_small[0] = expected_small[3].clone();
        assert!(!rosters_match_unordered(&dup_small, &expected_small));

        let mut sorted_mismatch = expected_small.clone();
        sorted_mismatch[11] = inst(99);
        assert!(!rosters_match_unordered(&sorted_mismatch, &expected_small));

        let expected_large: Vec<_> = (1..=70).map(inst).collect();
        let reversed_large: Vec<_> = expected_large.iter().rev().cloned().collect();
        assert!(rosters_match_unordered(&reversed_large, &expected_large));

        let mut dup_large = reversed_large;
        dup_large[5] = expected_large[0].clone();
        assert!(!rosters_match_unordered(&dup_large, &expected_large));
    }
}
