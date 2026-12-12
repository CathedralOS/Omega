/*
Provider installation custody joining canonical candidates and boundary call
occurrences inside the invocation's selected abstract scope.

Canonical Terminal keeps the complete candidate catalog; scope selection
precedes installation so no later consumer has to discard orphaned call
receipts. Optimizations never select providers or redirect family heads.
*/

/*
We bind Omega's provider policy only to exact rows preserved from the verified
terminal catalog. Installation checks selections against the retained artifact
view before returning the private-field `AdmittedProviderInstallation` carrier
used by execution, preventing target lowering from reconstructing authority from
a candidate machine ID alone.
*/

mod call_validation;

use abstract_operations::AbstractOperationPlan;
use call_validation::validate_installed_provider_calls;
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use semantic_vocabulary::{InvocationSite, MachineId, OperationId};
use terminal_psi::ProviderCandidateConformance;

#[derive(Debug)]
pub enum ProviderInstallationError {
    InvalidLoweredCatalog,
    MissingSelectedProvider {
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
    SelectedProviderMismatch {
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
    AmbiguousSelectedProvider {
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
    PsiAdmission(psi_provider_selections::ProviderInstallationError),
    TerminalIdentityMismatch,
    InstalledContentClaimMismatch {
        caller: MachineId,
        operation: OperationId,
        boundary: semantic_vocabulary::BoundaryMachineId,
        claim: semantic_vocabulary::ClaimId,
        reason: &'static str,
    },
    InstalledCallMismatch {
        caller: MachineId,
        invocation_site: InvocationSite,
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
    ExternalCompletionResultMismatch {
        caller: MachineId,
        invocation_site: InvocationSite,
        boundary: semantic_vocabulary::BoundaryMachineId,
        reason: String,
    },
}

pub use target_bound_program::SelectedProviderAdapter;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedProviderInstallation {
    pub(crate) terminal_selection: psi_provider_selections::AdmittedProviderSelections,
    pub(crate) installed_candidates: Vec<ProviderCandidateConformance>,
    pub(crate) installed_calls: Vec<InstalledProviderCallEvidence>,
}

impl AdmittedProviderInstallation {
    pub const fn psi(&self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal_selection.terminal_psi()
    }

    pub const fn terminal_selection(&self) -> &psi_provider_selections::AdmittedProviderSelections {
        &self.terminal_selection
    }

    pub(crate) fn installed_candidates(&self) -> &[ProviderCandidateConformance] {
        &self.installed_candidates
    }

    pub fn installed_provider_calls(&self) -> Vec<InstalledProviderCallEvidence> {
        self.installed_calls.clone()
    }
}

pub(crate) fn admit_provider_installation_with_projection(
    plan: &AbstractOperationPlan,
    artifact: terminal_codec::TerminalArtifactView<'_>,
    selected: &[SelectedProviderAdapter],
) -> Result<AdmittedProviderInstallation, ProviderInstallationError> {
    if artifact.identity() != plan.psi {
        return Err(ProviderInstallationError::TerminalIdentityMismatch);
    }
    let module = artifact.module();
    let (selections, installed_candidates) =
        select_provider_candidates(&plan.provider_candidates, &plan.identities, selected)?;
    let installation = psi_provider_selections::admit_provider_installation(artifact, &selections)
        .map_err(ProviderInstallationError::PsiAdmission)?;
    let installed_calls = validate_installed_provider_calls(plan, module, &installed_candidates)?;
    Ok(AdmittedProviderInstallation {
        terminal_selection: installation,
        installed_candidates,
        installed_calls,
    })
}

fn select_provider_candidates(
    candidates: &[terminal_psi::ProviderCandidateConformance],
    identities: &terminal_psi::TerminalIdentityTable,
    selected: &[SelectedProviderAdapter],
) -> Result<
    (
        Vec<psi_provider_selections::ProviderInstallationSelection>,
        Vec<terminal_psi::ProviderCandidateConformance>,
    ),
    ProviderInstallationError,
> {
    if candidates.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut selections = Vec::with_capacity(selected.len().min(candidates.len()));
    let mut installed_candidates = Vec::with_capacity(selected.len().min(candidates.len()));
    let mut sorted_candidates: Vec<&terminal_psi::ProviderCandidateConformance> =
        candidates.iter().collect();
    if sorted_candidates.len() > 1
        && !sorted_candidates.is_sorted_by_key(|candidate| candidate.boundary)
    {
        sorted_candidates.sort_unstable_by_key(|candidate| candidate.boundary);
    }
    let mut selected_rows: Vec<(&str, (&str, &str, &str))> = selected
        .iter()
        .map(|row| {
            (
                row.requirement_identity.as_str(),
                (
                    row.provider_declaration.as_str(),
                    row.provider_identity.as_str(),
                    row.machine_identity.as_str(),
                ),
            )
        })
        .collect();
    if selected_rows.len() > 1 && !selected_rows.is_sorted_by_key(|(req, _)| *req) {
        selected_rows.sort_by_key(|(req, _)| *req);
    }
    for candidates in sorted_candidates.chunk_by(|a, b| a.boundary == b.boundary) {
        let boundary = candidates[0].boundary;
        let requirement_identity = identities.text(candidates[0].requirement_identity);
        if requirement_identity.unwrap_or_default().is_empty()
            || candidates.iter().any(|candidate| {
                identities.text(candidate.requirement_identity) != requirement_identity
            })
        {
            return Err(ProviderInstallationError::InvalidLoweredCatalog);
        }
        let req_key = requirement_identity.unwrap_or_default();
        let start = selected_rows.partition_point(|(req, _)| *req < req_key);
        if start == selected_rows.len() || selected_rows[start].0 != req_key {
            return Err(ProviderInstallationError::MissingSelectedProvider { boundary });
        }
        let end = start + selected_rows[start..].partition_point(|(req, _)| *req == req_key);
        let matching_selected = &selected_rows[start..end];
        let mut exact = candidates.iter().filter(|candidate| {
            matching_selected
                .iter()
                .any(|(_, (declaration, provider, machine))| {
                    identities.text(candidate.provider_declaration.identity()) == Some(*declaration)
                        && identities.text(candidate.provider_identity) == Some(*provider)
                        && identities.text(candidate.candidate_identity) == Some(*machine)
                })
        });
        let candidate = match (exact.next(), exact.next()) {
            (Some(candidate), None) => candidate,
            (None, _) => {
                return Err(ProviderInstallationError::SelectedProviderMismatch { boundary });
            }
            (Some(_), Some(_)) => {
                return Err(ProviderInstallationError::AmbiguousSelectedProvider { boundary });
            }
        };
        selections.push(psi_provider_selections::ProviderInstallationSelection {
            boundary,
            provider_identity: identities
                .text(candidate.provider_identity)
                .unwrap_or_default()
                .to_string(),
            candidate: candidate.candidate,
            provider_declaration: identities
                .text(candidate.provider_declaration.identity())
                .ok_or(ProviderInstallationError::InvalidLoweredCatalog)?
                .to_owned(),
        });
        installed_candidates.push((**candidate).clone());
    }
    Ok((selections, installed_candidates))
}
