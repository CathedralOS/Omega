// Provider installation custody joining canonical candidates and boundary call
// occurrences inside the invocation's selected abstract scope.
//
// `admit_provider_installation_with_projection` matches each boundary chunk in
// `AbstractOperationPlan::provider_candidates` against a unique
// `SelectedProviderAdapter`, admits the resulting selections against the
// canonical `TerminalArtifactView` via `psi_provider_selections`, and then
// validates every installed boundary call and external completion in
// `call_validation::validate_installed_provider_calls`.

// Scope boundary: canonical Terminal keeps the complete candidate catalog, and
// scope selection precedes installation so no later consumer has to discard
// orphaned call receipts. We bind Omega's provider policy only to exact rows
// preserved from the verified terminal catalog; target lowering receives the
// private-field `AdmittedProviderInstallation` carrier and cannot reconstruct
// authority from a candidate machine ID alone. Optimizations never select
// providers or redirect family heads.

mod call_validation;

use crate::bindings::boundary_calls::BoundaryCalls;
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
        reason: std::sync::Arc<str>,
    },
}

pub use target_bound_program::SelectedProviderAdapter;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedProviderInstallation {
    pub(crate) terminal_selection: psi_provider_selections::AdmittedProviderSelections, // Sealed Psi-level admission bound to the canonical artifact identity.
    pub(crate) installed_candidates: Vec<ProviderCandidateConformance>,
    pub(crate) installed_calls: Vec<InstalledProviderCallEvidence>,
}

impl AdmittedProviderInstallation {
    pub fn psi(&self) -> terminal_psi::TerminalPsiIdentity {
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

    pub fn installed_provider_call_evidence(&self) -> &[InstalledProviderCallEvidence] {
        &self.installed_calls
    }
}

pub(crate) fn admit_provider_installation_with_projection(
    boundary_calls: &BoundaryCalls<'_>,
    artifact: terminal_codec::TerminalArtifactView<'_>,
    selected: &[SelectedProviderAdapter],
) -> Result<AdmittedProviderInstallation, ProviderInstallationError> {
    let plan = boundary_calls.plan();
    if artifact.identity() != plan.psi {
        return Err(ProviderInstallationError::TerminalIdentityMismatch);
    }
    let module = artifact.module();
    let (selections, installed_candidates) =
        select_provider_candidates(&plan.provider_candidates, &plan.identities, selected)?;
    let installation = psi_provider_selections::admit_provider_installation(artifact, &selections)
        .map_err(ProviderInstallationError::PsiAdmission)?;
    let installed_calls =
        validate_installed_provider_calls(boundary_calls, module, &installed_candidates)?;
    Ok(AdmittedProviderInstallation {
        terminal_selection: installation,
        installed_candidates,
        installed_calls,
    })
}

trait CandidateRef {
    fn as_candidate(&self) -> &terminal_psi::ProviderCandidateConformance;
}

impl CandidateRef for terminal_psi::ProviderCandidateConformance {
    fn as_candidate(&self) -> &terminal_psi::ProviderCandidateConformance {
        self
    }
}

impl CandidateRef for &terminal_psi::ProviderCandidateConformance {
    fn as_candidate(&self) -> &terminal_psi::ProviderCandidateConformance {
        self
    }
}

// Borrows `selected` directly when already sorted by `requirement_identity` to
// avoid allocating a temporary pointer table on canonical inputs.
enum SelectedLookup<'a> {
    Direct(&'a [SelectedProviderAdapter]),
    Sorted(Vec<&'a SelectedProviderAdapter>),
}

enum SelectedRange<'a, 'b> {
    Direct(&'a [SelectedProviderAdapter]),
    Sorted(&'b [&'a SelectedProviderAdapter]),
}

impl<'a> SelectedLookup<'a> {
    fn new(selected: &'a [SelectedProviderAdapter]) -> Self {
        if selected.len() <= 1 || selected.is_sorted_by_key(|row| row.requirement_identity.as_ref())
        {
            Self::Direct(selected)
        } else {
            let mut rows: Vec<&SelectedProviderAdapter> = selected.iter().collect();
            rows.sort_unstable_by_key(|row| row.requirement_identity.as_ref());
            Self::Sorted(rows)
        }
    }

    fn matching_range(&self, req_key: &str) -> Option<SelectedRange<'a, '_>> {
        match self {
            Self::Direct(rows) => {
                let start = rows.partition_point(|row| row.requirement_identity.as_ref() < req_key);
                if start == rows.len() || rows[start].requirement_identity.as_ref() != req_key {
                    return None;
                }
                let end = start
                    + rows[start..]
                        .partition_point(|row| row.requirement_identity.as_ref() == req_key);
                Some(SelectedRange::Direct(&rows[start..end]))
            }
            Self::Sorted(rows) => {
                let start = rows.partition_point(|row| row.requirement_identity.as_ref() < req_key);
                if start == rows.len() || rows[start].requirement_identity.as_ref() != req_key {
                    return None;
                }
                let end = start
                    + rows[start..]
                        .partition_point(|row| row.requirement_identity.as_ref() == req_key);
                Some(SelectedRange::Sorted(&rows[start..end]))
            }
        }
    }
}

impl SelectedRange<'_, '_> {
    fn matches(&self, declaration: &str, provider: &str, machine: &str) -> bool {
        let eq = |row: &SelectedProviderAdapter| {
            row.provider_declaration.as_ref() == declaration
                && row.provider_identity.as_ref() == provider
                && row.machine_identity.as_ref() == machine
        };
        match self {
            Self::Direct(rows) => rows.iter().any(eq),
            Self::Sorted(rows) => rows.iter().any(|row| eq(row)),
        }
    }
}

fn select_boundary_chunk<T: CandidateRef>(
    chunk: &[T],
    identities: &terminal_psi::TerminalIdentityTable,
    selected_lookup: &SelectedLookup<'_>,
    selections: &mut Vec<psi_provider_selections::ProviderInstallationSelection>,
    installed_candidates: &mut Vec<terminal_psi::ProviderCandidateConformance>,
) -> Result<(), ProviderInstallationError> {
    let first = chunk[0].as_candidate();
    let boundary = first.boundary;
    let requirement_identity = identities.text(first.requirement_identity);
    let Some(req_key) = requirement_identity.filter(|text| !text.is_empty()) else {
        return Err(ProviderInstallationError::InvalidLoweredCatalog);
    };
    if chunk[1..]
        .iter()
        .any(|entry| identities.text(entry.as_candidate().requirement_identity) != Some(req_key))
    {
        return Err(ProviderInstallationError::InvalidLoweredCatalog);
    }
    let Some(matching_selected) = selected_lookup.matching_range(req_key) else {
        return Err(ProviderInstallationError::MissingSelectedProvider { boundary });
    };
    let mut matched: Option<(&terminal_psi::ProviderCandidateConformance, &str, &str)> = None;
    for entry in chunk {
        let candidate = entry.as_candidate();
        let (Some(declaration), Some(provider), Some(machine)) = (
            identities.text(candidate.provider_declaration.identity()),
            identities.text(candidate.provider_identity),
            identities.text(candidate.candidate_identity),
        ) else {
            continue;
        };
        if matching_selected.matches(declaration, provider, machine) {
            if matched.is_some() {
                return Err(ProviderInstallationError::AmbiguousSelectedProvider { boundary });
            }
            matched = Some((candidate, provider, declaration));
        }
    }
    let Some((candidate, provider_identity, provider_declaration)) = matched else {
        return Err(ProviderInstallationError::SelectedProviderMismatch { boundary });
    };
    selections.push(psi_provider_selections::ProviderInstallationSelection {
        boundary,
        provider_identity: provider_identity.into(),
        candidate: candidate.candidate,
        provider_declaration: provider_declaration.into(),
    });
    installed_candidates.push(candidate.clone());
    Ok(())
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
    let selected_lookup = SelectedLookup::new(selected);
    if candidates.len() <= 1 || candidates.is_sorted_by_key(|candidate| candidate.boundary) {
        for chunk in candidates.chunk_by(|left, right| left.boundary == right.boundary) {
            select_boundary_chunk(
                chunk,
                identities,
                &selected_lookup,
                &mut selections,
                &mut installed_candidates,
            )?;
        }
    } else {
        let mut sorted_candidates: Vec<&terminal_psi::ProviderCandidateConformance> =
            candidates.iter().collect();
        sorted_candidates.sort_unstable_by_key(|candidate| candidate.boundary);
        for chunk in sorted_candidates.chunk_by(|left, right| left.boundary == right.boundary) {
            select_boundary_chunk(
                chunk,
                identities,
                &selected_lookup,
                &mut selections,
                &mut installed_candidates,
            )?;
        }
    }
    Ok((selections, installed_candidates))
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::BoundaryMachineId;
    use semantic_vocabulary::provider_identity::ProviderPlanDigest;
    use terminal_psi::{
        NominalDeclarationIdentity, ProviderRefinement, ProviderSignature, TerminalIdentityIndex,
        TerminalIdentityTableBuilder,
    };

    fn make_candidate(
        identities: &mut TerminalIdentityTableBuilder,
        boundary: u64,
        req: &str,
        declaration: &str,
        provider: &str,
        machine: &str,
        candidate_machine: u64,
    ) -> ProviderCandidateConformance {
        let req_id = identities.intern(req);
        let decl_id = identities.intern(declaration);
        let prov_id = identities.intern(provider);
        let mach_id = identities.intern(machine);
        ProviderCandidateConformance {
            boundary: BoundaryMachineId::new(boundary).unwrap(),
            requirement_identity: req_id,
            source_requirement_identity: req_id,
            declaration_application: TerminalIdentityIndex(0),
            receiving_application: TerminalIdentityIndex(0),
            receiving_region_arguments: Vec::new(),
            provider_identity: prov_id,
            provider_declaration: NominalDeclarationIdentity::new(decl_id),
            candidate_identity: mach_id,
            source_candidate_identity: mach_id,
            source_candidate_package_identity: None,
            candidate: MachineId::new(candidate_machine).unwrap(),
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        }
    }

    fn make_selected(
        req: &str,
        declaration: &str,
        provider: &str,
        machine: &str,
    ) -> SelectedProviderAdapter {
        SelectedProviderAdapter {
            provider_declaration: declaration.into(),
            provider_plan_digest: ProviderPlanDigest::from_digest([0u8; 32]),
            selected_requirement_identity: req.into(),
            requirement_identity: req.into(),
            provider_identity: provider.into(),
            machine_identity: machine.into(),
        }
    }

    #[test]
    fn select_provider_candidates_handles_sorted_and_unsorted_paths() {
        let mut builder = TerminalIdentityTableBuilder::default();
        let c10_a = make_candidate(&mut builder, 10, "req::a", "decl::a", "prov::a", "m::1", 11);
        let c10_b = make_candidate(&mut builder, 10, "req::a", "decl::a", "prov::a", "m::2", 12);
        let c20 = make_candidate(&mut builder, 20, "req::b", "decl::b", "prov::b", "m::3", 21);
        let identities = builder.build();

        let sel_a = make_selected("req::a", "decl::a", "prov::a", "m::2");
        let sel_b = make_selected("req::b", "decl::b", "prov::b", "m::3");

        // Fast path: already sorted by boundary and requirement_identity.
        let (s_sorted, instruction_sorted) = select_provider_candidates(
            &[c10_a.clone(), c10_b.clone(), c20.clone()],
            &identities,
            &[sel_a.clone(), sel_b.clone()],
        )
        .unwrap();
        assert_eq!(s_sorted.len(), 2);
        assert_eq!(s_sorted[0].boundary, BoundaryMachineId::new(10).unwrap());
        assert_eq!(s_sorted[0].candidate, MachineId::new(12).unwrap());
        assert_eq!(s_sorted[1].boundary, BoundaryMachineId::new(20).unwrap());
        assert_eq!(s_sorted[1].candidate, MachineId::new(21).unwrap());
        assert_eq!(instruction_sorted.len(), 2);

        // Unsorted fallback path produces identical results.
        let (s_unsorted, instruction_unsorted) = select_provider_candidates(
            &[c20.clone(), c10_a.clone(), c10_b.clone()],
            &identities,
            &[sel_b.clone(), sel_a.clone()],
        )
        .unwrap();
        assert_eq!(s_unsorted, s_sorted);
        assert_eq!(instruction_unsorted, instruction_sorted);

        // Fail-closed twins: missing, mismatch, ambiguous.
        assert!(matches!(
            select_provider_candidates(&[c10_a.clone(), c20], &identities, &[sel_b]),
            Err(ProviderInstallationError::MissingSelectedProvider { boundary })
                if boundary == BoundaryMachineId::new(10).unwrap()
        ));
        let wrong_sel = make_selected("req::a", "decl::a", "prov::a", "m::other");
        assert!(matches!(
            select_provider_candidates(std::slice::from_ref(&c10_a), &identities, &[wrong_sel]),
            Err(ProviderInstallationError::SelectedProviderMismatch { boundary })
                if boundary == BoundaryMachineId::new(10).unwrap()
        ));
        let sel_a_dup = make_selected("req::a", "decl::a", "prov::a", "m::1");
        assert!(matches!(
            select_provider_candidates(&[c10_a, c10_b], &identities, &[sel_a, sel_a_dup]),
            Err(ProviderInstallationError::AmbiguousSelectedProvider { boundary })
                if boundary == BoundaryMachineId::new(10).unwrap()
        ));
    }
}
