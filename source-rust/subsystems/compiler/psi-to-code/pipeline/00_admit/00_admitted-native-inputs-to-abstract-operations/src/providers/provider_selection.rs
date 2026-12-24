// Support module for `providers` that admits issued provider demand against
// host authorization and selects target providers into a `PublishedSelection`.
use crate::SelectedExecution;
use crate::target_supply::MissingTargetSupplies;
use diagnostics::Diagnostic;
use provider_demand::ProviderDemandInputs;

/// Why an exact target could not be prepared. Only a checked row whose remaining
/// requirements lack a provider can be retained as an incomplete deployment.
#[derive(Debug)]
pub enum TargetPreparationError {
    IncompleteSupply(MissingTargetSupplies), // Checked row whose remaining requirements lack a provider on this target.
    Invalid(Vec<Diagnostic>),                // Structural, admission, or contract refusal.
}

impl From<Vec<Diagnostic>> for TargetPreparationError {
    fn from(diagnostics: Vec<Diagnostic>) -> Self {
        Self::Invalid(diagnostics)
    }
}

impl From<TargetPreparationError> for Vec<Diagnostic> {
    fn from(error: TargetPreparationError) -> Self {
        match error {
            TargetPreparationError::IncompleteSupply(missing) => missing.into(),
            TargetPreparationError::Invalid(diagnostics) => diagnostics,
        }
    }
}

/// The publisher type survives planning and folding. Independent calculations
/// can be inspected without acquiring the portable compiler's issuance.
#[derive(Debug, PartialEq, Eq)]
pub struct PublishedSelection<Publisher, Plans> {
    plans: Plans, // Selected provider plans or execution state.
    authorization: psi_authorization::AdmittedTerminalArtifact, // Host-admitted artifact that `plans` were derived from.
    publisher: std::sync::Arc<provider_demand::ProviderDemandAuthority<Publisher>>, // Retains publisher provenance across planning and folding.
}

impl<Publisher, Plans: Clone> Clone for PublishedSelection<Publisher, Plans> {
    fn clone(&self) -> Self {
        Self {
            plans: self.plans.clone(),
            authorization: self.authorization.clone(),
            publisher: self.publisher.clone(),
        }
    }
}

impl<Publisher, Plans> PublishedSelection<Publisher, Plans> {
    pub fn published_authorization(&self) -> &psi_authorization::AdmittedTerminalArtifact {
        &self.authorization
    }

    pub fn publisher(&self) -> &Publisher {
        self.publisher.publisher()
    }
}

impl<Publisher, Plans> std::ops::Deref for PublishedSelection<Publisher, Plans> {
    type Target = Plans;

    fn deref(&self) -> &Plans {
        &self.plans
    }
}

// Verifies that the demand's artifact matches the host-authorized artifact so a
// demand computed for one publication cannot borrow another's authorization.
pub(crate) fn admit_provider_demand<Publisher>(
    authorization: &psi_authorization::AdmittedTerminalArtifact,
    demand: &provider_demand::IssuedProviderDemand<Publisher>,
) -> Result<(), psi_authorization::ArtifactTrustError> {
    let artifact = match demand.inputs() {
        ProviderDemandInputs::Unscoped { artifact, .. } => artifact,
        ProviderDemandInputs::Target { origins, .. } => origins.artifact(),
    };
    authorization.require_artifact(artifact)
}

pub fn select_published_providers<Publisher>(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    demand: provider_demand::IssuedProviderDemand<Publisher>,
    components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )>,
) -> Result<PublishedSelection<Publisher, SelectedExecution>, TargetPreparationError> {
    select_published_providers_with_analyses(authorization, demand, components, None)
}

pub(crate) fn select_published_providers_with_analyses<Publisher>(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    demand: provider_demand::IssuedProviderDemand<Publisher>,
    components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )>,
    shared_analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
) -> Result<PublishedSelection<Publisher, SelectedExecution>, TargetPreparationError> {
    admit_provider_demand(&authorization, &demand).map_err(|error| {
        vec![
            Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeInputAdmissionFailed),
        ]
    })?;
    let (facts, publisher) = demand.into_parts();
    Ok(PublishedSelection {
        plans: plan_provider_inputs(facts, components, shared_analyses)?,
        authorization,
        publisher,
    })
}

impl<Publisher> PublishedSelection<Publisher, SelectedExecution> {
    pub(crate) fn bind_folded_entry(
        &mut self,
        original: &terminal_codec::CanonicalTerminalArtifact,
        evidence: Option<&terminal_codec::EvidenceSeals>,
    ) -> Result<(), String> {
        self.plans.bind_folded_entry(original, evidence)
    }
}

fn plan_provider_inputs(
    demand: ProviderDemandInputs,
    components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )>,
    shared_analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
) -> Result<SelectedExecution, TargetPreparationError> {
    use crate::execution::{NativeProgramPlanningError, TargetPlanningRefusal};
    let (profile, logical, bodies, labels, origins, review, has_bound_applications) = match demand {
        ProviderDemandInputs::Unscoped { artifact, roots } => {
            return Ok(crate::execution::plan_unscoped_execution(
                artifact.view(),
                &roots,
            )?);
        }
        ProviderDemandInputs::Target {
            profile,
            logical,
            bodies,
            labels,
            origins,
            review,
            has_bound_applications,
        } => (
            profile,
            logical,
            bodies,
            labels,
            origins,
            review,
            has_bound_applications,
        ),
    };
    let artifact = std::sync::Arc::clone(origins.artifact());
    let module = artifact.semantic_module();
    crate::execution::plan_published_target_execution(
        origins,
        profile,
        &logical,
        &bodies,
        review,
        has_bound_applications,
        components,
        shared_analyses,
    )
    .map_err(|error| match error {
        TargetPlanningRefusal::Invalid(NativeProgramPlanningError::Supply(error)) => vec![
            Diagnostic::error(error.diagnostic(module))
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
        ]
        .into(),
        TargetPlanningRefusal::Invalid(NativeProgramPlanningError::Admission(diagnostics)) => {
            diagnostics.into()
        }
        TargetPlanningRefusal::Incomplete {
            target,
            missing,
            rows,
            review,
        } => {
            let requirements = missing
                .into_iter()
                .map(|boundary| {
                    let label = labels
                        .binary_search_by_key(&boundary, |(key, _)| *key)
                        .ok()
                        .map(|position| std::sync::Arc::from(labels[position].1.as_str()));
                    (boundary, label)
                })
                .collect();
            TargetPreparationError::IncompleteSupply(MissingTargetSupplies {
                review,
                target,
                requirements,
                rows,
                artifact: std::sync::Arc::clone(&artifact),
            })
        }
    })
}

#[cfg(test)]
mod tests {
    use super::admit_provider_demand;
    use provider_demand::{IssuedProviderDemand, ProviderDemandInputs};
    use psi_authorization::{ArtifactTrustError, HostProducerTrust, authorize_terminal_artifact};
    use std::sync::Arc;
    use terminal_codec::{
        CanonicalTerminalArtifact, TerminalDebugMap, build_identity_optimization_execution_record,
    };

    #[test]
    fn provider_admission_binds_host_trust_to_the_exact_published_artifact() {
        let module = terminal_psi::TerminalModule::declarations();
        let record = build_identity_optimization_execution_record(&module).unwrap();
        let original = Arc::new(
            CanonicalTerminalArtifact::from_parts(module.clone(), record.clone(), None).unwrap(),
        );
        let issue = || {
            IssuedProviderDemand::issue(
                (),
                ProviderDemandInputs::Unscoped {
                    artifact: Arc::clone(&original),
                    roots: Vec::new(),
                },
            )
        };

        let receive = |artifact, producer: Option<&HostProducerTrust>| {
            let authorization: psi_authorization::AdmittedTerminalArtifact =
                authorize_terminal_artifact(artifact, producer)?.into();
            let demand = issue();
            admit_provider_demand(&authorization, &demand)?;
            Ok(authorization)
        };
        let reopened =
            Arc::new(CanonicalTerminalArtifact::from_bytes(&original.to_bytes()).unwrap());
        assert!(matches!(
            receive(Arc::clone(&reopened), None),
            Err(ArtifactTrustError::ProducerTrustRequired)
        ));
        let host = HostProducerTrust::accept("admission test");
        let admitted = receive(Arc::clone(&reopened), Some(&host)).unwrap();
        assert_eq!(admitted.artifact(), reopened.as_ref());
        assert!(!admitted.artifact().requires_host_trust());

        let debug = TerminalDebugMap {
            semantic: original.view().identity(),
            files: Vec::new(),
            sites: Vec::new(),
        };
        let changed =
            Arc::new(CanonicalTerminalArtifact::from_parts(module, record, Some(&debug)).unwrap());
        assert_eq!(changed.view().identity(), original.view().identity());
        let authorized_identity = changed.manifest().identity();
        let demanded_identity = original.manifest().identity();
        assert_ne!(authorized_identity, demanded_identity);
        assert!(matches!(
            receive(changed, Some(&host)),
            Err(ArtifactTrustError::ArtifactMismatch { authorized, requested })
                if authorized == authorized_identity && requested == demanded_identity
        ));
    }
}
