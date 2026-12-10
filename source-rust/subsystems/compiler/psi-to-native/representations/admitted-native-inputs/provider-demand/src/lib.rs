//! Closed logical choices a publisher issues for one portable program.
#![forbid(unsafe_code)]

use diagnostics::Diagnostic;
use host_provider_inputs::ProviderExecutionOrigins;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use source_provider_publication::SourceProviderDemand;
use std::sync::Arc;
use terminal_semantics::{
    callable_values::CallableBoundaryImplementation, logical_providers::ClosedLogicalProviders,
};

pub use source_provider_publication::{
    PublishedTargetProviders, SourcePackageReviewRequirements as PackageReviewRequirements,
};

pub enum ProviderDemandInputs {
    Unscoped {
        artifact: Arc<terminal_codec::CanonicalTerminalArtifact>,
        roots: Vec<MachineId>,
    },
    Target {
        profile: target::TargetProfile,
        logical: ClosedLogicalProviders,
        has_bound_applications: bool,
        bodies: Vec<CallableBoundaryImplementation>,
        labels: Vec<(BoundaryMachineId, String)>,
        origins: ProviderExecutionOrigins,
        review: Option<PackageReviewRequirements>,
    },
}

/// An issuer hands over a complete request. Taking its facts consumes the
/// request and never yields the issuer needed to authorize another set.
#[derive(Debug, PartialEq, Eq)]
pub struct ProviderDemandAuthority<Publisher>(Publisher);

impl<Publisher> ProviderDemandAuthority<Publisher> {
    pub fn publisher(&self) -> &Publisher {
        &self.0
    }
}

pub struct IssuedProviderDemand<Publisher> {
    inputs: ProviderDemandInputs,
    publisher: Arc<ProviderDemandAuthority<Publisher>>,
}

impl<Publisher> IssuedProviderDemand<Publisher> {
    pub fn issue(publisher: Publisher, inputs: ProviderDemandInputs) -> Self {
        Self {
            inputs,
            publisher: Arc::new(ProviderDemandAuthority(publisher)),
        }
    }

    /// Project the publisher's checked choices onto the corresponding portable artifact.
    pub fn from_publication(
        publisher: Publisher,
        artifact: Arc<terminal_codec::CanonicalTerminalArtifact>,
        profile: Option<target::TargetProfile>,
        demand: SourceProviderDemand,
        package_permissions: Option<declaration_scope::ProductDeclarationScope>,
        semantic_bindings: Arc<[host_provider_inputs::AcceptedSemanticBinding]>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let inputs = match (profile, demand) {
            (None, SourceProviderDemand::Unscoped { roots }) => {
                ProviderDemandInputs::Unscoped { artifact, roots }
            }
            (
                Some(profile),
                SourceProviderDemand::Target {
                    closed,
                    labels,
                    bindings,
                    review,
                },
            ) => {
                let (logical, bodies) = closed.into_parts();
                let has_bound_applications = artifact
                    .publication_metadata()
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error("checked source lost its publication metadata")
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::NativeProposalInvalid,
                                ),
                        ]
                    })?
                    .has_bound_applications();
                let origins = ProviderExecutionOrigins::from_inputs(
                    artifact,
                    profile,
                    host_provider_inputs::ProviderInstallationInputs {
                        bindings,
                        package_permissions,
                        semantic_bindings,
                    },
                );
                ProviderDemandInputs::Target {
                    profile,
                    logical,
                    bodies,
                    has_bound_applications,
                    labels,
                    origins,
                    review,
                }
            }
            _ => {
                return Err(vec![
                    Diagnostic::error("closed provider demand has a different deployment scope")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]);
            }
        };
        Ok(Self::issue(publisher, inputs))
    }

    pub fn inputs(&self) -> &ProviderDemandInputs {
        &self.inputs
    }

    pub fn into_parts(
        self,
    ) -> (
        ProviderDemandInputs,
        Arc<ProviderDemandAuthority<Publisher>>,
    ) {
        (self.inputs, self.publisher)
    }
}

impl IssuedProviderDemand<()> {
    /// Close the saved program's logical entry and explicit host boundaries on this target.
    pub fn from_saved_program(
        artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
        profile: target::TargetProfile,
        mut requested_boundaries: Vec<BoundaryMachineId>,
        installation: host_provider_inputs::TargetProviderInstallation,
    ) -> Result<Self, Vec<Diagnostic>> {
        let origins = installation
            .attach(Arc::clone(artifact), profile)
            .map_err(refuse_proposal)?;
        let metadata = artifact.publication_metadata().ok_or_else(|| {
            refuse_proposal("saved Psi lacks publication metadata; recompile it to publish entry and calling declarations")
        })?;
        let module = artifact.semantic_module();
        let name = profile.target_name();
        let contract = module
            .program_entry_contract(name)
            .map_err(refuse_proposal)?;
        let schema = module
            .service_schema(contract.schema_declaration, contract.schema_application)
            .map_err(refuse_proposal)?;
        let bound_slot = profile
            .entry_slot_for_boundary_schema(schema.surface.identity_text(schema.surface.trait_name))
            .unwrap_or_else(|| profile.program_entry_slot());
        if bound_slot.schema != target::ProgramEntrySchema::UefiPhysicalImage
            && let Some(arrival) = bound_slot.physical_arrival_requirement
        {
            let method = schema
                .surface
                .entry_requirement(arrival)
                .map_err(refuse_proposal)?;
            let requirement = schema.surface.identity_text(method.requirement_identity);
            // The environment calls a selected physical entry before the program's
            // semantic root. Its provider is an independent invocation root.
            for choice in module
                .interfaces
                .provider_selections
                .iter()
                .filter(|choice| choice.target == name)
            {
                let chosen = &module
                    .service_schema(choice.schema_declaration, choice.schema_application)
                    .map_err(refuse_proposal)?
                    .surface;
                if chosen
                    .methods
                    .iter()
                    .any(|method| chosen.identity_text(method.requirement_identity) == requirement)
                {
                    requested_boundaries.extend(
                        module
                            .interfaces
                            .provider_candidates
                            .iter()
                            .filter_map(|candidate| {
                                (candidate.provider_identity == choice.provider_identity
                                    && candidate.provider_declaration.identity()
                                        == choice.provider_declaration
                                    && module
                                        .identities
                                        .text(candidate.source_requirement_identity)
                                        == Some(requirement))
                                .then_some(candidate.boundary)
                            }),
                    );
                }
            }
        }
        sort_and_dedup_boundaries(&mut requested_boundaries);
        Self::close_saved_roots(
            artifact,
            profile,
            &[contract.entry],
            &requested_boundaries,
            origins,
            metadata.has_bound_applications(),
        )
    }

    /// Close a saved `BuildProduct::SharedLibrary`'s exported roots and explicit host boundaries.
    pub fn from_saved_shared_library(
        artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
        profile: target::TargetProfile,
        entry_roots: &[MachineId],
        mut requested_boundaries: Vec<BoundaryMachineId>,
        installation: host_provider_inputs::TargetProviderInstallation,
    ) -> Result<Self, Vec<Diagnostic>> {
        if entry_roots.is_empty() {
            return Err(refuse_proposal(format!(
                "saved shared library has no exported roots for target `{}`",
                profile.target_name()
            )));
        }
        let origins = installation
            .attach(Arc::clone(artifact), profile)
            .map_err(refuse_proposal)?;
        let metadata = artifact.publication_metadata().ok_or_else(|| {
            refuse_proposal("saved Psi lacks publication metadata; recompile it to publish entry and calling declarations")
        })?;
        sort_and_dedup_boundaries(&mut requested_boundaries);
        Self::close_saved_roots(
            artifact,
            profile,
            entry_roots,
            &requested_boundaries,
            origins,
            metadata.has_bound_applications(),
        )
    }

    fn close_saved_roots(
        artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
        profile: target::TargetProfile,
        entry_roots: &[MachineId],
        requested_boundaries: &[BoundaryMachineId],
        origins: ProviderExecutionOrigins,
        has_bound_applications: bool,
    ) -> Result<Self, Vec<Diagnostic>> {
        let module = artifact.semantic_module();
        let name = profile.target_name();
        let numeric_support = profile.numeric_source_capabilities();
        let (logical, bodies) =
            psi_provider_selections::logical_reach::ProviderReach::with_identity(
                module,
                artifact.view().identity(),
            )
            .close_roots_with_numeric_support(
                name,
                entry_roots,
                requested_boundaries,
                Some(&numeric_support),
            )?
            .into_parts();
        let requirements = logical.requirements();
        let mut labels = Vec::with_capacity(requirements.len());
        for &id in requirements {
            if let Some(boundary) = module.boundary_machine(id)
                && let Some(text) = module.identities.text(boundary.identity)
            {
                labels.push((id, text.to_owned()));
            }
        }
        let facts = ProviderDemandInputs::Target {
            profile,
            logical,
            bodies,
            has_bound_applications,
            labels,
            origins,
            review: None,
        };
        Ok(Self::issue((), facts))
    }
}

fn refuse_proposal(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
    ]
}

fn sort_and_dedup_boundaries(requested_boundaries: &mut Vec<BoundaryMachineId>) {
    if requested_boundaries.len() <= 1 {
        return;
    }
    if !requested_boundaries.is_sorted() {
        requested_boundaries.sort_unstable();
    }
    requested_boundaries.dedup();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sort_and_dedup_boundaries_handles_sorted_unsorted_and_duplicates() {
        let id = |raw: u64| BoundaryMachineId::new(raw).unwrap();

        let mut empty = Vec::new();
        sort_and_dedup_boundaries(&mut empty);
        assert!(empty.is_empty());

        let mut single = vec![id(7)];
        sort_and_dedup_boundaries(&mut single);
        assert_eq!(single, vec![id(7)]);

        let mut already_sorted = vec![id(2), id(2), id(9)];
        sort_and_dedup_boundaries(&mut already_sorted);
        assert_eq!(already_sorted, vec![id(2), id(9)]);

        let mut unsorted = vec![id(12), id(5), id(12), id(3), id(5)];
        sort_and_dedup_boundaries(&mut unsorted);
        assert_eq!(unsorted, vec![id(3), id(5), id(12)]);
    }
}
