#![deny(clippy::wildcard_enum_match_arm)]
// We package a complete, closed set of logical provider choices and host execution origins
// into `IssuedProviderDemand<Publisher>`, paired with a one-way `ProviderDemandAuthority`.
// Consuming the request via `into_parts` hands out the inputs alongside an `Arc` to the
// authority without yielding the owned publisher needed to mint a second demand.
//
// Two paths construct a demand: `from_publication` projects an in-memory `SourceProviderDemand`
// directly from the source publisher, while `from_saved_program` and `from_saved_shared_library`
// re-close a serialized `CanonicalTerminalArtifact` on the receiving host using
// `ProviderReach::close`. For non-UEFI programs whose entry slot
// defines a physical arrival requirement, we also add that arrival provider's boundary as an
// independent root because the environment invokes it before the semantic program root.
//
// Scope boundary: this crate closes logical provider reach and bundles host execution origins
// into an issued demand. It does not lower functions or admit native callbacks and interrupts.
#![forbid(unsafe_code)]

use diagnostics::Diagnostic;
use host_provider_inputs::ProviderExecutionOrigins;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use std::sync::Arc;
use terminal_semantics::{
    callable_values::CallableBoundaryImplementation, logical_providers::ClosedLogicalProviders,
};

pub use source_provider_publication::{
    PublishedTargetProviders, SourcePackageReviewRequirements as PackageReviewRequirements,
    SourceProviderDemand,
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
        labels: Vec<(BoundaryMachineId, Arc<str>)>,
        origins: ProviderExecutionOrigins,
        review: Option<PackageReviewRequirements>,
    },
}

/// An issuer hands over a complete request. Taking its facts consumes the
/// request and never yields the issuer needed to authorize another set.
#[derive(Debug, PartialEq, Eq)]
pub struct ProviderDemandAuthority<Publisher>(Publisher);

impl<Publisher> ProviderDemandAuthority<Publisher> {
    pub const fn publisher(&self) -> &Publisher {
        &self.0
    }
}

pub struct IssuedProviderDemand<Publisher> {
    inputs: ProviderDemandInputs,
    publisher: Arc<ProviderDemandAuthority<Publisher>>,
    shared_analyses: Option<
        Arc<std::sync::Mutex<Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>>>,
    >,
}

impl<Publisher> IssuedProviderDemand<Publisher> {
    pub fn issue(publisher: Publisher, inputs: ProviderDemandInputs) -> Self {
        Self {
            inputs,
            publisher: Arc::new(ProviderDemandAuthority(publisher)),
            shared_analyses: None,
        }
    }

    /// Attach a lifetime-free `ReusableModuleAnalyses` computed during demand
    /// closure so Stage 01 binding over the same artifact can reuse it.
    pub fn with_shared_analyses(
        mut self,
        analyses: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    ) -> Self {
        self.shared_analyses = analyses.map(|bundle| Arc::new(std::sync::Mutex::new(Some(bundle))));
        self
    }

    /// Take the attached `ReusableModuleAnalyses` if present and not yet claimed.
    pub fn take_shared_analyses(
        &self,
    ) -> Option<terminal_semantics::module_analyses::ReusableModuleAnalyses> {
        self.shared_analyses
            .as_ref()
            .and_then(|cell| cell.lock().ok().and_then(|mut guard| guard.take()))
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

    pub const fn inputs(&self) -> &ProviderDemandInputs {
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
    /// Close the saved program's logical entry, any extra cohort roots, and explicit host boundaries on this target.
    pub fn from_saved_program(
        artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
        profile: target::TargetProfile,
        cohort_extra_roots: &[MachineId],
        mut requested_boundaries: Vec<BoundaryMachineId>,
        installation: host_provider_inputs::TargetProviderInstallation,
    ) -> Result<Self, Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        };
        let origins = installation
            .attach(Arc::clone(artifact), profile)
            .map_err(|reason| refuse(reason.into()))?;
        let metadata = artifact.publication_metadata().ok_or_else(|| {
            refuse("saved Psi lacks publication metadata; recompile it to publish entry and calling declarations".into())
        })?;
        let module = artifact.semantic_module();
        let name = profile.target_name();
        let contract = module.program_entry_contract(name).map_err(refuse)?;
        let schema = module
            .service_schema(contract.schema_declaration, contract.schema_application)
            .map_err(refuse)?;
        let bound_slot = profile
            .entry_slot_for_boundary_schema(schema.surface.identity_text(schema.surface.trait_name))
            .unwrap_or_else(|| profile.program_entry_slot());
        if bound_slot.schema != target::ProgramEntrySchema::UefiPhysicalImage
            && let Some(arrival) = bound_slot.physical_arrival_requirement
        {
            let method = schema.surface.entry_requirement(arrival).map_err(refuse)?;
            let requirement = schema.surface.identity_text(method.requirement_identity);
            // The environment calls the selected physical arrival provider before the program's
            // semantic root, so we must close it as an independent invocation root.
            let target_prefix = format!("targets::{name}::");
            let matches_req = |candidate_req: &str| {
                candidate_req == requirement
                    || requirement
                        .strip_prefix(target_prefix.as_str())
                        .is_some_and(|local| candidate_req == local)
            };
            let candidates = &module.interfaces.provider_candidates;
            for choice in module
                .interfaces
                .provider_selections
                .iter()
                .filter(|choice| choice.target.as_ref() == name)
            {
                let chosen = &module
                    .service_schema(choice.schema_declaration, choice.schema_application)
                    .map_err(refuse)?
                    .surface;
                if !candidates.is_empty()
                    && chosen.methods.iter().any(|method| {
                        matches_req(chosen.identity_text(method.requirement_identity))
                    })
                {
                    requested_boundaries.extend(candidates.iter().filter_map(|candidate| {
                        (candidate.provider_identity == choice.provider_identity
                            && candidate.provider_declaration.identity()
                                == choice.provider_declaration
                            && module
                                .identities
                                .text(candidate.source_requirement_identity)
                                .is_some_and(matches_req))
                        .then_some(candidate.boundary)
                    }));
                }
            }
        }
        if requested_boundaries.len() > 1 {
            if !requested_boundaries.is_sorted() {
                requested_boundaries.sort_unstable();
            }
            requested_boundaries.dedup();
        }
        let mut entry_roots = Vec::with_capacity(1 + cohort_extra_roots.len());
        entry_roots.push(contract.entry);
        entry_roots.extend_from_slice(cohort_extra_roots);
        Self::close_saved_roots(
            artifact,
            profile,
            &entry_roots,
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
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        };
        if entry_roots.is_empty() {
            return Err(refuse(format!(
                "saved shared library has no exported roots for target `{}`",
                profile.target_name()
            )));
        }
        let origins = installation
            .attach(Arc::clone(artifact), profile)
            .map_err(|reason| refuse(reason.into()))?;
        let metadata = artifact.publication_metadata().ok_or_else(|| {
            refuse("saved Psi lacks publication metadata; recompile it to publish entry and calling declarations".into())
        })?;
        if requested_boundaries.len() > 1 {
            if !requested_boundaries.is_sorted() {
                requested_boundaries.sort_unstable();
            }
            requested_boundaries.dedup();
        }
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
        let provider_reach = psi_provider_selections::logical_reach::ProviderReach::with_identity(
            module,
            artifact.view().identity(),
        );
        let (logical, bodies) = provider_reach
            .close(
                psi_provider_selections::logical_reach::ProviderClosureRequest {
                    target: name,
                    entry_roots,
                    selected_requirements: requested_boundaries,
                    numeric_support: Some(&numeric_support),
                    analyses: None,
                },
            )?
            .closed
            .into_parts();
        let reusable_analyses = provider_reach.into_reusable_analyses();
        let requirements = logical.requirements();
        let mut labels = Vec::with_capacity(requirements.len());
        for id in requirements {
            if let Some(boundary) = module.boundary_machine(*id)
                && let Some(text) = module.identities.text(boundary.identity)
            {
                labels.push((*id, Arc::from(text)));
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
        Ok(Self::issue((), facts).with_shared_analyses(reusable_analyses))
    }
}
