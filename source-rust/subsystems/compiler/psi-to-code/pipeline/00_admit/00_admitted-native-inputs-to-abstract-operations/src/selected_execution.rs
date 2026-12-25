// Support module holding `SelectedExecution` and `SelectedProviderResult`,
// which carry settled target providers, optional package review, entry
// nomination, and deferred folded-entry closure.

use crate::target_supply::{RealizedTargetSupply, SelectedProviderRealization};
use diagnostics::Diagnostic;
use std::sync::Arc;

/// The driver owns the remaining target-dependent fold while building a program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedExecution {
    result: SelectedProviderResult, // Settled provider realization, review, and entry nomination.
    folded_reach: Option<Result<crate::folded_entry::FoldedEntryReach, Arc<str>>>, // Pending scalar-evaluation reach; cleared once `bind_folded_entry` folds it.
}

/// Selected plans, realized rows, and entry nomination for this publication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProviderResult {
    original: terminal_psi::TerminalPsiIdentity, // Portable artifact identity before any target folding.
    target_profile: Option<target::TargetProfile>, // Selected deployment profile (`None` for unscoped planning).
    folded: Option<Arc<crate::folded_entry::FoldedTargetProgram>>, // Target-folded artifact once `bind_folded_entry` closes scalar dependencies.
    realization: Arc<SelectedProviderRealization>, // Realized provider plans, bindings, and permissions for this target.
    package_review: Option<Arc<crate::package_review::PackageTargetReview>>, // Independent package review inventory, if requested.
    entry: Result<crate::program_entry::PublishedEntryNomination, Vec<Diagnostic>>, // Nominated program entry or its refusal diagnostics.
}

impl std::ops::Deref for SelectedExecution {
    type Target = SelectedProviderResult;

    fn deref(&self) -> &Self::Target {
        self.result()
    }
}

impl SelectedExecution {
    pub const fn result(&self) -> &SelectedProviderResult {
        &self.result
    }

    /// Retains the provider realization already formed for this exact target.
    pub(super) fn from_realization(
        module: &terminal_psi::TerminalModule,
        target_profile: Option<target::TargetProfile>,
        realization: RealizedTargetSupply,
    ) -> Result<Self, Vec<Diagnostic>> {
        if realization.target() != target_profile.map(|profile| profile.target_name()) {
            return Err(vec![
                Diagnostic::error(
                    "selected execution and realized provider supply name different targets",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]);
        }
        let entry = crate::program_entry::PublishedEntryNomination::from_module(
            module,
            realization.program(),
            target_profile,
        );
        Ok(Self {
            result: SelectedProviderResult {
                original: realization.program(),
                target_profile,
                realization: Arc::new(realization.into_result()),
                package_review: None,
                folded: None,
                entry,
            },
            folded_reach: None,
        })
    }

    /// Capture a package's independent review inventory for this deployment.
    /// A refusal belongs to the requested review and cannot change execution.
    pub(super) fn with_package_review(
        mut self,
        module: &terminal_psi::TerminalModule,
        review: crate::package_review::PreparedReview,
    ) -> Self {
        if let Some(target) = self.target_profile {
            self.result.package_review =
                Some(Arc::new(review.finish(module, target, &self.realization)));
        }
        self
    }

    pub(super) fn with_folded_entry_reach(
        mut self,
        reach: Result<crate::folded_entry::FoldedEntryReach, String>,
    ) -> Self {
        self.folded_reach = Some(reach.map_err(Arc::from));
        self
    }

    /// Target commitments depend on the admitted native calling contracts. Only
    /// the closed portable reach may request them, and the source artifact is immutable.
    pub(crate) fn bind_folded_entry(
        &mut self,
        original: &terminal_codec::CanonicalTerminalArtifact,
        accepted_evidence: Option<&terminal_codec::EvidenceSeals>,
    ) -> Result<(), String> {
        self.target_profile
            .ok_or("executable entry metadata requires an explicit deployment target")?;
        self.realization
            .require_program(original.view().identity())?;
        let reach = self
            .folded_reach
            .as_ref()
            .ok_or("executable entry has no published scalar provider reach")?
            .as_ref()
            .map_err(|reason| reason.to_string())?;
        if let Some((realization, folded)) = RealizedTargetSupply::close_folded_entry(
            &self.realization,
            original,
            accepted_evidence,
            reach,
        )? {
            self.result.realization = Arc::new(realization);
            self.result.folded = Some(Arc::new(folded));
            // Clear the pending reach so the folded artifact cannot be folded a second time.
            self.folded_reach = None;
        }
        Ok(())
    }

    /// Rejoin the actual selected declarations to this canonical artifact.
    pub fn provider_proposal(
        &self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
        optimization_selection: optimization_selections::OptimizationSelectionIdentity,
    ) -> Option<target_provider_admission::TerminalTargetProviderProposal> {
        self.realization
            .provider_proposal(artifact, optimization_selection)
    }
}

impl crate::SelectedProviderRealization {
    pub(crate) fn provider_proposal(
        &self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
        optimization_selection: optimization_selections::OptimizationSelectionIdentity,
    ) -> Option<target_provider_admission::TerminalTargetProviderProposal> {
        let target = self.target()?;
        let selection = self
            .require_program(artifact.identity())
            .and_then(|()| {
                target_provider_admission::TerminalTargetProviderSelection::from_plans(
                    self.provider_declarations().to_vec(),
                    artifact,
                )
            })
            .map_err(|reason| {
                vec![std::sync::Arc::from(format!(
                    "provider proposal for `{target}`: {reason}"
                ))]
            });
        Some(target_provider_admission::TerminalTargetProviderProposal {
            target: std::sync::Arc::from(target),
            terminal_psi: artifact.identity(),
            optimization_selection,
            application_roots: None,
            application_required: true,
            selection,
        })
    }
}

impl SelectedProviderResult {
    /// A library can leave ordinary trait requirements to its consumer.
    /// Keep the checked inventory separate from executable target supply.
    pub fn review_library(missing: crate::MissingTargetSupplies) -> Result<Self, Vec<Diagnostic>> {
        let module = missing.artifact.semantic_module();
        if module.entry.is_some()
            || !module.interfaces.program_entry_contracts.is_empty()
            || !module.interfaces.provider_exports.is_empty()
            || missing
                .artifact
                .publication_metadata()
                .is_some_and(|metadata| {
                    !metadata.exported_machines().is_empty() || !metadata.exported_data().is_empty()
                })
            || missing.review.is_none()
            || !missing.requirements.iter().all(|(identity, _)| {
                module.boundary_machine(*identity).is_some_and(|boundary| {
                    boundary.kind == terminal_psi::BoundaryRequirementKind::Trait
                        && boundary.declaration.as_ref().is_some_and(|declaration| {
                            declaration.execution
                                == terminal_psi::CheckedBoundaryExecution::Provider
                        })
                })
            })
        {
            return Err(missing.into());
        }
        Ok(Self {
            original: missing.rows.program(),
            target_profile: Some(missing.target),
            realization: Arc::from(missing.rows),
            package_review: missing.review,
            folded: None,
            entry: Err(vec![
                Diagnostic::error("library requirements need consumer selection")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]),
        })
    }
    /// The admitted source program whose selected providers produced the effective artifact.
    pub fn original_program(&self) -> terminal_psi::TerminalPsiIdentity {
        self.original
    }

    pub(crate) fn entry_nomination(
        &self,
    ) -> Result<&crate::program_entry::PublishedEntryNomination, Vec<Diagnostic>> {
        self.entry.as_ref().map_err(Clone::clone)
    }

    pub fn package_review(&self) -> Option<&crate::package_review::PackageTargetReview> {
        self.package_review.as_deref()
    }

    pub fn realization(&self) -> &SelectedProviderRealization {
        &self.realization
    }

    /// The deployment profile the request named. Profiles that share a
    /// native ABI (such as windows_x64 and uefi_x64) stay distinct here.
    pub fn target_profile(&self) -> Option<target::TargetProfile> {
        self.target_profile
    }

    pub fn native_target(&self) -> Option<target::NativeTarget> {
        self.target_profile
            .map(target::TargetProfile::native_target)
    }

    pub fn plans(&self) -> &build_providers::selections::SelectedProviderPlanFacts {
        self.realization.plans()
    }

    pub fn shared_plans(&self) -> &Arc<build_providers::selections::SelectedProviderPlanFacts> {
        self.realization.shared_plans()
    }

    pub(crate) fn folded_program(&self) -> Option<&crate::folded_entry::FoldedTargetProgram> {
        self.folded.as_deref()
    }

    /// Return the exact executable code selected for a published source artifact.
    pub(crate) fn effective_artifact<'a>(
        &'a self,
        original: &'a Arc<terminal_codec::CanonicalTerminalArtifact>,
    ) -> Result<&'a Arc<terminal_codec::CanonicalTerminalArtifact>, String> {
        if let Some(folded) = self.folded_program() {
            if folded.original() != original.view().identity() {
                return Err("folded constant product belongs to another accepted program".into());
            }
            Ok(folded.artifact())
        } else {
            self.realization
                .require_program(original.view().identity())?;
            Ok(original)
        }
    }
}
