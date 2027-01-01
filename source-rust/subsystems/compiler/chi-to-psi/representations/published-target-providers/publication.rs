//! Source-issued provider choices and completed Build bindings for one Psi publication and target.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We seal a target's `SourceProviderDemand` inside `PublishedTargetProviders`
// alongside the manifest identity of the `CanonicalTerminalArtifact` and the
// deployment target name it was computed for. Downstream consumers unpack the
// demand through `receive`, which verifies both the artifact manifest identity
// and the target string and refuses with `ForeignProviderDemand` if either
// differs—even when two artifacts share the same semantic identity but differ
// in their manifest (such as attached debug maps).

// Scope boundary: this crate carries already-closed provider reach and
// materialized Build bindings for one publication; it does not resolve
// providers, run Build evaluations, or inspect source trees.

use build_model::receipts::NativeBindingMaterialization;
use diagnostics::{Diagnostic, PublicationRefusalKind};
use psi_provider_selections::logical_reach::ClosedLogicalProviderReach;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_codec::{CanonicalTerminalArtifact, TerminalArtifactIdentity};

pub type SourceNativeBinding = Result<NativeBindingMaterialization, String>;

/// Includes declarations outside the executable entry's reachable requirements.
#[derive(Clone)]
pub struct SourcePackageReviewRequirements {
    pub admitted_paths: Vec<psi_provider_selections::dependency_reach::AdmittedUnsafeCall>,
    pub numeric: Result<Vec<BoundaryMachineId>, Vec<Diagnostic>>,
    pub bindings: Result<SourceNativeBindingInventory, Vec<Diagnostic>>,
}

#[derive(Clone, Default)]
pub struct SourceNativeBindingInventory {
    pub applications: Vec<(BoundaryMachineId, NativeBindingMaterialization)>,
    /// These checked import declarations have no concrete boundary in this publication.
    pub unused_generic_imports: Vec<NativeBindingMaterialization>,
}

#[derive(Clone)]
pub enum SourceProviderDemand {
    Unscoped {
        roots: Vec<MachineId>,
    },
    Target {
        closed: ClosedLogicalProviderReach,
        labels: Vec<(BoundaryMachineId, std::sync::Arc<str>)>,
        bindings: Vec<SourceNativeBinding>,
        review: Option<SourcePackageReviewRequirements>,
    },
}

impl SourceProviderDemand {
    /// Supply the independently selected packages for this target in canonical sorted order.
    /// Explicit Build selections participate in this closure even when the entry calls none of
    /// their methods.
    pub fn independent_packages(
        &self,
    ) -> Result<Vec<semantic_vocabulary::PackageKeyIdentity>, String> {
        let SourceProviderDemand::Target { closed, .. } = self else {
            return Ok(Vec::new());
        };
        let mut packages: Vec<semantic_vocabulary::PackageKeyIdentity> = closed
            .selection()
            .providers()
            .iter()
            .filter(|provider| {
                provider.choice.composition_mode
                    == semantic_vocabulary::source_selections::CompositionMode::Independent
            })
            .map(|provider| {
                // Independent composition compiles the supplier separately, so
                // an unowned (non-package) provider cannot be linked as one.
                provider.choice.provider_package.ok_or_else(|| {
                    "separately compiled supplier needs a package-owned provider".to_owned()
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        packages.sort_unstable();
        packages.dedup();
        Ok(packages)
    }

    /// Assemble the reachable bindings and optional package-wide review for this target.
    pub fn for_target(
        closed: ClosedLogicalProviderReach,
        labels: Vec<(BoundaryMachineId, std::sync::Arc<str>)>,
        bindings: Vec<NativeBindingMaterialization>,
        review_paths: Option<Vec<psi_provider_selections::dependency_reach::AdmittedUnsafeCall>>,
        applications: Vec<(BoundaryMachineId, NativeBindingMaterialization)>,
        unused_generic_imports: Vec<NativeBindingMaterialization>,
    ) -> Self {
        Self::Target {
            closed,
            labels,
            bindings: bindings.into_iter().map(Ok).collect(),
            review: review_paths.map(|admitted_paths| SourcePackageReviewRequirements {
                admitted_paths,
                numeric: Ok(Vec::new()),
                bindings: Ok(SourceNativeBindingInventory {
                    applications,
                    unused_generic_imports,
                }),
            }),
        }
    }
}

/// One publication's selected deployment. Receiving it requires the same program and target.
#[derive(Clone)]
pub struct PublishedTargetProviders {
    manifest: TerminalArtifactIdentity, // Manifest-level digest, not just semantic identity, so debug/manifest drift is caught.
    target: Box<str>,
    demand: SourceProviderDemand,
}

pub fn issue_target_provider_demand(
    artifact: &CanonicalTerminalArtifact,
    target: &str,
    demand: SourceProviderDemand,
) -> PublishedTargetProviders {
    PublishedTargetProviders {
        manifest: artifact.manifest().identity(),
        target: Box::from(target),
        demand,
    }
}

impl PublishedTargetProviders {
    pub fn independent_packages(
        &self,
    ) -> Result<Vec<semantic_vocabulary::PackageKeyIdentity>, String> {
        self.demand.independent_packages()
    }

    pub fn receive(
        self,
        artifact: &CanonicalTerminalArtifact,
        target: &str,
    ) -> Result<SourceProviderDemand, Vec<Diagnostic>> {
        if self.manifest != artifact.manifest().identity() || self.target.as_ref() != target {
            return Err(vec![
                Diagnostic::error(
                    "source provider publication names a different program or deployment target",
                )
                .with_refusal_kind(PublicationRefusalKind::ForeignProviderDemand),
            ]);
        }
        Ok(self.demand)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_codec::{TerminalDebugMap, build_identity_optimization_execution_record};

    #[test]
    fn source_choices_follow_the_exact_publication_and_target() {
        let module = terminal_psi::TerminalModule::declarations();
        let record = build_identity_optimization_execution_record(&module).unwrap();
        let source =
            CanonicalTerminalArtifact::from_parts(module.clone(), record.clone(), None).unwrap();
        let reopened = CanonicalTerminalArtifact::from_bytes(&source.to_bytes()).unwrap();
        let debug = TerminalDebugMap {
            semantic: source.view().identity(),
            files: Vec::new(),
            sites: Vec::new(),
        };
        let other = CanonicalTerminalArtifact::from_parts(module, record, Some(&debug)).unwrap();
        assert_eq!(other.view().identity(), source.view().identity());
        assert_ne!(other.manifest().identity(), source.manifest().identity());

        let target = "linux_x86_64";
        let closed = psi_provider_selections::logical_reach::close_providers(
            source.semantic_module(),
            psi_provider_selections::logical_reach::ProviderClosureRequest::for_target(target),
        )
        .unwrap();
        let publish = || {
            issue_target_provider_demand(
                &source,
                target,
                SourceProviderDemand::Target {
                    closed: closed.clone(),
                    bindings: Vec::new(),
                    labels: Vec::new(),
                    review: None,
                },
            )
        };
        match publish().receive(&reopened, target).unwrap() {
            SourceProviderDemand::Target {
                closed: received, ..
            } => assert_eq!(received, closed),
            _ => panic!("receiving this publication changed its source demand"),
        }
        for (artifact, deployment) in [(&other, target), (&reopened, "windows_x86_64")] {
            let refusal = publish().receive(artifact, deployment).err().unwrap();
            assert_eq!(
                refusal[0].refusal_kind,
                Some(diagnostics::RefusalKind::Publication(
                    PublicationRefusalKind::ForeignProviderDemand
                ))
            );
        }
    }
}
