//! Verify the terminal closure of each separately produced package under the receiving target.
// Support module for `driver::inputs`: iteratively verifies independent
// component supplier packages in post-order, sharing diamonds and rejecting
// cyclic supplier graphs before native lowering starts.

use component_description::{
    AcceptedComponentAssumptions, ComponentVerificationRequest, VerifiedComponent,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::PackageKeyIdentity;
use std::sync::Arc;

/// One dependency's own Build and target-specific source publication.
pub struct ComponentSourcePublication {
    pub package: semantic_vocabulary::PackageKeyIdentity,
    pub authorization: psi_authorization::AuthorizedTerminalArtifact,
    pub providers: provider_demand::PublishedTargetProviders,
    pub exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub package_permissions: Option<declaration_scope::ProductDeclarationScope>,
    pub optimizations: optimization_core::OptimizationSelections,
    pub x86_features: target::X86FeatureSet,
    pub x86_disabled_features: target::X86FeatureSet,
    pub aarch64_features: target::Aarch64FeatureSet,
    pub aarch64_disabled_features: target::Aarch64FeatureSet,
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>,
    pub semantic_bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
}

// Kept sorted by `PackageKeyIdentity` so `supplier` can resolve packages via
// binary search without a hash map.
pub(crate) type VerifiedSuppliers = Vec<(PackageKeyIdentity, Supplier)>;

pub(crate) fn supplier(
    suppliers: &VerifiedSuppliers,
    package: PackageKeyIdentity,
) -> Option<&Supplier> {
    suppliers
        .binary_search_by_key(&package, |(key, _)| *key)
        .ok()
        .map(|supplier_position| &suppliers[supplier_position].1)
}

pub(crate) struct Supplier {
    pub component: Arc<VerifiedComponent>,
    pub selection: provider_realization::PublishedSelection<
        terminal_codec::TerminalArtifactIdentity,
        provider_realization::SelectedExecution,
    >,
    pub exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub optimizations: optimization_core::OptimizationSelections,
    pub x86_features: target::X86FeatureSet,
    pub x86_disabled_features: target::X86FeatureSet,
    pub aarch64_features: target::Aarch64FeatureSet,
    pub aarch64_disabled_features: target::Aarch64FeatureSet,
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>,
}

/// Verify each provider under the descriptions its own Build selected. A diamond
/// shares the finished package, and a back edge rejects the selection before native lowering.
pub(super) fn verify(
    roots: impl IntoIterator<Item = PackageKeyIdentity>,
    profile: target::TargetProfile,
    mut publish: impl FnMut(
        PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<ComponentSourcePublication, Vec<Diagnostic>>,
) -> Result<VerifiedSuppliers, Vec<Diagnostic>> {
    enum Visit {
        Open(PackageKeyIdentity),
        Finish(Arc<ComponentSourcePublication>, Vec<PackageKeyIdentity>),
    }
    let mut pending: Vec<_> = roots.into_iter().map(Visit::Open).collect();
    let mut open: Vec<PackageKeyIdentity> = Vec::new();
    let mut verified: VerifiedSuppliers = Vec::new();
    while let Some(visit) = pending.pop() {
        match visit {
            Visit::Open(package) if supplier(&verified, package).is_some() => {
                continue;
            }
            Visit::Open(package) => {
                match open.binary_search(&package) {
                    Ok(_) => {
                        return Err(vec![
                            Diagnostic::error("cyclic independent supplier selection")
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::ComponentSupplyInvalid,
                                ),
                        ]);
                    }
                    Err(open_position) => open.insert(open_position, package),
                }
                let component = publish(package, profile)?;
                if component.package != package {
                    return Err(vec![
                        Diagnostic::error("independent supplier has a different package owner")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ComponentSupplyInvalid,
                            ),
                    ]);
                }
                let dependencies: Vec<PackageKeyIdentity> = component
                    .providers
                    .independent_packages()
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::NativeRefusalKind::ComponentSupplyInvalid,
                        )]
                    })?;
                if dependencies.is_empty() {
                    pending.push(Visit::Finish(Arc::new(component), dependencies));
                } else {
                    let children: Vec<_> = dependencies.iter().copied().map(Visit::Open).collect();
                    pending.push(Visit::Finish(Arc::new(component), dependencies));
                    pending.extend(children);
                }
            }
            Visit::Finish(component, dependencies) => {
                let package = component.package;
                let descriptions = dependencies
                    .into_iter()
                    .map(|dependency| {
                        supplier(&verified, dependency)
                            .map(|supplier| (dependency, Arc::clone(&supplier.component)))
                            .ok_or_else(|| {
                                vec![
                                    Diagnostic::error(
                                        "independent supplier dependency was not verified",
                                    )
                                    .with_refusal_kind(
                                        diagnostics::NativeRefusalKind::ComponentSupplyInvalid,
                                    ),
                                ]
                            })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let component = Arc::try_unwrap(component)
                    .unwrap_or_else(|_| unreachable!("unique Visit::Finish component"));
                let result = verify_publication(component, profile, descriptions)?;
                match verified.binary_search_by_key(&package, |(key, _)| *key) {
                    Ok(verified_position) => verified[verified_position].1 = result,
                    Err(verified_position) => verified.insert(verified_position, (package, result)),
                }
                if let Ok(open_position) = open.binary_search(&package) {
                    open.remove(open_position);
                }
            }
        }
    }
    Ok(verified)
}

fn verify_publication(
    component: ComponentSourcePublication,
    profile: target::TargetProfile,
    descriptions: Vec<(PackageKeyIdentity, Arc<VerifiedComponent>)>,
) -> Result<Supplier, Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
        ]
    };
    let artifact = Arc::clone(component.authorization.shared_artifact());
    let publication = component
        .providers
        .receive(&artifact, profile.target_name())?;
    let issued = provider_demand::IssuedProviderDemand::from_publication(
        artifact.manifest().identity(),
        Arc::clone(&artifact),
        Some(profile),
        publication,
        component.package_permissions,
        component.semantic_bindings,
    )?;
    let selection = provider_realization::bind(provider_realization::PublishedProviderSelection {
        authorization: component.authorization.into(),
        demand: issued,
        components: descriptions,
    })?;
    let description = provider_admission::describe_portable_component(&artifact, selection.plans())
        .map_err(|why| refuse(why.to_string()))?;
    // Verify the supplier under its own authenticated subject. The receiving program must
    // compare every environmental premise with its own acceptance before release.
    let checked = component_description::verify_component(
        &description,
        &ComponentVerificationRequest {
            expected_subject: artifact.view().identity(),
            accepted_schemas: [component_description::COMPONENT_DESCRIPTION_SCHEMA]
                .into_iter()
                .collect(),
            accepted_assumptions: AcceptedComponentAssumptions::PendingConsumerAcceptance,
        },
    )
    .and_then(|checked| checked.with_executable_artifact(&artifact))
    .map_err(|why| refuse(why.to_string()))?;
    Ok(Supplier {
        component: Arc::new(checked),
        selection,
        exclusions: component.exclusions,
        optimizations: component.optimizations,
        x86_features: component.x86_features,
        x86_disabled_features: component.x86_disabled_features,
        aarch64_features: component.aarch64_features,
        aarch64_disabled_features: component.aarch64_disabled_features,
        x86_scalar_fma_provider: component.x86_scalar_fma_provider,
    })
}
