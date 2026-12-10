//! The published Psi and source-issued declarations that belong to one deployment.

use crate::{PublishedPsi, source_state};
use checked_program_to_psi::PublishedTargetProviders;
use diagnostics::{Diagnostic, PublicationRefusalKind};
use std::sync::Arc;

/// Source choices for one deployment, judged by the same stage that published the Psi.
#[derive(Clone)]
pub struct PublishedTargetProgram {
    pub(crate) subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub(crate) artifact: PublishedPsi,
    pub(crate) providers: PublishedTargetProviders,
    pub(crate) exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub(crate) runtime_declarations: RuntimePermissionDeclarations,
}

/// Compact nominal owner for a checked Product boundary service or requirement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuntimeNominalOwner {
    Package(semantic_vocabulary::PackageKeyIdentity),
    ToolchainSource([u8; 32]),
}

/// Compact nominal identity for a checked Product boundary service or requirement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeNominalIdentity {
    pub owner: RuntimeNominalOwner,
    pub path: String,
}

/// Checked requirement declaration extracted for locked runtime consent comparison.
#[derive(Clone, Debug)]
pub struct RuntimeServiceRequirementDeclaration {
    pub callable: String,
    pub identity: Result<RuntimeNominalIdentity, Vec<Diagnostic>>,
}

/// Checked boundary service declaration extracted for locked runtime consent comparison.
#[derive(Clone, Debug)]
pub struct RuntimeServiceDeclaration {
    pub display_path: String,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub is_process_exit_service: bool,
    pub identity: Result<RuntimeNominalIdentity, Vec<Diagnostic>>,
    pub requirements: Vec<RuntimeServiceRequirementDeclaration>,
}

impl RuntimeServiceDeclaration {
    pub fn identity(&self) -> Result<&RuntimeNominalIdentity, Vec<Diagnostic>> {
        self.identity.as_ref().map_err(Clone::clone)
    }

    pub fn requirement_identity(
        &self,
        callable: &str,
        declaration_path: &str,
    ) -> Result<&RuntimeNominalIdentity, Vec<Diagnostic>> {
        let mut methods = self
            .requirements
            .iter()
            .filter(|method| method.callable == callable);
        let (Some(method), None) = (methods.next(), methods.next()) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "no unique checked method `{callable}` on `{declaration_path}`"
                ))
                .with_refusal_kind(PublicationRefusalKind::RuntimePermissionDeclarationInvalid),
            ]);
        };
        method.identity.as_ref().map_err(Clone::clone)
    }
}

/// The checked declarations used to publish this particular deployment,
/// summarized so native emission does not retain the full typed trees.
#[derive(Clone)]
pub struct RuntimePermissionDeclarations {
    root_grants: Arc<[symbols::root_grants::AuthoredRootGrant]>,
    root_grant_packages: Arc<[Option<semantic_vocabulary::PackageKeyIdentity>]>,
    services: Arc<[RuntimeServiceDeclaration]>,
}

impl RuntimePermissionDeclarations {
    pub(crate) fn from_checked(
        source: &source_state::TypedTrees,
        grants: &[symbols::root_grants::AuthoredRootGrant],
    ) -> Self {
        let root_grant_packages: Arc<[Option<semantic_vocabulary::PackageKeyIdentity>]> = grants
            .iter()
            .map(|grant| {
                source
                    .symbols
                    .symbol_package_identity(grant.selecting_machine)
            })
            .collect();
        let mut toolchain_digests: Vec<Option<Result<[u8; 32], String>>> = Vec::new();
        let mut nominal =
            |symbol: symbols::SymbolHandle| -> Result<RuntimeNominalIdentity, Vec<Diagnostic>> {
                let unavailable = |reason: &str| {
                    vec![
                        Diagnostic::error(format!(
                            "cannot identify the accepted declaration: {reason}"
                        ))
                        .with_refusal_kind(
                            PublicationRefusalKind::RuntimePermissionDeclarationInvalid,
                        ),
                    ]
                };
                let symbols = &source.symbols;
                if !symbols.symbols().nodes().is_valid(symbol) {
                    return Err(unavailable(
                        "internal compiler error: stale named declaration",
                    ));
                }
                let owner = if let Some(package) = symbols.symbol_package_identity(symbol) {
                    RuntimeNominalOwner::Package(package)
                } else {
                    let file = symbols
                        .symbol_provenance_source_span(symbol)
                        .and_then(|span| symbols.source_file(span))
                        .filter(|file| file.origin.is_toolchain())
                        .ok_or_else(|| {
                            unavailable("declaration without package or toolchain custody")
                        })?;
                    let slot_idx = file.source_id.0;
                    if toolchain_digests.len() <= slot_idx {
                        toolchain_digests.resize_with(slot_idx + 1, || None);
                    }
                    let digest = toolchain_digests[slot_idx]
                        .get_or_insert_with(|| {
                            source_admission::source_identity::toolchain_source_identity_digest(
                                file,
                            )
                        })
                        .as_ref()
                        .copied()
                        .map_err(|reason| unavailable(reason))?;
                    RuntimeNominalOwner::ToolchainSource(digest)
                };
                let path = source
                    .authored_declaration_path(symbol)
                    .map_err(|reason| unavailable(&reason))?;
                if path.is_empty() {
                    return Err(unavailable("declaration without a stable path"));
                }
                Ok(RuntimeNominalIdentity { owner, path })
            };
        let services: Arc<[RuntimeServiceDeclaration]> = source
            .traits()
            .iter()
            .filter(|service| {
                service.is_boundary
                    && source.symbols.symbol_is_in_dependency_scope(
                        service.symbol,
                        source_provenance::DependencyScope::Product,
                    )
            })
            .map(|service| {
                let display_path = source.symbols.display_path(service.symbol, "::");
                let package = source.symbols.symbol_package_identity(service.symbol);
                let is_process_exit_service = source.core_vocabulary(service.symbol)
                    == Some(language_core::core_vocabulary::CoreVocabulary::ProcessExitService);
                let identity = nominal(service.symbol);
                let requirements = source
                    .trait_machine_signatures(service)
                    .iter()
                    .map(|method| RuntimeServiceRequirementDeclaration {
                        callable: source.trait_requirement_callable_identity_text(service, method),
                        identity: nominal(method.symbol),
                    })
                    .collect();
                RuntimeServiceDeclaration {
                    display_path,
                    package,
                    is_process_exit_service,
                    identity,
                    requirements,
                }
            })
            .collect();
        Self {
            root_grants: grants.into(),
            root_grant_packages,
            services,
        }
    }

    /// Only the root's own checked Build may authorize a provider for the locked product.
    pub fn root_provider_grants(
        &self,
        root: semantic_vocabulary::PackageKeyIdentity,
    ) -> Result<&[symbols::root_grants::AuthoredRootGrant], Vec<Diagnostic>> {
        for (grant, selecting_package) in
            self.root_grants.iter().zip(self.root_grant_packages.iter())
        {
            if *selecting_package != Some(root)
                || grant.subject_package.is_some_and(|package| package != root)
            {
                return Err(vec![
                    Diagnostic::error(
                        "a locked root Build cannot grant a dependency's claims through its own source",
                    )
                    .with_refusal_kind(PublicationRefusalKind::LockedRootGrantInvalid)
                    .with_source_span(grant.source_span),
                ]);
            }
        }
        Ok(&self.root_grants)
    }

    pub fn service_declaration(
        &self,
        declaration_path: &str,
        package: semantic_vocabulary::PackageKeyIdentity,
        is_process_exit_service: bool,
    ) -> Result<&RuntimeServiceDeclaration, Vec<Diagnostic>> {
        let mut services = self.services.iter().filter(|service| {
            service.display_path == declaration_path
                && if is_process_exit_service {
                    service.is_process_exit_service
                } else {
                    service.package == Some(package)
                }
        });
        match (services.next(), services.next()) {
            (Some(service), None) => Ok(service),
            _ => Err(vec![
                Diagnostic::error(format!(
                    "no unique checked Product service declaration for `{declaration_path}`"
                ))
                .with_refusal_kind(PublicationRefusalKind::RuntimePermissionDeclarationInvalid),
            ]),
        }
    }
}

impl PublishedTargetProgram {
    pub fn independent_packages(
        &self,
    ) -> Result<std::collections::BTreeSet<semantic_vocabulary::PackageKeyIdentity>, String> {
        self.providers.independent_packages()
    }

    pub fn subject(&self) -> Option<semantic_vocabulary::PackageKeyIdentity> {
        self.subject
    }

    pub fn runtime_permission_declarations(&self) -> &RuntimePermissionDeclarations {
        &self.runtime_declarations
    }

    pub fn into_parts(
        self,
    ) -> (
        PublishedPsi,
        PublishedTargetProviders,
        Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    ) {
        (self.artifact, self.providers, self.exclusions)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::PackageKeyIdentity;
    use symbols::root_grants::{AuthoredRootGrant, RootGrantSubject};

    #[test]
    fn runtime_declarations_resolve_services_and_root_grants_without_typed_trees() {
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let other = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let grant = AuthoredRootGrant {
            selector: "pkg::Service".to_owned(),
            subject: RootGrantSubject::Provider {
                declaration: "pkg::Service".to_owned(),
                application: None,
            },
            subject_package: Some(root),
            selecting_machine: symbols::SymbolHandle::from_arena_index(0),
            source_span: Default::default(),
            selected_targets: Vec::new(),
        };
        let service_identity = RuntimeNominalIdentity {
            owner: RuntimeNominalOwner::Package(root),
            path: "pkg::Service".to_owned(),
        };
        let method_identity = RuntimeNominalIdentity {
            owner: RuntimeNominalOwner::Package(root),
            path: "pkg::Service::call".to_owned(),
        };
        let declarations = RuntimePermissionDeclarations {
            root_grants: vec![grant].into(),
            root_grant_packages: vec![Some(root)].into(),
            services: vec![RuntimeServiceDeclaration {
                display_path: "pkg::Service".to_owned(),
                package: Some(root),
                is_process_exit_service: false,
                identity: Ok(service_identity.clone()),
                requirements: vec![RuntimeServiceRequirementDeclaration {
                    callable: "call".to_owned(),
                    identity: Ok(method_identity.clone()),
                }],
            }]
            .into(),
        };

        assert_eq!(declarations.root_provider_grants(root).unwrap().len(), 1);
        let grant_refusal = declarations.root_provider_grants(other).unwrap_err();
        assert_eq!(
            grant_refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::LockedRootGrantInvalid
            ))
        );
        assert_eq!(grant_refusal[0].source_span, Some(Default::default()));

        let service = declarations
            .service_declaration("pkg::Service", root, false)
            .unwrap();
        assert_eq!(service.identity().unwrap(), &service_identity);
        assert_eq!(
            service
                .requirement_identity("call", "pkg::Service")
                .unwrap(),
            &method_identity
        );
        let missing_method = service
            .requirement_identity("missing", "pkg::Service")
            .unwrap_err();
        assert_eq!(
            missing_method[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::RuntimePermissionDeclarationInvalid
            ))
        );
        let missing_service = declarations
            .service_declaration("pkg::Service", other, false)
            .unwrap_err();
        assert_eq!(
            missing_service[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::RuntimePermissionDeclarationInvalid
            ))
        );
    }

    #[test]
    fn runtime_declarations_resolve_process_exit_and_reject_duplicates() {
        let root = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let other = PackageKeyIdentity::from_digest([4; 32]).unwrap();
        let identity = RuntimeNominalIdentity {
            owner: RuntimeNominalOwner::ToolchainSource([0xab; 32]),
            path: "core::ProcessExit".to_owned(),
        };
        let exit_service = RuntimeServiceDeclaration {
            display_path: "core::ProcessExit".to_owned(),
            package: None,
            is_process_exit_service: true,
            identity: Ok(identity.clone()),
            requirements: vec![
                RuntimeServiceRequirementDeclaration {
                    callable: "exit".to_owned(),
                    identity: Ok(identity.clone()),
                },
                RuntimeServiceRequirementDeclaration {
                    callable: "exit".to_owned(),
                    identity: Ok(identity),
                },
            ],
        };
        let single = RuntimePermissionDeclarations {
            root_grants: Vec::new().into(),
            root_grant_packages: Vec::new().into(),
            services: vec![exit_service.clone()].into(),
        };
        let resolved = single
            .service_declaration("core::ProcessExit", other, true)
            .unwrap();
        let dup_method = resolved
            .requirement_identity("exit", "core::ProcessExit")
            .unwrap_err();
        assert_eq!(
            dup_method[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::RuntimePermissionDeclarationInvalid
            ))
        );

        let duplicated = RuntimePermissionDeclarations {
            root_grants: Vec::new().into(),
            root_grant_packages: Vec::new().into(),
            services: vec![exit_service.clone(), exit_service].into(),
        };
        let dup_service = duplicated
            .service_declaration("core::ProcessExit", root, true)
            .unwrap_err();
        assert_eq!(
            dup_service[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::RuntimePermissionDeclarationInvalid
            ))
        );
    }
}
