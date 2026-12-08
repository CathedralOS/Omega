// Source-seed discovery and declaration admission for dependency-owned Product
// provider selections (`product_selection_source_seeds`,
// `admitted_package_provider_selections`, `admit_retained_product_declaration`).
// Authenticates each retained base or generated source file against the
// receiving compilation's immutable `SourceFileSystem` or supplying
// `PackageBuildHandoff` before providing its declarations to Product preparation.

use super::provider_defaults::CompletedProviderDefaults;
use super::{PackageBuildHandoff, PackageCompilationInputs};
use crate::build_declarations::DependencyPurpose;
use diagnostics::Diagnostic;
use retained_product_selections::{RetainedProductApplication, RetainedProviderSelection};
use source_admission::RetainedDeclaration;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_symbol_table::source_inputs::SourceMap;
use std::path::PathBuf;

impl PackageCompilationInputs {
    pub(crate) fn product_selection_source_seeds(
        &self,
        loaded_sources: Option<&SourceMap>,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let mut paths = Vec::new();
        for (scope, bundle) in self.dependency_build_handoff_instances() {
            if scope != DependencyPurpose::Product {
                continue;
            }
            self.admit_provider_activation(bundle)?;
            let package_sliced = loaded_sources.is_some_and(|sources| {
                sources
                    .selected_files()
                    .any(|file| file.package_identity == Some(bundle.package()))
            });
            for declaration in bundle.native_declarations() {
                let anchor =
                    self.admit_retained_product_declaration(bundle, &declaration.requirement)?;
                if anchor.source().resolution_stratum == SourceResolutionStratum::Base {
                    let reached = !package_sliced
                        || declaration.dependency_alias.is_some()
                        || loaded_sources.is_none_or(|sources| {
                            sources
                                .selected_files()
                                .any(|file| file.path == anchor.source().path)
                        });
                    if reached {
                        paths.push(anchor.source().path.clone());
                        if let Some(application) = &declaration.application {
                            let application =
                                self.admit_retained_product_application(bundle, application)?;
                            for span in application.declaration_spans() {
                                let file =
                                    application.sources.get(span.source_id).ok_or_else(|| {
                                        vec![Diagnostic::error(
                                            "internal compiler error: native application has a foreign source location",
                                        ).with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid)]
                                    })?;
                                if file.resolution_stratum == SourceResolutionStratum::Base {
                                    paths.push(file.path.clone());
                                }
                            }
                        }
                    }
                }
            }
            if let Some(defaults) =
                CompletedProviderDefaults::from_package(bundle).map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                    )]
                })?
            {
                paths.extend(defaults.reached_source_seeds(self, loaded_sources)?);
            }
        }
        paths.sort();
        paths.dedup();
        Ok(paths)
    }

    pub fn admitted_package_provider_selections(
        &self,
        purpose: DependencyPurpose,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        let mut selections = Vec::new();
        for (scope, bundle) in self.dependency_build_handoff_instances() {
            if scope != purpose {
                continue;
            }
            selections.extend(self.admitted_provider_defaults(bundle)?);
        }
        Ok(selections)
    }

    pub(crate) fn admitted_provider_defaults(
        &self,
        bundle: &PackageBuildHandoff,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        match CompletedProviderDefaults::from_package(bundle).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        })? {
            Some(defaults) => defaults.admit(self),
            None => Ok(Vec::new()),
        }
    }

    pub(super) fn admit_provider_activation(
        &self,
        bundle: &PackageBuildHandoff,
    ) -> Result<(), Vec<Diagnostic>> {
        let Some(first) = bundle.provider_selections().first() else {
            return Ok(());
        };
        let source = first.origin.activation().source();
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        };
        let relative = source
            .path
            .strip_prefix(&source.package_root)
            .map_err(|_| {
                refuse("package provider activation is outside its original source root".into())
            })?;
        let root = self.package_root(bundle.package()).ok_or_else(|| {
            refuse(
                "internal compiler error: package provider has no configured source supplier"
                    .into(),
            )
        })?;
        if source.package_identity != Some(bundle.package())
            || bundle.selection_observation().is_none()
        {
            return Err(refuse(
                "package provider activation lost its original package or evaluation observation"
                    .into(),
            ));
        }
        let current = self
            .source_filesystem()
            .read_to_string(&root.join(relative))
            .map_err(|error| {
                refuse(format!(
                    "cannot admit original package provider activation: {error}"
                ))
            })?;
        if current != source.source {
            return Err(refuse(
                "package provider activation differs from its immutable source supplier".into(),
            ));
        }
        Ok(())
    }

    pub(crate) fn admit_retained_product_declaration(
        &self,
        bundle: &PackageBuildHandoff,
        anchor: &RetainedDeclaration,
    ) -> Result<RetainedDeclaration, Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        };
        let source = self.admit_retained_product_source(bundle, anchor.source())?;
        RetainedDeclaration::from_retained_parts(source, anchor.span(), anchor.kind())
            .map_err(|reason| refuse(reason.into()))
    }

    pub(super) fn admit_retained_product_application(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
    ) -> Result<RetainedProductApplication, Vec<Diagnostic>> {
        let mut admitted = application.clone();
        let mut needed = application
            .declaration_spans()
            .map(|span| span.source_id)
            .collect::<Vec<_>>();
        needed.sort_unstable_by_key(|id| id.0);
        needed.dedup();
        let files = application
            .sources
            .files()
            .map(|file| {
                if needed
                    .binary_search_by_key(&file.source_id.0, |id| id.0)
                    .is_ok()
                {
                    self.admit_retained_product_source(bundle, file)
                } else {
                    Ok(file.clone())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        admitted.sources = std::sync::Arc::new(SourceMap::from_files(files));
        Ok(admitted)
    }

    pub(super) fn admit_retained_product_source(
        &self,
        bundle: &PackageBuildHandoff,
        original: &source_admission::SourceFile,
    ) -> Result<source_admission::SourceFile, Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        };
        let mut source = original.clone();
        let relative = source
            .path
            .strip_prefix(&source.package_root)
            .map_err(|_| refuse("provider source is outside its package root".into()))?
            .to_path_buf();
        if source.origin == SourceOrigin::Toolchain {
            let core = crate::source::source_imports::bundled_core_root()?;
            if !source.path.starts_with(core) {
                return Err(refuse(
                    "provider anchor is outside the core toolchain".into(),
                ));
            }
        } else {
            let owner = source.package_identity.ok_or_else(|| {
                refuse("provider declaration has no immutable supplying package".into())
            })?;
            let root = self.package_root(owner).ok_or_else(|| refuse(
                "internal compiler error: saved provider declaration belongs to a package outside the accepted dependency set".into(),
            ))?;
            source.path = root.join(&relative);
            source.package_root = root.to_path_buf();
        }
        match source.resolution_stratum {
            SourceResolutionStratum::Base => {
                let current = self
                    .source_filesystem()
                    .read_to_string(&source.path)
                    .map_err(|error| {
                        refuse(format!(
                            "cannot load provider source {}: {error}",
                            source.path.display()
                        ))
                    })?;
                if current != source.source {
                    return Err(refuse(
                        "retained provider source differs from immutable supplier custody".into(),
                    ));
                }
            }
            SourceResolutionStratum::CurrentActivationExtension
            | SourceResolutionStratum::DependencyActivationExtension => {
                let owner = source.package_identity.ok_or_else(|| {
                    refuse("generated provider source has no supplying package".into())
                })?;
                let supplying_bundle = if owner == bundle.package() {
                    bundle
                } else {
                    self.dependency_build_handoff_instances()
                        .find(|(scope, supplied)| *scope == DependencyPurpose::Product && supplied.package() == owner)
                        .map(|(_, supplied)| supplied)
                        .ok_or_else(|| refuse("generated provider source has no Build handoff for its supplying package and purpose".into()))?
                };
                let relative = source
                    .path
                    .strip_prefix(
                        source
                            .package_root
                            .join(source_admission::GENERATED_SOURCE_DIRECTORY),
                    )
                    .map_err(|_| {
                        refuse(
                            "generated provider source is outside its generated namespace".into(),
                        )
                    })?
                    .to_path_buf();
                let generated = supplying_bundle
                    .generated_source(&[relative])
                    .map_err(|reason| refuse(reason.into()))?
                    .ok_or_else(|| {
                        refuse(
                            "generated provider declaration has no matching Build source handoff"
                                .into(),
                        )
                    })?;
                if generated.bytes() != source.source.as_bytes() {
                    return Err(refuse(
                        "generated provider declaration does not match its Build source handoff"
                            .into(),
                    ));
                }
                source.resolution_stratum = SourceResolutionStratum::DependencyActivationExtension;
            }
        }
        Ok(source)
    }
}
