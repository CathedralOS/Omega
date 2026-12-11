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
use semantic_vocabulary::PackageKeyIdentity;
use source_admission::RetainedDeclaration;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_symbol_table::source_inputs::SourceMap;
use std::cmp::Ordering;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq, Eq)]
struct AdmittedSourceKey {
    source_ptr: usize,
    source_len: usize,
    bundle_package: PackageKeyIdentity,
    origin: u8,
    resolution_stratum: u8,
    package_identity: Option<PackageKeyIdentity>,
    path: PathBuf,
    package_root: PathBuf,
}

impl AdmittedSourceKey {
    #[allow(clippy::too_many_arguments)]
    fn cmp_borrowed(
        &self,
        source_ptr: usize,
        source_len: usize,
        bundle_package: PackageKeyIdentity,
        origin: u8,
        resolution_stratum: u8,
        package_identity: Option<PackageKeyIdentity>,
        path: &Path,
        package_root: &Path,
    ) -> Ordering {
        self.source_ptr
            .cmp(&source_ptr)
            .then_with(|| self.source_len.cmp(&source_len))
            .then_with(|| self.bundle_package.cmp(&bundle_package))
            .then_with(|| self.origin.cmp(&origin))
            .then_with(|| self.resolution_stratum.cmp(&resolution_stratum))
            .then_with(|| self.package_identity.cmp(&package_identity))
            .then_with(|| self.path.as_path().cmp(path))
            .then_with(|| self.package_root.as_path().cmp(package_root))
    }
}

const fn source_origin_tag(origin: SourceOrigin) -> u8 {
    match origin {
        SourceOrigin::User => 0,
        SourceOrigin::Toolchain => 1,
        SourceOrigin::ToolchainContract => 2,
        SourceOrigin::ToolchainLibrary => 3,
    }
}

const fn resolution_stratum_tag(stratum: SourceResolutionStratum) -> u8 {
    match stratum {
        SourceResolutionStratum::Base => 0,
        SourceResolutionStratum::CurrentActivationExtension => 1,
        SourceResolutionStratum::DependencyActivationExtension => 2,
    }
}

#[derive(Default)]
pub(super) struct VerifiedSourceTable {
    verified: Vec<(
        AdmittedSourceKey,
        (PathBuf, PathBuf, SourceResolutionStratum),
    )>,
}

impl PackageCompilationInputs {
    pub(crate) fn product_selection_source_seeds(
        &self,
        loaded_sources: Option<&SourceMap>,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let mut selected_index = None;
        let mut verified_sources = VerifiedSourceTable::default();
        let mut paths = Vec::new();
        let mut needed = Vec::new();
        for (scope, bundle) in self.dependency_build_handoff_instances() {
            if scope != DependencyPurpose::Product {
                continue;
            }
            self.admit_provider_activation(bundle)?;
            if bundle.native_declarations().is_empty() && bundle.provider_selections().is_empty() {
                continue;
            }
            let selected = selected_index.get_or_insert_with(|| {
                loaded_sources.map(|sources| {
                    let mut packages = Vec::new();
                    let mut selected_paths = Vec::new();
                    for file in sources.selected_files() {
                        if let Some(identity) = file.package_identity {
                            packages.push(identity);
                        }
                        selected_paths.push(file.path.as_path());
                    }
                    if !packages.is_sorted() {
                        packages.sort_unstable();
                    }
                    packages.dedup();
                    if !selected_paths.is_sorted() {
                        selected_paths.sort_unstable();
                    }
                    selected_paths.dedup();
                    (packages, selected_paths)
                })
            });
            let package_sliced = selected
                .as_ref()
                .is_some_and(|(packages, _)| packages.binary_search(&bundle.package()).is_ok());
            for declaration in bundle.native_declarations() {
                let source = self.admit_retained_product_source_indexed(
                    bundle,
                    declaration.requirement.source(),
                    &mut verified_sources,
                )?;
                if source.resolution_stratum == SourceResolutionStratum::Base {
                    let reached = !package_sliced
                        || declaration.dependency_alias.is_some()
                        || selected.as_ref().is_none_or(|(_, selected_paths)| {
                            selected_paths.binary_search(&source.path.as_path()).is_ok()
                        });
                    if reached {
                        paths.push(source.path);
                        if let Some(application) = &declaration.application {
                            needed.clear();
                            needed
                                .extend(application.declaration_spans().map(|span| span.source_id));
                            if needed.len() > 1 {
                                if !needed.is_sorted_by_key(|id| id.0) {
                                    needed.sort_unstable_by_key(|id| id.0);
                                }
                                needed.dedup();
                            }
                            for &source_id in &needed {
                                let file =
                                    application.sources.get(source_id).ok_or_else(|| {
                                        vec![Diagnostic::error(
                                            "internal compiler error: native application has a foreign source location",
                                        ).with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid)]
                                    })?;
                                let admitted_file = self.admit_retained_product_source_indexed(
                                    bundle,
                                    file,
                                    &mut verified_sources,
                                )?;
                                if admitted_file.resolution_stratum == SourceResolutionStratum::Base
                                {
                                    paths.push(admitted_file.path);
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
                let selected_paths = selected
                    .as_ref()
                    .map(|(_, selected_paths)| selected_paths.as_slice());
                defaults.reached_source_seeds_into(
                    self,
                    package_sliced,
                    selected_paths,
                    &mut verified_sources,
                    &mut needed,
                    &mut paths,
                )?;
            }
        }
        if paths.len() > 1 {
            if !paths.is_sorted() {
                paths.sort();
            }
            paths.dedup();
        }
        Ok(paths)
    }

    pub fn admitted_package_provider_selections(
        &self,
        purpose: DependencyPurpose,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        let mut selections = Vec::new();
        let mut verified_sources = VerifiedSourceTable::default();
        for (scope, bundle) in self.dependency_build_handoff_instances() {
            if scope != purpose {
                continue;
            }
            if let Some(defaults) =
                CompletedProviderDefaults::from_package(bundle).map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                    )]
                })?
            {
                selections.extend(defaults.admit_with_cache(self, &mut verified_sources)?);
            }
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
            Some(defaults) => {
                let mut verified_sources = VerifiedSourceTable::default();
                defaults.admit_with_cache(self, &mut verified_sources)
            }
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

    pub(super) fn admit_retained_product_declaration_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        anchor: &RetainedDeclaration,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<RetainedDeclaration, Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        };
        let source =
            self.admit_retained_product_source_indexed(bundle, anchor.source(), verified_sources)?;
        RetainedDeclaration::from_retained_parts(source, anchor.span(), anchor.kind())
            .map_err(|reason| refuse(reason.into()))
    }

    pub(super) fn admit_retained_product_application_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<RetainedProductApplication, Vec<Diagnostic>> {
        let mut needed = application
            .declaration_spans()
            .map(|span| span.source_id)
            .collect::<Vec<_>>();
        if needed.is_empty() {
            return Ok(application.clone());
        }
        if needed.len() > 1 {
            if !needed.is_sorted_by_key(|id| id.0) {
                needed.sort_unstable_by_key(|id| id.0);
            }
            needed.dedup();
        }
        let mut admitted = application.clone();
        let files = application
            .sources
            .files()
            .map(|file| {
                if needed
                    .binary_search_by_key(&file.source_id.0, |id| id.0)
                    .is_ok()
                {
                    self.admit_retained_product_source_indexed(bundle, file, verified_sources)
                } else {
                    Ok(file.clone())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        admitted.sources = std::sync::Arc::new(SourceMap::from_files(files));
        Ok(admitted)
    }

    pub(super) fn admit_retained_product_source_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        original: &source_admission::SourceFile,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<source_admission::SourceFile, Vec<Diagnostic>> {
        let bundle_package = bundle.package();
        let origin = source_origin_tag(original.origin);
        let resolution_stratum = resolution_stratum_tag(original.resolution_stratum);
        let source_ptr = original.source.as_ptr() as usize;
        let source_len = original.source.len();
        let insert_index = match verified_sources.verified.binary_search_by(|(existing, _)| {
            existing.cmp_borrowed(
                source_ptr,
                source_len,
                bundle_package,
                origin,
                resolution_stratum,
                original.package_identity,
                original.path.as_path(),
                original.package_root.as_path(),
            )
        }) {
            Ok(existing_index) => {
                let (path, package_root, admitted_stratum) =
                    &verified_sources.verified[existing_index].1;
                return Ok(source_admission::SourceFile {
                    source_id: original.source_id,
                    path: path.clone(),
                    package_root: package_root.clone(),
                    package_identity: original.package_identity,
                    dependency_scope: original.dependency_scope,
                    origin: original.origin,
                    resolution_stratum: *admitted_stratum,
                    source: std::sync::Arc::clone(&original.source),
                });
            }
            Err(insert_index) => insert_index,
        };
        let admitted = self.admit_retained_product_source(bundle, original)?;
        let key = AdmittedSourceKey {
            source_ptr,
            source_len,
            bundle_package,
            origin,
            resolution_stratum,
            package_identity: original.package_identity,
            path: original.path.clone(),
            package_root: original.package_root.clone(),
        };
        verified_sources.verified.insert(
            insert_index,
            (
                key,
                (
                    admitted.path.clone(),
                    admitted.package_root.clone(),
                    admitted.resolution_stratum,
                ),
            ),
        );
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
        let relative = original
            .path
            .strip_prefix(&original.package_root)
            .map_err(|_| refuse("provider source is outside its package root".into()))?;
        let (path, package_root) = if original.origin == SourceOrigin::Toolchain {
            let core = crate::source::source_imports::bundled_core_root()?;
            if !original.path.starts_with(core) {
                return Err(refuse(
                    "provider anchor is outside the core toolchain".into(),
                ));
            }
            (original.path.clone(), original.package_root.clone())
        } else {
            let owner = original.package_identity.ok_or_else(|| {
                refuse("provider declaration has no immutable supplying package".into())
            })?;
            let root = self.package_root(owner).ok_or_else(|| refuse(
                "internal compiler error: saved provider declaration belongs to a package outside the accepted dependency set".into(),
            ))?;
            (root.join(relative), root.to_path_buf())
        };
        let mut source = source_admission::SourceFile {
            source_id: original.source_id,
            path,
            package_root,
            package_identity: original.package_identity,
            dependency_scope: original.dependency_scope,
            origin: original.origin,
            resolution_stratum: original.resolution_stratum,
            source: std::sync::Arc::clone(&original.source),
        };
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
