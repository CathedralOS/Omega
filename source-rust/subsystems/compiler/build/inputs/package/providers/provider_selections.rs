// Discovers source seeds and admits retained Product declarations and provider selections against immutable `SourceFileSystem` and Build handoff custody.

use crate::build_declarations::DependencyPurpose;
use crate::package::provider_defaults::CompletedProviderDefaults;
use crate::package::{PackageBuildHandoff, PackageCompilationInputs, SelectedPaths};
use diagnostics::Diagnostic;
use retained_product_selections::{RetainedProductApplication, RetainedProviderSelection};
use semantic_vocabulary::PackageKeyIdentity;
use source_admission::RetainedDeclaration;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_symbol_table::source_inputs::SourceMap;
use std::path::{Path, PathBuf};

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AdmittedSourceKeyHeader {
    source_ptr: usize, // Pointer to the `Arc<str>` buffer; identifies exact in-memory text without re-hashing bytes.
    source_len: usize, // Byte length paired with `source_ptr` so sub-slices or empty buffers never alias.
    bundle_package: PackageKeyIdentity,
    origin: u8,
    resolution_stratum: u8,
    package_identity: Option<PackageKeyIdentity>,
}

impl AdmittedSourceKeyHeader {
    fn hash_u64(&self) -> u64 {
        const MIX: u64 = 0x517c_c1b7_2722_0a95;
        let bundle = self.bundle_package.digest();
        let bundle_word = u64::from_le_bytes([
            bundle[0], bundle[1], bundle[2], bundle[3], bundle[4], bundle[5], bundle[6], bundle[7],
        ]);
        let package_word = match self.package_identity {
            Some(identity) => {
                let bytes = identity.digest();
                u64::from_le_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
                ])
            }
            None => 0,
        };
        let tags = ((self.origin as u64) << 8) | (self.resolution_stratum as u64);
        let mut hash = (self.source_ptr as u64).wrapping_mul(MIX);
        hash = (hash ^ (self.source_len as u64)).wrapping_mul(MIX);
        hash = (hash ^ bundle_word).wrapping_mul(MIX);
        hash = (hash ^ package_word).wrapping_mul(MIX);
        hash = (hash ^ tags).wrapping_mul(MIX);
        hash ^ (hash >> 32)
    }
}

#[derive(Clone, Copy)]
struct AdmittedSourceKeyRef<'a> {
    header: AdmittedSourceKeyHeader,
    path: &'a Path,
    package_root: &'a Path,
}

impl<'a> AdmittedSourceKeyRef<'a> {
    fn from_source(
        bundle_package: PackageKeyIdentity,
        original: &'a source_admission::SourceFile,
    ) -> Self {
        Self {
            header: AdmittedSourceKeyHeader {
                source_ptr: original.source.as_ptr() as usize,
                source_len: original.source.len(),
                bundle_package,
                origin: source_origin_tag(original.origin),
                resolution_stratum: resolution_stratum_tag(original.resolution_stratum),
                package_identity: original.package_identity,
            },
            path: &original.path,
            package_root: &original.package_root,
        }
    }
}

struct VerifiedSourceEntry {
    header: AdmittedSourceKeyHeader,
    header_hash: u64,
    // Retain separate lookup paths only when admission re-rooted them onto the receiving package root.
    original_path: Option<Box<Path>>,
    original_package_root: Option<Box<Path>>,
    admitted_path: Box<Path>,
    admitted_package_root: Box<Path>,
    admitted_stratum: SourceResolutionStratum,
}

const VERIFIED_ACTIVATION_BIT: u8 = 1;
const VERIFIED_HANDOFF_CUSTODY_BIT: u8 = 2;

impl VerifiedSourceEntry {
    fn matches_key(&self, header_hash: u64, key: &AdmittedSourceKeyRef<'_>) -> bool {
        self.header_hash == header_hash
            && self.header == key.header
            && self.original_path.as_deref().unwrap_or(&self.admitted_path) == key.path
            && self
                .original_package_root
                .as_deref()
                .unwrap_or(&self.admitted_package_root)
                == key.package_root
    }

    fn is_identity_for(&self, original: &source_admission::SourceFile) -> bool {
        self.original_path.is_none()
            && self.original_package_root.is_none()
            && self.admitted_stratum == original.resolution_stratum
    }
}

#[derive(Default)]
pub(crate) struct VerifiedSourceTable {
    // Open-addressed power-of-2 index table storing `entry_index + 1` (0 = empty).
    // Indexing append-only `entries` keeps returned indices stable across growth
    // without B-tree node allocations or per-header bucket chains.
    slots: Vec<usize>,
    entries: Vec<VerifiedSourceEntry>,
    // Sorted `(package, flags)` table tracking verified provider activations
    // (bit 1) and full handoff custody sweeps (bit 2) during this table's lifetime.
    verified_activations: Vec<(PackageKeyIdentity, u8)>,
}

impl VerifiedSourceTable {
    fn grow_slots(&mut self) {
        let new_capacity = if self.slots.is_empty() {
            8
        } else {
            self.slots.len() * 2
        };
        let mut new_slots = vec![0usize; new_capacity];
        let mask = new_capacity - 1;
        for &encoded in &self.slots {
            if encoded == 0 {
                continue;
            }
            let entry_index = encoded - 1;
            let mut slot = (self.entries[entry_index].header_hash as usize) & mask;
            while new_slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = encoded;
        }
        self.slots = new_slots;
    }

    fn lookup(&self, key: &AdmittedSourceKeyRef<'_>) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        let header_hash = key.header.hash_u64();
        let mask = self.slots.len() - 1;
        let mut slot = (header_hash as usize) & mask;
        loop {
            let encoded = self.slots[slot];
            if encoded == 0 {
                return None;
            }
            let entry_index = encoded - 1;
            if self.entries[entry_index].matches_key(header_hash, key) {
                return Some(entry_index);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(
        &mut self,
        key: AdmittedSourceKeyRef<'_>,
        admitted_path: PathBuf,
        admitted_package_root: PathBuf,
        admitted_stratum: SourceResolutionStratum,
    ) -> usize {
        let entry_index = self.entries.len();
        if self.slots.is_empty() || (entry_index + 1) * 2 > self.slots.len() {
            self.grow_slots();
        }
        let header_hash = key.header.hash_u64();
        let mask = self.slots.len() - 1;
        let mut slot = (header_hash as usize) & mask;
        loop {
            let encoded = self.slots[slot];
            if encoded == 0 || self.entries[encoded - 1].matches_key(header_hash, &key) {
                self.slots[slot] = entry_index + 1;
                break;
            }
            slot = (slot + 1) & mask;
        }
        self.entries.push(VerifiedSourceEntry {
            header: key.header,
            header_hash,
            original_path: (key.path != admitted_path).then(|| Box::from(key.path)),
            original_package_root: (key.package_root != admitted_package_root)
                .then(|| Box::from(key.package_root)),
            admitted_path: admitted_path.into_boxed_path(),
            admitted_package_root: admitted_package_root.into_boxed_path(),
            admitted_stratum,
        });
        entry_index
    }

    fn collect_seed_paths(&self, mut indices: Vec<usize>) -> Vec<PathBuf> {
        // Sort and deduplicate by admitted path, including aliases across slots.
        if indices.len() > 1 {
            if !indices.is_sorted_by_key(|&entry_index| self.admitted_path(entry_index)) {
                indices.sort_unstable_by_key(|&entry_index| self.admitted_path(entry_index));
            }
            indices.dedup_by_key(|entry_index| self.admitted_path(*entry_index));
        }
        indices
            .into_iter()
            .map(|entry_index| self.entries[entry_index].admitted_path.to_path_buf())
            .collect()
    }

    fn has_verified_flag(&self, package: PackageKeyIdentity, flag: u8) -> bool {
        self.verified_activations
            .binary_search_by_key(&package, |(existing, _)| *existing)
            .ok()
            .is_some_and(|slot| self.verified_activations[slot].1 & flag != 0)
    }

    fn record_verified_flag(&mut self, package: PackageKeyIdentity, flag: u8) {
        match self
            .verified_activations
            .binary_search_by_key(&package, |(existing, _)| *existing)
        {
            Ok(slot) => self.verified_activations[slot].1 |= flag,
            Err(slot) => {
                self.verified_activations.push((package, flag));
                if slot + 1 < self.verified_activations.len() {
                    self.verified_activations[slot..].rotate_right(1);
                }
            }
        }
    }

    pub(in crate::package) fn has_verified_activation(&self, package: PackageKeyIdentity) -> bool {
        self.has_verified_flag(package, VERIFIED_ACTIVATION_BIT)
    }

    pub(in crate::package) fn record_verified_activation(&mut self, package: PackageKeyIdentity) {
        self.record_verified_flag(package, VERIFIED_ACTIVATION_BIT);
    }

    pub(in crate::package) fn has_verified_handoff_custody(
        &self,
        package: PackageKeyIdentity,
    ) -> bool {
        self.has_verified_flag(package, VERIFIED_HANDOFF_CUSTODY_BIT)
    }

    pub(in crate::package) fn record_verified_handoff_custody(
        &mut self,
        package: PackageKeyIdentity,
    ) {
        self.record_verified_flag(package, VERIFIED_HANDOFF_CUSTODY_BIT);
    }

    pub(in crate::package) fn is_identity_entry(
        &self,
        entry_index: usize,
        original: &source_admission::SourceFile,
    ) -> bool {
        self.entries[entry_index].is_identity_for(original)
    }

    pub(in crate::package) fn admitted_path(&self, entry_index: usize) -> &Path {
        &self.entries[entry_index].admitted_path
    }

    pub(in crate::package) fn admitted_stratum(
        &self,
        entry_index: usize,
    ) -> SourceResolutionStratum {
        self.entries[entry_index].admitted_stratum
    }

    fn build_source_file(
        &self,
        entry_index: usize,
        original: &source_admission::SourceFile,
    ) -> source_admission::SourceFile {
        let entry = &self.entries[entry_index];
        source_admission::SourceFile {
            source_id: original.source_id,
            path: entry.admitted_path.clone(),
            package_root: entry.admitted_package_root.clone(),
            package_identity: original.package_identity,
            dependency_scope: original.dependency_scope,
            origin: original.origin,
            resolution_stratum: entry.admitted_stratum,
            source: std::sync::Arc::clone(&original.source),
        }
    }
}

impl PackageCompilationInputs {
    #[cfg(test)]
    pub(crate) fn product_selection_source_seeds(
        &self,
        loaded_sources: Option<&SourceMap>,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let mut verified_sources = VerifiedSourceTable::default();
        self.product_selection_source_seeds_in_filesystem(
            loaded_sources,
            self.source_filesystem(),
            &mut verified_sources,
        )
    }

    pub(crate) fn product_selection_source_seeds_in_filesystem(
        &self,
        loaded_sources: Option<&SourceMap>,
        toolchain_filesystem: &build_consent::source_acquisition::capture::SourceFileSystem,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let mut selected_index: Option<Option<(Vec<PackageKeyIdentity>, SelectedPaths<'_>)>> = None;
        let mut seed_indices = Vec::new();
        let mut needed_sources = Vec::new();
        for (scope, bundle) in self.dependency_build_handoff_instances() {
            if scope != DependencyPurpose::Product {
                continue;
            }
            if !bundle.provider_selections().is_empty()
                && !verified_sources.has_verified_activation(bundle.package())
            {
                self.admit_provider_activation(bundle)?;
                verified_sources.record_verified_activation(bundle.package());
            }
            if bundle.native_declarations().is_empty() && bundle.provider_selections().is_empty() {
                continue;
            }
            let selected = selected_index.get_or_insert_with(|| {
                loaded_sources.map(|sources| {
                    let selected_files = sources.selected_files();
                    let capacity = selected_files.size_hint().0;
                    let mut selected_packages = Vec::with_capacity(capacity);
                    let mut selected_paths = Vec::with_capacity(capacity);
                    for file in selected_files {
                        if let Some(identity) = file.package_identity {
                            selected_packages.push(identity);
                        }
                        selected_paths.push(file.path.as_ref());
                    }
                    if selected_packages.len() > 1 {
                        if !selected_packages.is_sorted() {
                            selected_packages.sort_unstable();
                        }
                        selected_packages.dedup();
                    }
                    (selected_packages, SelectedPaths::new(selected_paths))
                })
            });
            let package_sliced = selected.as_ref().is_some_and(|(selected_packages, _)| {
                crate::package::lookup_sorted(selected_packages, &bundle.package()).is_some()
            });
            let custody_verified = verified_sources.has_verified_handoff_custody(bundle.package());
            for declaration in bundle.native_declarations() {
                let entry_index = self.admit_retained_product_source_entry_index_in(
                    bundle,
                    declaration.requirement.source(),
                    toolchain_filesystem,
                    verified_sources,
                )?;
                if verified_sources.admitted_stratum(entry_index) == SourceResolutionStratum::Base {
                    let admitted_path = verified_sources.admitted_path(entry_index);
                    let reached = !package_sliced
                        || declaration.dependency_alias.is_some()
                        || selected.as_ref().is_none_or(|(_, selected_paths)| {
                            selected_paths.contains(admitted_path)
                        });
                    if reached {
                        seed_indices.push(entry_index);
                        if let Some(application) = &declaration.application {
                            needed_sources.clear();
                            needed_sources
                                .extend(application.declaration_spans().map(|span| span.source_id));
                            if needed_sources.len() > 1 {
                                if !needed_sources.is_sorted_by_key(|source_id| source_id.0) {
                                    needed_sources.sort_unstable_by_key(|source_id| source_id.0);
                                }
                                needed_sources.dedup();
                            }
                            for &source_id in &needed_sources {
                                let file =
                                    application.sources.get(source_id).ok_or_else(|| {
                                        vec![Diagnostic::error(
                                            "internal compiler error: native application has a foreign source location",
                                        ).with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid)]
                                    })?;
                                let application_entry_index = self
                                    .admit_retained_product_source_entry_index_in(
                                        bundle,
                                        file,
                                        toolchain_filesystem,
                                        verified_sources,
                                    )?;
                                if verified_sources.admitted_stratum(application_entry_index)
                                    == SourceResolutionStratum::Base
                                {
                                    seed_indices.push(application_entry_index);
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
                let selected_paths = selected.as_ref().map(|(_, selected_paths)| selected_paths);
                defaults.reached_source_seeds_into(
                    super::provider_defaults::ReachedSourceSeedContext {
                        inputs: self,
                        toolchain_filesystem,
                        package_sliced,
                        selected_paths,
                        custody_verified,
                    },
                    verified_sources,
                    &mut needed_sources,
                    &mut seed_indices,
                )?;
            }
            verified_sources.record_verified_handoff_custody(bundle.package());
        }
        Ok(verified_sources.collect_seed_paths(seed_indices))
    }

    pub fn admitted_package_provider_selections(
        &self,
        purpose: DependencyPurpose,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        let mut verified_sources = VerifiedSourceTable::default();
        self.admitted_package_provider_selections_with_table(purpose, &mut verified_sources)
    }

    pub(in crate::package) fn admitted_package_provider_selections_with_table(
        &self,
        purpose: DependencyPurpose,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        let mut selections = Vec::new();
        let matching_bundles: Vec<_> = self
            .dependency_build_handoff_instances()
            .filter(|(scope, _)| *scope == purpose)
            .map(|(_, bundle)| bundle)
            .collect();
        for bundle in &matching_bundles {
            if let Some(defaults) =
                CompletedProviderDefaults::from_package(bundle).map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                    )]
                })?
            {
                let peer_targets: Vec<&str> = matching_bundles
                    .iter()
                    .filter(|other| other.package() == bundle.package())
                    .map(|other| other.target().target_name())
                    .collect();
                selections.extend(defaults.admit_with_cache_for_targets(
                    self,
                    verified_sources,
                    &peer_targets,
                )?);
            }
        }
        Ok(selections)
    }

    pub(crate) fn admitted_provider_defaults(
        &self,
        bundle: &PackageBuildHandoff,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        let Some(defaults) = CompletedProviderDefaults::from_package(bundle).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        })?
        else {
            return Ok(Vec::new());
        };
        let mut verified_sources = VerifiedSourceTable::default();
        defaults.admit_with_cache(self, &mut verified_sources)
    }

    pub(in crate::package) fn admit_provider_activation(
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
        let matches = self
            .source_filesystem()
            .check_file_bytes(&root.join(relative), source.source.as_bytes())
            .map_err(|error| {
                refuse(format!(
                    "cannot admit original package provider activation: {error}"
                ))
            })?;
        if !matches {
            return Err(refuse(
                "package provider activation differs from its immutable source supplier".into(),
            ));
        }
        Ok(())
    }

    pub(in crate::package) fn admit_retained_product_declaration_indexed(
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
        let entry_index = self.admit_retained_product_source_entry_index_in(
            bundle,
            anchor.source(),
            self.source_filesystem(),
            verified_sources,
        )?;
        if verified_sources.is_identity_entry(entry_index, anchor.source()) {
            return Ok(anchor.clone());
        }
        let source = verified_sources.build_source_file(entry_index, anchor.source());
        RetainedDeclaration::from_retained_parts(source, anchor.span(), anchor.kind())
            .map_err(|reason| refuse(reason.into()))
    }

    pub(in crate::package) fn verify_retained_product_application_identity(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
        verified_sources: &mut VerifiedSourceTable,
        needed_sources: &mut Vec<source_text::SourceId>,
    ) -> Result<bool, Vec<Diagnostic>> {
        needed_sources.clear();
        needed_sources.extend(application.declaration_spans().map(|span| span.source_id));
        if needed_sources.is_empty() {
            return Ok(true);
        }
        if needed_sources.len() > 1 {
            if !needed_sources.is_sorted_by_key(|source_id| source_id.0) {
                needed_sources.sort_unstable_by_key(|source_id| source_id.0);
            }
            needed_sources.dedup();
        }
        let mut all_identity = true;
        for &source_id in needed_sources.iter() {
            let file =
                application.sources.get(source_id).ok_or_else(|| {
                    vec![Diagnostic::error(
                    "internal compiler error: native application has a foreign source location",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid)]
                })?;
            let entry_index = self.admit_retained_product_source_entry_index_in(
                bundle,
                file,
                self.source_filesystem(),
                verified_sources,
            )?;
            all_identity &= verified_sources.is_identity_entry(entry_index, file);
        }
        Ok(all_identity)
    }

    pub(in crate::package) fn admit_retained_product_application_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<RetainedProductApplication, Vec<Diagnostic>> {
        let mut needed_sources = Vec::new();
        if self.verify_retained_product_application_identity(
            bundle,
            application,
            verified_sources,
            &mut needed_sources,
        )? {
            return Ok(application.clone());
        }
        let files = application
            .sources
            .files()
            .map(|file| {
                if crate::package::lookup_sorted_by(&needed_sources, |source_id| {
                    source_id.0.cmp(&file.source_id.0)
                })
                .is_some()
                {
                    self.admit_retained_product_source_indexed(bundle, file, verified_sources)
                } else {
                    Ok(file.clone())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut admitted = application.clone();
        admitted.sources = std::sync::Arc::new(SourceMap::from_files(files));
        Ok(admitted)
    }

    pub(in crate::package) fn verify_retained_product_declaration_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        anchor: &RetainedDeclaration,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<usize, Vec<Diagnostic>> {
        self.admit_retained_product_source_entry_index_in(
            bundle,
            anchor.source(),
            self.source_filesystem(),
            verified_sources,
        )
    }

    pub(in crate::package) fn verify_retained_product_application_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
        verified_sources: &mut VerifiedSourceTable,
        needed_sources: &mut Vec<source_text::SourceId>,
    ) -> Result<(), Vec<Diagnostic>> {
        let _ = self.verify_retained_product_application_identity(
            bundle,
            application,
            verified_sources,
            needed_sources,
        )?;
        Ok(())
    }

    pub(in crate::package) fn admit_retained_product_source_entry_index_in(
        &self,
        bundle: &PackageBuildHandoff,
        original: &source_admission::SourceFile,
        toolchain_filesystem: &build_consent::source_acquisition::capture::SourceFileSystem,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<usize, Vec<Diagnostic>> {
        let key = AdmittedSourceKeyRef::from_source(bundle.package(), original);
        if let Some(entry_index) = verified_sources.lookup(&key) {
            return Ok(entry_index);
        }
        let (path, package_root, stratum) =
            self.admit_retained_product_source_parts(bundle, original, toolchain_filesystem)?;
        Ok(verified_sources.insert(key, path, package_root, stratum))
    }

    pub(in crate::package) fn admit_retained_product_source_indexed(
        &self,
        bundle: &PackageBuildHandoff,
        original: &source_admission::SourceFile,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<source_admission::SourceFile, Vec<Diagnostic>> {
        let entry_index = self.admit_retained_product_source_entry_index_in(
            bundle,
            original,
            self.source_filesystem(),
            verified_sources,
        )?;
        Ok(verified_sources.build_source_file(entry_index, original))
    }

    fn admit_retained_product_source_parts(
        &self,
        bundle: &PackageBuildHandoff,
        original: &source_admission::SourceFile,
        toolchain_filesystem: &build_consent::source_acquisition::capture::SourceFileSystem,
    ) -> Result<(PathBuf, PathBuf, SourceResolutionStratum), Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        };
        let relative_path = original
            .path
            .strip_prefix(&original.package_root)
            .map_err(|_| refuse("provider source is outside its package root".into()))?;
        let (admitted_path, admitted_package_root) = if original.origin == SourceOrigin::Toolchain {
            let core_root = crate::source::source_imports::bundled_core_root()?;
            if !original.path.starts_with(core_root) {
                return Err(refuse(
                    "provider anchor is outside the core toolchain".into(),
                ));
            }
            (
                original.path.to_path_buf(),
                original.package_root.to_path_buf(),
            )
        } else {
            let owner = original.package_identity.ok_or_else(|| {
                refuse("provider declaration has no immutable supplying package".into())
            })?;
            let package_root = self.package_root(owner).ok_or_else(|| refuse(
                "internal compiler error: saved provider declaration belongs to a package outside the accepted dependency set".into(),
            ))?;
            (package_root.join(relative_path), package_root.to_path_buf())
        };
        let admitted_stratum = match original.resolution_stratum {
            SourceResolutionStratum::Base => {
                let verification_fs = if original.origin == SourceOrigin::Toolchain {
                    toolchain_filesystem
                } else {
                    self.source_filesystem()
                };
                let matches = verification_fs
                    .check_file_bytes(&admitted_path, original.source.as_bytes())
                    .map_err(|error| {
                        refuse(format!(
                            "cannot load provider source {}: {error}",
                            admitted_path.display()
                        ))
                    })?;
                if !matches {
                    return Err(refuse(
                        "retained provider source differs from immutable supplier custody".into(),
                    ));
                }
                SourceResolutionStratum::Base
            }
            SourceResolutionStratum::CurrentActivationExtension
            | SourceResolutionStratum::DependencyActivationExtension => {
                let owner = original.package_identity.ok_or_else(|| {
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
                let generated_relative = relative_path
                    .strip_prefix(source_admission::GENERATED_SOURCE_DIRECTORY)
                    .map_err(|_| {
                        refuse(
                            "generated provider source is outside its generated namespace".into(),
                        )
                    })?
                    .to_path_buf();
                let generated = supplying_bundle
                    .generated_source(&[generated_relative])
                    .map_err(|reason| refuse(reason.into()))?
                    .ok_or_else(|| {
                        refuse(
                            "generated provider declaration has no matching Build source handoff"
                                .into(),
                        )
                    })?;
                if generated.bytes() != original.source.as_bytes() {
                    return Err(refuse(
                        "generated provider declaration does not match its Build source handoff"
                            .into(),
                    ));
                }
                SourceResolutionStratum::DependencyActivationExtension
            }
        };
        Ok((admitted_path, admitted_package_root, admitted_stratum))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build_declarations::DependencyPurpose;
    use crate::{
        BuildDeclarationKind, PackageDependencyBinding, PackageSourceBinding,
        PackageSourceConsumptionCommitment,
    };
    use retained_product_selections::RetainedProviderSubject;
    use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};
    use source_admission::SourceFile;
    use source_declarations::declaration_selection::BuildSelectionOrigin;
    use source_provenance::DependencyScope;
    use source_text::{SourceId, Span};
    use std::sync::Arc;
    use symbols::SymbolKind;

    fn make_source_file(
        source_id: usize,
        package_root: &Path,
        path: &Path,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        source: Arc<str>,
    ) -> SourceFile {
        SourceFile {
            source_id: SourceId(source_id),
            path: Box::from(path),
            package_root: Box::from(package_root),
            package_identity,
            dependency_scope: DependencyScope::Product,
            origin,
            resolution_stratum,
            source,
        }
    }

    #[test]
    fn verified_source_table_reuses_entries_and_distinguishes_all_key_fields() {
        let package_alpha = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let package_beta = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let shared_text: Arc<str> = Arc::from("machine entry() {}");
        let distinct_text: Arc<str> = Arc::from("machine entry() {}");
        let original_root = PathBuf::from("/original/dep");
        let original_path = original_root.join("alpha.omg");
        let admitted_root = PathBuf::from("/admitted/dep");
        let admitted_path = admitted_root.join("alpha.omg");

        let base_source = make_source_file(
            0,
            &original_root,
            &original_path,
            Some(package_alpha),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            Arc::clone(&shared_text),
        );
        let same_path_source = make_source_file(
            1,
            &admitted_root,
            &admitted_path,
            Some(package_beta),
            SourceOrigin::ToolchainLibrary,
            SourceResolutionStratum::CurrentActivationExtension,
            Arc::clone(&shared_text),
        );

        let mut verified_sources = VerifiedSourceTable::default();

        let key_second = AdmittedSourceKeyRef::from_source(package_beta, &same_path_source);
        let entry_second = verified_sources.insert(
            key_second,
            admitted_path.clone(),
            admitted_root.clone(),
            SourceResolutionStratum::DependencyActivationExtension,
        );
        assert!(
            verified_sources.entries[entry_second]
                .original_path
                .is_none()
        );
        assert!(
            verified_sources.entries[entry_second]
                .original_package_root
                .is_none()
        );

        let key_first = AdmittedSourceKeyRef::from_source(package_alpha, &base_source);
        let entry_first = verified_sources.insert(
            key_first,
            admitted_path.clone(),
            admitted_root.clone(),
            SourceResolutionStratum::Base,
        );
        assert_eq!(
            verified_sources.entries[entry_first]
                .original_path
                .as_deref(),
            Some(original_path.as_path())
        );
        assert_eq!(
            verified_sources.entries[entry_first]
                .original_package_root
                .as_deref(),
            Some(original_root.as_path())
        );

        assert_eq!(verified_sources.lookup(&key_first), Some(entry_first));
        assert_eq!(verified_sources.lookup(&key_second), Some(entry_second));
        assert_eq!(
            verified_sources.admitted_path(entry_first),
            admitted_path.as_path()
        );
        assert_eq!(
            verified_sources.admitted_stratum(entry_second),
            SourceResolutionStratum::DependencyActivationExtension
        );

        let rebuilt = verified_sources.build_source_file(entry_first, &base_source);
        assert_eq!(rebuilt.path.as_ref(), admitted_path.as_path());
        assert_eq!(rebuilt.package_root.as_ref(), admitted_root.as_path());
        assert_eq!(rebuilt.resolution_stratum, SourceResolutionStratum::Base);
        assert!(Arc::ptr_eq(&rebuilt.source, &shared_text));

        // Changing any individual key field must miss.
        let mut diff_bundle = key_first;
        diff_bundle.header.bundle_package = package_beta;
        assert!(verified_sources.lookup(&diff_bundle).is_none());

        for origin in [
            SourceOrigin::Toolchain,
            SourceOrigin::ToolchainContract,
            SourceOrigin::ToolchainLibrary,
        ] {
            let mut diff_origin = key_first;
            diff_origin.header.origin = source_origin_tag(origin);
            assert!(verified_sources.lookup(&diff_origin).is_none());
        }

        let mut diff_package_none = key_first;
        diff_package_none.header.package_identity = None;
        assert!(verified_sources.lookup(&diff_package_none).is_none());

        let mut diff_package_other = key_first;
        diff_package_other.header.package_identity = Some(package_beta);
        assert!(verified_sources.lookup(&diff_package_other).is_none());

        let mut diff_stratum = key_first;
        diff_stratum.header.resolution_stratum =
            resolution_stratum_tag(SourceResolutionStratum::DependencyActivationExtension);
        assert!(verified_sources.lookup(&diff_stratum).is_none());

        let other_path = original_root.join("beta.omg");
        let mut diff_path = key_first;
        diff_path.path = other_path.as_path();
        assert!(verified_sources.lookup(&diff_path).is_none());

        let other_root = PathBuf::from("/other/dep");
        let mut diff_root = key_first;
        diff_root.package_root = other_root.as_path();
        assert!(verified_sources.lookup(&diff_root).is_none());

        // Three entries share one header. A path hit must also match its root,
        // and adding a collision must keep earlier seed indices valid.
        let other_path_index = verified_sources.insert(
            diff_path,
            admitted_root.join("beta.omg"),
            admitted_root.clone(),
            SourceResolutionStratum::Base,
        );
        let other_root_index = verified_sources.insert(
            diff_root,
            admitted_path.clone(),
            admitted_root.clone(),
            SourceResolutionStratum::Base,
        );
        assert_eq!(verified_sources.lookup(&diff_path), Some(other_path_index));
        assert_eq!(verified_sources.lookup(&diff_root), Some(other_root_index));
        assert_eq!(verified_sources.lookup(&key_first), Some(entry_first));

        let mut diff_ptr = key_first;
        diff_ptr.header.source_ptr = distinct_text.as_ptr() as usize;
        assert!(verified_sources.lookup(&diff_ptr).is_none());

        let mut diff_len = key_first;
        diff_len.header.source_len = key_first.header.source_len.saturating_sub(1);
        assert!(verified_sources.lookup(&diff_len).is_none());
        assert_eq!(
            verified_sources.collect_seed_paths(vec![
                other_path_index,
                entry_first,
                other_root_index,
                entry_first
            ]),
            vec![admitted_path, admitted_root.join("beta.omg")]
        );
    }

    #[test]
    fn product_selection_source_seeds_sorts_dedups_filters_and_fails_closed() {
        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "provider-selection-seeds",
            false,
        )
        .unwrap();
        let root_package = PackageKeyIdentity::from_digest([10; 32]).unwrap();
        let dependency_package = PackageKeyIdentity::from_digest([20; 32]).unwrap();
        let root_dir = temporary.path().join("root");
        let dependency_dir = temporary.path().join("dep");
        std::fs::create_dir(&root_dir).unwrap();
        std::fs::create_dir(&dependency_dir).unwrap();

        let activation_text = "machine build() {}";
        let alpha_subject_text = "trait Alpha {}";
        let beta_subject_text = "trait Beta {}";
        let shared_provider_text = "machine shared_provider() {}";
        let beta_provider_text = "machine beta_provider() {}";
        let root_entry_text = "machine main() {}";

        std::fs::write(dependency_dir.join("build.omg"), activation_text).unwrap();
        std::fs::write(dependency_dir.join("subject_alpha.omg"), alpha_subject_text).unwrap();
        std::fs::write(dependency_dir.join("subject_beta.omg"), beta_subject_text).unwrap();
        std::fs::write(
            dependency_dir.join("provider_shared.omg"),
            shared_provider_text,
        )
        .unwrap();
        std::fs::write(dependency_dir.join("provider_beta.omg"), beta_provider_text).unwrap();
        std::fs::write(root_dir.join("main.omg"), root_entry_text).unwrap();

        let base_inputs = PackageCompilationInputs::new(
            root_package,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(root_package, "root", root_dir.clone()),
                PackageSourceBinding::new(dependency_package, "dep", dependency_dir.clone()),
            ],
            vec![PackageDependencyBinding::for_purpose(
                root_package,
                "dep",
                dependency_package,
                DependencyPurpose::Product,
            )],
        )
        .unwrap();

        let canonical_root = base_inputs
            .package_root(root_package)
            .unwrap()
            .to_path_buf();
        let canonical_dep = base_inputs
            .package_root(dependency_package)
            .unwrap()
            .to_path_buf();
        let dep_file = |source_id: usize, name: &str, text: &str| {
            make_source_file(
                source_id,
                &canonical_dep,
                &canonical_dep.join(name),
                Some(dependency_package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                Arc::from(text),
            )
        };
        let make_anchor = |file: SourceFile, kind: SymbolKind| {
            let end = file.source.len().min(7);
            RetainedDeclaration::from_retained_parts(file, Span::new(0, end), kind).unwrap()
        };

        let activation_anchor = make_anchor(
            dep_file(0, "build.omg", activation_text),
            SymbolKind::Machine,
        );
        let make_origin = |ordinal: u64| {
            BuildSelectionOrigin::from_retained_parts(
                activation_anchor.clone(),
                activation_anchor.clone(),
                Span::new(0, 7),
                Some(ordinal),
            )
            .unwrap()
        };

        let alpha_subject = make_anchor(
            dep_file(1, "subject_alpha.omg", alpha_subject_text),
            SymbolKind::Trait,
        );
        let beta_subject = make_anchor(
            dep_file(2, "subject_beta.omg", beta_subject_text),
            SymbolKind::Trait,
        );
        let shared_provider = make_anchor(
            dep_file(3, "provider_shared.omg", shared_provider_text),
            SymbolKind::Machine,
        );
        let beta_provider = make_anchor(
            dep_file(4, "provider_beta.omg", beta_provider_text),
            SymbolKind::Machine,
        );

        let selection_alpha = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: alpha_subject.clone(),
                identity: "dep::Alpha".into(),
                application: None,
            },
            provider: shared_provider.clone(),
            record_constants: Vec::new(),
            provider_identity: "dep::shared_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::LinuxX86_64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(0),
        };
        let selection_beta = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: beta_subject,
                identity: "dep::Beta".into(),
                application: None,
            },
            provider: beta_provider,
            record_constants: Vec::new(),
            provider_identity: "dep::beta_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::LinuxX86_64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(1),
        };
        let selection_duplicate = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: alpha_subject,
                identity: "dep::AlphaDup".into(),
                application: None,
            },
            provider: shared_provider.clone(),
            record_constants: Vec::new(),
            provider_identity: "dep::shared_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::LinuxX86_64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(2),
        };

        let make_handoff = |selections: Vec<RetainedProviderSelection>| {
            PackageBuildHandoff::from_checked(
                dependency_package,
                DependencyPurpose::Product,
                target::TargetProfile::LinuxX64,
                None,
                base_inputs.dependency_closure_for(dependency_package),
                PackageSourceConsumptionCommitment::from_retained_digest([0; 32]),
                Vec::new(),
            )
            .with_retained_provider_selections(selections, Some([0x5a; 32]))
            .unwrap()
        };

        let valid_inputs = base_inputs
            .clone()
            .with_complete_dependency_build_handoffs(vec![make_handoff(vec![
                selection_beta.clone(),
                selection_alpha.clone(),
                selection_duplicate,
            ])])
            .unwrap();

        let expected_all = vec![
            canonical_dep.join("provider_beta.omg"),
            canonical_dep.join("provider_shared.omg"),
            canonical_dep.join("subject_alpha.omg"),
            canonical_dep.join("subject_beta.omg"),
        ];

        // Unsliced (`loaded_sources = None`): returns all seeds sorted and deduplicated.
        assert_eq!(
            valid_inputs.product_selection_source_seeds(None).unwrap(),
            expected_all
        );

        // Sliced to `dep`'s `subject_beta.omg` (with unsorted `selected_files`):
        // only `selection_beta`'s seeds are returned.
        let sliced_sources = SourceMap::from_files(vec![
            make_source_file(
                10,
                &canonical_root,
                &canonical_root.join("main.omg"),
                Some(root_package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                Arc::from(root_entry_text),
            ),
            dep_file(11, "subject_beta.omg", beta_subject_text),
        ]);
        assert_eq!(
            valid_inputs
                .product_selection_source_seeds(Some(&sliced_sources))
                .unwrap(),
            vec![
                canonical_dep.join("provider_beta.omg"),
                canonical_dep.join("subject_beta.omg"),
            ]
        );

        // Loaded sources touching only `root` (not `dep`): `dep` is not sliced, so all seeds return.
        let root_only_sources = SourceMap::from_files(vec![make_source_file(
            12,
            &canonical_root,
            &canonical_root.join("main.omg"),
            Some(root_package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            Arc::from(root_entry_text),
        )]);
        assert_eq!(
            valid_inputs
                .product_selection_source_seeds(Some(&root_only_sources))
                .unwrap(),
            expected_all
        );

        // Fail-closed custody check: even when `selection_alpha` is unreached under `sliced_sources`,
        // tampered retained source text MUST still be refused.
        let tampered_alpha_subject = make_anchor(
            dep_file(20, "subject_alpha.omg", "trait Tampered {}"),
            SymbolKind::Trait,
        );
        let tampered_selection = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: tampered_alpha_subject,
                identity: "dep::Alpha".into(),
                application: None,
            },
            provider: shared_provider,
            record_constants: Vec::new(),
            provider_identity: "dep::shared_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::LinuxX86_64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(0),
        };
        let tampered_handoff = make_handoff(vec![tampered_selection, selection_beta]);
        let tampered_inputs = base_inputs
            .with_complete_dependency_build_handoffs(vec![tampered_handoff])
            .unwrap();
        let refusal = tampered_inputs
            .product_selection_source_seeds(Some(&sliced_sources))
            .unwrap_err();
        assert!(refusal.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::BuildRefusalKind::PackageConstructionInvalid.into())
                && diagnostic
                    .message
                    .contains("retained provider source differs from immutable supplier custody")
        }));
    }

    #[test]
    fn verified_source_table_rehashes_and_preserves_stable_indices() {
        let package = PackageKeyIdentity::from_digest([42; 32]).unwrap();
        let root = PathBuf::from("/dep");
        let shared_text: Arc<str> = Arc::from("machine entry() {}");
        let mut table = VerifiedSourceTable::default();
        let mut files = Vec::new();
        let mut indices = Vec::new();

        // Insert 20 entries sharing the same header (forcing linear probing and
        // multiple table resizes from 8 -> 16 -> 32 -> 64).
        for index in 0..20usize {
            let path = root.join(format!("file_{index:02}.omg"));
            let file = make_source_file(
                index,
                &root,
                &path,
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                Arc::clone(&shared_text),
            );
            let key = AdmittedSourceKeyRef::from_source(package, &file);
            let inserted = table.insert(
                key,
                path.clone(),
                root.clone(),
                SourceResolutionStratum::Base,
            );
            assert_eq!(inserted, index);
            indices.push(inserted);
            files.push(file);
        }

        assert!(table.slots.len() >= 64);
        for (index, file) in files.iter().enumerate() {
            let key = AdmittedSourceKeyRef::from_source(package, file);
            assert_eq!(table.lookup(&key), Some(index));
            assert_eq!(table.admitted_path(index), file.path.as_ref());
        }

        // Verify already-sorted indices skip sorting cleanly and preserve order.
        let paths = table.collect_seed_paths(indices);
        assert_eq!(paths.len(), 20);
        assert_eq!(paths[0], root.join("file_00.omg"));
        assert_eq!(paths[19], root.join("file_19.omg"));
    }

    #[test]
    fn handoff_custody_sweep_and_combined_admission_match_separate_paths() {
        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "provider-custody-combined",
            false,
        )
        .unwrap();
        let root_package = PackageKeyIdentity::from_digest([30; 32]).unwrap();
        let dependency_package = PackageKeyIdentity::from_digest([40; 32]).unwrap();
        let root_dir = temporary.path().join("root");
        let dependency_dir = temporary.path().join("dep");
        std::fs::create_dir(&root_dir).unwrap();
        std::fs::create_dir(&dependency_dir).unwrap();

        let activation_text = "machine build() {}";
        let subject_text = "trait Service {}";
        let provider_text = "machine linux_provider() {}";
        let foreign_provider_text = "machine macos_provider() {}";
        let root_entry_text = "machine main() {}";

        std::fs::write(dependency_dir.join("build.omg"), activation_text).unwrap();
        std::fs::write(dependency_dir.join("subject.omg"), subject_text).unwrap();
        std::fs::write(dependency_dir.join("provider_linux.omg"), provider_text).unwrap();
        std::fs::write(
            dependency_dir.join("provider_macos.omg"),
            foreign_provider_text,
        )
        .unwrap();
        std::fs::write(root_dir.join("main.omg"), root_entry_text).unwrap();

        let base_inputs = PackageCompilationInputs::new(
            root_package,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(root_package, "root", root_dir.clone()),
                PackageSourceBinding::new(dependency_package, "dep", dependency_dir.clone()),
            ],
            vec![PackageDependencyBinding::for_purpose(
                root_package,
                "dep",
                dependency_package,
                DependencyPurpose::Product,
            )],
        )
        .unwrap();

        let canonical_dep = base_inputs
            .package_root(dependency_package)
            .unwrap()
            .to_path_buf();
        let dep_file = |source_id: usize, name: &str, text: &str| {
            make_source_file(
                source_id,
                &canonical_dep,
                &canonical_dep.join(name),
                Some(dependency_package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                Arc::from(text),
            )
        };
        let make_anchor = |file: SourceFile, kind: SymbolKind| {
            let end = file.source.len().min(7);
            RetainedDeclaration::from_retained_parts(file, Span::new(0, end), kind).unwrap()
        };
        let activation_anchor = make_anchor(
            dep_file(0, "build.omg", activation_text),
            SymbolKind::Machine,
        );
        let make_origin = |ordinal: u64| {
            BuildSelectionOrigin::from_retained_parts(
                activation_anchor.clone(),
                activation_anchor.clone(),
                Span::new(0, 7),
                Some(ordinal),
            )
            .unwrap()
        };
        let subject = make_anchor(dep_file(1, "subject.omg", subject_text), SymbolKind::Trait);
        let linux_provider = make_anchor(
            dep_file(2, "provider_linux.omg", provider_text),
            SymbolKind::Machine,
        );
        let macos_provider = make_anchor(
            dep_file(3, "provider_macos.omg", foreign_provider_text),
            SymbolKind::Machine,
        );

        let matching_selection = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: subject.clone(),
                identity: "dep::Service".into(),
                application: None,
            },
            provider: linux_provider,
            record_constants: Vec::new(),
            provider_identity: "dep::linux_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::LinuxX86_64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(0),
        };
        let foreign_target_selection = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: subject.clone(),
                identity: "dep::Service".into(),
                application: None,
            },
            provider: macos_provider,
            record_constants: Vec::new(),
            provider_identity: "dep::macos_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::MacosArm64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(1),
        };
        let dependency_closure = base_inputs.dependency_closure_for(dependency_package);
        let make_handoff = |selections: Vec<RetainedProviderSelection>| {
            PackageBuildHandoff::from_checked(
                dependency_package,
                DependencyPurpose::Product,
                target::TargetProfile::LinuxX64,
                None,
                dependency_closure.clone(),
                PackageSourceConsumptionCommitment::from_retained_digest([0; 32]),
                Vec::new(),
            )
            .with_retained_provider_selections(selections, Some([0x7b; 32]))
            .unwrap()
        };

        let valid_inputs = base_inputs
            .clone()
            .with_complete_dependency_build_handoffs(vec![make_handoff(vec![
                matching_selection.clone(),
                foreign_target_selection,
            ])])
            .unwrap();
        let mut shared_table = VerifiedSourceTable::default();
        let first_seeds = valid_inputs
            .product_selection_source_seeds_in_filesystem(
                None,
                valid_inputs.source_filesystem(),
                &mut shared_table,
            )
            .unwrap();
        assert!(shared_table.has_verified_handoff_custody(dependency_package));
        let second_seeds = valid_inputs
            .product_selection_source_seeds_in_filesystem(
                None,
                valid_inputs.source_filesystem(),
                &mut shared_table,
            )
            .unwrap();
        assert_eq!(first_seeds, second_seeds);

        let separate_providers = valid_inputs
            .admitted_package_provider_selections(DependencyPurpose::Product)
            .unwrap();
        let separate_native = valid_inputs.product_native_bindings().unwrap();
        let (combined_providers, combined_native) = valid_inputs
            .admitted_product_providers_and_native_bindings()
            .unwrap();
        assert_eq!(combined_providers, separate_providers);
        assert_eq!(combined_native.len(), separate_native.len());
        for (combined, separate) in combined_native.iter().zip(&separate_native) {
            assert_eq!(combined.declarations, separate.declarations);
            assert_eq!(combined.intents, separate.intents);
            assert_eq!(combined.evaluation, separate.evaluation);
        }

        // Tampered non-matching-target selection must still be rejected on the first sweep.
        let tampered_foreign = RetainedProviderSelection {
            subject: RetainedProviderSubject::Declaration {
                declaration: subject,
                identity: "dep::Service".into(),
                application: None,
            },
            provider: make_anchor(
                dep_file(4, "provider_macos.omg", "machine tampered_macos() {}"),
                SymbolKind::Machine,
            ),
            record_constants: Vec::new(),
            provider_identity: "dep::macos_provider".into(),
            provider_application: None,
            target: Some(ProductTarget::MacosArm64),
            composition_mode: CompositionMode::Fused,
            origin: make_origin(1),
        };
        let tampered_inputs = base_inputs
            .with_complete_dependency_build_handoffs(vec![make_handoff(vec![
                matching_selection,
                tampered_foreign,
            ])])
            .unwrap();
        let mut fresh_table = VerifiedSourceTable::default();
        let refusal = tampered_inputs
            .product_selection_source_seeds_in_filesystem(
                None,
                tampered_inputs.source_filesystem(),
                &mut fresh_table,
            )
            .unwrap_err();
        assert!(refusal.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::BuildRefusalKind::PackageConstructionInvalid.into())
                && diagnostic
                    .message
                    .contains("retained provider source differs from immutable supplier custody")
        }));
        assert!(!fresh_table.has_verified_handoff_custody(dependency_package));
    }
}
