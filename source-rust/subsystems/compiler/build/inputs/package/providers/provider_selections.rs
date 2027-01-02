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
    source_ptr: usize, // Pointer to the `SlabStr` slice; identifies exact in-memory text without re-hashing bytes.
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
            source: original.source.clone(),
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
                let entry_index = self.admit_retained_product_source_entry_index(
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
                            collect_sorted_unique_source_ids(
                                application.declaration_spans().map(|span| span.source_id),
                                &mut needed_sources,
                            );
                            for &source_id in &needed_sources {
                                let file = application.sources.get(source_id).ok_or_else(|| {
                                    package_construction_refusal(
                                        "internal compiler error: native application has a foreign source location",
                                    )
                                })?;
                                let application_entry_index = self
                                    .admit_retained_product_source_entry_index(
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
            if let Some(defaults) = CompletedProviderDefaults::from_package(bundle)
                .map_err(package_construction_refusal)?
            {
                let selected_paths = selected.as_ref().map(|(_, selected_paths)| selected_paths);
                defaults.reached_source_seeds_into(
                    self,
                    toolchain_filesystem,
                    super::provider_defaults::SeedSelectionPolicy {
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
        self.admit_package_provider_selections(purpose, &mut verified_sources)
    }

    pub(in crate::package) fn admit_package_provider_selections(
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
            if let Some(defaults) = CompletedProviderDefaults::from_package(bundle)
                .map_err(package_construction_refusal)?
            {
                let peer_targets: Vec<&str> = matching_bundles
                    .iter()
                    .filter(|other| other.package() == bundle.package())
                    .map(|other| other.target().target_name())
                    .collect();
                selections.extend(defaults.admit(self, verified_sources, &peer_targets)?);
            }
        }
        Ok(selections)
    }

    pub(crate) fn admitted_provider_defaults(
        &self,
        bundle: &PackageBuildHandoff,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        let Some(defaults) = CompletedProviderDefaults::from_package(bundle)
            .map_err(package_construction_refusal)?
        else {
            return Ok(Vec::new());
        };
        let mut verified_sources = VerifiedSourceTable::default();
        defaults.admit(self, &mut verified_sources, &[])
    }

    pub(in crate::package) fn admit_provider_activation(
        &self,
        bundle: &PackageBuildHandoff,
    ) -> Result<(), Vec<Diagnostic>> {
        let Some(first) = bundle.provider_selections().first() else {
            return Ok(());
        };
        let source = first.origin.activation().source();
        let relative = source
            .path
            .strip_prefix(&source.package_root)
            .map_err(|_| {
                package_construction_refusal(
                    "package provider activation is outside its original source root",
                )
            })?;
        let root = self.package_root(bundle.package()).ok_or_else(|| {
            package_construction_refusal(
                "internal compiler error: package provider has no configured source supplier",
            )
        })?;
        if source.package_identity != Some(bundle.package())
            || bundle.selection_observation().is_none()
        {
            return Err(package_construction_refusal(
                "package provider activation lost its original package or evaluation observation",
            ));
        }
        let matches = self
            .source_filesystem()
            .check_file_bytes(&root.join(relative), source.source.as_bytes())
            .map_err(|error| {
                package_construction_refusal(format!(
                    "cannot admit original package provider activation: {error}"
                ))
            })?;
        if !matches {
            return Err(package_construction_refusal(
                "package provider activation differs from its immutable source supplier",
            ));
        }
        Ok(())
    }

    pub(in crate::package) fn admit_retained_product_declaration(
        &self,
        bundle: &PackageBuildHandoff,
        anchor: &RetainedDeclaration,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<RetainedDeclaration, Vec<Diagnostic>> {
        let entry_index = self.admit_retained_product_source_entry_index(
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
            .map_err(package_construction_refusal)
    }

    pub(in crate::package) fn verify_retained_product_application(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
        verified_sources: &mut VerifiedSourceTable,
        needed_sources: &mut Vec<source_text::SourceId>,
    ) -> Result<bool, Vec<Diagnostic>> {
        collect_sorted_unique_source_ids(
            application.declaration_spans().map(|span| span.source_id),
            needed_sources,
        );
        if needed_sources.is_empty() {
            return Ok(true);
        }
        let mut all_identity = true;
        for &source_id in needed_sources.iter() {
            let file = application.sources.get(source_id).ok_or_else(|| {
                package_construction_refusal(
                    "internal compiler error: native application has a foreign source location",
                )
            })?;
            let entry_index = self.admit_retained_product_source_entry_index(
                bundle,
                file,
                self.source_filesystem(),
                verified_sources,
            )?;
            all_identity &= verified_sources.is_identity_entry(entry_index, file);
        }
        Ok(all_identity)
    }

    pub(in crate::package) fn admit_retained_product_application(
        &self,
        bundle: &PackageBuildHandoff,
        application: &RetainedProductApplication,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<RetainedProductApplication, Vec<Diagnostic>> {
        let mut needed_sources = Vec::new();
        if self.verify_retained_product_application(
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
                    self.admit_retained_product_source(bundle, file, verified_sources)
                } else {
                    Ok(file.clone())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut admitted = application.clone();
        admitted.sources = std::sync::Arc::new(SourceMap::from_files(files));
        Ok(admitted)
    }

    pub(in crate::package) fn verify_retained_product_declaration(
        &self,
        bundle: &PackageBuildHandoff,
        anchor: &RetainedDeclaration,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<usize, Vec<Diagnostic>> {
        self.admit_retained_product_source_entry_index(
            bundle,
            anchor.source(),
            self.source_filesystem(),
            verified_sources,
        )
    }

    pub(in crate::package) fn admit_retained_product_source_entry_index(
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

    pub(in crate::package) fn admit_retained_product_source(
        &self,
        bundle: &PackageBuildHandoff,
        original: &source_admission::SourceFile,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<source_admission::SourceFile, Vec<Diagnostic>> {
        let entry_index = self.admit_retained_product_source_entry_index(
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
        let relative_path = original
            .path
            .strip_prefix(&original.package_root)
            .map_err(|_| {
                package_construction_refusal("provider source is outside its package root")
            })?;
        let (admitted_path, admitted_package_root) = match original.origin {
            SourceOrigin::Toolchain => {
                let core_root = crate::source::source_imports::bundled_core_root()?;
                if !original.path.starts_with(core_root) {
                    return Err(package_construction_refusal(
                        "provider anchor is outside the core toolchain",
                    ));
                }
                (
                    original.path.to_path_buf(),
                    original.package_root.to_path_buf(),
                )
            }
            SourceOrigin::ToolchainLibrary => {
                let compiler_root = crate::source::source_imports::bundled_compiler_root()?;
                if !original.path.starts_with(compiler_root) {
                    return Err(package_construction_refusal(
                        "provider anchor is outside the toolchain compiler library",
                    ));
                }
                (
                    original.path.to_path_buf(),
                    original.package_root.to_path_buf(),
                )
            }
            SourceOrigin::User | SourceOrigin::ToolchainContract => {
                let owner = original.package_identity.ok_or_else(|| {
                    package_construction_refusal(
                        "provider declaration has no immutable supplying package",
                    )
                })?;
                let package_root = self.package_root(owner).ok_or_else(|| {
                    package_construction_refusal(
                        "internal compiler error: saved provider declaration belongs to a package outside the accepted dependency set",
                    )
                })?;
                (package_root.join(relative_path), package_root.to_path_buf())
            }
        };
        let admitted_stratum = match original.resolution_stratum {
            SourceResolutionStratum::Base => {
                let verification_fs = match original.origin {
                    SourceOrigin::Toolchain | SourceOrigin::ToolchainLibrary => {
                        toolchain_filesystem
                    }
                    SourceOrigin::User | SourceOrigin::ToolchainContract => {
                        self.source_filesystem()
                    }
                };
                let matches = verification_fs
                    .check_file_bytes(&admitted_path, original.source.as_bytes())
                    .map_err(|error| {
                        package_construction_refusal(format!(
                            "cannot load provider source {}: {error}",
                            admitted_path.display()
                        ))
                    })?;
                if !matches {
                    return Err(package_construction_refusal(
                        "retained provider source differs from immutable supplier custody",
                    ));
                }
                SourceResolutionStratum::Base
            }
            SourceResolutionStratum::CurrentActivationExtension
            | SourceResolutionStratum::DependencyActivationExtension => {
                let owner = original.package_identity.ok_or_else(|| {
                    package_construction_refusal(
                        "generated provider source has no supplying package",
                    )
                })?;
                let supplying_bundle = if owner == bundle.package() {
                    bundle
                } else {
                    self.dependency_build_handoff_instances()
                        .find(|(scope, supplied)| *scope == DependencyPurpose::Product && supplied.package() == owner)
                        .map(|(_, supplied)| supplied)
                        .ok_or_else(|| {
                            package_construction_refusal(
                                "generated provider source has no Build handoff for its supplying package and purpose",
                            )
                        })?
                };
                let generated_relative = relative_path
                    .strip_prefix(source_admission::GENERATED_SOURCE_DIRECTORY)
                    .map_err(|_| {
                        package_construction_refusal(
                            "generated provider source is outside its generated namespace",
                        )
                    })?
                    .to_path_buf();
                let generated = supplying_bundle
                    .generated_source(&[generated_relative])
                    .map_err(package_construction_refusal)?
                    .ok_or_else(|| {
                        package_construction_refusal(
                            "generated provider declaration has no matching Build source handoff",
                        )
                    })?;
                if generated.bytes() != original.source.as_bytes() {
                    return Err(package_construction_refusal(
                        "generated provider declaration does not match its Build source handoff",
                    ));
                }
                SourceResolutionStratum::DependencyActivationExtension
            }
        };
        Ok((admitted_path, admitted_package_root, admitted_stratum))
    }
}

fn package_construction_refusal(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason.into())
            .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
    ]
}

fn collect_sorted_unique_source_ids(
    source_ids: impl IntoIterator<Item = source_text::SourceId>,
    destination: &mut Vec<source_text::SourceId>,
) {
    destination.clear();
    destination.extend(source_ids);
    if destination.len() > 1 {
        if !destination.is_sorted_by_key(|source_id| source_id.0) {
            destination.sort_unstable_by_key(|source_id| source_id.0);
        }
        destination.dedup();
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
    use symbols::SymbolKind;

    fn make_source_file(
        source_id: usize,
        package_root: &Path,
        path: &Path,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        source: source_admission::SlabStr,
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
        let shared_text = source_admission::SlabStr::from("machine entry() {}");
        let distinct_text = source_admission::SlabStr::from("machine entry() {}");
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
            shared_text.clone(),
        );
        let same_path_source = make_source_file(
            1,
            &admitted_root,
            &admitted_path,
            Some(package_beta),
            SourceOrigin::ToolchainLibrary,
            SourceResolutionStratum::CurrentActivationExtension,
            shared_text.clone(),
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
        assert!(source_admission::SlabStr::ptr_eq(
            &rebuilt.source,
            &shared_text
        ));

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

        let mut diff_pointer = key_first;
        diff_pointer.header.source_ptr = distinct_text.as_ptr() as usize;
        assert!(verified_sources.lookup(&diff_pointer).is_none());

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

    struct ProviderSelectionFixture {
        _temporary: platform_custody::temporary_directory::TemporaryDirectory,
        root_package: PackageKeyIdentity,
        dependency_package: PackageKeyIdentity,
        base_inputs: PackageCompilationInputs,
        canonical_root: PathBuf,
        canonical_dep: PathBuf,
        activation_anchor: RetainedDeclaration,
    }

    impl ProviderSelectionFixture {
        fn new(
            temp_prefix: &str,
            root_digest_byte: u8,
            dep_digest_byte: u8,
            dep_files: &[(&str, &str)],
            root_entry_text: &str,
        ) -> Self {
            let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
                temp_prefix,
                false,
            )
            .unwrap();
            let root_package = PackageKeyIdentity::from_digest([root_digest_byte; 32]).unwrap();
            let dependency_package =
                PackageKeyIdentity::from_digest([dep_digest_byte; 32]).unwrap();
            let root_dir = temporary.path().join("root");
            let dependency_dir = temporary.path().join("dep");
            std::fs::create_dir(&root_dir).unwrap();
            std::fs::create_dir(&dependency_dir).unwrap();

            let activation_text = "machine build() {}";
            std::fs::write(dependency_dir.join("build.omg"), activation_text).unwrap();
            for &(file_name, text) in dep_files {
                std::fs::write(dependency_dir.join(file_name), text).unwrap();
            }
            std::fs::write(root_dir.join("main.omg"), root_entry_text).unwrap();

            let base_inputs = PackageCompilationInputs::new(
                root_package,
                BuildDeclarationKind::Application,
                vec![
                    PackageSourceBinding::new(root_package, "root", root_dir),
                    PackageSourceBinding::new(dependency_package, "dep", dependency_dir),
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
            let activation_file = make_source_file(
                0,
                &canonical_dep,
                &canonical_dep.join("build.omg"),
                Some(dependency_package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_admission::SlabStr::from(activation_text),
            );
            let activation_anchor = Self::anchor(activation_file, SymbolKind::Machine);
            Self {
                _temporary: temporary,
                root_package,
                dependency_package,
                base_inputs,
                canonical_root,
                canonical_dep,
                activation_anchor,
            }
        }

        fn dep_file(&self, source_id: usize, name: &str, text: &str) -> SourceFile {
            make_source_file(
                source_id,
                &self.canonical_dep,
                &self.canonical_dep.join(name),
                Some(self.dependency_package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_admission::SlabStr::from(text),
            )
        }

        fn root_file(&self, source_id: usize, name: &str, text: &str) -> SourceFile {
            make_source_file(
                source_id,
                &self.canonical_root,
                &self.canonical_root.join(name),
                Some(self.root_package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_admission::SlabStr::from(text),
            )
        }

        fn anchor(file: SourceFile, kind: SymbolKind) -> RetainedDeclaration {
            let end = file.source.len().min(7);
            RetainedDeclaration::from_retained_parts(file, Span::new(0, end), kind).unwrap()
        }

        fn dep_anchor(
            &self,
            source_id: usize,
            name: &str,
            text: &str,
            kind: SymbolKind,
        ) -> RetainedDeclaration {
            Self::anchor(self.dep_file(source_id, name, text), kind)
        }

        fn selection(
            &self,
            subject: RetainedDeclaration,
            subject_identity: &str,
            provider: RetainedDeclaration,
            provider_identity: &str,
            target: ProductTarget,
            ordinal: u64,
        ) -> RetainedProviderSelection {
            let origin = BuildSelectionOrigin::from_retained_parts(
                self.activation_anchor.clone(),
                self.activation_anchor.clone(),
                Span::new(0, 7),
                Some(ordinal),
            )
            .unwrap();
            RetainedProviderSelection {
                subject: RetainedProviderSubject::Declaration {
                    declaration: subject,
                    identity: subject_identity.into(),
                    application: None,
                },
                provider,
                record_constants: Vec::new(),
                provider_identity: provider_identity.into(),
                provider_application: None,
                target: Some(target),
                composition_mode: CompositionMode::Fused,
                origin,
            }
        }

        fn inputs_with_selections(
            &self,
            selections: Vec<RetainedProviderSelection>,
            observation_digest: [u8; 32],
        ) -> PackageCompilationInputs {
            let handoff = PackageBuildHandoff::from_checked(
                self.dependency_package,
                DependencyPurpose::Product,
                target::TargetProfile::LinuxX64,
                None,
                self.base_inputs
                    .dependency_closure_for(self.dependency_package),
                PackageSourceConsumptionCommitment::from_retained_digest([0; 32]),
                Vec::new(),
            )
            .with_retained_provider_selections(selections, Some(observation_digest))
            .unwrap();
            self.base_inputs
                .clone()
                .with_complete_dependency_build_handoffs(vec![handoff])
                .unwrap()
        }
    }

    fn assert_custody_mismatch_refusal(refusal: &[Diagnostic]) {
        assert!(refusal.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::BuildRefusalKind::PackageConstructionInvalid.into())
                && diagnostic
                    .message
                    .contains("retained provider source differs from immutable supplier custody")
        }));
    }

    #[test]
    fn product_selection_source_seeds_sorts_dedups_filters_and_fails_closed() {
        let alpha_subject_text = "trait Alpha {}";
        let beta_subject_text = "trait Beta {}";
        let shared_provider_text = "machine shared_provider() {}";
        let beta_provider_text = "machine beta_provider() {}";
        let root_entry_text = "machine main() {}";

        let fixture = ProviderSelectionFixture::new(
            "provider-selection-seeds",
            10,
            20,
            &[
                ("subject_alpha.omg", alpha_subject_text),
                ("subject_beta.omg", beta_subject_text),
                ("provider_shared.omg", shared_provider_text),
                ("provider_beta.omg", beta_provider_text),
            ],
            root_entry_text,
        );

        let alpha_subject = fixture.dep_anchor(
            1,
            "subject_alpha.omg",
            alpha_subject_text,
            SymbolKind::Trait,
        );
        let beta_subject =
            fixture.dep_anchor(2, "subject_beta.omg", beta_subject_text, SymbolKind::Trait);
        let shared_provider = fixture.dep_anchor(
            3,
            "provider_shared.omg",
            shared_provider_text,
            SymbolKind::Machine,
        );
        let beta_provider = fixture.dep_anchor(
            4,
            "provider_beta.omg",
            beta_provider_text,
            SymbolKind::Machine,
        );

        let selection_alpha = fixture.selection(
            alpha_subject.clone(),
            "dep::Alpha",
            shared_provider.clone(),
            "dep::shared_provider",
            ProductTarget::LinuxX86_64,
            0,
        );
        let selection_beta = fixture.selection(
            beta_subject,
            "dep::Beta",
            beta_provider,
            "dep::beta_provider",
            ProductTarget::LinuxX86_64,
            1,
        );
        let selection_duplicate = fixture.selection(
            alpha_subject,
            "dep::AlphaDup",
            shared_provider.clone(),
            "dep::shared_provider",
            ProductTarget::LinuxX86_64,
            2,
        );

        let valid_inputs = fixture.inputs_with_selections(
            vec![selection_beta.clone(), selection_alpha, selection_duplicate],
            [0x5a; 32],
        );

        let expected_all = vec![
            fixture.canonical_dep.join("provider_beta.omg"),
            fixture.canonical_dep.join("provider_shared.omg"),
            fixture.canonical_dep.join("subject_alpha.omg"),
            fixture.canonical_dep.join("subject_beta.omg"),
        ];

        // Unsliced (`loaded_sources = None`): returns all seeds sorted and deduplicated.
        assert_eq!(
            valid_inputs.product_selection_source_seeds(None).unwrap(),
            expected_all
        );

        // Sliced to `dep`'s `subject_beta.omg` (with unsorted `selected_files`):
        // only `selection_beta`'s seeds are returned.
        let sliced_sources = SourceMap::from_files(vec![
            fixture.root_file(10, "main.omg", root_entry_text),
            fixture.dep_file(11, "subject_beta.omg", beta_subject_text),
        ]);
        assert_eq!(
            valid_inputs
                .product_selection_source_seeds(Some(&sliced_sources))
                .unwrap(),
            vec![
                fixture.canonical_dep.join("provider_beta.omg"),
                fixture.canonical_dep.join("subject_beta.omg"),
            ]
        );

        // Loaded sources touching only `root` (not `dep`): `dep` is not sliced, so all seeds return.
        let root_only_sources =
            SourceMap::from_files(vec![fixture.root_file(12, "main.omg", root_entry_text)]);
        assert_eq!(
            valid_inputs
                .product_selection_source_seeds(Some(&root_only_sources))
                .unwrap(),
            expected_all
        );

        // Fail-closed custody check: even when `selection_alpha` is unreached under `sliced_sources`,
        // tampered retained source text MUST still be refused.
        let tampered_alpha_subject = fixture.dep_anchor(
            20,
            "subject_alpha.omg",
            "trait Tampered {}",
            SymbolKind::Trait,
        );
        let tampered_selection = fixture.selection(
            tampered_alpha_subject,
            "dep::Alpha",
            shared_provider,
            "dep::shared_provider",
            ProductTarget::LinuxX86_64,
            0,
        );
        let tampered_inputs =
            fixture.inputs_with_selections(vec![tampered_selection, selection_beta], [0x5a; 32]);
        let refusal = tampered_inputs
            .product_selection_source_seeds(Some(&sliced_sources))
            .unwrap_err();
        assert_custody_mismatch_refusal(&refusal);
    }

    #[test]
    fn verified_source_table_rehashes_and_preserves_stable_indices() {
        let package = PackageKeyIdentity::from_digest([42; 32]).unwrap();
        let root = PathBuf::from("/dep");
        let shared_text = source_admission::SlabStr::from("machine entry() {}");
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
                shared_text.clone(),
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
        let subject_text = "trait Service {}";
        let provider_text = "machine linux_provider() {}";
        let foreign_provider_text = "machine macos_provider() {}";

        let fixture = ProviderSelectionFixture::new(
            "provider-custody-combined",
            30,
            40,
            &[
                ("subject.omg", subject_text),
                ("provider_linux.omg", provider_text),
                ("provider_macos.omg", foreign_provider_text),
            ],
            "machine main() {}",
        );

        let subject = fixture.dep_anchor(1, "subject.omg", subject_text, SymbolKind::Trait);
        let linux_provider =
            fixture.dep_anchor(2, "provider_linux.omg", provider_text, SymbolKind::Machine);
        let macos_provider = fixture.dep_anchor(
            3,
            "provider_macos.omg",
            foreign_provider_text,
            SymbolKind::Machine,
        );

        let matching_selection = fixture.selection(
            subject.clone(),
            "dep::Service",
            linux_provider,
            "dep::linux_provider",
            ProductTarget::LinuxX86_64,
            0,
        );
        let foreign_target_selection = fixture.selection(
            subject.clone(),
            "dep::Service",
            macos_provider,
            "dep::macos_provider",
            ProductTarget::MacosArm64,
            1,
        );

        let valid_inputs = fixture.inputs_with_selections(
            vec![matching_selection.clone(), foreign_target_selection],
            [0x7b; 32],
        );
        let mut shared_table = VerifiedSourceTable::default();
        let first_seeds = valid_inputs
            .product_selection_source_seeds_in_filesystem(
                None,
                valid_inputs.source_filesystem(),
                &mut shared_table,
            )
            .unwrap();
        assert!(shared_table.has_verified_handoff_custody(fixture.dependency_package));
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
        let tampered_foreign = fixture.selection(
            subject,
            "dep::Service",
            fixture.dep_anchor(
                4,
                "provider_macos.omg",
                "machine tampered_macos() {}",
                SymbolKind::Machine,
            ),
            "dep::macos_provider",
            ProductTarget::MacosArm64,
            1,
        );
        let tampered_inputs =
            fixture.inputs_with_selections(vec![matching_selection, tampered_foreign], [0x7b; 32]);
        let mut fresh_table = VerifiedSourceTable::default();
        let refusal = tampered_inputs
            .product_selection_source_seeds_in_filesystem(
                None,
                tampered_inputs.source_filesystem(),
                &mut fresh_table,
            )
            .unwrap_err();
        assert_custody_mismatch_refusal(&refusal);
        assert!(!fresh_table.has_verified_handoff_custody(fixture.dependency_package));
    }
}
