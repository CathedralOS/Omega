// Append-only `SourceCatalogue`, open-addressed `CheckedInstanceIndex`, and
// lineage-shared `SharedFileFactLedger` hashing and deduplication.

use super::{
    AdmittedSource, CheckedInstanceIndex, FILE_FACT_SHARD_COUNT, FileFactShard,
    ProductDependencies, SharedCataloguePrefix, SharedFileFactLedger, SharedFileFacts,
    SourceCatalogue, SourceFileRows, SourceMap, SourceSelection, admitted_rows_equal,
    insert_selected_id_sorted, next_catalogue_id, paths_equal, same_source,
};
use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
use source_provenance::{DependencyScope, PackageKeyIdentity};
use source_text::SourceId;
use std::hash::BuildHasher;
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::sync::Arc;

pub(super) fn hash_file_facts(
    origin: SourceOrigin,
    resolution_stratum: SourceResolutionStratum,
    package_identity: Option<PackageKeyIdentity>,
    path: &std::path::Path,
    package_root: &std::path::Path,
    source_len: usize,
) -> u64 {
    let stratum_tag: u8 = match resolution_stratum {
        SourceResolutionStratum::Base => 0,
        SourceResolutionStratum::CurrentActivationExtension => 1,
        SourceResolutionStratum::DependencyActivationExtension => 2,
    };
    let raw = arena::BuildIndexHasher.hash_one((
        origin,
        stratum_tag,
        package_identity,
        path,
        package_root,
        source_len,
    ));
    let mixed = raw.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    mixed ^ (mixed >> 32)
}

#[inline]
fn hash_checked_instance_from_base(base_hash: u64, dependency_scope: DependencyScope) -> u64 {
    let scope_salt: u64 = match dependency_scope {
        DependencyScope::Build => 0x517C_C1B7_2722_0A95,
        DependencyScope::Product => 0x9E37_79B9_7F4A_7C15,
    };
    let mixed = (base_hash ^ scope_salt).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    mixed ^ (mixed >> 32)
}

#[inline]
pub(super) fn hash_checked_instance(
    dependency_scope: DependencyScope,
    origin: SourceOrigin,
    resolution_stratum: SourceResolutionStratum,
    package_identity: Option<PackageKeyIdentity>,
    path: &std::path::Path,
    package_root: &std::path::Path,
    source_len: usize,
) -> u64 {
    let base_hash = hash_file_facts(
        origin,
        resolution_stratum,
        package_identity,
        path,
        package_root,
        source_len,
    );
    hash_checked_instance_from_base(base_hash, dependency_scope)
}

impl CheckedInstanceIndex {
    pub(super) fn with_base_offset(base_offset: usize) -> Self {
        Self {
            buckets: Vec::new(),
            hashes: Vec::new(),
            base_offset,
        }
    }

    pub(super) fn rebuild(files: &[Arc<AdmittedSource>]) -> Self {
        let mut index = Self::with_base_offset(0);
        if files.is_empty() {
            return index;
        }
        index.hashes.reserve(files.len());
        let capacity = (files.len() * 2).next_power_of_two().max(32);
        index.buckets = vec![None; capacity];
        for (slot, row) in files.iter().enumerate() {
            index.record_existing(files, slot, &row.file);
        }
        index
    }

    fn ensure_capacity(&mut self, next_entries: usize) {
        let required = next_entries * 2;
        if required <= self.buckets.len() {
            return;
        }
        let capacity = required.next_power_of_two().max(32);
        let mut buckets = vec![None; capacity];
        let mask = capacity - 1;
        for handle in self.buckets.iter().copied().flatten() {
            let hash = self.hashes[handle.get() as usize - 1];
            let mut bucket = (hash as usize) & mask;
            while buckets[bucket].is_some() {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = Some(handle);
        }
        self.buckets = buckets;
    }

    fn find_slot(
        &self,
        files: &[Arc<AdmittedSource>],
        hash: u64,
        dependency_scope: DependencyScope,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        package_identity: Option<PackageKeyIdentity>,
        path: &std::path::Path,
        package_root: &std::path::Path,
        source: &Arc<str>,
    ) -> usize {
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        while let Some(handle) = self.buckets[bucket] {
            let slot = handle.get() as usize - 1;
            if self.hashes[slot] == hash {
                let file = &files[slot].file;
                if file.dependency_scope == dependency_scope
                    && file.origin == origin
                    && file.resolution_stratum == resolution_stratum
                    && file.package_identity == package_identity
                    && file.source.len() == source.len()
                    && paths_equal(&file.path, path)
                    && paths_equal(&file.package_root, package_root)
                    && same_source(&file.source, source)
                {
                    break;
                }
            }
            bucket = (bucket + 1) & mask;
        }
        bucket
    }

    #[allow(clippy::too_many_arguments)]
    fn find_latest_hashed(
        &self,
        files: &[Arc<AdmittedSource>],
        hash: u64,
        dependency_scope: DependencyScope,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        package_identity: Option<PackageKeyIdentity>,
        path: &std::path::Path,
        package_root: &std::path::Path,
        source: &Arc<str>,
    ) -> Option<SourceId> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket = self.find_slot(
            files,
            hash,
            dependency_scope,
            origin,
            resolution_stratum,
            package_identity,
            path,
            package_root,
            source,
        );
        self.buckets[bucket].map(|handle| SourceId(self.base_offset + (handle.get() as usize - 1)))
    }

    fn record_existing_hashed(
        &mut self,
        files: &[Arc<AdmittedSource>],
        local_slot: usize,
        file: &SourceFile,
        hash: u64,
    ) {
        if self.hashes.len() <= local_slot {
            self.hashes.resize(local_slot + 1, 0);
        }
        self.hashes[local_slot] = hash;
        let bucket = self.find_slot(
            files,
            hash,
            file.dependency_scope,
            file.origin,
            file.resolution_stratum,
            file.package_identity,
            &file.path,
            &file.package_root,
            &file.source,
        );
        self.buckets[bucket] = NonZeroU32::new(
            u32::try_from(local_slot + 1).expect("source catalogue fits in u32 handles"),
        );
    }

    fn record_existing(
        &mut self,
        files: &[Arc<AdmittedSource>],
        local_slot: usize,
        file: &SourceFile,
    ) {
        let hash = hash_checked_instance(
            file.dependency_scope,
            file.origin,
            file.resolution_stratum,
            file.package_identity,
            &file.path,
            &file.package_root,
            file.source.len(),
        );
        self.record_existing_hashed(files, local_slot, file, hash);
    }

    fn record_hashed(&mut self, files: &[Arc<AdmittedSource>], source_id: SourceId, hash: u64) {
        let local_slot = source_id
            .0
            .checked_sub(self.base_offset)
            .expect("recorded source id lies within local catalogue tail");
        self.ensure_capacity(local_slot + 1);
        let file = &files[local_slot].file;
        self.record_existing_hashed(files, local_slot, file, hash);
    }
}

impl FileFactShard {
    fn ensure_capacity(&mut self, next_len: usize) {
        let required = next_len.saturating_mul(2);
        if self.buckets.len() >= required && !self.buckets.is_empty() {
            return;
        }
        let capacity = required.next_power_of_two().max(32);
        let mut buckets = vec![None; capacity];
        let mask = capacity - 1;
        for handle in self.buckets.iter().copied().flatten() {
            let entry_hash = self.hashes[handle.get() as usize - 1];
            let mut bucket = (entry_hash as usize) & mask;
            while buckets[bucket].is_some() {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = Some(handle);
        }
        self.buckets = buckets;
    }

    #[allow(clippy::too_many_arguments)]
    fn find(
        &self,
        hash: u64,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        package_identity: Option<PackageKeyIdentity>,
        path: &std::path::Path,
        package_root: &std::path::Path,
        source: &Arc<str>,
    ) -> Option<Arc<SharedFileFacts>> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        while let Some(handle) = self.buckets[bucket] {
            let slot = handle.get() as usize - 1;
            if self.hashes[slot] == hash {
                let candidate = &self.entries[slot];
                if candidate.origin == origin
                    && candidate.resolution_stratum == resolution_stratum
                    && candidate.package_identity == package_identity
                    && candidate.source.len() == source.len()
                    && paths_equal(&candidate.path, path)
                    && paths_equal(&candidate.package_root, package_root)
                    && same_source(&candidate.source, source)
                {
                    return Some(Arc::clone(candidate));
                }
            }
            bucket = (bucket + 1) & mask;
        }
        None
    }

    fn insert_or_get(&mut self, hash: u64, facts: Arc<SharedFileFacts>) -> Arc<SharedFileFacts> {
        if let Some(existing) = self.find(
            hash,
            facts.origin,
            facts.resolution_stratum,
            facts.package_identity,
            &facts.path,
            &facts.package_root,
            &facts.source,
        ) {
            return existing;
        }
        let slot = self.entries.len();
        self.ensure_capacity(slot + 1);
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        while self.buckets[bucket].is_some() {
            bucket = (bucket + 1) & mask;
        }
        self.entries.push(Arc::clone(&facts));
        self.hashes.push(hash);
        self.buckets[bucket] = NonZeroU32::new(
            u32::try_from(slot + 1).expect("shared file fact shard fits in u32 handles"),
        );
        facts
    }
}

impl SharedFileFactLedger {
    #[allow(clippy::too_many_arguments)]
    fn resolve_or_admit_hashed(
        &self,
        hash: u64,
        source_id: SourceId,
        path: PathBuf,
        source: Arc<str>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> AdmittedSource {
        let shard_index = (hash as usize) & (FILE_FACT_SHARD_COUNT - 1);
        if let Ok(guard) = self.shards[shard_index].read()
            && let Some(facts) = guard.find(
                hash,
                origin,
                resolution_stratum,
                package_identity,
                &path,
                &package_root,
                &source,
            )
        {
            return AdmittedSource {
                file: SourceFile {
                    source_id,
                    path: path.into_boxed_path(),
                    package_root: package_root.into_boxed_path(),
                    package_identity,
                    dependency_scope,
                    origin,
                    resolution_stratum,
                    source: Arc::clone(&facts.source),
                },
                root_hash: facts.root_hash,
                bundled: facts.bundled,
                logical_filename: facts.logical_filename.clone(),
                content_digest: facts.content_digest,
                digest: facts.digest.clone(),
            };
        }
        let file = SourceFile {
            source_id,
            path: path.into_boxed_path(),
            package_root: package_root.into_boxed_path(),
            package_identity,
            dependency_scope,
            origin,
            resolution_stratum,
            source,
        };
        let admitted = AdmittedSource::new(file);
        let facts = Arc::new(SharedFileFacts {
            path: admitted.file.path.clone(),
            package_root: admitted.file.package_root.clone(),
            package_identity: admitted.file.package_identity,
            origin: admitted.file.origin,
            resolution_stratum: admitted.file.resolution_stratum,
            source: Arc::clone(&admitted.file.source),
            root_hash: admitted.root_hash,
            bundled: admitted.bundled,
            logical_filename: admitted.logical_filename.clone(),
            content_digest: admitted.content_digest,
            digest: admitted.digest.clone(),
        });
        if let Ok(mut guard) = self.shards[shard_index].write() {
            let _ = guard.insert_or_get(hash, facts);
        }
        admitted
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_hashed(
        &self,
        hash: u64,
        path: &std::path::Path,
        source: &Arc<str>,
        package_root: &std::path::Path,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
    ) {
        let shard_index = (hash as usize) & (FILE_FACT_SHARD_COUNT - 1);
        if let Ok(guard) = self.shards[shard_index].read()
            && guard
                .find(
                    hash,
                    origin,
                    resolution_stratum,
                    package_identity,
                    path,
                    package_root,
                    source,
                )
                .is_some()
        {
            return;
        }
        let file = SourceFile {
            source_id: SourceId(0),
            path: Box::from(path),
            package_root: Box::from(package_root),
            package_identity,
            dependency_scope: DependencyScope::Product,
            origin,
            resolution_stratum,
            source: Arc::clone(source),
        };
        let admitted = AdmittedSource::new(file);
        let facts = Arc::new(SharedFileFacts {
            path: admitted.file.path,
            package_root: admitted.file.package_root,
            package_identity: admitted.file.package_identity,
            origin: admitted.file.origin,
            resolution_stratum: admitted.file.resolution_stratum,
            source: admitted.file.source,
            root_hash: admitted.root_hash,
            bundled: admitted.bundled,
            logical_filename: admitted.logical_filename,
            content_digest: admitted.content_digest,
            digest: admitted.digest,
        });
        if let Ok(mut guard) = self.shards[shard_index].write() {
            let _ = guard.insert_or_get(hash, facts);
        }
    }
}

const FREEZE_REBUILD_MIN_LOCAL_ROWS: usize = 64;

impl SourceCatalogue {
    pub fn len(&self) -> usize {
        self.shared_len + self.local_files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Freeze accumulated local rows into an immutable shared `Arc` prefix so
    /// subsequent `fork()` calls and derived selections share them in O(1).
    pub fn freeze_for_fork(&mut self) {
        if self.local_files.is_empty() {
            return;
        }
        if self.shared.is_none() {
            let files = std::mem::take(&mut self.local_files);
            let checked_index = std::mem::take(&mut self.local_index);
            let shared_len = files.len();
            self.shared = Some(Arc::new(SharedCataloguePrefix {
                files,
                checked_index,
            }));
            self.shared_len = shared_len;
            self.local_index = CheckedInstanceIndex::with_base_offset(shared_len);
        } else if self.local_files.len() >= FREEZE_REBUILD_MIN_LOCAL_ROWS {
            let existing = self.shared.as_ref().expect("checked shared is Some");
            let mut merged = Vec::with_capacity(self.shared_len + self.local_files.len());
            merged.extend_from_slice(&existing.files);
            merged.append(&mut self.local_files);
            let checked_index = CheckedInstanceIndex::rebuild(&merged);
            let shared_len = merged.len();
            self.shared = Some(Arc::new(SharedCataloguePrefix {
                files: merged,
                checked_index,
            }));
            self.shared_len = shared_len;
            self.local_index = CheckedInstanceIndex::with_base_offset(shared_len);
        }
    }

    pub fn fork(&self) -> Self {
        Self {
            id: next_catalogue_id(),
            parent_watermark: Some((self.id, self.len())),
            has_duplicate_occurrences: self.has_duplicate_occurrences,
            file_facts: Arc::clone(&self.file_facts),
            shared: self.shared.clone(),
            shared_len: self.shared_len,
            local_files: self.local_files.clone(),
            local_index: self.local_index.clone(),
        }
    }

    pub fn begin_selection(&self) -> SourceMap {
        let len = self.len();
        SourceMap {
            files: SourceFileRows::from_catalogue_parts(
                self.shared.clone(),
                self.shared_len,
                self.local_files.clone(),
            ),
            selected_toolchain_identities: Ok(Vec::new()),
            selection: SourceSelection::Explicit(vec![false; len]),
            selected_ids: Some(Vec::new()),
            verified_catalogue: Some((self.id, len)),
            has_non_deduplicated_selection: false,
            source_rejoins: Vec::new(),
            product_dependencies: ProductDependencies::new(),
            query_dependencies: None,
            returned_product: None,
        }
    }

    fn row(&self, index: usize) -> Option<&Arc<AdmittedSource>> {
        if index < self.shared_len {
            self.shared
                .as_ref()
                .and_then(|prefix| prefix.files.get(index))
        } else {
            self.local_files.get(index - self.shared_len)
        }
    }

    fn retains_selection(&self, selection: &SourceMap) -> bool {
        let selection_len = selection.files.len();
        if selection.verified_catalogue == Some((self.id, selection_len)) {
            return true;
        }
        if let Some((parent_id, parent_len)) = self.parent_watermark
            && selection.verified_catalogue == Some((parent_id, selection_len))
            && selection_len <= parent_len
        {
            return true;
        }
        if self.len() < selection_len {
            return false;
        }
        let skip_prefix = match (&self.shared, &selection.files.shared) {
            (Some(left_prefix), Some(right_prefix)) if Arc::ptr_eq(left_prefix, right_prefix) => {
                self.shared_len.min(selection.files.shared_len)
            }
            _ => 0,
        };
        for index in skip_prefix..selection_len {
            let left = self.row(index).expect("checked length above");
            let right = selection.files.get(index).expect("checked length above");
            if !admitted_rows_equal(left, right) {
                return false;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn find_checked_instance_hashed(
        &self,
        instance_hash: u64,
        dependency_scope: DependencyScope,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        package_identity: Option<PackageKeyIdentity>,
        path: &std::path::Path,
        package_root: &std::path::Path,
        source: &Arc<str>,
    ) -> Option<SourceId> {
        if let Some(existing) = self.local_index.find_latest_hashed(
            &self.local_files,
            instance_hash,
            dependency_scope,
            origin,
            resolution_stratum,
            package_identity,
            path,
            package_root,
            source,
        ) {
            return Some(existing);
        }
        self.shared.as_ref().and_then(|prefix| {
            prefix.checked_index.find_latest_hashed(
                &prefix.files,
                instance_hash,
                dependency_scope,
                origin,
                resolution_stratum,
                package_identity,
                path,
                package_root,
                source,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn append_checked_instance_hashed(
        &mut self,
        base_hash: u64,
        instance_hash: u64,
        path: PathBuf,
        source: Arc<str>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> SourceId {
        let source_id = SourceId(self.len());
        let admitted = self.file_facts.resolve_or_admit_hashed(
            base_hash,
            source_id,
            path,
            source,
            package_root,
            package_identity,
            origin,
            resolution_stratum,
            dependency_scope,
        );
        self.local_files.push(Arc::new(admitted));
        self.local_index
            .record_hashed(&self.local_files, source_id, instance_hash);
        source_id
    }

    /// Pre-compute pure file facts (BLAKE3 digest, bundled classification, and
    /// logical filename) into the sharded fact ledger so parallel callers can
    /// hash large source frontiers concurrently before sequential admission.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_file_fact(
        &self,
        path: &std::path::Path,
        source: &Arc<str>,
        package_root: &std::path::Path,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
    ) {
        let base_hash = hash_file_facts(
            origin,
            resolution_stratum,
            package_identity,
            path,
            package_root,
            source.len(),
        );
        self.file_facts.prepare_hashed(
            base_hash,
            path,
            source,
            package_root,
            package_identity,
            origin,
            resolution_stratum,
        );
    }

    pub fn admit_checked_instance<'selection>(
        &mut self,
        selection: &'selection mut SourceMap,
        path: PathBuf,
        source: impl Into<Arc<str>>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> Result<&'selection SourceFile, String> {
        if !self.retains_selection(selection) {
            return Err(
                "source selection does not belong to this catalogue's coordinate prefix".into(),
            );
        }
        resolution_stratum.directory_namespace(&path, &package_root)?;
        let source = source.into();
        let deduplicatable = resolution_stratum
            != SourceResolutionStratum::CurrentActivationExtension
            && !(origin == SourceOrigin::User && package_identity.is_none());
        let unique_catalogue_lookup = deduplicatable
            && !self.has_duplicate_occurrences
            && !selection.has_non_deduplicated_selection
            && matches!(selection.selection, SourceSelection::Explicit(_));
        let base_hash = hash_file_facts(
            origin,
            resolution_stratum,
            package_identity,
            &path,
            &package_root,
            source.len(),
        );
        let instance_hash = hash_checked_instance_from_base(base_hash, dependency_scope);
        let admitted = if unique_catalogue_lookup {
            if let Some(existing) = self.find_checked_instance_hashed(
                instance_hash,
                dependency_scope,
                origin,
                resolution_stratum,
                package_identity,
                &path,
                &package_root,
                &source,
            ) {
                if selection.source_is_selected(existing) {
                    return Ok(&selection
                        .files
                        .get(existing.0)
                        .expect("selected source exists")
                        .file);
                }
                existing
            } else {
                self.append_checked_instance_hashed(
                    base_hash,
                    instance_hash,
                    path,
                    source,
                    package_root,
                    package_identity,
                    origin,
                    resolution_stratum,
                    dependency_scope,
                )
            }
        } else {
            if deduplicatable {
                let mut selected = selection
                    .selected_files()
                    .filter(|file| {
                        file.dependency_scope == dependency_scope
                            && file.origin == origin
                            && file.resolution_stratum == resolution_stratum
                            && file.package_identity == package_identity
                            && file.source.len() == source.len()
                            && paths_equal(&file.path, &path)
                            && paths_equal(&file.package_root, &package_root)
                            && same_source(&file.source, &source)
                    })
                    .map(|file| file.source_id);
                let existing = selected.next();
                if selected.next().is_some() {
                    return Err(
                        "source frontier selected more than one exact dependency occurrence".into(),
                    );
                }
                if let Some(existing) = existing {
                    return Ok(&selection
                        .files
                        .get(existing.0)
                        .expect("selected source exists")
                        .file);
                }
            }
            if !deduplicatable {
                self.append_checked_instance_hashed(
                    base_hash,
                    instance_hash,
                    path,
                    source,
                    package_root,
                    package_identity,
                    origin,
                    resolution_stratum,
                    dependency_scope,
                )
            } else if let Some(existing) = self.find_checked_instance_hashed(
                instance_hash,
                dependency_scope,
                origin,
                resolution_stratum,
                package_identity,
                &path,
                &package_root,
                &source,
            ) {
                existing
            } else {
                self.append_checked_instance_hashed(
                    base_hash,
                    instance_hash,
                    path,
                    source,
                    package_root,
                    package_identity,
                    origin,
                    resolution_stratum,
                    dependency_scope,
                )
            }
        };
        Ok(self.activate_instance(selection, admitted))
    }

    pub fn admit_source_occurrence<'selection>(
        &mut self,
        selection: &'selection mut SourceMap,
        occurrence: &SourceFile,
    ) -> Result<&'selection SourceFile, String> {
        if !self.retains_selection(selection) {
            return Err(
                "source occurrence does not belong to this catalogue's coordinate prefix".into(),
            );
        }
        self.has_duplicate_occurrences = true;
        selection.has_non_deduplicated_selection = true;
        let base_hash = hash_file_facts(
            occurrence.origin,
            occurrence.resolution_stratum,
            occurrence.package_identity,
            &occurrence.path,
            &occurrence.package_root,
            occurrence.source.len(),
        );
        let instance_hash = hash_checked_instance_from_base(base_hash, occurrence.dependency_scope);
        let admitted = self.append_checked_instance_hashed(
            base_hash,
            instance_hash,
            occurrence.path.to_path_buf(),
            Arc::clone(&occurrence.source),
            occurrence.package_root.to_path_buf(),
            occurrence.package_identity,
            occurrence.origin,
            occurrence.resolution_stratum,
            occurrence.dependency_scope,
        );
        Ok(self.activate_instance(selection, admitted))
    }

    fn activate_instance<'selection>(
        &self,
        selection: &'selection mut SourceMap,
        admitted: SourceId,
    ) -> &'selection SourceFile {
        let previous_length = selection.files.len();
        if matches!(selection.selection, SourceSelection::All) {
            selection.selection = SourceSelection::Explicit(vec![true; previous_length]);
            selection.selected_ids = Some((0..previous_length).map(SourceId).collect());
        }
        selection.files.sync_from_catalogue(
            self.shared.as_ref(),
            self.shared_len,
            &self.local_files,
        );
        if let SourceSelection::Explicit(selected) = &mut selection.selection {
            selected.resize(self.len(), false);
            if !selected[admitted.0] {
                selected[admitted.0] = true;
                if let Some(ids) = &mut selection.selected_ids {
                    insert_selected_id_sorted(ids, admitted);
                }
            }
        }
        selection.verified_catalogue = Some((self.id, selection.files.len()));
        let row = selection
            .files
            .get(admitted.0)
            .expect("activated source exists in synced selection");
        let is_toolchain = row.file.origin.is_toolchain();
        if is_toolchain {
            selection.insert_selected_toolchain_identity(admitted);
        }
        &selection
            .files
            .get(admitted.0)
            .expect("activated source exists in synced selection")
            .file
    }
}
