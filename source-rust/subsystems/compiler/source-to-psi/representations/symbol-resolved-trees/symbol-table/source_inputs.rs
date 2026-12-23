// Source admission map, selection masks, visibility predicates, and the
// append-only `SourceCatalogue` shared across compilation views.
//
// Each admitted file is wrapped in `Arc<AdmittedSource>` so clones and
// snapshots share source bytes and precomputed metadata (`root_hash`,
// `bundled`, `logical_filename`, `content_digest`, `digest`) without copying
// or rehashing. `SourceCatalogue` owns an append-only backing `SourceMap` plus
// an open-addressed `CheckedInstanceIndex` so repeated admissions of the same
// checked instance reuse its exact `SourceId`. Individual compilations take a
// `SourceMap` view over that prefix with a `SourceSelection` (`All` or
// `Explicit(Vec<bool>)`) and a sorted `selected_ids` mirror so iteration visits
// only active files instead of scanning the whole catalogue. `verified_catalogue`
// records a `(catalogue_id, prefix_len)` watermark so `retains_selection` can
// confirm coordinate stability in O(1) unless an in-place edit cleared it.
//
// Scope boundary: owns source admission, coordinate stability, package/stratum
// visibility rules, and relocation-invariant canonical encoding for core reuse.
// It does not parse files, allocate symbols, or grant execution authority
// (`InvocationSourceConsent` only governs private source access inside a
// captured Build invocation).
//
// Provenance: unit tests live in inline `mod tests` and `mod identity_tests`
// at the bottom of this file.

use language_core::bundled_files::{BuildCompanionFile, BundledFile};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use source_admission::SourceFile;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_provenance::DependencyScope;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceId, SourceSpan};
use std::borrow::{Borrow, Cow};
use std::hash::BuildHasher;
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SortedKeyMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for SortedKeyMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K: Ord, V> SortedKeyMap<K, V> {
    fn new() -> Self {
        Self::default()
    }

    fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.entries
            .binary_search_by(|(entry_key, _)| entry_key.borrow().cmp(key))
            .ok()
            .map(|slot| &self.entries[slot].1)
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        if let Some((last_key, last_value)) = self.entries.last_mut() {
            match (*last_key).cmp(&key) {
                std::cmp::Ordering::Less => {
                    self.entries.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Greater => {}
            }
        }
        match self
            .entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(slot) => Some(std::mem::replace(&mut self.entries[slot].1, value)),
            Err(slot) => {
                self.entries.insert(slot, (key, value));
                None
            }
        }
    }

    fn get_or_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        if let Some(last_order) = self.entries.last().map(|(last_key, _)| last_key.cmp(&key)) {
            match last_order {
                std::cmp::Ordering::Less => {
                    self.entries.push((key, V::default()));
                    return &mut self.entries.last_mut().expect("pushed entry").1;
                }
                std::cmp::Ordering::Equal => {
                    return &mut self.entries.last_mut().expect("non-empty entries").1;
                }
                std::cmp::Ordering::Greater => {}
            }
        }
        match self
            .entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(slot) => &mut self.entries[slot].1,
            Err(slot) => {
                self.entries.insert(slot, (key, V::default()));
                &mut self.entries[slot].1
            }
        }
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(k, v)| (k, v))
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|(_, v)| v)
    }
}

impl<K: Record + Ord, V: Record> Record for SortedKeyMap<K, V> {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.sequence(self.entries.len())?;
        for (key, value) in &self.entries {
            key.write(output)?;
            value.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let length = input.sequence::<(K, V)>()?;
        let mut values = Self {
            entries: Vec::with_capacity(length),
        };
        for _ in 0..length {
            let key = K::read(input)?;
            let value = V::read(input)?;
            if values
                .entries
                .last()
                .is_none_or(|(last_key, _)| *last_key < key)
            {
                values.entries.push((key, value));
            } else if values.insert(key, value).is_some() {
                return Err(input.error("duplicate map key"));
            }
        }
        Ok(values)
    }
}

fn compact_sorted_entries_keep_last<K: Eq, V>(entries: &mut Vec<(K, V)>) {
    if entries.len() <= 1 {
        return;
    }
    let mut write_index = 0usize;
    for read_index in 1..entries.len() {
        if entries[write_index].0 == entries[read_index].0 {
            entries.swap(write_index, read_index);
        } else {
            write_index += 1;
            if write_index != read_index {
                entries.swap(write_index, read_index);
            }
        }
    }
    entries.truncate(write_index + 1);
}

impl<K: Ord, V> FromIterator<(K, V)> for SortedKeyMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut entries: Vec<(K, V)> = iter.into_iter().collect();
        if entries.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
            entries.sort_by(|(left_key, _), (right_key, _)| left_key.cmp(right_key));
            compact_sorted_entries_keep_last(&mut entries);
        }
        Self { entries }
    }
}

pub(super) type DependencyEdges = SortedKeyMap<String, PackageKeyIdentity>;
type ProductDependencies = SortedKeyMap<PackageKeyIdentity, DependencyEdges>;

/// Controls private source access inside a captured Build invocation.
/// Grants no ownership, dependency edges, or effects; execution checks still apply.
pub trait InvocationSourceConsent: Send + Sync {
    fn allows_selection(
        &self,
        sources: &Arc<SourceMap>,
        requester: SourceSpan,
        declaration: SourceSpan,
        purpose: DependencyScope,
    ) -> bool;

    /// Returns true if the caller supplied this library for the captured Build.
    fn allows_supplied_library(
        &self,
        _sources: &Arc<SourceMap>,
        _requester: SourceSpan,
        _declaration: SourceSpan,
    ) -> bool {
        false
    }
}

/// Immutable admission data shared by catalogue snapshots. Selection, routing
/// and rejoin evidence belong to each SourceMap, never to this record.
#[derive(Debug, Clone, PartialEq, Eq)]
struct AdmittedSource {
    file: SourceFile,
    root_hash: u64, // Lookup hint only; always compare the full `package_root` on a collision.
    bundled: Option<AdmittedBundledFile>, // Authenticated against installed bytes at admission/decode.
    logical_filename: Result<String, String>,
    content_digest: [u8; 32], // BLAKE3 digest of `file.source` bytes.
    digest: Result<[u8; 32], String>, // Toolchain identity digest for toolchain files, else `Ok(content_digest)`.
}

impl AdmittedSource {
    fn new(file: SourceFile) -> Self {
        let content_digest = source_provenance::source_content_digest(file.source.as_bytes());
        let digest = if file.origin.is_toolchain() {
            source_admission::source_identity::toolchain_source_identity_digest_with_digest(
                &file,
                content_digest,
            )
        } else {
            Ok(content_digest)
        };
        Self {
            root_hash: arena::BuildIndexHasher.hash_one(&file.package_root),
            bundled: recognize_bundled_file(&file),
            logical_filename: file.logical_filename(),
            file,
            content_digest,
            digest,
        }
    }

    fn toolchain_digest(&self) -> Option<&Result<[u8; 32], String>> {
        self.file.origin.is_toolchain().then_some(&self.digest)
    }
}

fn build_selected_ids(selection: &SourceSelection) -> Option<Vec<SourceId>> {
    match selection {
        SourceSelection::All => None,
        SourceSelection::Explicit(selected) => Some(
            selected
                .iter()
                .enumerate()
                .filter_map(|(index, included)| included.then_some(SourceId(index)))
                .collect(),
        ),
    }
}

fn insert_selected_id_sorted(ids: &mut Vec<SourceId>, id: SourceId) {
    if ids.last().is_none_or(|last| last.0 < id.0) {
        ids.push(id);
    } else if let Err(pos) = ids.binary_search_by_key(&id.0, |existing| existing.0) {
        ids.insert(pos, id);
    }
}

/// Immutable prefix snapshot shared across a `SourceCatalogue`, its forks,
/// and derived `SourceMap` selections without cloning per-file `Arc`s.
#[derive(Debug)]
struct SharedCataloguePrefix {
    files: Vec<Arc<AdmittedSource>>,
    checked_index: CheckedInstanceIndex,
}

/// Append-only file storage backed by an optional immutable shared prefix
/// (`0..shared_len`) plus a local delta tail (`shared_len..len()`).
#[derive(Debug, Clone, Default)]
struct SourceFileRows {
    shared: Option<Arc<SharedCataloguePrefix>>,
    shared_len: usize,
    local: Vec<Arc<AdmittedSource>>,
}

impl PartialEq for SourceFileRows {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        if let (Some(left_prefix), Some(right_prefix)) = (&self.shared, &other.shared)
            && Arc::ptr_eq(left_prefix, right_prefix)
            && self.shared_len == other.shared_len
        {
            return self.local == other.local;
        }
        self.iter().eq(other.iter())
    }
}

impl Eq for SourceFileRows {}

impl SourceFileRows {
    fn from_local(local: Vec<Arc<AdmittedSource>>) -> Self {
        Self {
            shared: None,
            shared_len: 0,
            local,
        }
    }

    fn from_catalogue_parts(
        shared: Option<Arc<SharedCataloguePrefix>>,
        shared_len: usize,
        local: Vec<Arc<AdmittedSource>>,
    ) -> Self {
        Self {
            shared,
            shared_len,
            local,
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.shared_len + self.local.len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn shared_slice(&self) -> &[Arc<AdmittedSource>] {
        match &self.shared {
            Some(prefix) => &prefix.files[..self.shared_len],
            None => &[],
        }
    }

    #[inline]
    fn get(&self, index: usize) -> Option<&Arc<AdmittedSource>> {
        if index < self.shared_len {
            self.shared
                .as_ref()
                .and_then(|prefix| prefix.files.get(index))
        } else {
            self.local.get(index - self.shared_len)
        }
    }

    #[inline]
    fn iter(
        &self,
    ) -> std::iter::Chain<
        std::slice::Iter<'_, Arc<AdmittedSource>>,
        std::slice::Iter<'_, Arc<AdmittedSource>>,
    > {
        self.shared_slice().iter().chain(self.local.iter())
    }

    fn push(&mut self, row: Arc<AdmittedSource>) {
        self.local.push(row);
    }

    fn rposition(&self, mut predicate: impl FnMut(&Arc<AdmittedSource>) -> bool) -> Option<usize> {
        if let Some(offset) = self.local.iter().rposition(&mut predicate) {
            return Some(self.shared_len + offset);
        }
        self.shared_slice().iter().rposition(predicate)
    }

    fn materialize_local(&mut self) -> &mut [Arc<AdmittedSource>] {
        if self.shared_len > 0 {
            let shared_rows = self.shared_slice();
            let mut merged = Vec::with_capacity(shared_rows.len() + self.local.len());
            merged.extend_from_slice(shared_rows);
            merged.append(&mut self.local);
            self.shared = None;
            self.shared_len = 0;
            self.local = merged;
        }
        &mut self.local
    }

    fn sync_from_catalogue(
        &mut self,
        shared: Option<&Arc<SharedCataloguePrefix>>,
        shared_len: usize,
        local_files: &[Arc<AdmittedSource>],
    ) {
        let same_shared = match (&self.shared, shared) {
            (Some(current), Some(target)) => {
                Arc::ptr_eq(current, target) && self.shared_len == shared_len
            }
            (None, None) => self.shared_len == 0 && shared_len == 0,
            _ => false,
        };
        if same_shared {
            let previous_local = self.local.len();
            if previous_local < local_files.len() {
                self.local.extend_from_slice(&local_files[previous_local..]);
            }
        } else {
            self.shared = shared.cloned();
            self.shared_len = shared_len;
            self.local.clear();
            self.local.extend_from_slice(local_files);
        }
    }

    fn retains_prefix(&self, predecessor: &Self) -> bool {
        if self.len() < predecessor.len() {
            return false;
        }
        let skip_prefix = match (&self.shared, &predecessor.shared) {
            (Some(left_prefix), Some(right_prefix)) if Arc::ptr_eq(left_prefix, right_prefix) => {
                self.shared_len.min(predecessor.shared_len)
            }
            _ => 0,
        };
        for index in skip_prefix..predecessor.len() {
            let left = self.get(index).expect("checked length above");
            let right = predecessor.get(index).expect("checked length above");
            if !admitted_rows_equal(left, right) {
                return false;
            }
        }
        true
    }
}

#[inline]
fn admitted_rows_equal(left: &Arc<AdmittedSource>, right: &Arc<AdmittedSource>) -> bool {
    if Arc::ptr_eq(left, right) {
        return true;
    }
    let (left_file, right_file) = (&left.file, &right.file);
    left_file.source_id == right_file.source_id
        && left_file.origin == right_file.origin
        && left_file.dependency_scope == right_file.dependency_scope
        && left_file.resolution_stratum == right_file.resolution_stratum
        && left_file.package_identity == right_file.package_identity
        && left_file.path == right_file.path
        && left_file.package_root == right_file.package_root
        && (Arc::ptr_eq(&left_file.source, &right_file.source)
            || left_file.source == right_file.source)
}

#[derive(Debug, Clone)]
pub struct SourceMap {
    // --- Admitted files, active selection, and derived tables ---
    files: SourceFileRows,
    selected_toolchain_identities: Result<Vec<(SourceId, [u8; 32])>, String>, // Selected toolchain identities in `SourceId` order (rebuilt on decode).
    selection: SourceSelection,
    selected_ids: Option<Vec<SourceId>>, // Sorted active IDs when `selection` is `Explicit`, avoiding full-prefix scans.
    verified_catalogue: Option<(u64, usize)>, // Proven `(catalogue_id, prefix_len)` watermark; cleared on any in-place row edit.
    has_non_deduplicated_selection: bool, // True if any non-deduplicated or in-place-mutated selection may exist.

    // --- Scope routing and Build/Product provenance (serialized) ---
    source_rejoins: Vec<(SourceId, SourceId)>, // Producer-issued correspondence when an anonymous Build capture becomes a Product instance.
    product_dependencies: ProductDependencies, // Authorized `DependencyPurpose::Product` alias edges by requester.
    query_dependencies: Option<(PathBuf, DependencyEdges)>, // Invocation-local routing before Build has a final declaration owner.
    returned_product: Option<ReturnedBuildProduct>,
}

impl PartialEq for SourceMap {
    fn eq(&self, other: &Self) -> bool {
        self.files == other.files
            && self.selected_toolchain_identities == other.selected_toolchain_identities
            && self.selection == other.selection
            && self.source_rejoins == other.source_rejoins
            && self.product_dependencies == other.product_dependencies
            && self.query_dependencies == other.query_dependencies
            && self.returned_product == other.returned_product
    }
}

impl Eq for SourceMap {}

impl Default for SourceMap {
    fn default() -> Self {
        Self {
            files: SourceFileRows::default(),
            selected_toolchain_identities: Ok(Vec::new()),
            selection: SourceSelection::default(),
            selected_ids: None,
            verified_catalogue: None,
            has_non_deduplicated_selection: false,
            source_rejoins: Vec::new(),
            product_dependencies: ProductDependencies::new(),
            query_dependencies: None,
            returned_product: None,
        }
    }
}

impl Record for SourceMap {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            // Keep the SourceFile sequence on the wire. Sharing and its derived
            // metadata are local to this invocation and rebuilt on decode.
            output.record(|output| {
                output.sequence(self.files.len())?;
                for source in self.files.iter() {
                    source.file.write(output)?;
                }
                Ok(())
            })?;
            self.selection.write(output)?;
            self.source_rejoins.write(output)?;
            self.product_dependencies.write(output)?;
            self.query_dependencies.write(output)?;
            self.returned_product.write(output)?;
            Ok(())
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let files = Vec::<SourceFile>::read(input)?;
            let selection = SourceSelection::read(input)?;
            let source_rejoins = Vec::<(SourceId, SourceId)>::read(input)?;
            let product_dependencies = ProductDependencies::read(input)?;
            let query_dependencies = Option::<(PathBuf, DependencyEdges)>::read(input)?;
            let returned_product = Option::<ReturnedBuildProduct>::read(input)?;
            // Re-verify bundled files and toolchain digests against admitted bytes on decode.
            let files = SourceFileRows::from_local(
                files
                    .into_iter()
                    .map(|file| Arc::new(AdmittedSource::new(file)))
                    .collect(),
            );
            let selected_toolchain_identities =
                build_selected_toolchain_identities(&files, &selection);
            let selected_ids = build_selected_ids(&selection);
            Ok(Self {
                files,
                selected_toolchain_identities,
                selection,
                selected_ids,
                verified_catalogue: None,
                has_non_deduplicated_selection: true,
                source_rejoins,
                product_dependencies,
                query_dependencies,
                returned_product,
            })
        })
    }
}

/// Embedded library file matched against compiler bytes (core or Build companion).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AdmittedBundledFile {
    Core(BundledFile),
    BuildCompanion(BuildCompanionFile),
}

fn recognize_bundled_file(file: &SourceFile) -> Option<AdmittedBundledFile> {
    crate::source_symbols::recognize_bundled_core_file(file)
        .map(AdmittedBundledFile::Core)
        .or_else(|| {
            crate::source_symbols::recognize_build_companion_file(file)
                .map(AdmittedBundledFile::BuildCompanion)
        })
}

fn build_selected_toolchain_identities(
    files: &SourceFileRows,
    selection: &SourceSelection,
) -> Result<Vec<(SourceId, [u8; 32])>, String> {
    let mut identities = Vec::new();
    for source in files.iter() {
        let file = &source.file;
        if !selection.includes(file.source_id) {
            continue;
        }
        if let Some(digest) = source.toolchain_digest() {
            identities.push((file.source_id, digest.clone()?));
        }
    }
    if !identities.windows(2).all(|pair| pair[0].0.0 <= pair[1].0.0) {
        identities.sort_unstable_by_key(|(source_id, _)| source_id.0);
    }
    Ok(identities)
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct ReturnedBuildProduct {
    root: PathBuf,
    build: PackageKeyIdentity,
    product: PackageKeyIdentity,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
enum SourceSelection {
    #[default]
    All,
    Explicit(Vec<bool>),
}

#[inline]
fn paths_equal(left: &std::path::Path, right: &std::path::Path) -> bool {
    left.as_os_str() == right.as_os_str() || left == right
}

#[inline]
fn same_source(left: &Arc<str>, right: &Arc<str>) -> bool {
    Arc::ptr_eq(left, right) || left == right
}

static NEXT_CATALOGUE_ID: AtomicU64 = AtomicU64::new(1);

fn next_catalogue_id() -> u64 {
    NEXT_CATALOGUE_ID.fetch_add(1, Ordering::Relaxed)
}

#[inline]
fn hash_file_facts(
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
fn hash_checked_instance(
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

// Open-addressed deduplication index over a contiguous slice of admitted rows
// starting at `base_offset`. Buckets store 1-based local slots (`NonZeroU32`)
// with power-of-two capacity kept at <= 50% load (`next_entries * 2`).
#[derive(Debug, Default, Clone)]
struct CheckedInstanceIndex {
    buckets: Vec<Option<NonZeroU32>>, // Power-of-two table; `Some(n)` refers to `files[n - 1]`.
    hashes: Vec<u64>,                 // Parallel to the indexed `files` slice.
    base_offset: usize,               // Global `SourceId` index of `files[0]`.
}

impl CheckedInstanceIndex {
    fn with_base_offset(base_offset: usize) -> Self {
        Self {
            buckets: Vec::new(),
            hashes: Vec::new(),
            base_offset,
        }
    }

    fn rebuild(files: &[Arc<AdmittedSource>]) -> Self {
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

/// Pure file-admission facts independent of per-catalogue `SourceId` and
/// `DependencyScope`, shared across forks of a `SourceCatalogue` lineage so
/// repeated admissions of the same file avoid re-hashing its bytes or
/// re-computing path/bundled classifications.
#[derive(Debug)]
struct SharedFileFacts {
    path: PathBuf,
    package_root: PathBuf,
    package_identity: Option<PackageKeyIdentity>,
    origin: SourceOrigin,
    resolution_stratum: SourceResolutionStratum,
    source: Arc<str>,
    root_hash: u64,
    bundled: Option<AdmittedBundledFile>,
    logical_filename: Result<String, String>,
    content_digest: [u8; 32],
    digest: Result<[u8; 32], String>,
}

const FILE_FACT_SHARD_COUNT: usize = 32;

#[derive(Debug, Default)]
struct FileFactShard {
    entries: Vec<Arc<SharedFileFacts>>,
    hashes: Vec<u64>,
    buckets: Vec<Option<NonZeroU32>>,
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

#[derive(Debug)]
struct SharedFileFactLedger {
    shards: [std::sync::RwLock<FileFactShard>; FILE_FACT_SHARD_COUNT],
}

impl Default for SharedFileFactLedger {
    fn default() -> Self {
        Self {
            shards: std::array::from_fn(|_| std::sync::RwLock::new(FileFactShard::default())),
        }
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
                    path,
                    package_root,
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
            path,
            package_root,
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
            path: path.to_path_buf(),
            package_root: package_root.to_path_buf(),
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

#[derive(Debug)]
pub struct SourceCatalogue {
    id: u64, // Monotonic process-local ID paired with `SourceMap::verified_catalogue`.
    parent_watermark: Option<(u64, usize)>, // `(parent_id, parent_len)` frozen at fork for O(1) `retains_selection`.
    has_duplicate_occurrences: bool, // True if `admit_source_occurrence` or wire decode may have introduced duplicate keys.
    file_facts: Arc<SharedFileFactLedger>, // Lineage-wide ledger of pure file digests and classifications.
    shared: Option<Arc<SharedCataloguePrefix>>, // Immutable coordinate prefix shared across forks and selections.
    shared_len: usize, // Always equals `shared.as_ref().map_or(0, |prefix| prefix.files.len())`.
    local_files: Vec<Arc<AdmittedSource>>, // Append-only rows added after `shared`.
    local_index: CheckedInstanceIndex, // O(1) lookup for `local_files`, offset by `shared_len`.
}

impl Default for SourceCatalogue {
    fn default() -> Self {
        Self {
            id: next_catalogue_id(),
            parent_watermark: None,
            has_duplicate_occurrences: false,
            file_facts: Arc::new(SharedFileFactLedger::default()),
            shared: None,
            shared_len: 0,
            local_files: Vec::new(),
            local_index: CheckedInstanceIndex::with_base_offset(0),
        }
    }
}

impl Record for SourceCatalogue {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        let total = self.len();
        output.record(|output| {
            output.record(|output| {
                output.record(|output| {
                    output.sequence(total)?;
                    if let Some(prefix) = &self.shared {
                        for source in &prefix.files {
                            source.file.write(output)?;
                        }
                    }
                    for source in &self.local_files {
                        source.file.write(output)?;
                    }
                    Ok(())
                })?;
                SourceSelection::All.write(output)?;
                Vec::<(SourceId, SourceId)>::new().write(output)?;
                ProductDependencies::new().write(output)?;
                Option::<(PathBuf, DependencyEdges)>::None.write(output)?;
                Option::<ReturnedBuildProduct>::None.write(output)?;
                Ok(())
            })
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let mut backing = SourceMap::read(input)?;
            let files = backing.files.materialize_local().to_vec();
            if files.is_empty() {
                return Ok(Self::default());
            }
            let checked_index = CheckedInstanceIndex::rebuild(&files);
            let shared_len = files.len();
            Ok(Self {
                id: next_catalogue_id(),
                parent_watermark: None,
                has_duplicate_occurrences: true,
                file_facts: Arc::new(SharedFileFactLedger::default()),
                shared: Some(Arc::new(SharedCataloguePrefix {
                    files,
                    checked_index,
                })),
                shared_len,
                local_files: Vec::new(),
                local_index: CheckedInstanceIndex::with_base_offset(shared_len),
            })
        })
    }
}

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
            occurrence.path.clone(),
            Arc::clone(&occurrence.source),
            occurrence.package_root.clone(),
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

impl SourceSelection {
    fn includes(&self, source: SourceId) -> bool {
        match self {
            Self::All => true,
            Self::Explicit(selected) => selected.get(source.0).copied().unwrap_or(false),
        }
    }
}

impl SourceMap {
    pub fn from_files(files: Vec<SourceFile>) -> Self {
        let files = SourceFileRows::from_local(
            files
                .into_iter()
                .map(|file| Arc::new(AdmittedSource::new(file)))
                .collect(),
        );
        let selection = SourceSelection::All;
        let selected_toolchain_identities = build_selected_toolchain_identities(&files, &selection);
        Self {
            files,
            selected_toolchain_identities,
            selection,
            selected_ids: None,
            verified_catalogue: None,
            has_non_deduplicated_selection: true,
            source_rejoins: Vec::new(),
            product_dependencies: ProductDependencies::new(),
            query_dependencies: None,
            returned_product: None,
        }
    }

    /// Checks that every selected file has a unique logical filename within its
    /// package and dependency scope.
    pub fn validate_logical_filenames(&self) -> Result<(), String> {
        let mut names = Vec::with_capacity(self.files.len());
        for file in self.selected_files() {
            // Skip in-memory Build prelude/default entries that reuse the root path.
            if file.origin.is_toolchain() && file.path == file.package_root {
                continue;
            }
            let name = self
                .logical_filename(file.source_id)
                .ok_or_else(|| {
                    format!(
                        "source `{}` is absent from the source map",
                        file.source_id.0
                    )
                })?
                .map_err(str::to_owned)?;
            let unnamed = file
                .package_identity
                .is_none()
                .then_some((file.package_root.as_path(), file.origin));
            names.push((file.package_identity, unnamed, file.dependency_scope, name));
        }
        names.sort_unstable_by(|left, right| left.3.cmp(right.3));
        let mut run_start = 0usize;
        while run_start < names.len() {
            let name = names[run_start].3;
            let mut run_end = run_start + 1;
            while run_end < names.len() && names[run_end].3 == name {
                run_end += 1;
            }
            for left in run_start..run_end {
                for right in (left + 1)..run_end {
                    if names[left] == names[right] {
                        return Err(format!(
                            "more than one source was admitted as logical file `{name}` in the same package and source context"
                        ));
                    }
                }
            }
            run_start = run_end;
        }
        Ok(())
    }

    pub fn source_is_selected(&self, source: SourceId) -> bool {
        source.0 < self.files.len() && self.selection.includes(source)
    }

    pub fn retain_source_rejoin(
        &mut self,
        original: SourceId,
        selected: SourceId,
    ) -> Result<(), String> {
        if original == selected {
            return Ok(());
        }
        let before = self
            .get(original)
            .ok_or("source rejoin lost its original file")?;
        let after = self
            .get(selected)
            .ok_or("source rejoin lost its current file")?;
        if !self.source_is_selected(selected)
            || before.origin != SourceOrigin::User
            || before.resolution_stratum == SourceResolutionStratum::CurrentActivationExtension
            || !after.continues_capture_of(before)
        {
            return Err("source rejoin does not preserve its admitted captured instance".into());
        }
        if let Some((_, previous)) = self
            .source_rejoins
            .iter()
            .find(|(source, _)| *source == original)
        {
            if *previous != selected {
                return Err("source rejoin has more than one current destination".into());
            }
        } else {
            self.source_rejoins.push((original, selected));
        }
        Ok(())
    }

    pub fn source_rejoins(&self) -> impl Iterator<Item = (SourceId, SourceId)> + '_ {
        self.source_rejoins.iter().copied()
    }

    pub fn rejoined_source_id(&self, original: &SourceFile) -> Option<SourceId> {
        if self.get(original.source_id)? != original {
            return None;
        }
        if self.source_is_selected(original.source_id) {
            return Some(original.source_id);
        }
        self.source_rejoins.iter().find_map(|(source, selected)| {
            (*source == original.source_id && self.source_is_selected(*selected))
                .then_some(*selected)
        })
    }

    pub fn retain_selected_sources(&mut self, mut keep: impl FnMut(&SourceFile) -> bool) {
        let mut mask = Vec::with_capacity(self.files.len());
        let mut ids = Vec::new();
        for row in self.files.iter() {
            let file = &row.file;
            let included = self.selection.includes(file.source_id) && keep(file);
            mask.push(included);
            if included {
                ids.push(file.source_id);
            }
        }
        self.selection = SourceSelection::Explicit(mask);
        self.selected_ids = Some(ids);
        self.refresh_selected_toolchain_identities();
    }

    pub fn same_product_dependency_scope(
        &self,
        other: &Self,
        requester: PackageKeyIdentity,
    ) -> bool {
        fn scope(
            sources: &SourceMap,
            requester: PackageKeyIdentity,
        ) -> (Option<&ReturnedBuildProduct>, Option<&DependencyEdges>) {
            let returned = sources
                .returned_product
                .as_ref()
                .filter(|r| r.build == requester);
            let product = returned.map_or(requester, |r| r.product);
            (returned, sources.product_dependencies.get(&product))
        }
        scope(self, requester) == scope(other, requester)
    }

    pub fn retains_source_storage(&self, predecessor: &Self) -> bool {
        self.files.retains_prefix(&predecessor.files)
    }

    pub fn select_checked_instance(
        &mut self,
        path: PathBuf,
        source: impl Into<Arc<str>>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> &SourceFile {
        let source = source.into();
        let retained = self.files.rposition(|row| {
            let file = &row.file;
            file.dependency_scope == dependency_scope
                && file.origin == origin
                && file.resolution_stratum == resolution_stratum
                && file.package_identity == package_identity
                && file.source.len() == source.len()
                && paths_equal(&file.path, &path)
                && paths_equal(&file.package_root, &package_root)
                && same_source(&file.source, &source)
        });
        if let Some(position) = retained {
            if let SourceSelection::Explicit(selected) = &mut self.selection
                && !selected[position]
            {
                selected[position] = true;
                if let Some(ids) = &mut self.selected_ids {
                    insert_selected_id_sorted(ids, SourceId(position));
                }
                if self
                    .files
                    .get(position)
                    .is_some_and(|row| row.file.origin.is_toolchain())
                {
                    self.insert_selected_toolchain_identity(SourceId(position));
                }
            }
            return &self
                .files
                .get(position)
                .expect("retained source exists")
                .file;
        }
        self.add_checked_instance(
            path,
            source,
            package_root,
            package_identity,
            origin,
            resolution_stratum,
            dependency_scope,
        )
    }

    pub fn bind_anonymous_owner(
        &mut self,
        root: &std::path::Path,
        identity: PackageKeyIdentity,
    ) -> Result<(), String> {
        for file in self.selected_files() {
            if file.origin == SourceOrigin::User
                && file.package_identity.is_none()
                && file.package_root != root
            {
                return Err(format!(
                    "source {} has no supplied owner outside the anonymous capture",
                    file.path.display()
                ));
            }
        }
        let mut mutated = false;
        let selection = &self.selection;
        for row in self.files.materialize_local() {
            let file = &row.file;
            if !selection.includes(file.source_id) {
                continue;
            }
            if file.origin == SourceOrigin::User && file.package_identity.is_none() {
                let source = Arc::make_mut(row);
                source.file.package_identity = Some(identity);
                source.bundled = recognize_bundled_file(&source.file);
                mutated = true;
            }
        }
        if mutated {
            self.verified_catalogue = None;
            self.has_non_deduplicated_selection = true;
        }
        Ok(())
    }

    /// Assigns `identity` to unowned user files by appending new instances and
    /// recording rejoins, preserving existing `files` entries for `retains_source_storage`.
    pub fn rebind_anonymous_owner_retaining_storage(
        &mut self,
        root: &std::path::Path,
        identity: PackageKeyIdentity,
    ) -> Result<Vec<(SourceId, SourceId)>, String> {
        let mut to_rebind = Vec::new();
        for file in self.selected_files() {
            if file.origin == SourceOrigin::User && file.package_identity.is_none() {
                if file.package_root != root {
                    return Err(format!(
                        "source {} has no supplied owner outside the anonymous capture",
                        file.path.display()
                    ));
                }
                to_rebind.push(file.clone());
            }
        }
        if to_rebind.is_empty() {
            return Ok(Vec::new());
        }
        let mut remapped = Vec::with_capacity(to_rebind.len());
        for file in to_rebind {
            let new_id = self
                .select_checked_instance(
                    file.path,
                    file.source,
                    file.package_root,
                    Some(identity),
                    file.origin,
                    file.resolution_stratum,
                    file.dependency_scope,
                )
                .source_id;
            remapped.push((file.source_id, new_id));
        }
        self.retain_selected_sources(|file| {
            remapped
                .binary_search_by_key(&file.source_id.0, |&(old_id, _)| old_id.0)
                .is_err()
        });
        for &(old_id, new_id) in &remapped {
            self.retain_source_rejoin(old_id, new_id)?;
        }
        Ok(remapped)
    }

    pub fn retain_product_dependency_scope<'a>(
        &mut self,
        edges: impl IntoIterator<Item = (PackageKeyIdentity, &'a str, PackageKeyIdentity)>,
    ) {
        for (requester, alias, target) in edges {
            self.product_dependencies
                .get_or_default(requester)
                .insert(alias.to_owned(), target);
        }
    }

    pub fn product_dependency_target(
        &self,
        requester: PackageKeyIdentity,
        alias: &str,
    ) -> Option<PackageKeyIdentity> {
        self.product_dependencies
            .get(&requester)?
            .get(alias)
            .copied()
    }

    /// Records the Product package returned by a Build at `root`, so Build
    /// references can resolve declarations and dependencies in that Product.
    pub fn retain_returned_product(
        &mut self,
        root: PathBuf,
        build: PackageKeyIdentity,
        product: PackageKeyIdentity,
    ) {
        self.returned_product = Some(ReturnedBuildProduct {
            root,
            build,
            product,
        });
    }

    fn returned_product_for_file(&self, file: &SourceFile) -> Option<&ReturnedBuildProduct> {
        self.returned_product.as_ref().filter(|returned| {
            self.source_is_selected(file.source_id)
                && file.origin == SourceOrigin::User
                && file.dependency_scope == DependencyScope::Build
                && file.package_root == returned.root
                && file.package_identity == Some(returned.build)
        })
    }

    fn returned_product_of(&self, occurrence: SourceSpan) -> Option<&ReturnedBuildProduct> {
        let file = self.file_at(occurrence)?;
        self.returned_product_for_file(file)
    }

    pub(super) fn describes_own_product(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> bool {
        let Some(returned) = self.returned_product_of(reference) else {
            return false;
        };
        self.file_at(declaration).is_some_and(|file| {
            self.source_is_selected(file.source_id)
                && file.origin == SourceOrigin::User
                && file.dependency_scope == DependencyScope::Product
                && file.package_root == returned.root
                && file.package_identity == Some(returned.product)
        })
    }

    /// Returns true if `declaration` is visible in `supplier`'s Product scope.
    pub fn product_description_visible(
        &self,
        supplier: PackageKeyIdentity,
        declaration: &SourceFile,
        public: bool,
    ) -> bool {
        declaration.dependency_scope == DependencyScope::Product
            && self.source_is_selected(declaration.source_id)
            && (declaration.package_identity == Some(supplier)
                || public
                    && (declaration.origin == SourceOrigin::Toolchain
                        && declaration.resolution_stratum == SourceResolutionStratum::Base
                        || self
                            .product_dependencies
                            .get(&supplier)
                            .is_some_and(|edges| {
                                edges
                                    .values()
                                    .any(|target| Some(*target) == declaration.package_identity)
                            })))
    }

    /// Clone this source map with updated bytes for selected authored user files
    /// (used for staged source-rewrite rechecking before committing edits).
    pub fn with_replaced_sources(
        &self,
        overrides: &[(SourceId, Arc<str>)],
    ) -> Result<Self, String> {
        for (id, _) in overrides {
            let Some(file) = self.get(*id) else {
                return Err(format!("unknown source id {} in staged rewrite", id.0));
            };
            if file.origin != SourceOrigin::User
                || file.resolution_stratum != SourceResolutionStratum::Base
            {
                return Err(format!(
                    "refusing to stage rewrite for non-authored file {}",
                    file.path.display()
                ));
            }
        }
        let mut cloned = self.clone();
        cloned.verified_catalogue = None;
        cloned.has_non_deduplicated_selection = true;
        let local_rows = cloned.files.materialize_local();
        for (id, new_source) in overrides {
            let row = Arc::make_mut(&mut local_rows[id.0]);
            let content_digest = source_provenance::source_content_digest(new_source.as_bytes());
            row.file.source = Arc::clone(new_source);
            row.content_digest = content_digest;
            row.digest = Ok(content_digest);
        }
        Ok(cloned)
    }

    pub fn retain_query_dependencies(
        &mut self,
        root: PathBuf,
        dependencies: impl IntoIterator<Item = (String, PackageKeyIdentity)>,
    ) -> Result<(), String> {
        if self.query_dependencies.is_some() {
            return Err("Product query source scope was already supplied".into());
        }
        let mut edges = DependencyEdges::new();
        for (alias, target) in dependencies {
            if edges.insert(alias, target).is_some() {
                return Err("Product query dependency alias is repeated".into());
            }
        }
        self.query_dependencies = Some((root, edges));
        Ok(())
    }

    pub fn product_owner_at(&self, occurrence: SourceSpan) -> Option<PackageKeyIdentity> {
        let file = self.file_at(occurrence)?;
        self.returned_product_for_file(file)
            .map(|returned| returned.product)
            .or(file.package_identity)
    }

    pub fn product_dependency_at(
        &self,
        occurrence: SourceSpan,
        alias: &str,
    ) -> Option<PackageKeyIdentity> {
        self.product_dependencies_at(occurrence)?
            .get(alias)
            .copied()
    }

    pub(super) fn product_dependencies_at(
        &self,
        occurrence: SourceSpan,
    ) -> Option<&DependencyEdges> {
        let file = self.file_at(occurrence)?;
        if let Some(owner) = self
            .returned_product_for_file(file)
            .map(|returned| returned.product)
            .or(file.package_identity)
        {
            return self.product_dependencies.get(&owner);
        }
        let (root, dependencies) = self.query_dependencies.as_ref()?;
        (file.origin == SourceOrigin::User && file.package_root == *root).then_some(dependencies)
    }

    pub fn add(&mut self, path: PathBuf, source: String) -> &SourceFile {
        let package_root = path
            .parent()
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("."));
        self.add_with_metadata(path, source, package_root, None, SourceOrigin::User)
    }

    pub fn add_with_metadata(
        &mut self,
        path: PathBuf,
        source: String,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
    ) -> &SourceFile {
        self.add_with_metadata_and_resolution_stratum(
            path,
            source,
            package_root,
            package_identity,
            origin,
            SourceResolutionStratum::Base,
        )
    }

    pub fn add_with_metadata_and_resolution_stratum(
        &mut self,
        path: PathBuf,
        source: String,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
    ) -> &SourceFile {
        self.add_checked_instance(
            path,
            source,
            package_root,
            package_identity,
            origin,
            resolution_stratum,
            DependencyScope::Product,
        )
    }

    pub fn add_checked_instance(
        &mut self,
        path: PathBuf,
        source: impl Into<Arc<str>>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> &SourceFile {
        let source = source.into();
        let reused_metadata = origin
            .is_toolchain()
            .then(|| {
                self.files.rposition(|row| {
                    let existing = &row.file;
                    existing.origin == origin
                        && existing.resolution_stratum == resolution_stratum
                        && existing.package_identity == package_identity
                        && existing.source.len() == source.len()
                        && paths_equal(&existing.path, &path)
                        && paths_equal(&existing.package_root, &package_root)
                        && same_source(&existing.source, &source)
                })
            })
            .flatten();
        let source = reused_metadata.map_or(source, |index| {
            Arc::clone(
                &self
                    .files
                    .get(index)
                    .expect("reused toolchain row exists")
                    .file
                    .source,
            )
        });
        let file = SourceFile {
            source_id: SourceId(self.files.len()),
            path,
            package_root,
            package_identity,
            dependency_scope,
            origin,
            resolution_stratum,
            source,
        };
        let source_id = file.source_id;
        let admitted = match reused_metadata {
            Some(index) => {
                let previous = self.files.get(index).expect("reused toolchain row exists");
                AdmittedSource {
                    file,
                    root_hash: previous.root_hash,
                    bundled: previous.bundled,
                    content_digest: previous.content_digest,
                    digest: previous.digest.clone(),
                    logical_filename: previous.logical_filename.clone(),
                }
            }
            None => AdmittedSource::new(file),
        };
        self.files.push(Arc::new(admitted));
        self.verified_catalogue = None;
        self.has_non_deduplicated_selection = true;
        if let SourceSelection::Explicit(selected) = &mut self.selection {
            selected.push(true);
            if let Some(ids) = &mut self.selected_ids {
                ids.push(source_id);
            }
        }
        self.insert_selected_toolchain_identity(source_id);
        &self
            .files
            .get(source_id.0)
            .expect("pushed source row exists")
            .file
    }

    pub fn get(&self, source_id: SourceId) -> Option<&SourceFile> {
        self.files.get(source_id.0).map(|source| &source.file)
    }

    /// Returns the precomputed logical filename for `source_id`, if admitted.
    pub fn logical_filename(&self, source_id: SourceId) -> Option<Result<&str, &str>> {
        self.files
            .get(source_id.0)
            .map(|entry| entry.logical_filename.as_deref().map_err(String::as_str))
    }

    /// Returns the recognized bundled core file for `source_id`, if any.
    pub fn bundled_core_file(&self, source_id: SourceId) -> Option<BundledFile> {
        match self.files.get(source_id.0)?.bundled? {
            AdmittedBundledFile::Core(file) => Some(file),
            AdmittedBundledFile::BuildCompanion(_) => None,
        }
    }

    /// Returns the recognized Build companion file for `source_id`, if any.
    pub fn build_companion_file(&self, source_id: SourceId) -> Option<BuildCompanionFile> {
        match self.files.get(source_id.0)?.bundled? {
            AdmittedBundledFile::BuildCompanion(file) => Some(file),
            AdmittedBundledFile::Core(_) => None,
        }
    }

    pub fn file_at(&self, source_span: SourceSpan) -> Option<&SourceFile> {
        self.get(source_span.source_id)
    }

    pub fn same_package(&self, left: SourceSpan, right: SourceSpan) -> bool {
        if left.source_id == right.source_id {
            return self.get(left.source_id).is_some();
        }
        match (self.file_at(left), self.file_at(right)) {
            (Some(left), Some(right)) => same_package_files(left, right),
            _ => false,
        }
    }

    pub fn same_checked_instance(&self, left: SourceSpan, right: SourceSpan) -> bool {
        if left.source_id == right.source_id {
            return self.get(left.source_id).is_some();
        }
        match (self.file_at(left), self.file_at(right)) {
            (Some(left), Some(right)) => {
                left.dependency_scope == right.dependency_scope && same_package_files(left, right)
            }
            _ => false,
        }
    }

    pub fn reference_can_see_declaration(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> bool {
        if let SourceSelection::Explicit(_) = &self.selection
            && (!self.source_is_selected(declaration.source_id)
                || (reference.span.start != reference.span.end
                    && !self.source_is_selected(reference.source_id)))
        {
            return false;
        }
        if reference.span.start == reference.span.end {
            return true;
        }
        self.visible_source_pair(reference, declaration)
            .is_some_and(|(reference, declaration)| {
                reference.dependency_scope == declaration.dependency_scope
            })
    }

    pub fn reference_can_see_stratum(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> bool {
        if reference.span.start == reference.span.end {
            return true;
        }
        self.visible_source_pair(reference, declaration).is_some()
    }

    fn visible_source_pair(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> Option<(&SourceFile, &SourceFile)> {
        let reference = self.file_at(reference)?;
        let declaration = self.file_at(declaration)?;
        self.reference_can_see_stratum_at(reference, declaration)
            .then_some((reference, declaration))
    }

    fn reference_can_see_stratum_at(
        &self,
        reference: &SourceFile,
        declaration: &SourceFile,
    ) -> bool {
        match declaration.resolution_stratum {
            SourceResolutionStratum::Base => true,
            SourceResolutionStratum::CurrentActivationExtension => {
                reference.dependency_scope == DependencyScope::Product
            }
            SourceResolutionStratum::DependencyActivationExtension => true,
        }
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    pub fn files(&self) -> impl Iterator<Item = &SourceFile> {
        self.files.iter().map(|row| &row.file)
    }

    /*
        This map with every unselected file's path and text removed. Two
        compiles whose selected files, identities and routing agree have equal
        views, whatever else the invocation's catalogue holds.
    */

    pub fn selected_files(&self) -> impl Iterator<Item = &SourceFile> {
        enum SelectedIter<'a> {
            All(
                std::iter::Chain<
                    std::slice::Iter<'a, Arc<AdmittedSource>>,
                    std::slice::Iter<'a, Arc<AdmittedSource>>,
                >,
            ),
            Explicit {
                files: &'a SourceFileRows,
                ids: std::slice::Iter<'a, SourceId>,
            },
        }
        impl<'a> Iterator for SelectedIter<'a> {
            type Item = &'a SourceFile;

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                match self {
                    Self::All(iter) => iter.next().map(|row| &row.file),
                    Self::Explicit { files, ids } => ids
                        .next()
                        .map(|id| &files.get(id.0).expect("selected source id in bounds").file),
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                match self {
                    Self::All(iter) => iter.size_hint(),
                    Self::Explicit { ids, .. } => ids.size_hint(),
                }
            }
        }
        match &self.selected_ids {
            Some(ids) => SelectedIter::Explicit {
                files: &self.files,
                ids: ids.iter(),
            },
            None => SelectedIter::All(self.files.iter()),
        }
    }

    /// Precomputed BLAKE3 content digest of the admitted bytes for `source_id`.
    pub fn content_digest(&self, source_id: SourceId) -> Option<[u8; 32]> {
        self.files.get(source_id.0).map(|row| row.content_digest)
    }

    fn refresh_selected_toolchain_identities(&mut self) {
        self.selected_toolchain_identities =
            build_selected_toolchain_identities(&self.files, &self.selection);
    }

    fn insert_selected_toolchain_identity(&mut self, source_id: SourceId) {
        let Some(digest) = self
            .files
            .get(source_id.0)
            .and_then(|source| source.toolchain_digest())
        else {
            return;
        };
        match (&mut self.selected_toolchain_identities, digest) {
            (Ok(identities), Ok(hash)) => {
                if identities
                    .last()
                    .is_none_or(|(last_id, _)| last_id.0 < source_id.0)
                {
                    identities.push((source_id, *hash));
                } else {
                    match identities.binary_search_by_key(&source_id.0, |(id, _)| id.0) {
                        Ok(pos) => identities[pos] = (source_id, *hash),
                        Err(pos) => identities.insert(pos, (source_id, *hash)),
                    }
                }
            }
            (Ok(_), Err(error)) => {
                self.selected_toolchain_identities = Err(error.clone());
            }
            (Err(_), _) => {}
        }
    }

    /// Admitted toolchain revision digest for one source file in this map.
    pub fn toolchain_source_identity_digest(
        &self,
        source_id: SourceId,
    ) -> Result<[u8; 32], String> {
        let file = self
            .get(source_id)
            .ok_or_else(|| format!("source `{}` is absent from the source map", source_id.0))?;
        match self
            .files
            .get(source_id.0)
            .and_then(|source| source.toolchain_digest())
        {
            Some(digest) => digest.clone(),
            None => source_admission::source_identity::toolchain_source_identity_digest(file),
        }
    }

    /// Sorted `(SourceId, [u8; 32])` toolchain identity table for all currently
    /// selected toolchain files in this map, computed once at admission.
    pub fn toolchain_source_identities(&self) -> Result<&[(SourceId, [u8; 32])], String> {
        match &self.selected_toolchain_identities {
            Ok(entries) => Ok(entries.as_slice()),
            Err(error) => Err(error.clone()),
        }
    }

    /// Sorted `(SourceId, [u8; 32])` toolchain identity table for the selected
    /// toolchain files matching `keep`, reusing the digests computed at admission.
    pub fn toolchain_source_identities_matching(
        &self,
        mut keep: impl FnMut(&SourceFile) -> bool,
    ) -> Result<Vec<(SourceId, [u8; 32])>, String> {
        let mut identities = Vec::new();
        let mut visit = |source: &Arc<AdmittedSource>| -> Result<(), String> {
            let file = &source.file;
            if keep(file)
                && let Some(digest) = source.toolchain_digest()
            {
                identities.push((file.source_id, digest.clone()?));
            }
            Ok(())
        };
        if let Some(ids) = &self.selected_ids {
            for &id in ids {
                visit(self.files.get(id.0).expect("selected source id in bounds"))?;
            }
        } else {
            for source in self.files.iter() {
                if self.selection.includes(source.file.source_id) {
                    visit(source)?;
                }
            }
        }
        if !identities.windows(2).all(|pair| pair[0].0.0 <= pair[1].0.0) {
            identities.sort_unstable_by_key(|(source_id, _)| source_id.0);
        }
        Ok(identities)
    }

    pub fn text_at(&self, source_span: SourceSpan) -> &str {
        self.get(source_span.source_id)
            .map(|file| file.text_at(source_span.span))
            .unwrap_or("")
    }

    pub fn matching_source_ids(&self, path: &std::path::Path) -> Vec<u64> {
        self.files()
            .filter(|file| file.path == path)
            .map(|file| file.source_id.0 as u64)
            .collect()
    }

    /// Canonical encoding of admitted files and scope edges independent of the
    /// staging directory prefix of non-toolchain `package_root`s.
    pub fn canonical_core_inputs_bytes(
        &self,
        limits: record_storage::RecordLimits,
    ) -> Option<Vec<u8>> {
        self.encode_canonical_core_inputs(limits, false)
    }

    /// Canonical encoding restricted to currently selected files, their rejoins,
    /// and their package dependencies, independent of unselected catalogue entries.
    pub fn canonical_selected_core_inputs_bytes(
        &self,
        limits: record_storage::RecordLimits,
    ) -> Option<Vec<u8>> {
        self.encode_canonical_core_inputs(limits, true)
    }

    fn encode_canonical_core_inputs<'a>(
        &'a self,
        limits: record_storage::RecordLimits,
        selected_only: bool,
    ) -> Option<Vec<u8>> {
        #[derive(record_storage::Record)]
        enum CanonicalLocation<'a> {
            Toolchain {
                path: Cow<'a, str>,
                package_root: Cow<'a, str>,
            },
            Logical {
                root_ordinal: u64,
                logical_filename: Cow<'a, str>,
            },
            Raw {
                path: Cow<'a, str>,
                package_root: Cow<'a, str>,
            },
        }

        #[derive(record_storage::Record)]
        enum CanonicalRoot<'a> {
            Ordinal(u64),
            Raw(Cow<'a, str>),
        }

        #[derive(record_storage::Record)]
        struct CanonicalFile<'a> {
            source_id: SourceId,
            package_identity: Option<PackageKeyIdentity>,
            dependency_scope: DependencyScope,
            origin: SourceOrigin,
            resolution_stratum: SourceResolutionStratum,
            source_digest: [u8; 32],
            location: CanonicalLocation<'a>,
        }

        // The wire ordinal follows first encounter, independently of path order.
        // Catalogue prefixes can contain thousands of distinct package roots.
        let mut distinct_roots = SortedKeyMap::<(u64, &std::path::Path), u64>::new();
        let row_capacity = if selected_only {
            self.selected_ids
                .as_ref()
                .map_or(self.files.len(), Vec::len)
        } else {
            self.files.len()
        };
        let mut files = Vec::with_capacity(row_capacity);
        let mut kept_packages = Vec::new();
        let mut push_row = |row: &'a Arc<AdmittedSource>| {
            let file = &row.file;
            if selected_only
                && let Some(pkg) = file.package_identity
                && kept_packages.last() != Some(&pkg)
            {
                kept_packages.push(pkg);
            }
            let location = if file.origin.is_toolchain() {
                CanonicalLocation::Toolchain {
                    path: file.path.to_string_lossy(),
                    package_root: file.package_root.to_string_lossy(),
                }
            } else {
                let root = (row.root_hash, file.package_root.as_path());
                let root_ordinal = match distinct_roots.get(&root) {
                    Some(&ordinal) => ordinal,
                    None => {
                        let ordinal = distinct_roots.entries.len() as u64;
                        distinct_roots.insert(root, ordinal);
                        ordinal
                    }
                };
                match &row.logical_filename {
                    Ok(logical_filename) => CanonicalLocation::Logical {
                        root_ordinal,
                        logical_filename: Cow::Borrowed(logical_filename.as_str()),
                    },
                    _ => CanonicalLocation::Raw {
                        path: file.path.to_string_lossy(),
                        package_root: file.package_root.to_string_lossy(),
                    },
                }
            };
            let source_digest = row.digest.as_ref().copied().unwrap_or(row.content_digest);
            files.push(CanonicalFile {
                source_id: file.source_id,
                package_identity: file.package_identity,
                dependency_scope: file.dependency_scope,
                origin: file.origin,
                resolution_stratum: file.resolution_stratum,
                source_digest,
                location,
            });
        };
        if selected_only {
            if let Some(ids) = &self.selected_ids {
                for &id in ids {
                    push_row(self.files.get(id.0).expect("selected source id in bounds"));
                }
            } else {
                for row in self.files.iter() {
                    if self.selection.includes(row.file.source_id) {
                        push_row(row);
                    }
                }
            }
        } else {
            for row in self.files.iter() {
                push_row(row);
            }
        }

        let encode_root = |root: &'a std::path::Path| -> CanonicalRoot<'a> {
            distinct_roots
                .get(&(arena::BuildIndexHasher.hash_one(root), root))
                .copied()
                .map_or_else(
                    move || CanonicalRoot::Raw(root.to_string_lossy()),
                    CanonicalRoot::Ordinal,
                )
        };
        let query_dependencies = self
            .query_dependencies
            .as_ref()
            .map(|(root, edges)| (encode_root(root), edges.clone()));
        let returned_product = self.returned_product.as_ref().map(|returned| {
            (
                encode_root(&returned.root),
                returned.build,
                returned.product,
            )
        });

        let mut output = RecordWriter::new(limits);
        output
            .record(|output| {
                files.write(output)?;
                if selected_only {
                    SourceSelection::All.write(output)?;
                    let rejoins: Vec<_> = self
                        .source_rejoins
                        .iter()
                        .copied()
                        .filter(|(orig, sel)| {
                            self.selection.includes(*orig) || self.selection.includes(*sel)
                        })
                        .collect();
                    rejoins.write(output)?;
                    finalize_sorted_package_identities(&mut kept_packages);
                    let mut kept_cursor = 0usize;
                    let matching_deps: Vec<_> = self
                        .product_dependencies
                        .iter()
                        .filter(|(pkg, _)| {
                            sorted_contains_monotonic(&kept_packages, &mut kept_cursor, pkg)
                        })
                        .collect();
                    output.sequence(matching_deps.len())?;
                    for (pkg, edges) in matching_deps {
                        pkg.write(output)?;
                        edges.write(output)?;
                    }
                } else {
                    self.selection.write(output)?;
                    Cow::Borrowed(self.source_rejoins.as_slice()).write(output)?;
                    self.product_dependencies.write(output)?;
                }
                query_dependencies.write(output)?;
                returned_product.write(output)?;
                Ok(())
            })
            .ok()?;
        Some(output.finish())
    }

    /// Verifies that `other` matches `self` semantically for pre-checked core
    /// reuse, allowing relocated non-toolchain `package_root`s under a strict
    /// bijection with identical logical filenames and contents.
    pub fn equivalent_for_core_reuse(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        if self.files.len() != other.files.len()
            || self.selection != other.selection
            || self.source_rejoins != other.source_rejoins
            || self.product_dependencies != other.product_dependencies
        {
            return false;
        }
        let mut root_pairs: Vec<(&std::path::Path, &std::path::Path)> = Vec::new();
        for (current, candidate) in self.files.iter().zip(other.files.iter()) {
            let left = &current.file;
            let right = &candidate.file;
            if left.source_id != right.source_id
                || left.origin != right.origin
                || left.dependency_scope != right.dependency_scope
                || left.resolution_stratum != right.resolution_stratum
                || left.package_identity != right.package_identity
                || (!Arc::ptr_eq(&left.source, &right.source) && left.source != right.source)
            {
                return false;
            }
            if left.origin.is_toolchain() {
                if left.path != right.path || left.package_root != right.package_root {
                    return false;
                }
                continue;
            }
            let left_root = left.package_root.as_path();
            let right_root = right.package_root.as_path();
            if let Some((_, existing_right)) = root_pairs
                .iter()
                .find(|(existing_left, _)| *existing_left == left_root)
            {
                if *existing_right != right_root {
                    return false;
                }
            } else if root_pairs
                .iter()
                .any(|(_, existing_right)| *existing_right == right_root)
            {
                return false;
            } else {
                root_pairs.push((left_root, right_root));
            }
            let same_name = match (&current.logical_filename, &candidate.logical_filename) {
                (Ok(a), Ok(b)) => a == b,
                _ => left.path == right.path && left.package_root == right.package_root,
            };
            if !same_name {
                return false;
            }
        }
        let roots_match = |left_root: &std::path::Path, right_root: &std::path::Path| -> bool {
            if let Some((_, mapped)) = root_pairs
                .iter()
                .find(|(existing_left, _)| *existing_left == left_root)
            {
                *mapped == right_root
            } else if root_pairs
                .iter()
                .any(|(_, existing_right)| *existing_right == right_root)
            {
                false
            } else {
                left_root == right_root
            }
        };
        let query_ok = match (&self.query_dependencies, &other.query_dependencies) {
            (Some((left_root, left_edges)), Some((right_root, right_edges))) => {
                left_edges == right_edges && roots_match(left_root, right_root)
            }
            (None, None) => true,
            _ => false,
        };
        if !query_ok {
            return false;
        }
        match (&self.returned_product, &other.returned_product) {
            (Some(left), Some(right)) => {
                left.build == right.build
                    && left.product == right.product
                    && roots_match(&left.root, &right.root)
            }
            (None, None) => true,
            _ => false,
        }
    }

    /// Build a base `SourceMap` keeping only files accepted by `keep`, while
    /// replacing interior gaps with neutral placeholders so `SourceId`s stay aligned.
    /// Later catalogue admissions cannot change any coordinate in this base.
    pub fn masked_for_base(&self, mut keep: impl FnMut(&SourceFile) -> bool) -> Self {
        let mut kept_flags: Vec<_> = self
            .files()
            .map(|file| self.source_is_selected(file.source_id) && keep(file))
            .collect();
        let len = kept_flags
            .iter()
            .rposition(|selected| *selected)
            .map_or(0, |last| last + 1);
        kept_flags.truncate(len);
        let mut files = Vec::with_capacity(len);
        let mut kept_packages = Vec::new();
        let mut selected_ids = Vec::new();
        let empty_source: Arc<str> = Arc::from("");
        let empty_digest = source_provenance::source_content_digest(b"");
        let empty_root_hash = arena::BuildIndexHasher.hash_one(std::path::Path::new(""));
        let mut empty_logical_filename: Option<Result<String, String>> = None;
        for (index, row) in self.files.iter().take(len).enumerate() {
            let file = &row.file;
            if kept_flags[index] {
                selected_ids.push(file.source_id);
                if let Some(pkg) = file.package_identity
                    && kept_packages.last() != Some(&pkg)
                {
                    kept_packages.push(pkg);
                }
                files.push(Arc::clone(row));
            } else {
                let placeholder = SourceFile {
                    source_id: file.source_id,
                    path: PathBuf::new(),
                    package_root: PathBuf::new(),
                    package_identity: None,
                    dependency_scope: DependencyScope::Product,
                    origin: SourceOrigin::User,
                    resolution_stratum: SourceResolutionStratum::Base,
                    source: Arc::clone(&empty_source),
                };
                let logical_filename = empty_logical_filename
                    .get_or_insert_with(|| placeholder.logical_filename())
                    .clone();
                files.push(Arc::new(AdmittedSource {
                    file: placeholder,
                    root_hash: empty_root_hash,
                    bundled: None,
                    logical_filename,
                    content_digest: empty_digest,
                    digest: Ok(empty_digest),
                }));
            }
        }
        finalize_sorted_package_identities(&mut kept_packages);
        let files = SourceFileRows::from_local(files);
        let selection = SourceSelection::Explicit(kept_flags);
        let selected_toolchain_identities = build_selected_toolchain_identities(&files, &selection);
        let source_rejoins = self
            .source_rejoins
            .iter()
            .copied()
            .filter(|(orig, sel)| selection.includes(*orig) && selection.includes(*sel))
            .collect();
        let mut kept_cursor = 0usize;
        let product_dependencies = ProductDependencies {
            entries: self
                .product_dependencies
                .iter()
                .filter(|(pkg, _)| sorted_contains_monotonic(&kept_packages, &mut kept_cursor, pkg))
                .map(|(pkg, edges)| (*pkg, edges.clone()))
                .collect(),
        };
        Self {
            files,
            selected_toolchain_identities,
            selection,
            selected_ids: Some(selected_ids),
            verified_catalogue: None,
            has_non_deduplicated_selection: true,
            source_rejoins,
            product_dependencies,
            query_dependencies: None,
            returned_product: None,
        }
    }

    /// Checks whether every selected file in `self` and `other` matches (ignoring
    /// unselected masked placeholder slots and unselected package dependency edges).
    pub fn equivalent_selected_for_base_reuse(&self, other: &Self) -> bool {
        if self.files.len() != other.files.len() || self.selection != other.selection {
            return false;
        }
        let matching_rejoins =
            other.source_rejoins.iter().copied().filter(|(orig, sel)| {
                self.selection.includes(*orig) && self.selection.includes(*sel)
            });
        if !self.source_rejoins.iter().copied().eq(matching_rejoins) {
            return false;
        }
        let mut kept_packages = Vec::new();
        for (index, (left, right)) in self.files().zip(other.files()).enumerate() {
            if !self.selection.includes(SourceId(index)) {
                continue;
            }
            if left != right {
                return false;
            }
            if let Some(pkg) = left.package_identity
                && kept_packages.last() != Some(&pkg)
            {
                kept_packages.push(pkg);
            }
        }
        finalize_sorted_package_identities(&mut kept_packages);
        let mut kept_cursor = 0usize;
        self.product_dependencies
            .iter()
            .eq(other.product_dependencies.iter().filter(|(pkg, _)| {
                sorted_contains_monotonic(&kept_packages, &mut kept_cursor, pkg)
            }))
    }
}

fn finalize_sorted_package_identities(packages: &mut Vec<PackageKeyIdentity>) {
    if packages.windows(2).any(|pair| pair[0] >= pair[1]) {
        packages.sort_unstable();
        packages.dedup();
    }
}

fn sorted_contains_monotonic<T: Ord>(sorted: &[T], cursor: &mut usize, target: &T) -> bool {
    while *cursor < sorted.len() && sorted[*cursor] < *target {
        *cursor += 1;
    }
    *cursor < sorted.len() && sorted[*cursor] == *target
}

fn same_package_files(left: &SourceFile, right: &SourceFile) -> bool {
    match (left.package_identity, right.package_identity) {
        (Some(left), Some(right)) => left == right,
        (None, None) => left.origin == right.origin && left.package_root == right.package_root,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use source_text::Span;
    use std::path::PathBuf;
    use std::sync::Arc;

    use super::{
        DependencyScope, SourceFile, SourceId, SourceMap, SourceOrigin, SourceResolutionStratum,
        SourceSpan,
    };
    use source_provenance::PackageKeyIdentity;

    #[test]
    fn two_files_cannot_claim_the_same_logical_filename_without_an_import() {
        let mut sources = SourceMap::default();
        let root = PathBuf::from("package");
        let other = PathBuf::from("other");
        let key = PackageKeyIdentity::from_digest([41; 32]).unwrap();
        let mut add = |root: &PathBuf, path: &str, owner, stratum, scope| {
            sources.add_checked_instance(
                root.join(path),
                "",
                root.clone(),
                owner,
                SourceOrigin::User,
                stratum,
                scope,
            );
        };
        use SourceResolutionStratum::{Base, DependencyActivationExtension};
        add(
            &root,
            "api/value.omg",
            Some(key),
            Base,
            DependencyScope::Product,
        );
        add(
            &root,
            "api/value.omg",
            Some(key),
            Base,
            DependencyScope::Build,
        );
        add(
            &other,
            "api/value.omg",
            None,
            Base,
            DependencyScope::Product,
        );
        add(
            &root,
            ".omega/generated/api/value.omg",
            Some(key),
            DependencyActivationExtension,
            DependencyScope::Product,
        );
        assert_eq!(
            sources.validate_logical_filenames().unwrap_err(),
            "more than one source was admitted as logical file `api/value.omg` in the same package and source context"
        );
        sources.retain_selected_sources(|file| file.resolution_stratum == Base);
        sources.validate_logical_filenames().unwrap();
    }

    #[test]
    fn only_the_issuing_build_describes_its_returned_product() {
        use DependencyScope::{Build, Product};
        let mut sources = SourceMap::default();
        let owner = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let build_owner = owner(1);
        let product_owner = owner(2);
        let dep = owner(3);
        let root = PathBuf::from("project");
        let mut add = |root: &PathBuf, name: &str, owner, scope| {
            let id = sources
                .add_checked_instance(
                    root.join(name),
                    "",
                    root.clone(),
                    Some(owner),
                    SourceOrigin::User,
                    SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            SourceSpan::new(id, Span::default())
        };
        let build = add(&root, "build.omg", build_owner, Build);
        let product = add(&root, "main.omg", product_owner, Product);
        let foreign = add(&root, "other.omg", dep, Product);
        let other_root = add(
            &PathBuf::from("elsewhere"),
            "main.omg",
            product_owner,
            Product,
        );
        let other_build = add(&root, "other_build.omg", product_owner, Build);
        sources.retain_product_dependency_scope([(product_owner, "dep", dep)]);
        let without_receipt = sources.clone();
        assert!(!sources.describes_own_product(build, product));
        sources.retain_returned_product(root, build_owner, product_owner);
        assert!(sources.describes_own_product(build, product));
        assert!(!sources.same_package(build, product));
        assert!(!sources.same_checked_instance(build, product));
        for other in [foreign, other_root, other_build] {
            assert!(!sources.describes_own_product(build, other));
        }
        assert!(!sources.describes_own_product(other_build, product));
        assert_eq!(sources.product_dependency_at(build, "dep"), Some(dep));
        assert_eq!(without_receipt.product_dependency_at(build, "dep"), None);
        assert!(!sources.same_product_dependency_scope(&without_receipt, build_owner));
        assert!(sources.same_product_dependency_scope(&without_receipt, product_owner));
        sources.retain_selected_sources(|file| file.source_id != product.source_id);
        assert!(!sources.describes_own_product(build, product));
    }

    #[test]
    fn source_span_carries_source_identity() {
        let file = SourceFile {
            source_id: SourceId(7),
            path: PathBuf::from("main.omg"),
            package_root: PathBuf::from("."),
            package_identity: None,
            dependency_scope: DependencyScope::Product,
            origin: SourceOrigin::User,
            resolution_stratum: SourceResolutionStratum::Base,
            source: Arc::from("machine main {}"),
        };
        let span = file.source_span(Span::new(8, 12));

        assert_eq!(span.source_id, SourceId(7));
        assert_eq!(file.text_at(span.span), "main");
    }

    #[test]
    fn retained_descriptions_use_visibility_in_the_captured_product() {
        use DependencyScope::{Build, Product};
        use SourceOrigin::{Toolchain, User};
        use SourceResolutionStratum::{Base, CurrentActivationExtension};

        let owner = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let dependency = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let mut sources = SourceMap::default();
        sources.retain_product_dependency_scope([(owner, "protocol", dependency)]);
        let mut visible = |origin, scope, stratum, package, public| {
            let file = sources
                .add_checked_instance(
                    PathBuf::from("record.omg"),
                    "",
                    PathBuf::from("."),
                    package,
                    origin,
                    stratum,
                    scope,
                )
                .clone();
            let mut hidden = sources.clone();
            hidden.retain_selected_sources(|_| false);
            assert!(!hidden.product_description_visible(owner, &file, public));
            sources.product_description_visible(owner, &file, public)
        };
        assert!(visible(
            User,
            Product,
            CurrentActivationExtension,
            Some(owner),
            false
        ));
        assert!(visible(User, Product, Base, Some(dependency), true));
        assert!(!visible(User, Product, Base, Some(dependency), false));
        assert!(visible(Toolchain, Product, Base, None, true));
        assert!(!visible(
            Toolchain,
            Product,
            CurrentActivationExtension,
            None,
            true
        ));
        assert!(!visible(User, Build, Base, Some(owner), true));
    }

    #[test]
    fn query_aliases_stay_in_the_unowned_authors_captured_scope() {
        let mut sources = SourceMap::default();
        let root = PathBuf::from("query-root");
        let selected = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let foreign = PackageKeyIdentity::from_digest([5; 32]).unwrap();
        let foreign_target = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let local = sources
            .add_with_metadata(
                root.join("build.omg"),
                String::new(),
                root.clone(),
                None,
                SourceOrigin::User,
            )
            .source_id;
        let helper = sources
            .add_with_metadata(
                PathBuf::from("helper/build.omg"),
                String::new(),
                PathBuf::from("helper"),
                Some(foreign),
                SourceOrigin::User,
            )
            .source_id;
        let toolchain = sources
            .add_with_metadata(
                root.join("prelude.omg"),
                String::new(),
                root.clone(),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let other = sources
            .add_with_metadata(
                PathBuf::from("unbound/build.omg"),
                String::new(),
                PathBuf::from("unbound"),
                None,
                SourceOrigin::User,
            )
            .source_id;
        sources.retain_product_dependency_scope([(foreign, "dep", foreign_target)]);
        sources
            .retain_query_dependencies(root.clone(), [("dep".into(), selected)])
            .unwrap();
        let at = |source| SourceSpan::new(source, Span::new(0, 0));
        assert_eq!(
            sources.product_dependency_at(at(local), "dep"),
            Some(selected)
        );
        assert_eq!(
            sources.product_dependency_at(at(helper), "dep"),
            Some(foreign_target)
        );
        assert_eq!(sources.product_dependency_at(at(toolchain), "dep"), None);
        assert_eq!(sources.product_dependency_at(at(other), "dep"), None);
        assert_eq!(sources.product_dependency_at(at(local), "missing"), None);
        assert_eq!(
            sources.get(local).unwrap().package_identity,
            None,
            "query routing must not assign a final declaration owner"
        );
        assert!(
            sources
                .retain_query_dependencies(root, [("dep".into(), foreign)])
                .is_err()
        );
        assert_eq!(
            sources.product_dependency_at(at(local), "dep"),
            Some(selected)
        );
    }

    #[test]
    fn invalid_source_span_resolves_to_empty_text() {
        let sources = SourceMap::default();
        let source_span = SourceSpan::new(SourceId(99), Span::new(0, 4));

        assert_eq!(sources.text_at(source_span), "");
    }

    #[test]
    fn authored_visibility_requires_both_source_files() {
        let mut sources = SourceMap::default();
        let known = sources
            .add(PathBuf::from("main.omg"), String::from("name"))
            .source_span(Span::new(0, 4));
        let missing = SourceSpan::new(SourceId(99), Span::new(0, 4));
        assert!(sources.reference_can_see_declaration(known, known));
        assert!(sources.reference_can_see_stratum(known, known));
        for (reference, declaration) in [(missing, known), (known, missing), (missing, missing)] {
            assert!(!sources.reference_can_see_declaration(reference, declaration));
            assert!(!sources.reference_can_see_stratum(reference, declaration));
        }
    }

    #[test]
    fn source_free_reference_remains_permissive_with_an_extension_declaration() {
        let mut sources = SourceMap::default();
        let extension = sources
            .add_with_metadata_and_resolution_stratum(
                PathBuf::from(".omega/generated/extension.omg"),
                String::from("data Extension {}"),
                PathBuf::from("."),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::CurrentActivationExtension,
            )
            .source_span(Span::new(5, 14));
        let source_free = sources
            .add(PathBuf::from("main.omg"), String::new())
            .source_span(Span::new(0, 0));

        assert!(sources.reference_can_see_declaration(SourceSpan::default(), extension));
        assert!(sources.reference_can_see_declaration(source_free, extension));
    }

    #[test]
    fn handwritten_and_generated_files_share_the_frozen_dependency_instance() {
        let kit = PackageKeyIdentity::from_digest([3; 32]).expect("nonzero identity");
        let consumer = PackageKeyIdentity::from_digest([4; 32]).expect("nonzero identity");
        let mut sources = SourceMap::default();
        let authored = sources
            .add_with_metadata(
                PathBuf::from("kit/main.omg"),
                String::from("public machine value() -> i32 { generated_value() }"),
                PathBuf::from("kit"),
                Some(kit),
                SourceOrigin::User,
            )
            .source_span(Span::new(29, 44));
        let generated = sources
            .add_with_metadata_and_resolution_stratum(
                PathBuf::from("kit/.omega/generated/generated.omg"),
                String::from("public machine generated_value() -> i32 { seed() }"),
                PathBuf::from("kit"),
                Some(kit),
                SourceOrigin::User,
                SourceResolutionStratum::DependencyActivationExtension,
            )
            .source_span(Span::new(12, 27));
        let generated_reference = SourceSpan::new(generated.source_id, Span::new(39, 43));
        let importer = sources
            .add_with_metadata(
                PathBuf::from("app/main.omg"),
                String::from("use {kit}/main.omg; machine entry() -> i32 { |main|::value() }"),
                PathBuf::from("app"),
                Some(consumer),
                SourceOrigin::User,
            )
            .source_span(Span::new(45, 58));

        assert!(sources.reference_can_see_declaration(authored, generated));
        assert!(sources.reference_can_see_declaration(importer, generated));
        assert!(sources.reference_can_see_declaration(generated_reference, authored));
        assert!(sources.reference_can_see_declaration(generated_reference, generated));
        assert!(sources.same_checked_instance(authored, generated));
    }

    #[test]
    fn reconciled_package_identity_supersedes_source_root_spelling() {
        let first_identity = PackageKeyIdentity::from_digest([1; 32]).expect("nonzero identity");
        let second_identity = PackageKeyIdentity::from_digest([2; 32]).expect("nonzero identity");
        let mut sources = SourceMap::default();
        let first = sources
            .add_with_metadata(
                PathBuf::from("cache/a.omg"),
                String::new(),
                PathBuf::from("cache"),
                Some(first_identity),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let second = sources
            .add_with_metadata(
                PathBuf::from("cache/b.omg"),
                String::new(),
                PathBuf::from("cache"),
                Some(second_identity),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let relocated = sources
            .add_with_metadata(
                PathBuf::from("other/c.omg"),
                String::new(),
                PathBuf::from("other"),
                Some(first_identity),
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let span = |source_id| SourceSpan::new(source_id, Span::new(0, 0));
        assert!(!sources.same_package(span(first), span(second)));
        assert!(sources.same_package(span(first), span(relocated)));
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;
    use source_admission::source_identity::*;
    use source_provenance::{ConsumedSourceUnit, ConsumedSourceUnitKind};

    fn toolchain(root: &str) -> SourceFile {
        let mut sources = SourceMap::default();
        let root = std::path::PathBuf::from(root).join("core");
        sources
            .add_with_metadata(
                root.join("numbers.omg"),
                "machine answer() -> u64 { 16 }".into(),
                root,
                None,
                SourceOrigin::Toolchain,
            )
            .clone()
    }

    #[test]
    fn toolchain_protocol_is_stable_across_physical_roots_and_source_ids() {
        let first = toolchain("first/toolchain");
        let mut relocated = toolchain("different/cache");
        relocated.source_id = source_text::SourceId(417);
        let digest = toolchain_source_identity_digest(&first).expect("identity");
        let hexadecimal = digest
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert_eq!(
            hexadecimal,
            "ad0299a92ab99ab06d8f44b1fdda63445a4bebc55beb39c00ef0d0261c558450"
        );
        assert_eq!(
            digest,
            toolchain_source_identity_digest(&relocated).expect("relocated identity")
        );
        relocated.source = "machine answer() -> u64 { 17 }".into();
        assert_ne!(
            digest,
            toolchain_source_identity_digest(&relocated).expect("changed identity")
        );
    }

    #[test]
    fn closed_contract_identity_retains_role_without_granting_core_exposure() {
        let mut file = toolchain("toolchain");
        let core = toolchain_source_identity_digest(&file).expect("core identity");
        file.origin = SourceOrigin::ToolchainContract;
        let contract = consumed_source_unit(&file, false).expect("contract identity");
        assert_eq!(contract.kind(), ConsumedSourceUnitKind::ToolchainContract);
        let encoded = canonical_source_entry(&file).expect("canonical contract");
        assert_eq!(encoded[0], 5);
        let digest = toolchain_source_identity_digest(&file).expect("contract digest");
        assert_ne!(core, digest, "changing exposure changes admission identity");
        assert_eq!(
            toolchain_source_identities([&file]).unwrap(),
            vec![(file.source_id, digest)]
        );
        assert_eq!(
            ConsumedSourceUnit::from_retained(
                contract.kind(),
                contract.package(),
                contract.toolchain_namespace().map(str::to_owned),
                contract.relative_path().to_vec(),
                contract.byte_count(),
                contract.content_digest(),
            )
            .unwrap(),
            contract,
        );
        assert!(consumed_source_unit(&file, true).is_err());
        file.path = "<build-prelude>".into();
        assert!(consumed_source_unit(&file, false).is_err());
    }

    #[test]
    fn changing_toolchain_role_does_not_share_an_unbound_namespace() {
        let core = toolchain("toolchain");
        let mut contract = core.clone();
        contract.source_id = source_text::SourceId(1);
        contract.origin = SourceOrigin::ToolchainContract;
        let core_span = core.source_span(source_text::Span::new(0, 4));
        let contract_span = contract.source_span(source_text::Span::new(0, 4));
        let sources = SourceMap::from_files(vec![core, contract]);
        assert!(!sources.same_package(core_span, contract_span));
        assert!(!sources.same_checked_instance(core_span, contract_span));
    }

    #[test]
    fn source_identity_does_not_grant_toolchain_or_generated_authority() {
        let mut file = toolchain("toolchain");
        assert!(
            consumed_source_unit(&file, true)
                .expect_err("generated toolchain")
                .contains("generated-source custody")
        );
        file.origin = SourceOrigin::User;
        assert!(
            toolchain_source_identity_digest(&file)
                .expect_err("user source")
                .contains("non-toolchain")
        );
        assert!(
            consumed_source_unit(&file, false)
                .expect_err("missing package")
                .contains("no reconciled package identity")
        );
    }

    #[test]
    fn generated_coordinates_retain_checked_scope_but_authored_bytes_share() {
        let mut file = toolchain("package");
        file.origin = SourceOrigin::User;
        file.package_identity = source_provenance::PackageKeyIdentity::from_digest([1; 32]);
        let authored = consumed_source_unit(&file, false).expect("authored");
        let generated = consumed_source_unit(&file, true).expect("generated");
        file.dependency_scope = source_provenance::DependencyScope::Build;
        assert_eq!(
            authored,
            consumed_source_unit(&file, false).expect("authored Build")
        );
        assert_ne!(
            generated,
            consumed_source_unit(&file, true).expect("generated Build")
        );
    }

    #[test]
    fn bundled_core_identity_is_authenticated_at_admission_and_record_decode() {
        let layout_text =
            std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreLayout)).unwrap();
        let mut sources = SourceMap::default();
        let core_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/memory/layout.omg"),
                layout_text.to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let user_id = sources
            .add_with_metadata(
                PathBuf::from("/workspace/layout.omg"),
                layout_text.to_owned(),
                PathBuf::from("/workspace"),
                None,
                SourceOrigin::User,
            )
            .source_id;
        let edited_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/memory/layout.omg"),
                format!("{layout_text}\n// edited"),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let wrong_path_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/other.omg"),
                layout_text.to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let packaged_id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/memory/layout.omg"),
                layout_text.to_owned(),
                PathBuf::from("/compiler/core"),
                source_provenance::PackageKeyIdentity::from_digest([7; 32]),
                SourceOrigin::Toolchain,
            )
            .source_id;

        assert_eq!(
            sources.bundled_core_file(core_id),
            Some(BundledFile::CoreLayout)
        );
        assert_eq!(sources.bundled_core_file(user_id), None);
        assert_eq!(sources.bundled_core_file(edited_id), None);
        assert_eq!(sources.bundled_core_file(wrong_path_id), None);
        assert_eq!(sources.bundled_core_file(packaged_id), None);

        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&sources, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(restored, sources);
        assert_eq!(
            restored.bundled_core_file(core_id),
            Some(BundledFile::CoreLayout)
        );
        assert_eq!(restored.bundled_core_file(user_id), None);
        assert_eq!(restored.bundled_core_file(edited_id), None);
        assert_eq!(restored.bundled_core_file(wrong_path_id), None);
        assert_eq!(restored.bundled_core_file(packaged_id), None);
    }

    /*
        Build companions are recognized once at admission: each needs its
        installed supplier, package directory, package-relative path and exact
        bytes. A copy from any other supplier, an edited file, or a core file
        is not a companion, and decoding re-authenticates the same answer.
    */
    #[test]
    fn build_companions_are_authenticated_at_admission_and_record_decode() {
        let text = |file| {
            std::str::from_utf8(bundled_declarations::build_companion_bytes(file))
                .unwrap()
                .to_owned()
        };
        let streams = text(BuildCompanionFile::SandboxStreams);
        let program = text(BuildCompanionFile::BuildProgram);
        let network = text(BuildCompanionFile::SandboxDatagram);
        let filesystem = text(BuildCompanionFile::SystemFilesystem);
        let package = source_provenance::PackageKeyIdentity::from_digest([7; 32]);
        let mut sources = SourceMap::default();
        let mut admit = |path: &str, text: &str, root: &str, packaged: bool, origin| {
            sources
                .add_with_metadata(
                    PathBuf::from(path),
                    text.to_owned(),
                    PathBuf::from(root),
                    package.filter(|_| packaged),
                    origin,
                )
                .source_id
        };
        let library = SourceOrigin::ToolchainLibrary;
        let streams_id = admit(
            "/compiler/core/sandbox/streams.omg",
            &streams,
            "/compiler/core",
            false,
            library,
        );
        let program_id = admit(
            "/compiler/build/program.omg",
            &program,
            "/compiler/build",
            false,
            library,
        );
        let network_id = admit(
            "/compiler/core/sandbox/datagram.omg",
            &network,
            "/compiler/core",
            false,
            library,
        );
        let user_network_id = admit(
            "/workspace/core/sandbox/datagram.omg",
            &network,
            "/workspace/core",
            false,
            SourceOrigin::User,
        );
        let edited_network_id = admit(
            "/compiler/core/sandbox/datagram.omg",
            &network.replace("::NetworkSend", "::NetworkReceive"),
            "/compiler/core",
            false,
            library,
        );
        let filesystem_id = admit(
            "/compiler/system/filesystem/filesystem.omg",
            &filesystem,
            "/compiler/system",
            true,
            SourceOrigin::User,
        );
        let user_streams_id = admit(
            "/workspace/core/sandbox/streams.omg",
            &streams,
            "/workspace/core",
            false,
            SourceOrigin::User,
        );
        let packaged_program_id = admit(
            "/compiler/build/program.omg",
            &program,
            "/compiler/build",
            true,
            library,
        );
        let edited_program_id = admit(
            "/compiler/build/program.omg",
            &format!("{program}\n// edited"),
            "/compiler/build",
            false,
            library,
        );
        let wrong_directory_id = admit(
            "/compiler/tools/program.omg",
            &program,
            "/compiler/tools",
            false,
            library,
        );
        let unowned_filesystem_id = admit(
            "/compiler/system/filesystem/filesystem.omg",
            &filesystem,
            "/compiler/system",
            false,
            SourceOrigin::User,
        );
        let expected = [
            (streams_id, Some(BuildCompanionFile::SandboxStreams)),
            (program_id, Some(BuildCompanionFile::BuildProgram)),
            (network_id, Some(BuildCompanionFile::SandboxDatagram)),
            (user_network_id, None),
            (edited_network_id, None),
            (filesystem_id, Some(BuildCompanionFile::SystemFilesystem)),
            (user_streams_id, None),
            (packaged_program_id, None),
            (edited_program_id, None),
            (wrong_directory_id, None),
            (unowned_filesystem_id, None),
        ];
        for (id, companion) in expected {
            assert_eq!(sources.build_companion_file(id), companion, "{id:?}");
            assert_eq!(sources.bundled_core_file(id), None, "{id:?}");
        }

        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&sources, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(restored, sources);
        for (id, companion) in expected {
            assert_eq!(restored.build_companion_file(id), companion, "{id:?}");
        }

        // Assigning a package owner re-runs companion recognition.
        let mut captured = SourceMap::default();
        let unowned = captured
            .add_with_metadata(
                PathBuf::from("/compiler/system/filesystem/filesystem.omg"),
                filesystem,
                PathBuf::from("/compiler/system"),
                None,
                SourceOrigin::User,
            )
            .source_id;
        assert_eq!(captured.build_companion_file(unowned), None);
        captured
            .bind_anonymous_owner(std::path::Path::new("/compiler/system"), package.unwrap())
            .unwrap();
        assert_eq!(
            captured.build_companion_file(unowned),
            Some(BuildCompanionFile::SystemFilesystem)
        );
    }

    #[test]
    fn admitted_toolchain_source_identities_match_fresh_digests_across_selection_and_decode() {
        let mut sources = SourceMap::default();
        let first = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/first.omg"),
                "machine first() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let user = sources
            .add_with_metadata(
                PathBuf::from("/workspace/app/main.omg"),
                "machine main() {}".to_owned(),
                PathBuf::from("/workspace/app"),
                source_provenance::PackageKeyIdentity::from_digest([3; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let second = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/second.omg"),
                "machine second() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::ToolchainContract,
            )
            .source_id;

        let fresh = source_admission::source_identity::toolchain_source_identities(
            sources.selected_files(),
        )
        .unwrap();
        let unqueried_clone = sources.clone();
        assert_eq!(
            sources.toolchain_source_identities().unwrap(),
            fresh.as_slice()
        );
        assert_eq!(sources, unqueried_clone);
        assert_eq!(
            sources.toolchain_source_identity_digest(first).unwrap(),
            fresh[0].1
        );
        assert_eq!(
            sources.toolchain_source_identity_digest(second).unwrap(),
            fresh[1].1
        );
        assert!(sources.toolchain_source_identity_digest(user).is_err());

        // Selection mutations invalidate the cached table while preserving exact digests.
        sources.retain_selected_sources(|file| file.source_id != second);
        let retained_fresh = source_admission::source_identity::toolchain_source_identities(
            sources.selected_files(),
        )
        .unwrap();
        assert_eq!(
            sources.toolchain_source_identities().unwrap(),
            retained_fresh.as_slice()
        );
        assert_eq!(retained_fresh.len(), 1);
        assert_eq!(retained_fresh[0].0, first);

        // Adding a new toolchain source invalidates the cached table.
        let third = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core/third.omg"),
                "machine third() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::ToolchainLibrary,
            )
            .source_id;
        let grown_fresh = source_admission::source_identity::toolchain_source_identities(
            sources.selected_files(),
        )
        .unwrap();
        assert_eq!(
            sources.toolchain_source_identities().unwrap(),
            grown_fresh.as_slice()
        );
        assert_eq!(grown_fresh.len(), 2);
        assert_eq!(grown_fresh[1].0, third);

        // Record round-trip restores an equal map with identical cached results.
        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&sources, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(restored, sources);
        assert_eq!(
            restored.toolchain_source_identities().unwrap(),
            grown_fresh.as_slice()
        );

        // Negative twin: a malformed toolchain source outside its root still refuses.
        let mut malformed = SourceMap::default();
        let bad = malformed
            .add_with_metadata(
                PathBuf::from("/elsewhere/bad.omg"),
                "machine bad() {}".to_owned(),
                PathBuf::from("/compiler/core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        assert!(malformed.toolchain_source_identity_digest(bad).is_err());
        assert!(malformed.toolchain_source_identities().is_err());
    }

    #[test]
    fn sorted_key_map_from_iter_deduplicates_keeping_last_value() {
        let map: SortedKeyMap<u32, &str> = [
            (3, "three-a"),
            (1, "one-a"),
            (3, "three-b"),
            (2, "two"),
            (1, "one-b"),
        ]
        .into_iter()
        .collect();
        let collected: Vec<(u32, &str)> = map.iter().map(|(&k, &v)| (k, v)).collect();
        assert_eq!(collected, vec![(1, "one-b"), (2, "two"), (3, "three-b")]);
    }

    #[test]
    fn canonical_root_numbers_follow_first_use_across_relocation() {
        let encode = |roots: [&str; 3], collide: bool| {
            let mut sources = SourceMap::default();
            for (n, root) in roots.into_iter().enumerate() {
                sources.add_with_metadata(
                    PathBuf::from(root).join(format!("{n}.omg")),
                    "same".to_owned(),
                    root.into(),
                    None,
                    SourceOrigin::User,
                );
            }
            if collide {
                for row in sources.files.materialize_local() {
                    std::sync::Arc::make_mut(row).root_hash = 0;
                }
            }
            sources
                .canonical_core_inputs_bytes(record_storage::RecordLimits::default())
                .unwrap()
        };
        let original = encode(["z", "a", "z"], false);
        assert_eq!(original, encode(["z", "a", "z"], true));
        assert_eq!(original, encode(["first", "second", "first"], false));
        assert_eq!(original, encode(["first", "second", "first/./"], false));
        assert_ne!(original, encode(["first", "second", "second"], true));
    }

    #[test]
    fn base_keeps_interior_coordinates_and_ignores_unselected_catalogue_growth() {
        let mut sources = SourceMap::default();
        sources.add("pkg/first.omg".into(), "first".into());
        sources.add("pkg/other.omg".into(), "other".into());
        sources.add("pkg/last.omg".into(), "last".into());
        let base =
            |sources: &SourceMap| sources.masked_for_base(|file| file.source_id != SourceId(1));
        let initial = base(&sources);
        assert!(!initial.source_is_selected(SourceId(1)));
        assert_eq!(initial.get(SourceId(2)).unwrap().source.as_ref(), "last");
        sources.add("pkg/extra.omg".into(), "later".into());
        assert_ne!(initial, base(&sources));
        sources.retain_selected_sources(|file| file.source_id != SourceId(3));
        let grown = base(&sources);
        assert_eq!(initial, grown);
        assert_eq!(sources.len(), 4);
        let limits = record_storage::RecordLimits::default();
        assert_eq!(
            initial.canonical_core_inputs_bytes(limits).unwrap(),
            grown.canonical_core_inputs_bytes(limits).unwrap()
        );
    }

    #[test]
    fn rewritten_snapshots_replace_only_the_changed_admission_and_its_digest() {
        let mut sources = SourceMap::default();
        sources.add("pkg/first.omg".into(), "first".into());
        sources.add("pkg/other.omg".into(), "other".into());
        let rewritten = sources
            .with_replaced_sources(&[(SourceId(0), Arc::from("new"))])
            .unwrap();
        assert!(Arc::ptr_eq(
            sources.files.get(1).unwrap(),
            rewritten.files.get(1).unwrap(),
        ));
        assert!(sources.retains_source_storage(&sources.clone()));
        assert!(!sources.retains_source_storage(&rewritten));
        assert_eq!(sources.get(SourceId(0)).unwrap().source.as_ref(), "first");
        let limits = record_storage::RecordLimits::default();
        let previous = sources.canonical_core_inputs_bytes(limits).unwrap();
        let updated = rewritten.canonical_core_inputs_bytes(limits).unwrap();
        assert_ne!(previous, updated);
        let bytes = record_storage::encode(&rewritten, limits).unwrap();
        let restored: SourceMap = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(
            restored.canonical_core_inputs_bytes(limits).unwrap(),
            updated
        );
        assert_eq!(restored, rewritten);
    }

    #[test]
    fn masked_for_base_and_reuse_handle_interleaved_package_identities() {
        let pkg_a = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();
        let pkg_c = PackageKeyIdentity::from_digest([3u8; 32]).unwrap();
        let mut sources = SourceMap::default();
        sources.add_with_metadata(
            PathBuf::from("/workspace/c1.omg"),
            "machine c1() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_c),
            SourceOrigin::User,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/a1.omg"),
            "machine a1() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_a),
            SourceOrigin::User,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/b1.omg"),
            "machine b1() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_b),
            SourceOrigin::User,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/a2.omg"),
            "machine a2() {}".to_owned(),
            PathBuf::from("/workspace"),
            Some(pkg_a),
            SourceOrigin::User,
        );
        sources.retain_product_dependency_scope([
            (pkg_c, "a", pkg_a),
            (pkg_b, "a", pkg_a),
            (pkg_a, "self", pkg_a),
        ]);

        let mut selected_sources = sources;
        selected_sources.retain_selected_sources(|file| file.package_identity != Some(pkg_b));
        let masked = selected_sources.masked_for_base(|_| true);
        assert!(masked.equivalent_selected_for_base_reuse(&selected_sources));

        // Perturbing an unselected package dependency leaves base reuse equivalent.
        let mut modified = selected_sources.clone();
        modified.retain_product_dependency_scope([
            (pkg_c, "a", pkg_a),
            (pkg_b, "extra", pkg_c),
            (pkg_a, "self", pkg_a),
        ]);
        assert!(masked.equivalent_selected_for_base_reuse(&modified));

        // Perturbing a selected package dependency breaks base reuse equivalence.
        let mut broken = selected_sources.clone();
        broken.retain_product_dependency_scope([
            (pkg_c, "extra", pkg_b),
            (pkg_b, "a", pkg_a),
            (pkg_a, "self", pkg_a),
        ]);
        assert!(!masked.equivalent_selected_for_base_reuse(&broken));
    }

    #[test]
    fn toolchain_source_identities_matching_agrees_with_recomputation_and_scopes_errors() {
        let mut sources = SourceMap::default();
        let core_root = PathBuf::from("/toolchain/core");
        let contract_root = PathBuf::from("/toolchain/contracts");
        sources.add_with_metadata(
            core_root.join("values.omg"),
            "data CoreValue {}".to_owned(),
            core_root.clone(),
            None,
            SourceOrigin::Toolchain,
        );
        sources.add_with_metadata(
            contract_root.join("entry.omg"),
            "data EntryContract {}".to_owned(),
            contract_root.clone(),
            None,
            SourceOrigin::ToolchainLibrary,
        );
        sources.add_with_metadata(
            PathBuf::from("/workspace/main.omg"),
            "machine main() {}".to_owned(),
            PathBuf::from("/workspace"),
            None,
            SourceOrigin::User,
        );
        // A toolchain file outside its declared package root has an invalid custody identity.
        sources.add_with_metadata(
            PathBuf::from("/other/bad.omg"),
            "data Bad {}".to_owned(),
            core_root.clone(),
            None,
            SourceOrigin::Toolchain,
        );

        let filtered = sources
            .toolchain_source_identities_matching(|file| file.package_root != core_root)
            .unwrap();
        let recomputed = source_admission::source_identity::toolchain_source_identities(
            sources
                .selected_files()
                .filter(|file| file.package_root != core_root),
        )
        .unwrap();
        assert_eq!(filtered, recomputed);
        assert_eq!(filtered.len(), 1);
        assert_eq!(filtered[0].0, SourceId(1));

        // Including the invalid toolchain file still reports its error.
        assert!(
            sources
                .toolchain_source_identities_matching(|_| true)
                .is_err()
        );
    }

    #[test]
    fn catalogue_index_selected_files_and_selected_canonical_bytes_match_semantics() {
        let mut catalogue = SourceCatalogue::default();
        let pkg_a = PackageKeyIdentity::from_digest([10u8; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([20u8; 32]).unwrap();
        let mut first = catalogue.begin_selection();
        let a_id = catalogue
            .admit_checked_instance(
                &mut first,
                PathBuf::from("/workspace/a/main.omg"),
                "machine a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        assert_eq!(
            first.content_digest(a_id),
            Some(source_provenance::source_content_digest(b"machine a() {}"))
        );

        let limits = record_storage::RecordLimits::default();
        let selected_before_growth = first.canonical_selected_core_inputs_bytes(limits).unwrap();

        // Adding an unrelated package to the shared catalogue does not change
        // selected-only canonical bytes for `a`, and indexed lookup reuses `a`'s exact SourceId.
        let mut second = catalogue.begin_selection();
        let b_id = catalogue
            .admit_checked_instance(
                &mut second,
                PathBuf::from("/workspace/b/main.omg"),
                "machine b() {}",
                PathBuf::from("/workspace/b"),
                Some(pkg_b),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        assert_ne!(a_id, b_id);
        let selected_b: Vec<_> = second.selected_files().map(|file| file.source_id).collect();
        assert_eq!(selected_b, vec![b_id]);

        let mut third = catalogue.begin_selection();
        let reused_a = catalogue
            .admit_checked_instance(
                &mut third,
                PathBuf::from("/workspace/a/main.omg"),
                "machine a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        assert_eq!(reused_a, a_id);
        assert_eq!(
            third.canonical_selected_core_inputs_bytes(limits).unwrap(),
            selected_before_growth
        );

        // Mutating a selection in place invalidates the catalogue prefix watermark
        // so admitting through the catalogue refuses a diverged map.
        let mut diverged = third
            .with_replaced_sources(&[(a_id, Arc::from("machine changed() {}"))])
            .unwrap();
        assert_eq!(
            diverged.content_digest(a_id),
            Some(source_provenance::source_content_digest(
                b"machine changed() {}"
            ))
        );
        assert!(
            catalogue
                .admit_checked_instance(
                    &mut diverged,
                    PathBuf::from("/workspace/b/main.omg"),
                    "machine b() {}",
                    PathBuf::from("/workspace/b"),
                    Some(pkg_b),
                    SourceOrigin::User,
                    SourceResolutionStratum::Base,
                    DependencyScope::Product,
                )
                .is_err()
        );
    }

    #[test]
    fn frozen_fork_shares_prefix_and_lineage_file_facts() {
        let mut parent = SourceCatalogue::default();
        let pkg_a = PackageKeyIdentity::from_digest([11; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([22; 32]).unwrap();
        let mut parent_selection = parent.begin_selection();
        let shared_a_id = parent
            .admit_checked_instance(
                &mut parent_selection,
                PathBuf::from("/workspace/a/main.omg"),
                "machine shared_a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .unwrap()
            .source_id;

        parent.freeze_for_fork();
        let mut fork_one = parent.fork();
        let mut fork_two = parent.fork();
        assert_eq!(fork_one.len(), parent.len());
        assert_eq!(fork_two.len(), parent.len());

        // Selection begun on parent remains valid on forks via `parent_watermark`.
        let mut sel_one = parent_selection.clone();
        let mut sel_two = fork_two.begin_selection();
        let b_source_one = Arc::<str>::from("machine shared_b() {}");
        let b_source_two = Arc::<str>::from("machine shared_b() {}");
        assert!(!Arc::ptr_eq(&b_source_one, &b_source_two));

        let b_id_one = fork_one
            .admit_checked_instance(
                &mut sel_one,
                PathBuf::from("/workspace/b/main.omg"),
                Arc::clone(&b_source_one),
                PathBuf::from("/workspace/b"),
                Some(pkg_b),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        let b_id_two = fork_two
            .admit_checked_instance(
                &mut sel_two,
                PathBuf::from("/workspace/b/main.omg"),
                Arc::clone(&b_source_two),
                PathBuf::from("/workspace/b"),
                Some(pkg_b),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .unwrap()
            .source_id;

        assert_eq!(b_id_one, b_id_two);
        assert_eq!(
            sel_one.content_digest(b_id_one),
            sel_two.content_digest(b_id_two)
        );
        assert_eq!(
            sel_one.logical_filename(b_id_one),
            sel_two.logical_filename(b_id_two)
        );
        // Lineage ledger deduplicates identical `Arc<str>` source allocations across forks.
        assert!(Arc::ptr_eq(
            &sel_one.get(b_id_one).unwrap().source,
            &sel_two.get(b_id_two).unwrap().source,
        ));
        // Re-admitting an already-shared Build file hits the frozen shared prefix.
        let again_a_id = fork_one
            .admit_checked_instance(
                &mut sel_one,
                PathBuf::from("/workspace/a/main.omg"),
                "machine shared_a() {}",
                PathBuf::from("/workspace/a"),
                Some(pkg_a),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .unwrap()
            .source_id;
        assert_eq!(again_a_id, shared_a_id);

        // `Record` roundtrip preserves both shared prefix and local tail rows.
        let mut writer = RecordWriter::new(record_storage::RecordLimits::default());
        fork_one.write(&mut writer).unwrap();
        let bytes = writer.finish();
        let mut reader =
            RecordReader::<()>::new(&bytes, record_storage::RecordLimits::default()).unwrap();
        let restored = SourceCatalogue::read(&mut reader).unwrap();
        reader.finish().unwrap();
        assert_eq!(restored.len(), fork_one.len());
    }
}
