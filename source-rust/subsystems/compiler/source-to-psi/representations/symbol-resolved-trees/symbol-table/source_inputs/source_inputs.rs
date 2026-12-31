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

use language_core::bundled_files::{BuildCompanionFile, BundledFile, CompilerLibraryFile};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use source_admission::SourceFile;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_provenance::DependencyScope;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceId, SourceSpan};
use std::borrow::Borrow;
use std::hash::BuildHasher;
use std::num::NonZeroU32;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

mod catalogue;
mod reuse_and_identity;
#[cfg(test)]
mod tests;
mod visibility_and_selection;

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

pub(super) type DependencyEdges = SortedKeyMap<Box<str>, PackageKeyIdentity>;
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
    logical_filename: Result<Box<str>, Box<str>>,
    content_digest: [u8; 32], // BLAKE3 digest of `file.source` bytes.
    digest: Result<[u8; 32], Box<str>>, // Toolchain identity digest for toolchain files, else `Ok(content_digest)`.
}

impl AdmittedSource {
    fn new(file: SourceFile) -> Self {
        let content_digest = source_provenance::source_content_digest(file.source.as_bytes());
        let digest = if file.origin.is_toolchain() {
            source_admission::source_identity::toolchain_source_identity_digest_with_digest(
                &file,
                content_digest,
            )
            .map_err(String::into_boxed_str)
        } else {
            Ok(content_digest)
        };
        Self {
            root_hash: arena::BuildIndexHasher.hash_one(&file.package_root),
            bundled: recognize_bundled_file(&file),
            logical_filename: file
                .logical_filename()
                .map(String::into_boxed_str)
                .map_err(String::into_boxed_str),
            file,
            content_digest,
            digest,
        }
    }

    fn toolchain_digest(&self) -> Option<&Result<[u8; 32], Box<str>>> {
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
        && (source_admission::SlabStr::ptr_eq(&left_file.source, &right_file.source)
            || left_file.source == right_file.source)
}

#[derive(Debug, Clone)]
pub struct SourceMap {
    // --- Admitted files, active selection, and derived tables ---
    files: SourceFileRows,
    selected_toolchain_identities: Result<Vec<(SourceId, [u8; 32])>, Box<str>>, // Selected toolchain identities in `SourceId` order (rebuilt on decode).
    selection: SourceSelection,
    selected_ids: Option<Vec<SourceId>>, // Sorted active IDs when `selection` is `Explicit`, avoiding full-prefix scans.
    verified_catalogue: Option<(u64, usize)>, // Proven `(catalogue_id, prefix_len)` watermark; cleared on any in-place row edit.
    has_non_deduplicated_selection: bool, // True if any non-deduplicated or in-place-mutated selection may exist.

    // --- Scope routing and Build/Product provenance (serialized) ---
    source_rejoins: Vec<(SourceId, SourceId)>, // Producer-issued correspondence when an anonymous Build capture becomes a Product instance.
    product_dependencies: ProductDependencies, // Authorized `DependencyPurpose::Product` alias edges by requester.
    query_dependencies: Option<(Box<Path>, DependencyEdges)>, // Invocation-local routing before Build has a final declaration owner.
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
            let query_dependencies = Option::<(Box<Path>, DependencyEdges)>::read(input)?;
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

/// Embedded library file matched against compiler bytes (core, Build companion, or compiler library).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AdmittedBundledFile {
    Core(BundledFile),
    BuildCompanion(BuildCompanionFile),
    CompilerLibrary(CompilerLibraryFile),
}

fn recognize_bundled_file(file: &SourceFile) -> Option<AdmittedBundledFile> {
    crate::source_symbols::recognize_bundled_core_file(file)
        .map(AdmittedBundledFile::Core)
        .or_else(|| {
            crate::source_symbols::recognize_build_companion_file(file)
                .map(AdmittedBundledFile::BuildCompanion)
        })
        .or_else(|| {
            crate::source_symbols::recognize_compiler_library_file(file)
                .map(AdmittedBundledFile::CompilerLibrary)
        })
}

fn build_selected_toolchain_identities(
    files: &SourceFileRows,
    selection: &SourceSelection,
) -> Result<Vec<(SourceId, [u8; 32])>, Box<str>> {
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
    root: Box<Path>,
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
fn same_source(left: &source_admission::SlabStr, right: &source_admission::SlabStr) -> bool {
    source_admission::SlabStr::ptr_eq(left, right) || left == right
}

static NEXT_CATALOGUE_ID: AtomicU64 = AtomicU64::new(1);

fn next_catalogue_id() -> u64 {
    NEXT_CATALOGUE_ID.fetch_add(1, Ordering::Relaxed)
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

/// Pure file-admission facts independent of per-catalogue `SourceId` and
/// `DependencyScope`, shared across forks of a `SourceCatalogue` lineage so
/// repeated admissions of the same file avoid re-hashing its bytes or
/// re-computing path/bundled classifications.
#[derive(Debug)]
struct SharedFileFacts {
    path: Box<Path>,
    package_root: Box<Path>,
    package_identity: Option<PackageKeyIdentity>,
    origin: SourceOrigin,
    resolution_stratum: SourceResolutionStratum,
    source: source_admission::SlabStr,
    root_hash: u64,
    bundled: Option<AdmittedBundledFile>,
    logical_filename: Result<Box<str>, Box<str>>,
    content_digest: [u8; 32],
    digest: Result<[u8; 32], Box<str>>,
}

const FILE_FACT_SHARD_COUNT: usize = 32;

#[derive(Debug, Default)]
struct FileFactShard {
    entries: Vec<Arc<SharedFileFacts>>,
    hashes: Vec<u64>,
    buckets: Vec<Option<NonZeroU32>>,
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
                Option::<(Box<Path>, DependencyEdges)>::None.write(output)?;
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
