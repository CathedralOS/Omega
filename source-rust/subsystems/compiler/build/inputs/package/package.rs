// We own the reconciled package dependency graph, source-routing custody, and
// per-target compilation attachments in `PackageCompilationInputs`.
// We split compilation inputs into two layers:
// 1. `PackageCompilationSourceInputs` (`Arc`-shared across target forks), which
//    holds the immutable `SourceFileSystem`, root identity and role, sorted
//    per-package `PackageCompilationSourceRecord` entries, a component-aligned
//    `SourceRootIndex`, and direct `PackageDependencyAcquisition` records.
// 2. `PackageCompilationTargetInputs`, which holds the checked activation
//    purpose, dependency `PackageBuildHandoff` bundles, accepted semantic
//    bindings, and independent component descriptions.

// Separating target-independent source routing from per-target attachments lets
// us share one immutable Psi 00/01 parse checkpoint across target compilations
// without reusing a checkpoint across divergent package graphs or letting target
// attachments bypass closure and custody validation when rejoined through
// `PackageCompilationInputs::from_parts`.

// Directory map (mirrors `source/subsystems/compiler/build/inputs/package/`):
// - `graph/`: package graph validation (`construction`) and reachable dependency
//   closures/cycles (`dependency_graph`).
// - `entries/`: caller-supplied binding carriers (`bindings`), entered Build
//   files (`build_entries`), and dependency Build handoffs (`build_handoffs`).
// - `providers/`: provider selection admission (`provider_selections`), defaults
//   (`provider_defaults`), provider identities (`provider_identity`), and native
//   bindings (`native_bindings`).
// - `identity/`: compilation input and native output identity digests
//   (`input_identity`, `native_output_identity`).
// - root: `package.rs` (canonical entry point), `bundled_record.rs` (wire record
//   codec), and `errors.rs` (`PackageCompilationInputError`).

#[doc(hidden)]
pub mod bundled_record;
mod entries;
mod errors;
mod graph;
mod identity;
mod providers;

pub use build_entries::PackageBuildEntries;
use build_model::receipts::NativeBuildEvaluation;
use entries::{bindings, build_entries, build_handoffs};
use graph::{construction, dependency_graph};
use identity::native_output_identity;
pub use native_bindings::NativeBindingProducer;
pub(crate) use provider_selections::VerifiedSourceTable;
use providers::{native_bindings, provider_defaults, provider_identity, provider_selections};

pub use bindings::{
    IndependentComponentDescription, PackageDependencyBinding, PackageSourceBinding,
};
pub use build_handoffs::PackageBuildHandoff;
pub(crate) use construction::canonical_source_root;
pub use dependency_graph::PackageDependencyClosure;
pub use errors::PackageCompilationInputError;

use crate::build_declarations::DependencyPurpose;
use crate::{AcceptedSemanticBinding, AcceptedSemanticBindingRole, BuildDeclarationKind};
use build_consent::filesystem_authority::CanonicalFilesystemMetadataIndex;
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use semantic_vocabulary::PackageKeyIdentity;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageCompilationInputs {
    source: Arc<PackageCompilationSourceInputs>, // Target-independent source graph shared across target forks.
    target: PackageCompilationTargetInputs, // Per-target purpose, handoffs, and admitted attachments.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageCompilationTargetInputs {
    purpose: DependencyPurpose, // Active compilation purpose (`Product` or `Build`).
    dependency_build_handoffs: Vec<((PackageKeyIdentity, DependencyPurpose), PackageBuildHandoff)>, // Sorted by `(package, purpose)` for binary search.
    accepted_semantic_bindings: Vec<(AcceptedSemanticBindingRole, AcceptedSemanticBinding)>, // Sorted by role; unique per role.
    independent_component_descriptions: Vec<(PackageKeyIdentity, IndependentComponentDescription)>, // Sorted by package; root is excluded.
}

impl Default for PackageCompilationTargetInputs {
    fn default() -> Self {
        Self {
            purpose: DependencyPurpose::Product,
            dependency_build_handoffs: Vec::new(),
            accepted_semantic_bindings: Vec::new(),
            independent_component_descriptions: Vec::new(),
        }
    }
}

#[cfg(unix)]
#[inline]
pub(crate) fn is_indexable_path(bytes: &[u8]) -> bool {
    if bytes.first() != Some(&b'/') {
        return false;
    }
    if bytes.len() == 1 {
        return true;
    }
    if bytes[bytes.len() - 1] == b'/' {
        return false;
    }
    let mut seg_start = 1usize;
    let mut byte_index = 1usize;
    while byte_index <= bytes.len() {
        let is_end = byte_index == bytes.len() || bytes[byte_index] == b'/';
        if is_end {
            let seg_len = byte_index - seg_start;
            if seg_len == 0
                || (seg_len == 1 && bytes[seg_start] == b'.')
                || (seg_len == 2 && bytes[seg_start] == b'.' && bytes[seg_start + 1] == b'.')
            {
                return false;
            }
            seg_start = byte_index + 1;
        } else if bytes[byte_index] == b'\\' {
            return false;
        }
        byte_index += 1;
    }
    true
}

// Compare raw prefixes only when each component has one spelling. Drive
// roots, UNC, mixed separators and relative paths keep Path::starts_with.
// Ordinary and verbatim drive paths have distinct Windows prefixes.
#[cfg(windows)]
pub(crate) fn is_indexable_path(bytes: &[u8]) -> bool {
    let drive = bytes.strip_prefix(br"\\?\").unwrap_or(bytes);
    matches!(drive, [b'A'..=b'Z', b':', b'\\', ..])
        && !drive.contains(&b'/')
        && drive[3..]
            .split(|&byte| byte == b'\\')
            .all(|component| !matches!(component, b"" | b"." | b".."))
}

#[cfg(not(any(unix, windows)))]
#[inline]
pub(crate) fn is_indexable_path(_bytes: &[u8]) -> bool {
    false
}

/// Membership index over selected source paths. When every path has only one
/// spelling, byte order answers a lookup without parsing path components.
pub(super) struct SelectedPaths<'sources> {
    paths: Vec<&'sources Path>, // Sorted by spelling when `single_spelling`, otherwise by `Path` order.
    single_spelling: bool,
}

impl<'sources> SelectedPaths<'sources> {
    pub(super) fn new(mut paths: Vec<&'sources Path>) -> Self {
        let single_spelling = paths
            .iter()
            .all(|path| is_indexable_path(path.as_os_str().as_encoded_bytes()));
        if single_spelling {
            paths.sort_unstable_by_key(|path| path.as_os_str().as_encoded_bytes());
        } else {
            paths.sort_unstable();
        }
        Self {
            paths,
            single_spelling,
        }
    }

    pub(super) fn contains(&self, path: &Path) -> bool {
        let spelling = path.as_os_str().as_encoded_bytes();
        if !self.single_spelling {
            self.paths.binary_search(&path).is_ok()
        } else if is_indexable_path(spelling) {
            self.paths
                .binary_search_by_key(&spelling, |selected| {
                    selected.as_os_str().as_encoded_bytes()
                })
                .is_ok()
        } else {
            self.paths.contains(&path)
        }
    }
}

#[inline]
fn hash_path_bytes(bytes: &[u8]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut hash = (bytes.len() as u64).wrapping_mul(K);
    let mut rest = bytes;
    while rest.len() >= 8 {
        let word = u64::from_ne_bytes([
            rest[0], rest[1], rest[2], rest[3], rest[4], rest[5], rest[6], rest[7],
        ]);
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[8..];
    }
    if rest.len() >= 4 {
        let word = u32::from_ne_bytes([rest[0], rest[1], rest[2], rest[3]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[4..];
    }
    if rest.len() >= 2 {
        let word = u16::from_ne_bytes([rest[0], rest[1]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[2..];
    }
    if let Some(&tail) = rest.first() {
        hash = (hash.rotate_left(5) ^ u64::from(tail)).wrapping_mul(K);
    }
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^= hash >> 33;
    hash as u32
}

#[inline]
fn last_separator(bytes: &[u8]) -> Option<usize> {
    bytes
        .iter()
        .rposition(|&byte| byte == std::path::MAIN_SEPARATOR as u8)
}

#[derive(Debug, Clone, Default)]
struct SourceRootIndex {
    all_clean: bool, // True only when every package `source_root` is a clean absolute path with native separators.
    /// Open-addressed power-of-2 buckets storing `(hash_low, one_based_package_index)`.
    buckets: Vec<(u32, u32)>, // `one_based_package_index == 0` marks an empty slot; load factor capped at 70%.
}

impl SourceRootIndex {
    fn build(packages: &[(PackageKeyIdentity, PackageCompilationSourceRecord)]) -> Self {
        if packages.is_empty() {
            return Self {
                all_clean: true,
                buckets: Vec::new(),
            };
        }
        let all_clean = packages.iter().all(|(_, record)| {
            is_indexable_path(record.source_root.as_os_str().as_encoded_bytes())
        });
        if !all_clean {
            return Self {
                all_clean: false,
                buckets: Vec::new(),
            };
        }
        let capacity = packages
            .len()
            .saturating_mul(10)
            .div_ceil(7)
            .next_power_of_two()
            .max(8);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for (index, (_, record)) in packages.iter().enumerate() {
            let root_bytes = record.source_root.as_os_str().as_encoded_bytes();
            let hash_low = hash_path_bytes(root_bytes);
            let one_based = u32::try_from(index + 1).expect("package count exceeds u32");
            let mut slot = (hash_low as usize) & mask;
            loop {
                let (stored_hash, existing) = buckets[slot];
                if existing == 0 {
                    buckets[slot] = (hash_low, one_based);
                    break;
                }
                if stored_hash == hash_low
                    && packages[(existing - 1) as usize]
                        .1
                        .source_root
                        .as_os_str()
                        .as_encoded_bytes()
                        == root_bytes
                {
                    // Match `Iterator::max_by_key`, which keeps the last tie in iteration order.
                    buckets[slot] = (hash_low, one_based);
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
        Self { all_clean, buckets }
    }

    #[inline]
    fn lookup_exact(
        &self,
        packages: &[(PackageKeyIdentity, PackageCompilationSourceRecord)],
        target: &[u8],
    ) -> Option<PackageKeyIdentity> {
        if self.buckets.is_empty() {
            return None;
        }
        let hash_low = hash_path_bytes(target);
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_low as usize) & mask;
        loop {
            let (stored_hash, one_based) = self.buckets[slot];
            if one_based == 0 {
                return None;
            }
            if stored_hash == hash_low {
                let index = (one_based - 1) as usize;
                if packages[index].1.source_root.as_os_str().as_encoded_bytes() == target {
                    return Some(packages[index].0);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn lookup(
        &self,
        packages: &[(PackageKeyIdentity, PackageCompilationSourceRecord)],
        clean_source: &[u8],
    ) -> Option<PackageKeyIdentity> {
        if let Some(identity) = self.lookup_exact(packages, clean_source) {
            return Some(identity);
        }
        let mut end = clean_source.len();
        while let Some(slash) = last_separator(&clean_source[..end]) {
            let prefix = if slash == 0 {
                &clean_source[..1]
            } else {
                &clean_source[..slash]
            };
            if let Some(identity) = self.lookup_exact(packages, prefix) {
                return Some(identity);
            }
            if slash == 0 {
                break;
            }
            end = slash;
        }
        None
    }
}

#[derive(Debug, Clone)]
pub struct PackageCompilationSourceInputs {
    filesystem: build_consent::source_acquisition::capture::SourceFileSystem, // Immutable captured source overlay for all packages.
    root: PackageKeyIdentity, // Compilation root package; guaranteed present in `packages`.
    root_role: BuildDeclarationKind, // Declared role (application, library, etc.) of `root`.
    packages: Vec<(PackageKeyIdentity, PackageCompilationSourceRecord)>, // Sorted by `PackageKeyIdentity`; unique keys.
    source_root_index: SourceRootIndex, // Derived lookup accelerator; excluded from equality and serialization.
    has_uncaptured_packages: bool, // Derived from `packages`; true iff any record lacks `captured_source`.
    sorted_acquired_roots: Vec<Box<Path>>, // Derived sorted acquired roots for O(depth * log P) disjointness checks.
    // Reachability is fixed before any target, grant, or handoff is selected.
    // Like the root index, it is derived again after decoding.
    dependency_instances: std::sync::OnceLock<Vec<(PackageKeyIdentity, DependencyPurpose)>>,
    retained_source_digest: std::sync::OnceLock<[u8; 32]>,
    dependency_acquisitions: Vec<PackageDependencyAcquisition>, // Direct root acquisitions in purpose-local request order.
}

impl PartialEq for PackageCompilationSourceInputs {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        self.filesystem == other.filesystem
            && self.root == other.root
            && self.root_role == other.root_role
            && self.packages == other.packages
            && self.dependency_acquisitions == other.dependency_acquisitions
    }
}

impl Eq for PackageCompilationSourceInputs {}

impl PackageCompilationSourceInputs {
    pub(super) fn new(
        filesystem: build_consent::source_acquisition::capture::SourceFileSystem,
        root: PackageKeyIdentity,
        root_role: BuildDeclarationKind,
        packages: Vec<(PackageKeyIdentity, PackageCompilationSourceRecord)>,
        dependency_acquisitions: Vec<PackageDependencyAcquisition>,
    ) -> Self {
        let source_root_index = SourceRootIndex::build(&packages);
        let has_uncaptured_packages = packages
            .iter()
            .any(|(_, record)| record.captured_source.is_none());
        let mut sorted_acquired_roots: Vec<Box<Path>> = packages
            .iter()
            .map(|(_, record)| Box::from(record.acquired_root()))
            .collect();
        sorted_acquired_roots.sort_unstable();
        sorted_acquired_roots.dedup();
        Self {
            filesystem,
            root,
            root_role,
            packages,
            source_root_index,
            has_uncaptured_packages,
            sorted_acquired_roots,
            dependency_instances: Default::default(),
            retained_source_digest: Default::default(),
            dependency_acquisitions,
        }
    }
    fn package_index(&self, identity: PackageKeyIdentity) -> Option<usize> {
        lookup_sorted_by(&self.packages, |(existing, _)| existing.cmp(&identity))
    }

    fn package(&self, identity: PackageKeyIdentity) -> Option<&PackageCompilationSourceRecord> {
        self.package_index(identity)
            .map(|index| &self.packages[index].1)
    }

    fn contains_package(&self, identity: PackageKeyIdentity) -> bool {
        self.package_index(identity).is_some()
    }
}

impl Record for PackageCompilationSourceInputs {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            self.filesystem.write(output)?;
            self.root.write(output)?;
            self.root_role.write(output)?;
            output.sequence(self.packages.len())?;
            for (identity, record) in &self.packages {
                identity.write(output)?;
                record.write(output)?;
            }
            self.dependency_acquisitions.write(output)
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let filesystem =
                build_consent::source_acquisition::capture::SourceFileSystem::read(input)?;
            let root = PackageKeyIdentity::read(input)?;
            let root_role = BuildDeclarationKind::read(input)?;
            let package_count =
                input.sequence::<(PackageKeyIdentity, PackageCompilationSourceRecord)>()?;
            let mut packages: Vec<(PackageKeyIdentity, PackageCompilationSourceRecord)> =
                Vec::with_capacity(package_count);
            for _ in 0..package_count {
                let identity = PackageKeyIdentity::read(input)?;
                let record = PackageCompilationSourceRecord::read(input)?;
                if packages.last().is_none_or(|(last, _)| *last < identity) {
                    packages.push((identity, record));
                } else {
                    match search_sorted_by(&packages, |(existing, _)| existing.cmp(&identity)) {
                        Ok(_) => return Err(input.error("duplicate map key")),
                        Err(index) => packages.insert(index, (identity, record)),
                    }
                }
            }
            let dependency_acquisitions = Vec::<PackageDependencyAcquisition>::read(input)?;
            Ok(Self::new(
                filesystem,
                root,
                root_role,
                packages,
                dependency_acquisitions,
            ))
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PackageDependencyAcquisition {
    pub request_ordinal: usize,
    pub request: crate::build_declarations::BuildRequest,
    pub package: PackageKeyIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct PackageUse {
    target: PackageKeyIdentity,
    max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
}
impl std::borrow::Borrow<PackageKeyIdentity> for PackageUse {
    fn borrow(&self) -> &PackageKeyIdentity {
        &self.target
    }
}

#[derive(Debug, Clone)]
pub(crate) struct PackageCompilationSourceRecord {
    pub(crate) build_entries: PackageBuildEntries,
    resolution: Option<[u8; 32]>, // Immutable acquisition digest when resolved from an external source.
    pub(crate) source_root: Box<Path>, // Canonical root directory for this package's source tree.
    pub(crate) local_lineage: Option<build_consent::source_acquisition::ExternalLocalLineage>,
    preparing_source: Option<crate::CapturedLocalSource>,
    canonical_name: Box<str>,
    canonical_source_metadata: Option<CanonicalFilesystemMetadataIndex>,
    captured_source: Option<Arc<build_consent::source_acquisition::capture::CapturedSourceTree>>,
    captured_build_source: Option<build_consent::build_output::CapturedBuildSourceInput>,
    dependencies: Vec<(Box<str>, PackageUse)>, // Product-scope edges sorted by requester-local alias.
    build_dependencies: Vec<(Box<str>, PackageUse)>, // Build-scope edges sorted by alias; only the compilation root may hold these.
}

impl PartialEq for PackageCompilationSourceRecord {
    fn eq(&self, other: &Self) -> bool {
        let same_captured = match (&self.captured_source, &other.captured_source) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
            (None, None) => true,
            _ => false,
        };
        self.resolution == other.resolution
            && self.canonical_name == other.canonical_name
            && self.source_root == other.source_root
            && self.local_lineage == other.local_lineage
            && self.build_entries == other.build_entries
            && self.dependencies == other.dependencies
            && self.build_dependencies == other.build_dependencies
            && self.preparing_source == other.preparing_source
            && self.canonical_source_metadata == other.canonical_source_metadata
            && self.captured_build_source == other.captured_build_source
            && same_captured
    }
}

impl Eq for PackageCompilationSourceRecord {}

impl PackageCompilationSourceRecord {
    fn acquired_root(&self) -> &Path {
        self.preparing_source
            .as_ref()
            .map_or(&self.source_root, |source| source.canonical_live_root())
    }

    fn edges(&self, purpose: DependencyPurpose) -> &[(Box<str>, PackageUse)] {
        match purpose {
            DependencyPurpose::Build => &self.build_dependencies,
            DependencyPurpose::Product => &self.dependencies,
        }
    }

    fn dependency(&self, purpose: DependencyPurpose, alias: &str) -> Option<&PackageUse> {
        let edges = self.edges(purpose);
        lookup_sorted_by(edges, |(existing, _)| existing.as_ref().cmp(alias))
            .map(|index| &edges[index].1)
    }
}

fn write_sorted_edges(
    edges: &[(Box<str>, PackageUse)],
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.sequence(edges.len())?;
    for (alias, edge) in edges {
        alias.write(output)?;
        edge.write(output)?;
    }
    Ok(())
}

fn read_sorted_edges<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<Vec<(Box<str>, PackageUse)>, RecordError> {
    let length = input.sequence::<(Box<str>, PackageUse)>()?;
    let mut edges: Vec<(Box<str>, PackageUse)> = Vec::with_capacity(length);
    for _ in 0..length {
        let alias = Box::<str>::read(input)?;
        let edge = PackageUse::read(input)?;
        if edges.last().is_none_or(|(last, _)| *last < alias) {
            edges.push((alias, edge));
        } else {
            match search_sorted_by(&edges, |(existing, _)| existing.cmp(&alias)) {
                Ok(_) => return Err(input.error("duplicate map key")),
                Err(index) => edges.insert(index, (alias, edge)),
            }
        }
    }
    Ok(edges)
}

impl Record for PackageCompilationSourceRecord {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            self.build_entries.write(output)?;
            self.resolution.write(output)?;
            self.source_root.to_path_buf().write(output)?;
            self.local_lineage.write(output)?;
            self.preparing_source.write(output)?;
            self.canonical_name.write(output)?;
            self.canonical_source_metadata.write(output)?;
            self.captured_source.write(output)?;
            self.captured_build_source.write(output)?;
            write_sorted_edges(&self.dependencies, output)?;
            write_sorted_edges(&self.build_dependencies, output)
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let build_entries = PackageBuildEntries::read(input)?;
            let resolution = Option::<[u8; 32]>::read(input)?;
            let source_root = PathBuf::read(input)?.into_boxed_path();
            let local_lineage =
                Option::<build_consent::source_acquisition::ExternalLocalLineage>::read(input)?;
            let preparing_source = Option::<crate::CapturedLocalSource>::read(input)?;
            let canonical_name = Box::<str>::read(input)?;
            let canonical_source_metadata =
                Option::<CanonicalFilesystemMetadataIndex>::read(input)?;
            let captured_source = Option::<
                Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
            >::read(input)?;
            let captured_build_source =
                Option::<build_consent::build_output::CapturedBuildSourceInput>::read(input)?;
            let dependencies = read_sorted_edges(input)?;
            let build_dependencies = read_sorted_edges(input)?;
            Ok(Self {
                build_entries,
                resolution,
                source_root,
                local_lineage,
                preparing_source,
                canonical_name,
                canonical_source_metadata,
                captured_source,
                captured_build_source,
                dependencies,
                build_dependencies,
            })
        })
    }
}

impl PackageCompilationInputs {
    pub(crate) fn hash_source_consumption_graph(
        &self,
        digest: &mut crate::digest_encoder::DomainDigestEncoder,
    ) {
        digest.u64(
            u64::try_from(self.source.packages.len()).expect("compiler package count fits u64"),
        );
        let mut dependency_count = 0usize;
        for (package, record) in &self.source.packages {
            digest.raw(&package.digest());
            record.build_entries.hash_into(digest);
            dependency_count += record.dependencies.len();
        }
        digest.u64(u64::try_from(dependency_count).expect("compiler dependency count fits u64"));
        for (requester, record) in &self.source.packages {
            for (alias, target) in &record.dependencies {
                digest.raw(&requester.digest());
                digest.bytes(alias.as_bytes());
                digest.raw(&target.target.digest());
            }
        }
    }

    pub(crate) fn source_owners(
        &self,
    ) -> impl Iterator<Item = (&PackageKeyIdentity, &PackageCompilationSourceRecord)> {
        self.source
            .packages
            .iter()
            .map(|(identity, record)| (identity, record))
    }

    pub(crate) fn dependency_build_file(
        &self,
        package: PackageKeyIdentity,
        path: &std::path::Path,
    ) -> bool {
        self.source.package(package).is_some_and(|owner| {
            path.strip_prefix(&owner.source_root)
                .is_ok_and(|file| owner.build_entries.contains(file))
        })
    }

    pub(crate) fn require_same_shared_product_sources(&self, other: &Self) -> Result<(), String> {
        let other_by_root: Option<Vec<(&Path, PackageKeyIdentity)>> =
            (self.source.packages.len() > 8 && other.source.packages.len() > 8).then(|| {
                let mut rows: Vec<(&Path, PackageKeyIdentity)> = other
                    .source
                    .packages
                    .iter()
                    .map(|(other_identity, other_record)| {
                        (other_record.source_root.as_ref(), *other_identity)
                    })
                    .collect();
                if !rows.is_sorted() {
                    rows.sort_unstable();
                }
                rows
            });
        for (identity, record) in &self.source.packages {
            if let Some(previous) = other.source.package(*identity)
                && (record.source_root != previous.source_root
                    || record.local_lineage != previous.local_lineage
                    || record.preparing_source != previous.preparing_source
                    || record.canonical_name != previous.canonical_name
                    || record.build_entries != previous.build_entries
                    || record.resolution != previous.resolution
                    || record.captured_source != previous.captured_source
                    || record.captured_build_source != previous.captured_build_source
                    || record.dependencies != previous.dependencies)
            {
                return Err("Product query graphs disagree about a shared package source".into());
            }
            let conflicting_owner = if let Some(indexed) = &other_by_root {
                let root = record.source_root.as_ref();
                let start = indexed.partition_point(|&(other_root, _)| other_root < root);
                indexed[start..]
                    .iter()
                    .take_while(|&&(other_root, _)| other_root == root)
                    .any(|&(_, other_identity)| other_identity != *identity)
            } else {
                other
                    .source
                    .packages
                    .iter()
                    .any(|(other_identity, other_record)| {
                        other_identity != identity && other_record.source_root == record.source_root
                    })
            };
            if conflicting_owner {
                return Err("Product query source root has different package owners".into());
            }
        }
        Ok(())
    }

    pub fn with_dependency_acquisitions(
        mut self,
        acquisitions: Vec<PackageDependencyAcquisition>,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let invalid = |reason: &str| {
            vec![PackageCompilationInputError::InvalidDependencyAcquisition {
                root: self.root(),
                reason: Box::from(reason),
            }]
        };
        let mut counts = [0usize; 2];
        for acquisition in &acquisitions {
            let crate::build_declarations::BuildRequest::Dependency {
                purpose,
                alias,
                max_reach,
                ..
            } = &acquisition.request
            else {
                return Err(invalid(
                    "acquisition does not describe a dependency request",
                ));
            };
            let position = if purpose.is_product() { 0 } else { 1 };
            if acquisition.request_ordinal != counts[position] {
                return Err(invalid(
                    "acquisitions do not retain purpose-local request order",
                ));
            }
            let selected_name = self
                .package_name(acquisition.package)
                .ok_or_else(|| invalid("selected dependency has no acquired source"))?;
            let alias = alias.as_ref().map_or(selected_name, |name| name.as_str());
            if self.dependency_max_reach(self.root(), *purpose, alias) != Some(max_reach) {
                return Err(invalid("acquired dependency has a different reach ceiling"));
            }
            if self.dependency_target_for_purpose(self.root(), *purpose, alias)
                != Some(acquisition.package)
            {
                return Err(invalid(
                    "acquisition differs from its requester-local alias and purpose",
                ));
            }
            counts[position] += 1;
        }
        if counts[0] != self.direct_dependencies(DependencyPurpose::Product).count()
            || counts[1] != self.direct_dependencies(DependencyPurpose::Build).count()
        {
            return Err(invalid(
                "acquisitions do not cover the exact direct source graph",
            ));
        }
        let source = Arc::make_mut(&mut self.source);
        source.dependency_acquisitions = acquisitions;
        source.retained_source_digest = Default::default();
        Ok(self)
    }

    pub fn dependency_acquisitions(&self) -> &[PackageDependencyAcquisition] {
        &self.source.dependency_acquisitions
    }

    pub fn validate_execution_context(
        &self,
        selected_target: Option<target::TargetProfile>,
        build_profile: Option<target::TargetProfile>,
    ) -> Result<(), Vec<diagnostics::Diagnostic>> {
        use diagnostics::Diagnostic;
        if self.compilation_purpose() == DependencyPurpose::Build
            && (build_profile.is_none() || selected_target != build_profile)
        {
            return Err(vec![Diagnostic::error(
                "internal compiler error: build package target does not match the build execution profile",
            ).with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid)]);
        }
        let diagnostics = |errors: Vec<PackageCompilationInputError>| {
            errors
                .into_iter()
                .map(|error| {
                    Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                    )
                })
                .collect::<Vec<_>>()
        };
        self.validate_dependency_build_handoff_execution_profile(build_profile)
            .map_err(diagnostics)?;
        self.validate_dependency_build_handoff_target(selected_target)
            .map_err(diagnostics)
    }

    pub(crate) fn validate_unbound_source_join(
        &self,
        root: &Path,
        capture: &build_consent::source_acquisition::capture::CapturedSourceTree,
    ) -> Result<(), String> {
        let record = self
            .source
            .package(self.source.root)
            .ok_or("joined package inputs lost their root")?;
        if record.source_root.as_ref() != root || record.captured_source.as_deref() != Some(capture)
        {
            return Err("joined package source differs from the original Build capture".into());
        }
        Ok(())
    }

    pub(crate) fn source_filesystem(
        &self,
    ) -> &build_consent::source_acquisition::capture::SourceFileSystem {
        &self.source.filesystem
    }

    pub fn captured_source_tree(
        &self,
        canonical_root: &Path,
    ) -> Option<&std::sync::Arc<build_consent::source_acquisition::capture::CapturedSourceTree>>
    {
        self.source.filesystem.captured_tree(canonical_root)
    }

    pub(crate) fn captured_source_input(
        &self,
        identity: PackageKeyIdentity,
    ) -> Option<&build_consent::build_output::CapturedBuildSourceInput> {
        self.source
            .package(identity)?
            .captured_build_source
            .as_ref()
    }
    pub fn root(&self) -> PackageKeyIdentity {
        self.source.root
    }

    pub fn root_role(&self) -> BuildDeclarationKind {
        self.source.root_role
    }

    pub fn package_root(&self, identity: PackageKeyIdentity) -> Option<&Path> {
        self.source
            .package(identity)
            .map(|record| record.source_root.as_ref())
    }

    pub(crate) fn resolution(&self, identity: PackageKeyIdentity) -> Option<[u8; 32]> {
        self.source.package(identity)?.resolution
    }

    pub fn package_name(&self, identity: PackageKeyIdentity) -> Option<&str> {
        self.source
            .package(identity)
            .map(|record| record.canonical_name.as_ref())
    }

    pub fn canonical_source_metadata(
        &self,
        identity: PackageKeyIdentity,
    ) -> Option<&CanonicalFilesystemMetadataIndex> {
        self.source
            .package(identity)?
            .canonical_source_metadata
            .as_ref()
    }

    pub fn packages(&self) -> impl Iterator<Item = (PackageKeyIdentity, &Path)> {
        self.source
            .packages
            .iter()
            .map(|(identity, record)| (*identity, record.source_root.as_ref()))
    }

    #[doc(hidden)]
    pub fn source_inputs(&self) -> Arc<PackageCompilationSourceInputs> {
        Arc::clone(&self.source)
    }

    /// Whether two review occurrences share every input read by source checking
    /// (`source_to_psi::review_package`), differing at most in accepted semantic
    /// bindings or independent component descriptions applied after source checking.
    pub fn same_source_review_inputs(&self, other: &Self) -> bool {
        self.source == other.source
            && self.target.purpose == other.target.purpose
            && self.target.dependency_build_handoffs == other.target.dependency_build_handoffs
    }

    /// Whether two review occurrences also share every input read by native
    /// provider review (`compiler::review_package_providers`): the source review
    /// inputs, imported component descriptions, and terminal-authority
    /// permissions carried on accepted semantic bindings.
    pub fn same_provider_review_inputs(&self, other: &Self) -> bool {
        self.same_source_review_inputs(other)
            && self.target.independent_component_descriptions
                == other.target.independent_component_descriptions
            && self
                .target
                .accepted_semantic_bindings
                .iter()
                .all(|(_, binding)| binding.terminal_authority_permissions().is_empty())
            && other
                .target
                .accepted_semantic_bindings
                .iter()
                .all(|(_, binding)| binding.terminal_authority_permissions().is_empty())
    }

    pub fn into_parts(
        self,
    ) -> (
        Arc<PackageCompilationSourceInputs>,
        PackageCompilationTargetInputs,
    ) {
        (self.source, self.target)
    }

    pub fn from_parts(
        source: Arc<PackageCompilationSourceInputs>,
        target: PackageCompilationTargetInputs,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let PackageCompilationTargetInputs {
            purpose,
            dependency_build_handoffs,
            accepted_semantic_bindings,
            independent_component_descriptions,
        } = target;
        let mut inputs = Self {
            source,
            target: PackageCompilationTargetInputs {
                purpose,
                ..PackageCompilationTargetInputs::default()
            },
        };
        inputs = inputs.with_accepted_semantic_bindings(
            accepted_semantic_bindings
                .into_iter()
                .map(|(_, binding)| binding)
                .collect(),
        )?;
        if !dependency_build_handoffs.is_empty() {
            inputs = inputs.with_complete_dependency_build_handoffs(
                dependency_build_handoffs
                    .into_iter()
                    .map(|(_, handoff)| handoff)
                    .collect(),
            )?;
        }
        inputs = inputs.with_independent_component_descriptions(
            independent_component_descriptions
                .into_iter()
                .map(|(_, description)| description)
                .collect(),
        )?;
        Ok(inputs)
    }

    pub fn with_compilation_purpose(
        self,
        purpose: DependencyPurpose,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let (source, mut target) = self.into_parts();
        target.purpose = purpose;
        Self::from_parts(source, target)
    }

    pub const fn compilation_purpose(&self) -> DependencyPurpose {
        self.target.purpose
    }

    pub fn with_accepted_semantic_bindings(
        mut self,
        bindings: Vec<AcceptedSemanticBinding>,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let mut errors = Vec::new();
        let mut accepted: Vec<(AcceptedSemanticBindingRole, AcceptedSemanticBinding)> =
            Vec::with_capacity(bindings.len());
        for binding in bindings {
            let role = binding.role();
            let package = binding.package();
            if !self.source.contains_package(package) {
                errors.push(
                    PackageCompilationInputError::ForeignSemanticBindingPackage { role, package },
                );
                continue;
            }
            if accepted.last().is_some_and(|(last, _)| *last < role) || accepted.is_empty() {
                accepted.push((role, binding));
            } else {
                match search_sorted_by(&accepted, |(existing, _)| existing.cmp(&role)) {
                    Ok(index) => {
                        accepted[index].1 = binding;
                        errors.push(PackageCompilationInputError::DuplicateSemanticBindingRole {
                            role,
                        });
                    }
                    Err(index) => accepted.insert(index, (role, binding)),
                }
            }
        }
        if errors.is_empty() {
            self.target.accepted_semantic_bindings = accepted;
            Ok(self)
        } else {
            Err(errors)
        }
    }

    #[doc(hidden)]
    pub fn accepted_semantic_binding(
        &self,
        role: AcceptedSemanticBindingRole,
    ) -> Option<&AcceptedSemanticBinding> {
        lookup_sorted_by(&self.target.accepted_semantic_bindings, |(existing, _)| {
            existing.cmp(&role)
        })
        .map(|index| &self.target.accepted_semantic_bindings[index].1)
    }

    #[doc(hidden)]
    pub fn accepted_semantic_bindings(&self) -> impl Iterator<Item = &AcceptedSemanticBinding> {
        self.target
            .accepted_semantic_bindings
            .iter()
            .map(|(_, binding)| binding)
    }

    pub fn with_independent_component_descriptions(
        mut self,
        descriptions: Vec<IndependentComponentDescription>,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let mut errors = Vec::new();
        let mut attached: Vec<(PackageKeyIdentity, IndependentComponentDescription)> =
            Vec::with_capacity(descriptions.len());
        for description in descriptions {
            let package = description.package();
            if package == self.source.root {
                errors.push(
                    PackageCompilationInputError::RootIndependentComponentDescription { package },
                );
                continue;
            }
            if !self.source.contains_package(package) {
                errors.push(
                    PackageCompilationInputError::ForeignIndependentComponentDescription {
                        package,
                    },
                );
                continue;
            }
            if !description.independent_suppliers().is_empty() {
                let dependencies = self.product_dependencies_of(package);
                for supplier in description.independent_suppliers() {
                    if *supplier == package || lookup_sorted(&dependencies, supplier).is_none() {
                        errors.push(PackageCompilationInputError::ForeignComponentSupplier {
                            package,
                            supplier: *supplier,
                        });
                    }
                }
            }
            if attached.last().is_none_or(|(last, _)| *last < package) {
                attached.push((package, description));
            } else {
                match search_sorted_by(&attached, |(existing, _)| existing.cmp(&package)) {
                    Ok(existing_index) => {
                        attached[existing_index].1 = description;
                        errors.push(
                            PackageCompilationInputError::DuplicateIndependentComponentDescription {
                                package,
                            },
                        );
                    }
                    Err(insert_index) => attached.insert(insert_index, (package, description)),
                }
            }
        }
        if errors.is_empty() {
            self.target.independent_component_descriptions = attached;
            Ok(self)
        } else {
            Err(errors)
        }
    }

    pub fn independent_component_description(
        &self,
        package: PackageKeyIdentity,
    ) -> Option<&IndependentComponentDescription> {
        lookup_sorted_by(
            &self.target.independent_component_descriptions,
            |(existing, _)| existing.cmp(&package),
        )
        .map(|index| &self.target.independent_component_descriptions[index].1)
    }

    pub fn independent_component_descriptions(
        &self,
    ) -> impl Iterator<Item = &IndependentComponentDescription> {
        self.target
            .independent_component_descriptions
            .iter()
            .map(|(_, description)| description)
    }

    #[doc(hidden)]
    pub fn package_label(&self, identity: PackageKeyIdentity) -> String {
        match self.package_name(identity) {
            Some(name) => format!("`{name}` ({})", display_identity(identity)),
            None => display_identity(identity),
        }
    }

    #[doc(hidden)]
    pub fn package_for_source(&self, source: &Path) -> Option<PackageKeyIdentity> {
        let source_bytes = source.as_os_str().as_encoded_bytes();
        if self.source.source_root_index.all_clean && is_indexable_path(source_bytes) {
            return self
                .source
                .source_root_index
                .lookup(&self.source.packages, source_bytes);
        }
        self.source
            .packages
            .iter()
            .filter(|(_, record)| source.starts_with(&record.source_root))
            .max_by_key(|(_, record)| record.source_root.components().count())
            .map(|(identity, _)| *identity)
    }
}

fn display_identity(identity: PackageKeyIdentity) -> String {
    crate::digest_encoder::hex(&identity.digest())
}

pub(super) fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

pub(super) fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

pub(super) fn search_sorted<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search(target) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

pub(super) fn search_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search_by(compare) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

pub(crate) fn clear_compatible_nested_cache() {
    graph::clear_compatible_nested_cache();
}

#[cfg(test)]
mod acquisition_tests {
    use super::*;
    use crate::build_declarations::{BuildDependencySource, BuildRequest, ProjectName};

    #[test]
    fn selected_paths_answer_membership_exactly_as_path_equality() {
        let host = |text: &str| {
            if cfg!(windows) {
                PathBuf::from(format!("C:{}", text.replace('/', "\\")))
            } else {
                PathBuf::from(text)
            }
        };
        let canonical = ["/pkg/b.omg", "/pkg/a/b.omg", "/pkg/a-b.omg", "/pkg/a.omg"].map(host);
        let respelled = host("/pkg/a").join(".").join("b.omg");
        let relative = PathBuf::from("pkg/a.omg");
        let absent = host("/pkg/a");
        let queries = canonical.iter().chain([&respelled, &relative, &absent]);
        for extra in [None, Some(&relative)] {
            let paths: Vec<&Path> = canonical
                .iter()
                .chain(extra)
                .map(PathBuf::as_path)
                .collect();
            let selected = SelectedPaths::new(paths.clone());
            assert_eq!(selected.single_spelling, extra.is_none());
            for query in queries.clone() {
                assert_eq!(
                    selected.contains(query),
                    paths.contains(&query.as_path()),
                    "{}",
                    query.display()
                );
            }
        }
    }

    fn product_import_graph(directory: &Path) -> (PackageCompilationInputs, PackageKeyIdentity) {
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let child = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let parent_path = directory.join("parent");
        let child_path = directory.join("child");
        std::fs::create_dir(&parent_path).unwrap();
        std::fs::create_dir(&child_path).unwrap();
        let inputs = PackageCompilationInputs::new(
            root,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(root, "parent", parent_path),
                PackageSourceBinding::new(child, "child", child_path),
            ],
            vec![PackageDependencyBinding::for_purpose(
                root,
                "child",
                child,
                DependencyPurpose::Product,
            )],
        )
        .unwrap();
        (inputs, child)
    }

    #[test]
    fn product_imports_keep_their_scope_when_a_build_supplies_the_handoff() {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "product-import-scope",
            false,
        )
        .unwrap();
        let (inputs, child) = product_import_graph(directory.path());
        let inputs = inputs
            .with_compilation_purpose(DependencyPurpose::Build)
            .unwrap();
        let bundle = PackageBuildHandoff::from_checked(
            child,
            DependencyPurpose::Build,
            target::TargetProfile::WindowsX64,
            None,
            inputs.dependency_closure_for(child),
            crate::PackageSourceConsumptionCommitment::from_retained_digest([3; 32]),
            Vec::new(),
        );
        let joined = inputs
            .with_complete_dependency_build_handoffs(vec![bundle.clone()])
            .unwrap();
        assert_eq!(
            joined.dependency_build_handoff_for_import(child, DependencyPurpose::Product),
            Some(&bundle)
        );
        assert_eq!(
            joined.dependency_build_handoff_for_import(child, DependencyPurpose::Build),
            None
        );
    }

    #[cfg(windows)]
    #[test]
    fn windows_root_index_agrees_with_component_ownership() {
        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "product-owner-index",
            false,
        )
        .unwrap();
        let (mut inputs, _) = product_import_graph(temporary.path());
        for prefix in [r"C:\kit", r"\\?\C:\kit"] {
            let source = Arc::make_mut(&mut inputs.source);
            source.packages[0].1.source_root = Path::new(prefix).into();
            source.packages[1].1.source_root = Path::new(prefix).join("sub").into();
            source.source_root_index = SourceRootIndex::build(&source.packages);
            source.retained_source_digest = Default::default();
            assert!(source.source_root_index.all_clean);
            for suffix in [
                "",
                r"\sub",
                r"\sub\file.omg",
                r"\submarine\file.omg",
                r"-other\sub",
                r"\sub/leaf.omg",
                r"\.\sub\leaf.omg",
                r"\sub\\file.omg",
                r"\sub\..\leaf.omg",
            ] {
                let path = PathBuf::from(format!("{prefix}{suffix}"));
                let expected = inputs
                    .packages()
                    .filter(|(_, root)| path.starts_with(root))
                    .max_by_key(|(_, root)| root.components().count())
                    .map(|(identity, _)| identity);
                assert_eq!(inputs.package_for_source(&path), expected, "{path:?}");
            }
        }
    }

    #[test]
    fn acquisition_order_and_aliases_are_scoped_by_purpose() {
        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "acquisition-inputs",
            false,
        )
        .unwrap();
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let child = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let root_path = temporary.path().join("root");
        let child_path = temporary.path().join("child");
        std::fs::create_dir(&root_path).unwrap();
        std::fs::create_dir(&child_path).unwrap();
        let purposes = [DependencyPurpose::Build, DependencyPurpose::Product];
        let inputs = PackageCompilationInputs::new(
            root,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(root, "root", root_path),
                PackageSourceBinding::new(child, "child", child_path),
            ],
            purposes
                .iter()
                .map(|purpose| {
                    PackageDependencyBinding::for_purpose(root, "shared", child, *purpose)
                })
                .collect(),
        )
        .unwrap();
        let acquisitions = purposes
            .iter()
            .map(|purpose| PackageDependencyAcquisition {
                request_ordinal: 0,
                request: BuildRequest::Dependency {
                    max_reach: Default::default(),
                    purpose: *purpose,
                    alias: Some(ProjectName::parse("shared").unwrap()),
                    source: BuildDependencySource::Path("../child".into()),
                },
                package: child,
            })
            .collect::<Vec<_>>();
        let valid = inputs
            .clone()
            .with_dependency_acquisitions(acquisitions.clone())
            .unwrap();
        assert_eq!(valid.dependency_acquisitions(), acquisitions);
        let mut missing = acquisitions.clone();
        missing.pop();
        assert!(inputs.clone().with_dependency_acquisitions(missing).unwrap_err().iter().any(|error| matches!(error,
            PackageCompilationInputError::InvalidDependencyAcquisition { reason, .. } if reason.contains("exact direct source graph"))));
        let mut wrong_order = acquisitions.clone();
        wrong_order[1].request_ordinal = 1;
        assert!(inputs.clone().with_dependency_acquisitions(wrong_order).unwrap_err().iter().any(|error| matches!(error,
            PackageCompilationInputError::InvalidDependencyAcquisition { reason, .. } if reason.contains("purpose-local request order"))));
        let mut wrong_package = acquisitions;
        wrong_package[0].package = root;
        assert!(inputs.with_dependency_acquisitions(wrong_package).unwrap_err().iter().any(|error| matches!(error,
            PackageCompilationInputError::InvalidDependencyAcquisition { reason, .. } if reason.contains("alias and purpose"))));
    }

    #[test]
    fn require_same_shared_product_sources_indexed_path_detects_owner_conflicts() {
        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "shared-product-sources",
            false,
        )
        .unwrap();
        let make_graph = |root_byte: u8, id_offset: u8, share_last_dir: bool| {
            let mut bindings = Vec::new();
            let mut deps = Vec::new();
            let root = PackageKeyIdentity::from_digest([root_byte; 32]).unwrap();
            let root_dir = temporary.path().join(format!("root_{root_byte}"));
            let _ = std::fs::create_dir(&root_dir);
            bindings.push(PackageSourceBinding::new(
                root,
                format!("root_{root_byte}"),
                root_dir,
            ));
            for idx in 1u8..=10 {
                let id = PackageKeyIdentity::from_digest([id_offset + idx; 32]).unwrap();
                let dir_name = if share_last_dir && idx == 10 {
                    "shared_pkg_10".to_owned()
                } else {
                    format!("pkg_{root_byte}_{idx}")
                };
                let dir = temporary.path().join(dir_name);
                let _ = std::fs::create_dir(&dir);
                bindings.push(PackageSourceBinding::new(id, format!("pkg_{idx}"), dir));
                deps.push(PackageDependencyBinding::for_purpose(
                    root,
                    format!("dep_{idx}"),
                    id,
                    DependencyPurpose::Product,
                ));
            }
            PackageCompilationInputs::new(root, BuildDeclarationKind::Application, bindings, deps)
                .unwrap()
        };
        let left = make_graph(1, 10, true);
        let same = make_graph(1, 10, true);
        let disagree_shared = make_graph(1, 50, true);
        let conflict_owner = make_graph(2, 80, true);
        assert_eq!(left.require_same_shared_product_sources(&same), Ok(()));
        assert_eq!(
            left.require_same_shared_product_sources(&disagree_shared),
            Err("Product query graphs disagree about a shared package source".to_owned())
        );
        assert_eq!(
            left.require_same_shared_product_sources(&conflict_owner),
            Err("Product query source root has different package owners".to_owned())
        );
    }
}
