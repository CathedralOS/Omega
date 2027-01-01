// Toolchain source-identity digests, relocation-invariant canonical core input
// encoding, core/base reuse equivalence, and kept-package masking on `SourceMap`.

use super::{
    AdmittedSource, ProductDependencies, SortedKeyMap, SourceFileRows, SourceMap, SourceSelection,
    build_selected_toolchain_identities,
};
use record_storage::{Record, RecordWriter};
use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
use source_provenance::{DependencyScope, PackageKeyIdentity};
use source_text::{SourceId, SourceSpan};
use std::borrow::Cow;
use std::hash::BuildHasher;
use std::sync::Arc;

impl SourceMap {
    /// Precomputed BLAKE3 content digest of the admitted bytes for `source_id`.
    pub fn content_digest(&self, source_id: SourceId) -> Option<[u8; 32]> {
        self.files.get(source_id.0).map(|row| row.content_digest)
    }

    pub(super) fn refresh_selected_toolchain_identities(&mut self) {
        self.selected_toolchain_identities =
            build_selected_toolchain_identities(&self.files, &self.selection);
    }

    pub(super) fn insert_selected_toolchain_identity(&mut self, source_id: SourceId) {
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
            Some(digest) => digest
                .as_ref()
                .copied()
                .map_err(|error| error.as_ref().to_owned()),
            None => source_admission::source_identity::toolchain_source_identity_digest(file),
        }
    }

    /// Sorted `(SourceId, [u8; 32])` toolchain identity table for all currently
    /// selected toolchain files in this map, computed once at admission.
    pub fn toolchain_source_identities(&self) -> Result<&[(SourceId, [u8; 32])], String> {
        match &self.selected_toolchain_identities {
            Ok(entries) => Ok(entries.as_slice()),
            Err(error) => Err(error.as_ref().to_owned()),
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
                let digest = digest
                    .as_ref()
                    .copied()
                    .map_err(|error| error.as_ref().to_owned())?;
                identities.push((file.source_id, digest));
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
            .filter(|file| file.path.as_ref() == path)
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
                let root = (row.root_hash, file.package_root.as_ref());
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
                        logical_filename: Cow::Borrowed(logical_filename.as_ref()),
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
                || (!source_admission::SlabStr::ptr_eq(&left.source, &right.source)
                    && left.source != right.source)
            {
                return false;
            }
            if left.origin.is_toolchain() {
                if left.path != right.path || left.package_root != right.package_root {
                    return false;
                }
                continue;
            }
            let left_root = left.package_root.as_ref();
            let right_root = right.package_root.as_ref();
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
        let empty_source = source_admission::SlabStr::empty();
        let empty_digest = source_provenance::source_content_digest(b"");
        let empty_root_hash = arena::BuildIndexHasher.hash_one(std::path::Path::new(""));
        let mut empty_logical_filename: Option<Result<Box<str>, Box<str>>> = None;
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
                    path: Box::from(std::path::Path::new("")),
                    package_root: Box::from(std::path::Path::new("")),
                    package_identity: None,
                    dependency_scope: DependencyScope::Product,
                    origin: SourceOrigin::User,
                    resolution_stratum: SourceResolutionStratum::Base,
                    source: empty_source.clone(),
                };
                let logical_filename = empty_logical_filename
                    .get_or_insert_with(|| {
                        placeholder
                            .logical_filename()
                            .map(String::into_boxed_str)
                            .map_err(String::into_boxed_str)
                    })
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
