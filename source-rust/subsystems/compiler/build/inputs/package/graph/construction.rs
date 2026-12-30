// Constructs and validates `PackageCompilationInputs`, enforcing canonical
// disjoint source roots, snake_case names/aliases, reachability, acyclicity,
// and toolchain disjointness.

use crate::BuildDeclarationKind;
use crate::build_declarations::DependencyPurpose;
use crate::package::dependency_graph::dependency_cycle;
use crate::package::{
    PackageCompilationInputError, PackageCompilationInputs, PackageCompilationSourceInputs,
    PackageCompilationSourceRecord, PackageCompilationTargetInputs, PackageDependencyBinding,
    PackageSourceBinding, display_identity,
};
use build_consent::source_acquisition::capture::CapturedSourceTree;
use diagnostics::Diagnostic;
use semantic_vocabulary::PackageKeyIdentity;
use std::hash::BuildHasher;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Weak};

impl PackageCompilationInputs {
    pub fn new(
        root: PackageKeyIdentity,
        root_role: BuildDeclarationKind,
        packages: Vec<PackageSourceBinding>,
        dependencies: Vec<PackageDependencyBinding>,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        Self::new_with_nested_captures(
            root,
            root_role,
            packages,
            dependencies,
            &mut NestedCaptureMemo::default(),
        )
    }

    /// Construct another graph in the same invocation, reusing comparisons of
    /// immutable acquisitions even when the selected package root changes.
    pub fn new_with_nested_captures(
        root: PackageKeyIdentity,
        root_role: BuildDeclarationKind,
        packages: Vec<PackageSourceBinding>,
        dependencies: Vec<PackageDependencyBinding>,
        nested: &mut NestedCaptureMemo,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let mut errors = Vec::new();
        if root_role == BuildDeclarationKind::Workspace {
            errors.push(PackageCompilationInputError::InvalidRootRole { role: root_role });
        }
        let mut canonical_packages: Vec<(PackageKeyIdentity, PackageCompilationSourceRecord)> =
            Vec::with_capacity(packages.len());

        for package in packages {
            if package.identity != root && package.canonical_source_metadata.is_some() {
                errors.push(PackageCompilationInputError::InvalidSourceRoot {
                    identity: package.identity,
                    path: package.source_root,
                    reason:
                        "only the current root package may retain canonical build Source metadata"
                            .into(),
                });
                continue;
            }
            if !is_snake_case(&package.canonical_name) {
                errors.push(PackageCompilationInputError::InvalidPackageName {
                    identity: package.identity,
                    name: package.canonical_name.clone(),
                });
            }
            let canonical_source_metadata = if package.identity == root {
                package.canonical_source_metadata().cloned()
            } else {
                None
            };
            let canonical_root = match if package.captured_source.is_some() {
                if package.source_root.is_absolute() {
                    Ok(package.source_root.clone())
                } else {
                    Err("captured source root must be absolute".to_owned())
                }
            } else {
                canonical_source_root(&package.source_root).map(PathBuf::into_boxed_path)
            } {
                Ok(root) => root,
                Err(reason) => {
                    errors.push(PackageCompilationInputError::InvalidSourceRoot {
                        identity: package.identity,
                        path: package.source_root,
                        reason: reason.into_boxed_str(),
                    });
                    continue;
                }
            };
            // A Build that returns a successor directory must keep that
            // directory captured and inside its preparing acquisition's root.
            if let Some(preparing) = &package.preparing_source
                && (package.captured_source.is_none()
                    || !normalize_root_for_comparison(&canonical_root).starts_with(
                        normalize_root_for_comparison(preparing.canonical_live_root()),
                    ))
            {
                errors.push(PackageCompilationInputError::InvalidSourceRoot {
                    identity: package.identity,
                    path: canonical_root,
                    reason: "returned package directory must belong to its preparing acquisition"
                        .into(),
                });
                continue;
            }
            let record = PackageCompilationSourceRecord {
                build_entries: package.build_entries,
                source_root: canonical_root,
                local_lineage: package.local_lineage,
                preparing_source: package.preparing_source,
                canonical_name: package.canonical_name,
                resolution: package.resolution,
                canonical_source_metadata,
                captured_source: package.captured_source,
                captured_build_source: package.captured_build_source,
                dependencies: Vec::new(),
                build_dependencies: Vec::new(),
            };
            canonical_packages.push((package.identity, record));
        }

        if canonical_packages.len() > 1 {
            canonical_packages.sort_by_key(|(identity, _)| *identity);
            let mut compacted: Vec<(PackageKeyIdentity, PackageCompilationSourceRecord)> =
                Vec::with_capacity(canonical_packages.len());
            for (identity, record) in canonical_packages {
                if let Some(last) = compacted.last_mut()
                    && last.0 == identity
                {
                    last.1 = record;
                    errors
                        .push(PackageCompilationInputError::DuplicatePackageIdentity { identity });
                } else {
                    compacted.push((identity, record));
                }
            }
            canonical_packages = compacted;
        }

        let mut roots: Vec<(std::borrow::Cow<'_, Path>, PackageKeyIdentity, usize)> =
            Vec::with_capacity(canonical_packages.len());
        for (package_index, (identity, record)) in canonical_packages.iter().enumerate() {
            roots.push((
                borrowed_root_for_comparison(&record.source_root),
                *identity,
                package_index,
            ));
        }

        if roots.len() > 1 {
            roots.sort_by(|left, right| left.0.cmp(&right.0));
            let mut write = 0usize;
            for read in 0..roots.len() {
                if write > 0 && roots[read].0 == roots[write - 1].0 {
                    let duplicate = roots[read].1;
                    let duplicate_index = roots[read].2;
                    let first = std::mem::replace(&mut roots[write - 1].1, duplicate);
                    roots[write - 1].2 = duplicate_index;
                    let path = canonical_packages[duplicate_index].1.source_root.clone();
                    errors.push(PackageCompilationInputError::DuplicateSourceRoot {
                        first,
                        duplicate,
                        path,
                    });
                } else {
                    if write != read {
                        roots.swap(write, read);
                    }
                    write += 1;
                }
            }
            roots.truncate(write);
        }

        // Directory handoffs retain their logical package paths for imports and
        // diagnostics. Compare the original acquisitions for physical overlap.
        if errors.is_empty()
            && canonical_packages
                .iter()
                .all(|(_, record)| record.preparing_source.is_none())
        {
            append_overlapping_source_root_refs(&roots, &canonical_packages, nested, &mut errors);
        } else {
            let mut acquired_roots: Vec<(std::borrow::Cow<'_, Path>, PackageKeyIdentity, usize)> =
                Vec::with_capacity(roots.len());
            for &(_, identity, package_index) in &roots {
                let acquired = canonical_packages[package_index].1.acquired_root();
                let normalized_acquired = borrowed_root_for_comparison(acquired);
                if acquired_roots
                    .last()
                    .is_none_or(|(last, _, _)| *last < normalized_acquired)
                {
                    acquired_roots.push((normalized_acquired, identity, package_index));
                } else {
                    match crate::package::search_sorted_by(&acquired_roots, |(existing, _, _)| {
                        existing.cmp(&normalized_acquired)
                    }) {
                        Ok(index) => {
                            let first = std::mem::replace(&mut acquired_roots[index].1, identity);
                            acquired_roots[index].2 = package_index;
                            errors.push(PackageCompilationInputError::DuplicateSourceRoot {
                                first,
                                duplicate: identity,
                                path: Box::from(acquired),
                            });
                        }
                        Err(index) => {
                            acquired_roots.push((normalized_acquired, identity, package_index));
                            acquired_roots[index..].rotate_right(1);
                        }
                    }
                }
            }
            append_overlapping_source_root_refs(
                &acquired_roots,
                &canonical_packages,
                nested,
                &mut errors,
            );
        }

        let root_index = crate::package::lookup_sorted_by(&canonical_packages, |(existing, _)| {
            existing.cmp(&root)
        });
        if root_index.is_none() {
            errors.push(PackageCompilationInputError::MissingRootPackage { root });
        }

        let mut last_requester: Option<(PackageKeyIdentity, usize)> = None;
        for dependency in dependencies {
            if !is_snake_case(&dependency.alias) {
                errors.push(PackageCompilationInputError::InvalidAlias {
                    requester: dependency.requester,
                    alias: dependency.alias,
                });
                continue;
            }
            let Some(requester_index) = last_requester
                .filter(|&(identity, _)| identity == dependency.requester)
                .map(|(_, index)| index)
                .or_else(|| {
                    let found =
                        crate::package::lookup_sorted_by(&canonical_packages, |(existing, _)| {
                            existing.cmp(&dependency.requester)
                        });
                    if let Some(index) = found {
                        last_requester = Some((dependency.requester, index));
                    }
                    found
                })
            else {
                errors.push(PackageCompilationInputError::MissingRequester {
                    requester: dependency.requester,
                });
                continue;
            };
            if crate::package::lookup_sorted_by(&canonical_packages, |(existing, _)| {
                existing.cmp(&dependency.target)
            })
            .is_none()
            {
                errors.push(PackageCompilationInputError::MissingTarget {
                    requester: dependency.requester,
                    alias: dependency.alias,
                    target: dependency.target,
                });
                continue;
            }

            let requester = &mut canonical_packages[requester_index].1;
            let aliases = match dependency.purpose {
                DependencyPurpose::Product => &mut requester.dependencies,
                DependencyPurpose::Build => {
                    if dependency.requester != root {
                        errors.push(PackageCompilationInputError::NonRootBuildDependency {
                            requester: dependency.requester,
                            alias: dependency.alias,
                        });
                        continue;
                    }
                    &mut requester.build_dependencies
                }
            };
            let entry = crate::package::PackageUse {
                target: dependency.target,
                max_reach: dependency.max_reach,
            };
            match crate::package::search_sorted_by(aliases, |(existing, _)| {
                existing.cmp(&dependency.alias)
            }) {
                Ok(index) => {
                    aliases[index].1 = entry;
                    errors.push(PackageCompilationInputError::DuplicateAlias {
                        requester: dependency.requester,
                        alias: dependency.alias,
                    });
                }
                Err(index) => {
                    aliases.push((dependency.alias, entry));
                    aliases[index..].rotate_right(1);
                }
            }
        }

        if let Some(root_index) = root_index {
            let mut reachable = vec![false; canonical_packages.len()];
            let mut pending_indices = Vec::with_capacity(canonical_packages.len());
            pending_indices.push(root_index);
            while let Some(package_index) = pending_indices.pop() {
                if reachable[package_index] {
                    continue;
                }
                reachable[package_index] = true;
                let (identity, record) = &canonical_packages[package_index];
                for (_, edge) in &record.dependencies {
                    if let Some(target_index) =
                        crate::package::lookup_sorted_by(&canonical_packages, |(existing, _)| {
                            existing.cmp(&edge.target)
                        })
                        && !reachable[target_index]
                    {
                        pending_indices.push(target_index);
                    }
                }
                if *identity == root {
                    for (_, edge) in &record.build_dependencies {
                        if let Some(target_index) = crate::package::lookup_sorted_by(
                            &canonical_packages,
                            |(existing, _)| existing.cmp(&edge.target),
                        ) && !reachable[target_index]
                        {
                            pending_indices.push(target_index);
                        }
                    }
                }
            }
            for (package_index, (identity, _)) in canonical_packages.iter().enumerate() {
                if !reachable[package_index] {
                    errors.push(PackageCompilationInputError::UnreachablePackage {
                        identity: *identity,
                    });
                }
            }
        }

        if let Some(cycle) = dependency_cycle(&canonical_packages) {
            errors.push(PackageCompilationInputError::DependencyCycle { cycle });
        }

        let captured_entries: Vec<_> = canonical_packages
            .iter()
            .filter_map(|(_, record)| {
                record
                    .captured_source
                    .as_ref()
                    .map(|tree| (record.source_root.to_path_buf(), Arc::clone(tree)))
            })
            .collect();
        let filesystem =
            match build_consent::source_acquisition::capture::SourceFileSystem::from_captures(
                captured_entries,
            ) {
                Ok(filesystem) => filesystem,
                Err(_) => {
                    // Fall back to per-package insertion only on error so every
                    // failing package reports its exact identity and reason.
                    let mut filesystem =
                        build_consent::source_acquisition::capture::SourceFileSystem::default();
                    for (identity, record) in &canonical_packages {
                        if let Some(tree) = &record.captured_source
                            && let Err(error) = filesystem
                                .add_capture(record.source_root.to_path_buf(), Arc::clone(tree))
                        {
                            errors.push(PackageCompilationInputError::InvalidSourceRoot {
                                identity: *identity,
                                path: record.source_root.clone(),
                                reason: error.to_string().into_boxed_str(),
                            });
                        }
                    }
                    filesystem
                }
            };

        if errors.is_empty() {
            Ok(Self {
                source: Arc::new(PackageCompilationSourceInputs::new(
                    filesystem,
                    root,
                    root_role,
                    canonical_packages,
                    Vec::new(),
                )),
                target: PackageCompilationTargetInputs::default(),
            })
        } else {
            Err(errors)
        }
    }

    // Re-verifies uncaptured physical roots against filesystem drift and
    // ensures neither the compilation root nor the toolchain root violates
    // package ownership boundaries.
    #[doc(hidden)]
    pub fn validate_for_compilation(
        &self,
        root_path: &Path,
        toolchain_root: &Path,
    ) -> Result<(), Vec<Diagnostic>> {
        let canonical_toolchain = toolchain_root.canonicalize().map_err(|error| {
            let mut diagnostics = self.collect_root_and_capture_diagnostics(root_path);
            diagnostics.push(
                Diagnostic::error(format!(
                    "failed to canonicalize toolchain root {} before compilation: {error}",
                    toolchain_root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            );
            diagnostics
        })?;
        self.validate_for_compilation_canonical_toolchain(root_path, &canonical_toolchain)
    }

    #[doc(hidden)]
    pub fn validate_for_compilation_canonical_toolchain(
        &self,
        root_path: &Path,
        canonical_toolchain: &Path,
    ) -> Result<(), Vec<Diagnostic>> {
        let mut diagnostics = self.collect_root_and_capture_diagnostics(root_path);
        if self.acquired_roots_overlap(canonical_toolchain) {
            for (identity, record) in &self.source.packages {
                let root = record.acquired_root();
                if root.starts_with(canonical_toolchain) || canonical_toolchain.starts_with(root) {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "package identity {} source root {} overlaps toolchain root {}",
                            display_identity(*identity),
                            root.display(),
                            canonical_toolchain.display()
                        ))
                        .with_refusal_kind(
                            diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                        ),
                    );
                }
            }
        }

        if diagnostics.is_empty() {
            Ok(())
        } else {
            Err(diagnostics)
        }
    }

    fn collect_root_and_capture_diagnostics(&self, root_path: &Path) -> Vec<Diagnostic> {
        let mut diagnostics = Vec::new();
        let filesystem = self.source_filesystem();

        if self.source.has_uncaptured_packages {
            for (identity, record) in &self.source.packages {
                if record.captured_source.is_some() {
                    continue;
                }
                let expected_root = &record.source_root;
                match canonical_source_root(expected_root) {
                    Ok(actual_root) if actual_root.as_path() == expected_root.as_ref() => {}
                    Ok(actual_root) => diagnostics.push(
                        Diagnostic::error(format!(
                            "package source root {} changed identity before compilation (now {})",
                            expected_root.display(),
                            actual_root.display()
                        ))
                        .with_refusal_kind(
                            diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                        ),
                    ),
                    Err(reason) => diagnostics.push(
                        Diagnostic::error(format!(
                            "package source root {} is no longer valid for identity {}: {reason}",
                            expected_root.display(),
                            display_identity(*identity)
                        ))
                        .with_refusal_kind(
                            diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                        ),
                    ),
                }
            }
        }
        match filesystem.canonicalize(root_path) {
            Ok(root_file) => {
                let expected_root = self
                    .package_root(self.source.root)
                    .expect("validated package graph retains its root");
                if self.package_for_source(&root_file) != Some(self.source.root) {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "compilation root {} is outside reconciled root package {}",
                            root_file.display(),
                            expected_root.display()
                        ))
                        .with_refusal_kind(
                            diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                        ),
                    );
                }
            }
            Err(error) => diagnostics.push(
                Diagnostic::error(format!(
                    "failed to canonicalize compilation root {}: {error}",
                    root_path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ),
        }
        diagnostics
    }

    fn acquired_roots_overlap(&self, target: &Path) -> bool {
        let roots = &self.source.sorted_acquired_roots;
        if roots.is_empty() {
            return false;
        }
        // Any package root that is an ancestor of `target` equals one of `target.ancestors()`.
        for ancestor in target.ancestors() {
            if crate::package::lookup_sorted_by(roots, |existing| existing.as_ref().cmp(ancestor))
                .is_some()
            {
                return true;
            }
        }
        // Any package root that is a descendant of `target` starts contiguously at the
        // first sorted root `>= target`.
        let start = roots.partition_point(|existing| existing.as_ref() < target);
        roots
            .get(start)
            .is_some_and(|candidate| candidate.starts_with(target))
    }
}

/// Strip Windows verbatim path prefixes (`\\?\C:\...`, `\\?\UNC\...`) so
/// canonicalized and logical package roots compare on one physical namespace.
fn borrowed_root_for_comparison(path: &Path) -> std::borrow::Cow<'_, Path> {
    #[cfg(windows)]
    {
        if let Some(text) = path.to_str() {
            if let Some(unc) = text.strip_prefix(r"\\?\UNC\") {
                return std::borrow::Cow::Owned(PathBuf::from(format!(r"\\{unc}")));
            }
            if let Some(stripped) = text.strip_prefix(r"\\?\") {
                return std::borrow::Cow::Borrowed(Path::new(stripped));
            }
        }
    }
    std::borrow::Cow::Borrowed(path)
}

fn normalize_root_for_comparison(path: &Path) -> PathBuf {
    borrowed_root_for_comparison(path).into_owned()
}

fn append_overlapping_source_root_refs(
    roots: &[(std::borrow::Cow<'_, Path>, PackageKeyIdentity, usize)],
    packages: &[(PackageKeyIdentity, PackageCompilationSourceRecord)],
    nested: &mut NestedCaptureMemo,
    errors: &mut Vec<PackageCompilationInputError>,
) {
    // Path ordering compares components. Every descendant immediately follows
    // its ancestor in one contiguous range, including grandchildren. Visit
    // each real overlap once, in diagnostic order, plus one stop per root.
    for (index, (ancestor_root, ancestor_identity, ancestor_slot)) in roots.iter().enumerate() {
        for (root, identity, child_slot) in &roots[index + 1..] {
            let Ok(relative) = root.strip_prefix(ancestor_root) else {
                break;
            };
            let ancestor_pkg = packages.get(*ancestor_slot).map(|(_, record)| record);
            let child_pkg = packages.get(*child_slot).map(|(_, record)| record);
            if let (Some(parent), Some(child)) = (
                ancestor_pkg.and_then(acquired_tree),
                child_pkg.and_then(acquired_tree),
            ) && nested.compatible(parent, relative, child)
            {
                continue;
            }
            errors.push(PackageCompilationInputError::OverlappingSourceRoots {
                first: *ancestor_identity,
                first_root: Box::from(ancestor_root.as_ref()),
                second: *identity,
                second_root: Box::from(root.as_ref()),
            });
        }
    }
}

#[cfg(test)]
pub(in crate::package) fn append_overlapping_source_roots(
    roots: &[(PathBuf, PackageKeyIdentity)],
    packages: &[(PackageKeyIdentity, PackageCompilationSourceRecord)],
    errors: &mut Vec<PackageCompilationInputError>,
) {
    let refs: Vec<(std::borrow::Cow<'_, Path>, PackageKeyIdentity, usize)> = roots
        .iter()
        .map(|(root, identity)| {
            let slot =
                crate::package::lookup_sorted_by(packages, |(existing, _)| existing.cmp(identity))
                    .unwrap_or(usize::MAX);
            (std::borrow::Cow::Borrowed(root.as_path()), *identity, slot)
        })
        .collect();
    append_overlapping_source_root_refs(&refs, packages, &mut NestedCaptureMemo::default(), errors);
}

fn acquired_tree(record: &PackageCompilationSourceRecord) -> Option<&Arc<CapturedSourceTree>> {
    record
        .preparing_source
        .as_ref()
        .map(|source| source.tree())
        .or(record.captured_source.as_ref())
}

/// Reuse exact nested inventory comparisons across graphs in one Build invocation.
/// Weak handles keep allocation identities distinct without keeping source bytes alive.
#[derive(Default)]
pub struct NestedCaptureMemo {
    entries: arena::InlineProbeTable<NestedCapture>,
    mounts: Vec<u8>, // Lossless platform path bytes, packed once per comparison.
}

struct NestedCapture {
    parent: Weak<CapturedSourceTree>,
    child: Weak<CapturedSourceTree>,
    mount: std::ops::Range<usize>,
    compatible: bool,
}

impl NestedCaptureMemo {
    fn compatible(
        &mut self,
        parent: &Arc<CapturedSourceTree>,
        relative: &Path,
        child: &Arc<CapturedSourceTree>,
    ) -> bool {
        // The probe hash only selects candidates. Compare the complete mount and
        // both live allocation identities before reusing either verdict.
        let parent_ptr = Arc::as_ptr(parent);
        let child_ptr = Arc::as_ptr(child);
        let mount = relative.as_os_str().as_encoded_bytes();
        let hash = arena::BuildIndexHasher.hash_one((parent_ptr, mount, child_ptr));
        if let Some(entry) = self.entries.get(hash, |entry| {
            entry.parent.as_ptr() == parent_ptr
                && entry.child.as_ptr() == child_ptr
                && &self.mounts[entry.mount.clone()] == mount
        }) {
            return entry.compatible;
        }

        let compatible = compatible_nested_capture(parent, relative, child);
        let start = self.mounts.len();
        self.mounts.extend_from_slice(mount);
        self.entries.push_unchecked(
            hash,
            NestedCapture {
                parent: Arc::downgrade(parent),
                child: Arc::downgrade(child),
                mount: start..self.mounts.len(),
                compatible,
            },
        );
        compatible
    }
}

fn compatible_nested_capture(
    parent: &CapturedSourceTree,
    relative: &Path,
    child: &CapturedSourceTree,
) -> bool {
    // A scoped parent can omit the child's directory entirely. Its inventory then
    // owns no part of the child's capture. A file or symlink on the way to the
    // mount still conflicts, even if the full child path is absent.
    // Every captured child has explicit parent directories. Probe each
    // ancestor by component so a missing directory cannot hide a symlink.
    let mut mounted = false;
    for ancestor in relative
        .ancestors()
        .filter(|path| !path.as_os_str().is_empty())
    {
        if let Some((path, node)) = parent.entries_under(ancestor).next()
            && path == ancestor
        {
            if !matches!(
                node,
                build_consent::source_acquisition::capture::CapturedSourceNode::Directory
            ) {
                return false;
            }
            mounted = ancestor == relative;
            break;
        }
    }
    if !mounted {
        return true;
    }
    // The child's own capture leaves out its root control file and build
    // output; the parent still holds them as ordinary entries under the
    // mount, which belong to the parent and not to the child.
    let mut child_entries = child.entries();
    for (path, node) in parent.entries_under(relative).filter_map(|(path, node)| {
        let member = path.strip_prefix(relative).ok()?;
        let first = member.components().next()?;
        (!build_consent::source_acquisition::capture::local_package_root_excludes(
            first.as_os_str(),
        ))
        .then_some((member, node))
    }) {
        let Some((child_path, child_node)) = child_entries.next() else {
            return false;
        };
        let same_node = match (node, child_node) {
            (
                build_consent::source_acquisition::capture::CapturedSourceNode::Symlink {
                    target: a,
                },
                build_consent::source_acquisition::capture::CapturedSourceNode::Symlink {
                    target: b,
                },
            ) => a.as_os_str() == b.as_os_str(),
            _ => node == child_node,
        };
        if path != child_path || !same_node {
            return false;
        }
    }
    child_entries.next().is_none()
}

pub(crate) fn canonical_source_root(path: &Path) -> Result<PathBuf, String> {
    let metadata = std::fs::symlink_metadata(path)
        .map_err(|error| format!("cannot inspect source root: {error}"))?;
    if metadata.file_type().is_symlink() {
        return Err("source root must not be a symbolic link".to_owned());
    }
    if !metadata.is_dir() {
        return Err("source root is not a directory".to_owned());
    }
    path.canonicalize()
        .map_err(|error| format!("cannot canonicalize source root: {error}"))
}

pub(in crate::package) fn is_snake_case(value: &str) -> bool {
    value.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && !value.ends_with('_')
        && !value.contains("__")
        && value
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_')
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;
    #[test]
    fn overlap_walk_visits_every_nested_pair_and_skips_similar_siblings() {
        let mut roots: Vec<_> = [
            "kit",
            "kit-old",
            "kit/sub",
            "kit/sub/lib",
            "kit/submarine",
            "other",
        ]
        .into_iter()
        .enumerate()
        .map(|(index, path)| {
            (
                PathBuf::from(path),
                PackageKeyIdentity::from_digest([(index + 1) as u8; 32]).unwrap(),
            )
        })
        .collect();
        roots.sort();
        let mut errors = Vec::new();
        append_overlapping_source_roots(&roots, &[], &mut errors);
        let pairs: Vec<_> = errors
            .iter()
            .map(|error| {
                let PackageCompilationInputError::OverlappingSourceRoots {
                    first_root,
                    second_root,
                    ..
                } = error
                else {
                    panic!("unexpected error {error:?}")
                };
                (first_root.as_ref(), second_root.as_ref())
            })
            .collect();
        assert_eq!(
            pairs,
            [
                (Path::new("kit"), Path::new("kit/sub")),
                (Path::new("kit"), Path::new("kit/sub/lib")),
                (Path::new("kit"), Path::new("kit/submarine")),
                (Path::new("kit/sub"), Path::new("kit/sub/lib"))
            ]
        );
    }

    #[test]
    fn nested_captures_accept_disjoint_inventories_and_require_matching_shared_contents() {
        use build_consent::source_acquisition::capture::CapturedSourceNode;

        let capture = |rows: &[(&str, CapturedSourceNode)]| {
            CapturedSourceTree::new(
                rows.iter()
                    .map(|(path, node)| (PathBuf::from(path), node.clone())),
            )
            .unwrap()
        };
        let directory = CapturedSourceNode::Directory;
        let file = CapturedSourceNode::File {
            bytes: build_consent::source_acquisition::capture::SlabBytes::from(&b"source"[..]),
            executable: false,
        };
        let link = CapturedSourceNode::Symlink {
            target: "elsewhere".into(),
        };
        let root = Path::new("members/dep");
        let child = capture(&[("api.omg", file.clone())]);
        let permits = |rows: &[(&str, CapturedSourceNode)]| {
            compatible_nested_capture(&capture(rows), root, &child)
        };

        assert!(permits(&[("main.omg", file.clone())]));
        assert!(permits(&[
            ("members", directory.clone()),
            ("members/other.omg", file.clone())
        ]));
        assert!(!permits(&[("members", link)]));
        assert!(permits(&[
            ("members", directory.clone()),
            ("members/dep", directory.clone()),
            ("members/dep/api.omg", file.clone()),
            ("members/departure", file.clone()),
            ("members/dep-old", file.clone()),
        ]));
        assert!(!permits(&[
            ("members", directory.clone()),
            ("members/dep", file.clone())
        ]));
        assert!(!permits(&[
            ("members", directory.clone()),
            ("members/dep", directory.clone())
        ]));
        assert!(permits(&[
            ("members", directory.clone()),
            ("members/dep", directory.clone()),
            ("members/dep/api.omg", file.clone())
        ]));
        // A nested package built on its own leaves its lock and build output
        // beside its sources; its own capture omits them, the parent's holds
        // them as parent files.
        assert!(permits(&[
            ("members", directory.clone()),
            ("members/dep", directory.clone()),
            ("members/dep/api.omg", file.clone()),
            ("members/dep/build", directory.clone()),
            ("members/dep/build/out.bin", file.clone()),
            ("members/dep/omega.lock", file.clone())
        ]));
        // Only the child's root control entries are set aside.
        assert!(!permits(&[
            ("members", directory.clone()),
            ("members/dep", directory.clone()),
            ("members/dep/api.omg", file.clone()),
            ("members/dep/extra.omg", file)
        ]));
    }

    #[test]
    fn nested_capture_memo_distinguishes_mounts_and_changed_inventories() {
        use build_consent::source_acquisition::capture::{CapturedSourceNode, SlabBytes};

        let directory = CapturedSourceNode::Directory;
        let file = CapturedSourceNode::File {
            bytes: SlabBytes::from(&b"source"[..]),
            executable: false,
        };
        let parent = Arc::new(
            CapturedSourceTree::new([
                ("full".into(), directory.clone()),
                ("full/api.omg".into(), file.clone()),
                ("empty".into(), directory),
            ])
            .unwrap(),
        );
        let child = Arc::new(CapturedSourceTree::new([("api.omg".into(), file)]).unwrap());
        let empty = Arc::new(CapturedSourceTree::default());
        let mut memo = NestedCaptureMemo::default();
        for _ in 0..2 {
            assert!(memo.compatible(&parent, Path::new("full"), &child));
            assert!(!memo.compatible(&parent, Path::new("empty"), &child));
            assert!(!memo.compatible(&parent, Path::new("full"), &empty));
            assert!(memo.compatible(&empty, Path::new("full"), &child));
        }
        assert_eq!(memo.entries.len(), 4);
        for ordinal in 0..64 {
            assert!(memo.compatible(&parent, Path::new(&format!("absent/{ordinal}")), &child));
        }
        let retained = memo.mounts.len();
        assert!(memo.compatible(&parent, Path::new("full"), &child));
        assert!(!memo.compatible(&parent, Path::new("empty"), &child));
        assert_eq!(memo.mounts.len(), retained);
        let released = Arc::downgrade(&child);
        drop(child);
        assert!(released.upgrade().is_none());
    }

    #[test]
    fn nested_generated_packages_compare_acquired_files_and_compile_selected_files() {
        let temp = TemporaryDirectory::create("generated-nested-package", false).unwrap();
        let child = temp.path().join("kit");
        std::fs::create_dir(&child).unwrap();
        std::fs::write(child.join("api.omg"), "public const VALUE: u32 = 1u32;").unwrap();
        let parent = crate::capture_anonymous_compilation_source(temp.path()).unwrap();
        let original = crate::capture_anonymous_compilation_source(&child).unwrap();
        std::fs::write(child.join("api.omg"), "public const VALUE: u32 = 2u32;").unwrap();
        let selected = crate::capture_anonymous_compilation_source(&child).unwrap();
        let root_id = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let kit_id = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let root = PackageSourceBinding::new(root_id, "root", parent.canonical_live_root().into())
            .with_captured_source(parent.tree().clone())
            .unwrap();
        let kit = PackageSourceBinding::new(kit_id, "kit", selected.canonical_live_root().into())
            .with_captured_source(selected.tree().clone())
            .unwrap();
        let mut nested = NestedCaptureMemo::default();
        let mut graph = |kit| {
            PackageCompilationInputs::new_with_nested_captures(
                root_id,
                BuildDeclarationKind::Application,
                vec![root.clone(), kit],
                vec![PackageDependencyBinding::for_purpose(
                    root_id,
                    "kit",
                    kit_id,
                    DependencyPurpose::Product,
                )],
                &mut nested,
            )
        };
        let errors = graph(kit.clone()).unwrap_err();
        assert!(errors.iter().any(|error| matches!(
            error,
            PackageCompilationInputError::OverlappingSourceRoots { .. }
        )));
        let prepared = kit.clone().with_preparing_source(Some(original));
        let accepted = graph(prepared.clone()).unwrap();
        assert_eq!(graph(kit).unwrap_err(), errors);
        assert_eq!(graph(prepared).unwrap(), accepted);
        assert_eq!(
            accepted
                .source
                .package(kit_id)
                .expect("kit package present")
                .captured_source
                .as_deref(),
            Some(selected.tree().as_ref())
        );
    }

    #[test]
    fn compilation_requires_a_resolved_and_disjoint_toolchain_root() {
        let temp = TemporaryDirectory::create("compilation-toolchain-root", false).unwrap();
        let package = temp.path().join("package");
        let toolchain = temp.path().join("toolchain");
        std::fs::create_dir(&package).unwrap();
        std::fs::create_dir(&toolchain).unwrap();
        let entry = package.join("main.omg");
        std::fs::write(&entry, "").unwrap();
        let owner = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let inputs = PackageCompilationInputs::new(
            owner,
            BuildDeclarationKind::Application,
            vec![PackageSourceBinding::new(owner, "example", package.clone())],
            Vec::new(),
        )
        .unwrap();

        inputs.validate_for_compilation(&entry, &toolchain).unwrap();
        let overlap = inputs
            .validate_for_compilation(&entry, &package)
            .unwrap_err();
        assert!(overlap.iter().any(|d| {
            d.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                ))
        }));

        std::fs::remove_dir(&toolchain).unwrap();
        let unavailable = inputs
            .validate_for_compilation(&entry, &toolchain)
            .unwrap_err();
        assert!(unavailable.iter().any(|d| {
            d.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                ))
        }));
    }

    #[test]
    fn sorted_acquired_roots_overlap_matches_nested_ancestor_and_descendant_boundaries() {
        let temp = TemporaryDirectory::create("sorted-root-overlap", false).unwrap();
        let alpha = temp.path().join("alpha");
        let beta = temp.path().join("beta");
        let gamma_nested = temp.path().join("gamma").join("sub").join("pkg");
        let disjoint = temp.path().join("gamma").join("other");
        let alpha_child = alpha.join("nested_toolchain");
        let gamma_parent = temp.path().join("gamma");
        for dir in [&alpha, &beta, &gamma_nested, &disjoint, &alpha_child] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let entry = alpha.join("main.omg");
        std::fs::write(&entry, "").unwrap();
        let owner_a = PackageKeyIdentity::from_digest([11; 32]).unwrap();
        let owner_b = PackageKeyIdentity::from_digest([12; 32]).unwrap();
        let owner_c = PackageKeyIdentity::from_digest([13; 32]).unwrap();
        let inputs = PackageCompilationInputs::new(
            owner_a,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(owner_a, "alpha", alpha.clone()),
                PackageSourceBinding::new(owner_b, "beta", beta.clone()),
                PackageSourceBinding::new(owner_c, "gamma_pkg", gamma_nested.clone()),
            ],
            vec![
                PackageDependencyBinding::for_purpose(
                    owner_a,
                    "beta",
                    owner_b,
                    DependencyPurpose::Product,
                ),
                PackageDependencyBinding::for_purpose(
                    owner_a,
                    "gamma_pkg",
                    owner_c,
                    DependencyPurpose::Product,
                ),
            ],
        )
        .unwrap();

        inputs.validate_for_compilation(&entry, &disjoint).unwrap();
        assert!(
            inputs
                .validate_for_compilation(&entry, &alpha_child)
                .is_err()
        );
        assert!(
            inputs
                .validate_for_compilation(&entry, &gamma_parent)
                .is_err()
        );
        assert!(inputs.validate_for_compilation(&entry, &beta).is_err());
    }
}
