// We select bundled packages from the verified toolchain library catalog,
// keeping selection anchored to that library even when a caller declares a
// local namesake.

use super::{
    AcquiredBuildSource, BuildSourceAcquisitions, PackageSourceNavigation,
    PackageSourceSelectionEvidence,
};
use crate::declarations::PackageName;
use crate::resolution::graph::PackageRootSourceRequest;
use build_consent::source_acquisition::local::resolution_observations::CapturedLocalSource;
use build_consent::source_acquisition::{
    ImmutableSourceResolution, LocalSourceLimits, SourceContentDigest, SourceLineage,
    SourceRelativePath,
};
use package_compilation::toolchain_library;
use std::path::Path;

pub(super) struct BundledPrefetch(Option<std::thread::JoinHandle<Result<BundledPackages, String>>>);

impl BundledPrefetch {
    fn join(&mut self) -> Result<BundledPackages, String> {
        self.0
            .take()
            .expect("bundled prefetch handle present")
            .join()
            .map_err(|_| "bundled library prefetch panicked".to_owned())?
    }
}

impl Drop for BundledPrefetch {
    fn drop(&mut self) {
        if let Some(handle) = self.0.take() {
            let _ = handle.join();
        }
    }
}

pub(super) struct BundledPackages {
    capture: CapturedLocalSource,
    library: SourceContentDigest,
    directories: Vec<(PackageName, SourceRelativePath)>, // Sorted by `PackageName` for binary search in `lookup_catalog_name`.
    directories_by_path: Box<[u32]>, // Indices into `directories`, sorted by `SourceRelativePath::as_str()`.
}

impl BundledPackages {
    fn open() -> Result<Self, String> {
        let capture = toolchain_library::snapshot()?;
        let library = SourceContentDigest::parse_hex(&capture.normalized().content_identity)
            .map_err(|error| error.to_string())?;
        let text = capture
            .tree()
            .read_to_string(Path::new(toolchain_library::PACKAGE_CATALOG))
            .map_err(|error| format!("cannot read installed package catalog: {error}"))?;
        let directories = parse_bundled_catalog(&text)?;
        let mut directories_by_path: Vec<u32> = (0..directories.len())
            .map(|index| u32::try_from(index).expect("bundled catalog count fits u32"))
            .collect();
        directories_by_path.sort_unstable_by(|&left, &right| {
            directories[left as usize]
                .1
                .as_str()
                .cmp(directories[right as usize].1.as_str())
        });
        Ok(Self {
            capture,
            library,
            directories,
            directories_by_path: directories_by_path.into_boxed_slice(),
        })
    }

    pub(super) fn relative_name(
        &self,
        owner: &SourceContentDigest,
        base: &SourceRelativePath,
        location: &str,
    ) -> Result<PackageName, String> {
        if &self.library != owner {
            return Err("relative package request belongs to a different installed library".into());
        }
        let path = super::workspace_path::normalize_member_path(Some(base.as_str()), location)?;
        self.directories_by_path
            .binary_search_by(|&index| {
                self.directories[index as usize]
                    .1
                    .as_str()
                    .cmp(path.as_str())
            })
            .ok()
            .map(|pos| {
                self.directories[self.directories_by_path[pos] as usize]
                    .0
                    .clone()
            })
            .ok_or_else(|| {
                format!(
                    "the installed library does not supply a package at {}",
                    path.as_str()
                )
            })
    }
}

impl BuildSourceAcquisitions<'_> {
    /// The complete library snapshot that supplied this operation's catalogue
    /// and bundled package contents. A new acquisition takes its own snapshot.
    pub(crate) fn bundled_library_identity(&self) -> Option<&str> {
        Some(&self.bundled.as_ref()?.capture.normalized().content_identity)
    }

    pub(crate) fn acquire_bundled_package(
        &mut self,
        name: &str,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        let name = PackageName::parse(name)?;
        self.acquire_bundled(&name, limits)
    }

    /// Begins capturing the verified toolchain library catalog on a background
    /// thread so root Build compilation overlaps the filesystem snapshot.
    pub(crate) fn start_bundled_prefetch(&mut self) {
        if self.bundled.is_some()
            || self.bundled_prefetch.is_some()
            || worker_budget::current_workers() <= 1
        {
            return;
        }
        let read_scope = build_consent::source_acquisition::capture::reads::current_scope();
        self.bundled_prefetch =
            Some(BundledPrefetch(Some(std::thread::spawn(
                move || match read_scope {
                    Some(scope) => scope.enter(BundledPackages::open),
                    None => BundledPackages::open(),
                },
            ))));
    }

    fn ensure_bundled_loaded(&mut self) -> Result<(), String> {
        if self.bundled.is_none() {
            let loaded = match self.bundled_prefetch.take() {
                Some(mut prefetch) => prefetch.join()?,
                None => BundledPackages::open()?,
            };
            self.bundled = Some(loaded);
        }
        Ok(())
    }

    pub(crate) fn acquire_bundled_relative(
        &mut self,
        owner: &SourceContentDigest,
        base: &SourceRelativePath,
        location: &str,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        self.ensure_bundled_loaded()
            .map_err(|error| format!("cannot select bundled package at {location}: {error}"))?;
        let name = self
            .bundled
            .as_ref()
            .expect("opened the installed package catalog")
            .relative_name(owner, base, location)?;
        self.acquire_bundled(&name, limits)
    }

    pub(super) fn acquire_bundled(
        &mut self,
        name: &PackageName,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        self.ensure_bundled_loaded().map_err(|error| {
            format!(
                "cannot select bundled package named {}: {error}",
                name.as_str()
            )
        })?;
        let catalog = self
            .bundled
            .as_ref()
            .expect("opened the installed package catalog");
        let directory = lookup_catalog_name(&catalog.directories, name)
            .ok()
            .map(|pos| &catalog.directories[pos].1)
            .ok_or_else(|| {
                format!(
                    "the installed library does not supply bundled package named {}",
                    name.as_str()
                )
            })?;
        let lineage = SourceLineage::Bundled {
            library: catalog.library.clone(),
            directory: directory.clone(),
        };
        if let Some(retained) = self.find_source(&lineage, &PackageSourceNavigation::Root) {
            let mut acquired = retained.clone();
            let bounded = limits.compiler_bounded();
            if matches!(
                retained.resolution,
                ImmutableSourceResolution::Bundled { .. }
            ) && retained.limits.max_bytes <= bounded.max_bytes
                && retained.limits.max_entries <= bounded.max_entries
                && retained.limits.max_depth <= bounded.max_depth
            {
                acquired.limits = bounded;
            } else {
                acquired.check_bundled_limits(limits)?;
            }
            return Ok(acquired);
        }
        let limits = limits.compiler_bounded();
        let capture = catalog
            .capture
            .workspace_member(
                Path::new(directory.as_str()),
                &build_consent::source_acquisition::SourceCaptureRequest::entire_tree(),
            )
            .map_err(|error| {
                format!("cannot acquire bundled package {}: {error}", name.as_str())
            })?;
        let content = SourceContentDigest::derive(capture.normalized().content_identity.as_bytes());
        let mut acquired = AcquiredBuildSource {
            capture,
            successor_capture: None,
            lineage,
            limits,
            resolution: ImmutableSourceResolution::Bundled { content },
            root_request: PackageRootSourceRequest::Bundled { name: name.clone() },
            navigation: PackageSourceNavigation::Root,
            selection: PackageSourceSelectionEvidence::Root,
        };
        acquired.check_bundled_limits(limits)?;
        Ok(acquired)
    }
}

impl AcquiredBuildSource {
    fn check_bundled_limits(&mut self, limits: LocalSourceLimits) -> Result<(), String> {
        let limits = limits.compiler_bounded();
        if self.capture.normalized().byte_count > limits.max_bytes
            || self.capture.tree().entries().count() > limits.max_entries
            || self
                .capture
                .tree()
                .entries()
                .any(|(path, _)| path.components().count() > limits.max_depth)
        {
            return Err("bundled package exceeds source acquisition limits".into());
        }
        self.limits = limits;
        Ok(())
    }
}

fn lookup_catalog_name(
    directories: &[(PackageName, SourceRelativePath)],
    name: &PackageName,
) -> Result<usize, usize> {
    let Some((last, _)) = directories.last() else {
        return Err(0);
    };
    let last_index = directories.len() - 1;
    match last.cmp(name) {
        std::cmp::Ordering::Less => return Err(directories.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match directories[0].0.cmp(name) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match directories[1..last_index].binary_search_by(|(candidate, _)| candidate.cmp(name)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn lookup_sorted_str(seen: &[std::borrow::Cow<'_, str>], key: &str) -> Result<usize, usize> {
    let Some(last) = seen.last() else {
        return Err(0);
    };
    let last_index = seen.len() - 1;
    match last.as_ref().cmp(key) {
        std::cmp::Ordering::Less => return Err(seen.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match seen[0].as_ref().cmp(key) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match seen[1..last_index].binary_search_by(|candidate| candidate.as_ref().cmp(key)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn parse_bundled_catalog(text: &str) -> Result<Vec<(PackageName, SourceRelativePath)>, String> {
    let mut directories: Vec<(PackageName, SourceRelativePath)> = Vec::new();
    let mut seen_paths: Vec<std::borrow::Cow<'_, str>> = Vec::new();
    for (row_index, line) in text.lines().enumerate() {
        let (raw_name, raw_directory) = line
            .split_once('\t')
            .ok_or_else(|| format!("invalid bundled package catalog row {}", row_index + 1))?;
        let name = PackageName::parse(raw_name)?;
        let directory =
            SourceRelativePath::parse(raw_directory).map_err(|error| error.to_string())?;
        let path_key = if directory.as_str() == raw_directory {
            std::borrow::Cow::Borrowed(raw_directory)
        } else {
            std::borrow::Cow::Owned(directory.as_str().to_owned())
        };
        match lookup_sorted_str(&seen_paths, path_key.as_ref()) {
            Ok(_) => {
                return Err(format!(
                    "duplicate directory or name in bundled package catalog row {}",
                    row_index + 1
                ));
            }
            Err(pos) if pos == seen_paths.len() => seen_paths.push(path_key),
            Err(pos) => seen_paths.insert(pos, path_key),
        }
        match lookup_catalog_name(&directories, &name) {
            Ok(_) => {
                return Err(format!(
                    "duplicate directory or name in bundled package catalog row {}",
                    row_index + 1
                ));
            }
            Err(pos) if pos == directories.len() => directories.push((name, directory)),
            Err(pos) => directories.insert(pos, (name, directory)),
        }
    }
    Ok(directories)
}

#[cfg(test)]
mod tests {
    use super::parse_bundled_catalog;

    #[test]
    fn parse_bundled_catalog_sorts_out_of_order_rows_and_rejects_duplicates() {
        let sorted = parse_bundled_catalog("alpha\tpackages/alpha\nbeta\tpackages/beta\n").unwrap();
        assert_eq!(sorted.len(), 2);
        assert_eq!(sorted[0].0.as_str(), "alpha");
        assert_eq!(sorted[1].0.as_str(), "beta");

        let reordered =
            parse_bundled_catalog("zeta\tpackages/zeta\nalpha\tpackages/alpha\n").unwrap();
        assert_eq!(reordered.len(), 2);
        assert_eq!(reordered[0].0.as_str(), "alpha");
        assert_eq!(reordered[1].0.as_str(), "zeta");

        let dup_name =
            parse_bundled_catalog("beta\tpackages/b1\nalpha\tpackages/a\nbeta\tpackages/b2\n")
                .unwrap_err();
        assert!(dup_name.contains("row 3"), "{dup_name}");

        let dup_dir =
            parse_bundled_catalog("alpha\tpackages/shared\nbeta\tpackages/shared\n").unwrap_err();
        assert!(dup_dir.contains("row 2"), "{dup_dir}");
    }
}
