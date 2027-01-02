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
use std::path::PathBuf;

pub(super) const BUNDLED_COMPILER_PACKAGE_NAME: &str = "compiler";
pub(super) const BUNDLED_COMPILER_PACKAGE_DIRECTORY: &str = "subsystems/compiler/library";

pub(super) fn is_bundled_compiler_source_directory(directory: &str) -> bool {
    directory.starts_with("subsystems/") || directory.starts_with("foundation/")
}

pub(super) struct BundledPackages {
    library_root: PathBuf,
    compiler_source_root: Option<PathBuf>,
    library_identity: String,
    library: SourceContentDigest,
    directories: Box<[(PackageName, SourceRelativePath)]>, // Sorted by `PackageName` for binary search in `lookup_catalog_name`.
    directories_by_path: Box<[u32]>, // Indices into `directories`, sorted by `SourceRelativePath::as_str()`.
    member_slots: Box<[Option<CapturedLocalSource>]>, // Lazily captured per-package immutable trees indexed alongside `directories`.
}

impl BundledPackages {
    fn open_for(initial_package_name: Option<&str>) -> Result<Self, String> {
        let snapshot = toolchain_library::open_catalog(initial_package_name)?;
        let library_root = snapshot.normalized.root;
        let compiler_source_root = toolchain_library::compiler_source_root().ok();
        let library_identity = snapshot.normalized.content_identity;
        let library =
            SourceContentDigest::parse_hex(&library_identity).map_err(|error| error.to_string())?;
        let directories = parse_bundled_catalog(&snapshot.catalog_text)?.into_boxed_slice();
        let mut directories_by_path: Vec<u32> = (0..directories.len())
            .map(|index| u32::try_from(index).expect("bundled catalog count fits u32"))
            .collect();
        directories_by_path.sort_unstable_by(|&left, &right| {
            directories[left as usize]
                .1
                .as_str()
                .cmp(directories[right as usize].1.as_str())
        });
        let directories_by_path = directories_by_path.into_boxed_slice();
        let mut member_slots = vec![None; directories.len()].into_boxed_slice();
        if let Some((directory, capture)) = snapshot.initial_member
            && let Ok(position) = directories_by_path.binary_search_by(|&index| {
                directories[index as usize]
                    .1
                    .as_str()
                    .cmp(directory.as_str())
            })
        {
            member_slots[directories_by_path[position] as usize] = Some(capture);
        }
        Ok(Self {
            library_root,
            compiler_source_root,
            library_identity,
            library,
            directories,
            directories_by_path,
            member_slots,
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
            .map(|position| {
                self.directories[self.directories_by_path[position] as usize]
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
    /// The verified release identity or development catalogue identity.
    /// Each acquired member contributes its own immutable content digest.
    pub(crate) fn bundled_library_identity(&self) -> Option<&str> {
        Some(&self.bundled.as_ref()?.library_identity)
    }

    pub(crate) fn acquire_bundled_package(
        &mut self,
        name: &str,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        let name = PackageName::parse(name)?;
        self.acquire_bundled(&name, limits)
    }

    fn ensure_bundled_loaded(&mut self, initial_name: Option<&str>) -> Result<(), String> {
        if self.bundled.is_none() {
            self.bundled = Some(BundledPackages::open_for(initial_name)?);
        }
        Ok(())
    }

    pub(super) fn prepare_bundled_capture_slot(
        &mut self,
        name: &PackageName,
        limits: LocalSourceLimits,
    ) -> Result<Option<(usize, PathBuf, String, LocalSourceLimits)>, String> {
        self.ensure_bundled_loaded(Some(name.as_str()))
            .map_err(|error| {
                format!(
                    "cannot select bundled package named {}: {error}",
                    name.as_str()
                )
            })?;
        let (slot, lineage, library_root, directory_name, has_member) = {
            let catalog = self
                .bundled
                .as_ref()
                .expect("opened the installed package catalog");
            let Ok(slot) = lookup_catalog_name(&catalog.directories, name) else {
                if name.as_str() == BUNDLED_COMPILER_PACKAGE_NAME
                    && catalog.compiler_source_root.is_some()
                {
                    return Ok(None);
                }
                return Err(format!(
                    "the installed library does not supply bundled package named {}",
                    name.as_str()
                ));
            };
            let directory = &catalog.directories[slot].1;
            let lineage = SourceLineage::Bundled {
                library: catalog.library.clone(),
                directory: directory.clone(),
            };
            (
                slot,
                lineage,
                catalog.library_root.clone(),
                directory.as_str().to_owned(),
                catalog.member_slots[slot].is_some(),
            )
        };
        if has_member
            || self
                .find_source(&lineage, &PackageSourceNavigation::Root)
                .is_some()
        {
            return Ok(None);
        }
        Ok(Some((
            slot,
            library_root,
            directory_name,
            limits.compiler_bounded(),
        )))
    }

    pub(super) fn install_bundled_member_capture(
        &mut self,
        slot: usize,
        captured: CapturedLocalSource,
    ) {
        if let Some(catalog) = self.bundled.as_mut()
            && slot < catalog.member_slots.len()
            && catalog.member_slots[slot].is_none()
        {
            catalog.member_slots[slot] = Some(captured);
        }
    }

    fn acquire_bundled_compiler_directory(
        &mut self,
        directory: SourceRelativePath,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        let (source_root, library) = {
            let catalog = self
                .bundled
                .as_ref()
                .expect("opened the installed package catalog");
            let source_root = catalog.compiler_source_root.clone().ok_or_else(|| {
                "the installed toolchain does not supply bundled compiler library sources"
                    .to_owned()
            })?;
            (source_root, catalog.library.clone())
        };
        let lineage = SourceLineage::Bundled {
            library,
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
        let capture = toolchain_library::capture_member(&source_root, directory.as_str(), limits)
            .map_err(|error| {
            format!(
                "cannot acquire bundled compiler package at {}: {error}",
                directory.as_str()
            )
        })?;
        let content = SourceContentDigest::derive(capture.normalized().content_identity.as_bytes());
        let root_name = PackageName::parse(BUNDLED_COMPILER_PACKAGE_NAME)?;
        let mut acquired = AcquiredBuildSource {
            capture,
            successor_capture: None,
            lineage,
            limits,
            resolution: ImmutableSourceResolution::Bundled { content },
            root_request: PackageRootSourceRequest::Bundled { name: root_name },
            navigation: PackageSourceNavigation::Root,
            selection: PackageSourceSelectionEvidence::Root,
        };
        acquired.check_bundled_limits(limits)?;
        Ok(acquired)
    }

    pub(super) fn acquire_bundled_relative(
        &mut self,
        owner: &SourceContentDigest,
        base: &SourceRelativePath,
        location: &str,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        let is_compiler_member = is_bundled_compiler_source_directory(base.as_str());
        if is_compiler_member {
            let catalog_library = self
                .bundled
                .as_ref()
                .ok_or("bundled source has no installed package catalog")?
                .library
                .clone();
            if &catalog_library != owner {
                return Err(
                    "relative package request belongs to a different installed library".into(),
                );
            }
            let normalized =
                super::workspace_path::normalize_member_path(Some(base.as_str()), location)?;
            if !is_bundled_compiler_source_directory(normalized.as_str()) {
                return Err(format!(
                    "bundled compiler relative path escaped compiler source tree: {}",
                    normalized.as_str()
                ));
            }
            let directory = SourceRelativePath::parse(normalized.as_str())
                .map_err(|error| error.to_string())?;
            return self.acquire_bundled_compiler_directory(directory, limits);
        }
        let catalog = self
            .bundled
            .as_ref()
            .ok_or("bundled source has no installed package catalog")?;
        let name = catalog.relative_name(owner, base, location)?;
        self.acquire_bundled(&name, limits)
    }

    pub(super) fn acquire_bundled(
        &mut self,
        name: &PackageName,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        self.ensure_bundled_loaded(Some(name.as_str()))
            .map_err(|error| {
                format!(
                    "cannot select bundled package named {}: {error}",
                    name.as_str()
                )
            })?;
        let (slot, lineage, library_root, directory_name, existing_member) = {
            let catalog = self
                .bundled
                .as_ref()
                .expect("opened the installed package catalog");
            let Ok(slot) = lookup_catalog_name(&catalog.directories, name) else {
                if name.as_str() == BUNDLED_COMPILER_PACKAGE_NAME {
                    let directory = SourceRelativePath::parse(BUNDLED_COMPILER_PACKAGE_DIRECTORY)
                        .map_err(|error| error.to_string())?;
                    return self.acquire_bundled_compiler_directory(directory, limits);
                }
                return Err(format!(
                    "the installed library does not supply bundled package named {}",
                    name.as_str()
                ));
            };
            let directory = &catalog.directories[slot].1;
            let lineage = SourceLineage::Bundled {
                library: catalog.library.clone(),
                directory: directory.clone(),
            };
            (
                slot,
                lineage,
                catalog.library_root.clone(),
                directory.as_str().to_owned(),
                catalog.member_slots[slot].clone(),
            )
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
        let capture = match existing_member {
            Some(captured) => captured,
            None => {
                let captured =
                    toolchain_library::capture_member(&library_root, &directory_name, limits)
                        .map_err(|error| {
                            format!("cannot acquire bundled package {}: {error}", name.as_str())
                        })?;
                if let Some(catalog) = self.bundled.as_mut() {
                    catalog.member_slots[slot] = Some(captured.clone());
                }
                captured
            }
        };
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
            Err(position) if position == seen_paths.len() => seen_paths.push(path_key),
            Err(position) => seen_paths.insert(position, path_key),
        }
        match lookup_catalog_name(&directories, &name) {
            Ok(_) => {
                return Err(format!(
                    "duplicate directory or name in bundled package catalog row {}",
                    row_index + 1
                ));
            }
            Err(position) if position == directories.len() => directories.push((name, directory)),
            Err(position) => directories.insert(position, (name, directory)),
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
