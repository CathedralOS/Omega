// A distribution lists the declared package names it supplies. Selection stays
// anchored to its verified library even when a caller declares a local namesake.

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

pub(super) struct BundledPackages {
    capture: CapturedLocalSource,
    library: SourceContentDigest,
    directories: Vec<(PackageName, SourceRelativePath)>,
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
        let mut directories: Vec<(PackageName, SourceRelativePath)> = Vec::new();
        let mut out_of_order_directories: Option<
            std::collections::BTreeMap<PackageName, SourceRelativePath>,
        > = None;
        let mut seen_paths: std::collections::HashSet<std::borrow::Cow<'_, str>> =
            std::collections::HashSet::new();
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
            if !seen_paths.insert(path_key) {
                return Err(format!(
                    "duplicate directory or name in bundled package catalog row {}",
                    row_index + 1
                ));
            }
            if let Some(directory_map) = out_of_order_directories.as_mut() {
                if directory_map.insert(name, directory).is_some() {
                    return Err(format!(
                        "duplicate directory or name in bundled package catalog row {}",
                        row_index + 1
                    ));
                }
            } else if directories.last().is_none_or(|(last, _)| last < &name) {
                directories.push((name, directory));
            } else if directories.last().is_some_and(|(last, _)| last == &name) {
                return Err(format!(
                    "duplicate directory or name in bundled package catalog row {}",
                    row_index + 1
                ));
            } else {
                let mut directory_map: std::collections::BTreeMap<_, _> =
                    directories.drain(..).collect();
                if directory_map.insert(name, directory).is_some() {
                    return Err(format!(
                        "duplicate directory or name in bundled package catalog row {}",
                        row_index + 1
                    ));
                }
                out_of_order_directories = Some(directory_map);
            }
        }
        if let Some(directory_map) = out_of_order_directories {
            directories = directory_map.into_iter().collect();
        }
        Ok(Self {
            capture,
            library,
            directories,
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
        self.directories
            .iter()
            .find(|(_, value)| value.as_str() == path.as_str())
            .map(|(name, _)| name.clone())
            .ok_or_else(|| {
                format!(
                    "the installed library does not supply a package at {}",
                    path.as_str()
                )
            })
    }
}

impl BuildSourceAcquisitions<'_> {
    pub(crate) fn acquire_bundled_package(
        &mut self,
        name: &str,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        let name = PackageName::parse(name)?;
        self.acquire_bundled(&name, limits)
    }

    pub(super) fn acquire_bundled(
        &mut self,
        name: &PackageName,
        limits: LocalSourceLimits,
    ) -> Result<AcquiredBuildSource, String> {
        if self.bundled.is_none() {
            self.bundled = Some(BundledPackages::open().map_err(|error| {
                format!(
                    "cannot select bundled package named {}: {error}",
                    name.as_str()
                )
            })?);
        }
        let catalog = self
            .bundled
            .as_ref()
            .expect("opened the installed package catalog");
        let directory = catalog
            .directories
            .binary_search_by(|(candidate, _)| candidate.cmp(name))
            .map(|pos| &catalog.directories[pos].1)
            .map_err(|_| {
                format!(
                    "the installed library does not supply bundled package named {}",
                    name.as_str()
                )
            })?;
        let lineage = SourceLineage::Bundled {
            library: catalog.library.clone(),
            directory: directory.clone(),
        };
        if let Some(retained) = self
            .sources
            .iter()
            .find(|candidate| candidate.lineage == lineage)
        {
            let mut acquired = retained.clone();
            acquired.check_bundled_limits(limits)?;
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
