// We own the host and captured filesystem authority granted to an admitted
// `build.omg` machine (`BuildMachineFilesystemScope`).
//
// Every build activation operates under two explicit grant roots:
// 1. `BUILD_SOURCE_ROOT_IDENTITY` (`1`) is the read-only `Source` root, backed
//    either by an immutable compiler-captured `CapturedBuildSourceInput` or by
//    an explicitly admitted `BoundDirectory` directory capability.
// 2. `BUILD_OUTPUT_ROOT_IDENTITY` (`2`) is the append-and-seal `Output`
//    staging directory (`build_dir`), governed by a `FilesystemSponsor`.

// Why we record `admitted_build_dir_key` at admission and re-verify at
// establishment:
// The write root (`build_dir`) is spelled at admission but written through by
// path across the build occurrence. If an ancestor directory were swapped for
// a symlink after admission, `create_dir_all` or subsequent file opens would
// silently redirect writes outside the staging fence or onto the read-only
// `Source` root. We compute a spelling-independent `overlap_key` (resolving
// the longest existing prefix through `canonicalize` while keeping dangling
// symlinks visible via `symlink_metadata`) at admission, verify that
// `source_root` does not sit inside `admitted_build_dir_key`, and re-verify
// both before and after materializing `build_dir` that its resolved key has
// not drifted.
//
// Why `staged_output_tree` canonicalizes unreachable-filesystem runs to
// `empty()`:
// When the selected build machine cannot reach the filesystem at all, the
// `Output` namespace is provably empty without needing a physical staging
// directory. Returning `Some(empty())` ensures sponsored review and ordinary
// production record the exact same staged-output observation.

// Provenance:
// - Capability-bound reads from admitted directories: `platform_custody::bound_directory`.
// - Delegated parent-to-child filesystem views: `delegated.rs`.
// - Request-to-scope preparation and private sponsor provisioning: `preparation.rs`.
// - Terminal Psi runtime filesystem host (`BuildFilesystemRuntime`): `runtime/runtime.rs`.

use platform_custody::bound_directory;
pub mod delegated;
pub mod preparation;
#[path = "runtime/runtime.rs"]
pub mod runtime;
pub(super) mod runtime_directory;
pub(super) mod successor_directory;

use super::observations::{
    BuildActivation, BuildCapturedSourceInventory, BuildRequiredOutputSettlement,
};
use crate::BuildCanonicalSourceMetadataIdentity;
use build_consent::build_output::{
    BuildStagedOutputTree, CapturedBuildSourceInput, capture, empty,
};
use build_consent::filesystem_authority::FilesystemSponsorEntry;
use build_consent::filesystem_authority::{
    FilesystemGrantRoot, FilesystemGrantRootIdentity, FilesystemMetadataLayout, FilesystemSponsor,
    FsGrants,
};
use diagnostics::Diagnostic;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum BuildMachineFilesystemAccess {
    #[default]
    Virtual,
    RealUnscoped,
    RealScoped(FsGrants),
    RealScopedSponsored {
        grants: FsGrants,
        sponsor: FilesystemSponsor,
    },
    CapturedScoped {
        source: CapturedBuildSourceInput,
        grants: FsGrants,
        sponsor: Option<FilesystemSponsor>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuildMachineExecutionMode {
    Pure,
    Granted {
        filesystem: BuildMachineFilesystemAccess,
        filesystem_metadata_layout: FilesystemMetadataLayout,
    },
}

pub const BUILD_SOURCE_ROOT_IDENTITY: FilesystemGrantRootIdentity =
    match FilesystemGrantRootIdentity::new(1) {
        Some(identity) => identity,
        None => panic!("build source root identity must be nonzero"),
    };
pub const BUILD_OUTPUT_ROOT_IDENTITY: FilesystemGrantRootIdentity =
    match FilesystemGrantRootIdentity::new(2) {
        Some(identity) => identity,
        None => panic!("build output root identity must be nonzero"),
    };

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildMachineFilesystemScope {
    source_root: Box<Path>, // Physical source root path.
    live_source: Option<bound_directory::BoundDirectory>, // Capability-bound live source directory when uncaptured.
    canonical_source_metadata:
        Option<build_consent::filesystem_authority::CanonicalFilesystemMetadataIndex>, // Validated canonical Source metadata index.
    canonical_source_metadata_required: bool, // Whether package/anonymous custody requires canonical metadata.
    build_dir: Box<Path>,                     // Physical Output staging root path.
    admitted_build_dir_key: Box<Path>,        // Overlap key of `build_dir` recorded at admission.
    sponsor: Option<FilesystemSponsor>,       // Staging directory quota and custody sponsor.
    root_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>, // Bound root package identity.
    root_role: Option<crate::BuildDeclarationKind>, // Bound root declaration role (`Library` or `Product`).
    build_execution_profile: Option<target::TargetProfile>, // Admitted execution profile for build-scope evaluation.
    captured_source_input: Option<CapturedBuildSourceInput>, // Immutable captured Source inventory.
    pub(super) product_source_directory: Option<Vec<u8>>, // Optional staged subdirectory exported as generated Product sources.
    required_outputs: Vec<Vec<u8>>, // Declared required sealed output paths in canonical order.
    directories: runtime_directory::BuildDirectoryMappings, // Caller-issued absolute guest directory mounts.
    delegated_filesystem: Option<delegated::DelegatedFilesystem>, // Parent-delegated view replacing default source/staging roots.
}

const REQUIRED_BUILD_OUTPUT_LIMIT: usize = 4_096;

fn overlap_key(path: &Path) -> PathBuf {
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        match std::env::current_dir() {
            Ok(current_dir) => current_dir.join(path),
            Err(_) => path.to_path_buf(),
        }
    };
    let mut folded = PathBuf::new();
    for component in absolute.components() {
        match component {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if !folded.pop() {
                    return absolute;
                }
            }
            other @ std::path::Component::Prefix(_)
            | other @ std::path::Component::RootDir
            | other @ std::path::Component::Normal(_) => folded.push(other.as_os_str()),
        }
    }
    let mut base = folded.as_path();
    let mut tail: Vec<std::ffi::OsString> = Vec::new();
    while std::fs::symlink_metadata(base).is_err() {
        match base
            .file_name()
            .map(|name| (name.to_os_string(), base.parent()))
        {
            Some((name, Some(parent))) => {
                tail.push(name);
                base = parent;
            }
            _ => break,
        }
    }
    let mut key = std::fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    for name in tail.iter().rev() {
        key.push(name);
    }
    key
}

/// Record the key `build_dir` must still resolve to when it is materialized.
/// A private staging child needs no filesystem lookup here: its sponsor
/// resolved the parent when it created it, and `ensure_write_roots` resolves
/// the live path again and refuses any difference before the first write.
fn admission_key(build_dir: &Path, sponsor: Option<&FilesystemSponsor>) -> PathBuf {
    if sponsor.is_some_and(|sponsor| sponsor.is_private_staging_child(build_dir)) {
        return build_dir.to_path_buf();
    }
    overlap_key(build_dir)
}

fn resolved_write_fence(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| overlap_key(path))
}

impl BuildMachineFilesystemScope {
    #[cfg(test)]
    pub(crate) fn establish_filesystem_access(
        &mut self,
    ) -> Result<BuildMachineFilesystemAccess, Vec<Diagnostic>> {
        self.ensure_write_roots()?;
        self.ensure_canonical_source_metadata()?;
        if self.captured_source_input.is_none() && self.live_source.is_none() {
            self.live_source = Some(
                bound_directory::BoundDirectory::bind(&self.source_root).map_err(|error| {
                    vec![
                        Diagnostic::error(format!(
                            "could not bind Build source directory: {error}"
                        ))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
                    ]
                })?,
            );
        }
        Ok(self.filesystem_access())
    }

    pub(crate) fn for_root(
        root_path: &Path,
        build_dir: PathBuf,
        sponsor: Option<FilesystemSponsor>,
    ) -> Self {
        let source_root = root_path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(Box::from)
            .unwrap_or_else(|| Box::from(Path::new(".")));
        let admitted_build_dir_key = overlap_key(&build_dir).into_boxed_path();
        Self {
            source_root,
            live_source: None,
            canonical_source_metadata: None,
            canonical_source_metadata_required: false,
            admitted_build_dir_key,
            build_dir: build_dir.into_boxed_path(),
            sponsor,
            root_package_identity: None,
            root_role: None,
            build_execution_profile: None,
            captured_source_input: None,
            required_outputs: Vec::new(),
            product_source_directory: None,
            directories: Default::default(),
            delegated_filesystem: None,
        }
    }

    #[doc(hidden)]
    pub(crate) fn for_admitted_root(
        source_root: PathBuf,
        build_dir: PathBuf,
        sponsor: Option<FilesystemSponsor>,
        metadata: Option<build_consent::filesystem_authority::CanonicalFilesystemMetadataIndex>,
    ) -> Self {
        let admitted_build_dir_key = admission_key(&build_dir, sponsor.as_ref()).into_boxed_path();
        Self {
            source_root: source_root.into_boxed_path(),
            live_source: None,
            canonical_source_metadata: metadata,
            canonical_source_metadata_required: true,
            admitted_build_dir_key,
            build_dir: build_dir.into_boxed_path(),
            sponsor,
            root_package_identity: None,
            root_role: None,
            build_execution_profile: None,
            captured_source_input: None,
            required_outputs: Vec::new(),
            product_source_directory: None,
            directories: Default::default(),
            delegated_filesystem: None,
        }
    }

    pub(crate) fn with_package_activation(
        mut self,
        root_package_identity: semantic_vocabulary::PackageKeyIdentity,
        root_role: crate::BuildDeclarationKind,
    ) -> Self {
        self.root_package_identity = Some(root_package_identity);
        self.root_role = Some(root_role);
        self
    }

    pub(crate) fn with_execution_profile(
        mut self,
        build_execution_profile: Option<target::TargetProfile>,
    ) -> Self {
        self.build_execution_profile = build_execution_profile;
        self
    }

    pub(crate) fn with_captured_source_input(
        mut self,
        input: CapturedBuildSourceInput,
    ) -> Result<Self, Vec<Diagnostic>> {
        if let Some(existing) = &self.canonical_source_metadata {
            if existing != input.canonical_source_metadata() {
                return Err(vec![Diagnostic::error(
                    "internal compiler error: captured build source metadata does not match the validated index",
                ).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)]);
            }
        } else {
            self.canonical_source_metadata = Some(input.canonical_source_metadata().clone());
        }
        self.bind_captured_source_input(input)
    }

    fn with_scoped_package_source_input(
        self,
        input: CapturedBuildSourceInput,
        complete: &CapturedBuildSourceInput,
    ) -> Result<Self, Vec<Diagnostic>> {
        if self.canonical_source_metadata.as_ref() != Some(complete.canonical_source_metadata())
            || !input.is_subset_of(complete)
        {
            return Err(
                vec![Diagnostic::error(
                "scoped build source input does not match the validated complete package capture",
            ).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)],
            );
        }
        self.bind_captured_source_input(input)
    }

    fn bind_captured_source_input(
        mut self,
        input: CapturedBuildSourceInput,
    ) -> Result<Self, Vec<Diagnostic>> {
        input.validate_snapshot_paths()?;
        self.captured_source_input = Some(input);
        self.live_source = None;
        Ok(self)
    }

    pub(crate) fn with_required_outputs(
        mut self,
        required_outputs: impl IntoIterator<Item = Vec<u8>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let required_outputs = required_outputs.into_iter();
        let mut roster = Vec::with_capacity(
            required_outputs
                .size_hint()
                .0
                .min(REQUIRED_BUILD_OUTPUT_LIMIT),
        );
        for name in required_outputs {
            if roster.len() >= REQUIRED_BUILD_OUTPUT_LIMIT {
                return Err(
                    vec![Diagnostic::error(format!(
                    "required build outputs exceed the limit of {REQUIRED_BUILD_OUTPUT_LIMIT} entries"
                )).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)],
                );
            }
            if !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
                &name, false,
            ) {
                return Err(vec![
                    Diagnostic::error(format!(
                        "required build output name must be a normalized relative path: {name:?}"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
                ]);
            }
            roster.push(name);
        }
        if !roster.windows(2).all(|pair| pair[0] <= pair[1]) {
            roster.sort();
        }
        // Maintain an ancestor stack rather than checking only adjacent sorted
        // pairs: `'-'` (45) and `'.'` (46) sort between `"dir"` and
        // `"dir/child"` (`'/'` = 47), so siblings can separate an ancestor from
        // its colliding descendant.
        let mut ancestors: Vec<&[u8]> = Vec::new();
        for name in &roster {
            let path = name.as_slice();
            while let Some(top) = ancestors.last().copied() {
                if path.starts_with(top) {
                    break;
                }
                ancestors.pop();
            }
            if let Some(existing) = ancestors.last().copied()
                && (path.len() == existing.len() || path[existing.len()] == b'/')
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "required build output `{}` duplicates or collides with `{}`",
                        String::from_utf8_lossy(path),
                        String::from_utf8_lossy(existing)
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
                ]);
            }
            ancestors.push(path);
        }
        self.required_outputs = roster;
        Ok(self)
    }

    pub fn activation(&self) -> BuildActivation {
        BuildActivation {
            root_package_identity: self.root_package_identity,
            root_role: self.root_role,
            build_execution_profile: self.build_execution_profile,
        }
    }

    pub fn required_outputs(&self) -> &[Vec<u8>] {
        &self.required_outputs
    }

    pub fn directories(&self) -> &super::BuildDirectoryMappings {
        &self.directories
    }

    pub fn delegated_filesystem(&self) -> Option<&delegated::DelegatedFilesystem> {
        self.delegated_filesystem.as_ref()
    }

    /// Checks a program's file grants against the Source and private Output
    /// roots before the Build runs.
    pub fn admit_program_files(&self, read: &[Vec<u8>], write: &[Vec<u8>]) -> Result<(), String> {
        if read.is_empty() && write.is_empty() {
            return Ok(());
        }
        if !self.has_private_staging() {
            return Err("program file grants require private activation staging".into());
        }
        for path in read {
            let present = match (&self.captured_source_input, &self.live_source) {
                (Some(snapshot), _) => snapshot.open_file(path).is_ok(),
                (None, Some(source)) => source.open_read(path).is_ok(),
                (None, None) => false,
            };
            if !present {
                return Err(format!(
                    "file `{}` is outside the allowed Build source directory",
                    String::from_utf8_lossy(path)
                ));
            }
        }
        Ok(())
    }

    pub fn has_private_staging(&self) -> bool {
        self.sponsor
            .as_ref()
            .is_some_and(|scope| scope.owns_private_staging_root(&self.build_dir))
    }

    pub fn has_captured_files(&self) -> bool {
        self.captured_source_input.is_some()
    }

    pub fn captured_source_inventory(&self) -> Option<BuildCapturedSourceInventory> {
        self.captured_source_input
            .as_ref()
            .map(CapturedBuildSourceInput::inventory)
    }

    pub(crate) fn filesystem_access(&self) -> BuildMachineFilesystemAccess {
        let mut read_roots = Vec::new();
        if self.captured_source_input.is_none() {
            let mut source_root = FilesystemGrantRoot::new(
                BUILD_SOURCE_ROOT_IDENTITY,
                self.source_root.to_path_buf(),
            );
            if let Some(metadata) = &self.canonical_source_metadata {
                source_root = source_root.with_canonical_metadata(metadata.clone());
            }
            read_roots.push(source_root);
        }
        let grants = FsGrants {
            read_roots,
            write_roots: vec![FilesystemGrantRoot::new(
                BUILD_OUTPUT_ROOT_IDENTITY,
                self.build_dir.to_path_buf(),
            )],
        };
        if let Some(source) = &self.captured_source_input {
            return BuildMachineFilesystemAccess::CapturedScoped {
                source: source.clone(),
                grants,
                sponsor: self.sponsor.clone(),
            };
        }
        match &self.sponsor {
            Some(sponsor) => BuildMachineFilesystemAccess::RealScopedSponsored {
                grants,
                sponsor: sponsor.clone(),
            },
            None => BuildMachineFilesystemAccess::RealScoped(grants),
        }
    }

    pub(crate) fn is_private_snapshot_execution(
        &self,
        access: &BuildMachineFilesystemAccess,
    ) -> bool {
        let BuildMachineFilesystemAccess::CapturedScoped {
            sponsor: Some(sponsor),
            grants,
            ..
        } = access
        else {
            return false;
        };
        self.captured_source_input.is_some()
            && grants.read_roots.is_empty()
            && sponsor.owns_private_staging_root(&self.build_dir)
            && access == &self.filesystem_access()
    }

    pub(crate) fn ensure_write_roots(&self) -> Result<(), Vec<Diagnostic>> {
        self.admit_write_roots()?;
        self.verify_materialized_write_root()
    }

    fn verify_materialized_write_root(&self) -> Result<(), Vec<Diagnostic>> {
        let write_root = std::fs::canonicalize(&self.build_dir).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "failed to resolve build output directory `{}`: {error}",
                    self.build_dir.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
            ]
        })?;
        if resolved_write_fence(&self.source_root).starts_with(&write_root) {
            return Err(vec![Diagnostic::error(format!(
                "build output directory `{}` resolved to source root `{}` after setup; a parent directory changed",
                self.build_dir.display(),
                self.source_root.display()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)]);
        }
        Ok(())
    }

    fn admit_write_roots(&self) -> Result<(), Vec<Diagnostic>> {
        let admitted_build_dir_key = &self.admitted_build_dir_key;
        if overlap_key(&self.source_root).starts_with(admitted_build_dir_key) {
            return Err(vec![
                Diagnostic::error(format!(
                    "build write root `{}` must not cover the source root `{}`",
                    self.build_dir.display(),
                    self.source_root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
            ]);
        }
        if overlap_key(&self.build_dir).as_path() != admitted_build_dir_key.as_ref() {
            return Err(
                vec![Diagnostic::error(format!(
                "build write root `{}` resolves to a different directory than admission checked",
                self.build_dir.display()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)],
            );
        }
        if let Some(sponsor) = &self.sponsor {
            let path = sponsor
                .bind_path(&self.build_dir)
                .map_err(|error| self.sponsor_diagnostic(error))?;
            match sponsor
                .entry(&path)
                .map_err(|error| self.sponsor_diagnostic(error))?
            {
                Some(FilesystemSponsorEntry::Directory) => {
                    return self.ensure_established_write_root(admitted_build_dir_key);
                }
                Some(_) => {
                    return Err(vec![
                        Diagnostic::error(format!(
                            "sponsored build machine write root `{}` is not a directory",
                            self.build_dir.display()
                        ))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
                    ]);
                }
                None => {}
            }
            let prepared = sponsor
                .prepare_create_directory(&path)
                .map_err(|error| self.sponsor_diagnostic(error))?;
            if let Err(error) = std::fs::create_dir(&self.build_dir) {
                prepared.abort();
                return Err(
                    vec![Diagnostic::error(format!(
                    "failed to create sponsored build machine filesystem write root `{}`: {error}",
                    self.build_dir.display()
                )).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)],
                );
            }
            if let Err(error) = prepared.commit() {
                let _ = std::fs::remove_dir(&self.build_dir);
                return Err(self.sponsor_diagnostic(error));
            }
            if let Err(diagnostics) = self.ensure_established_write_root(admitted_build_dir_key) {
                let _ = std::fs::remove_dir(&self.build_dir);
                return Err(diagnostics);
            }
            return Ok(());
        }
        std::fs::create_dir_all(&self.build_dir).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "failed to create build machine filesystem write root `{}`: {error}",
                    self.build_dir.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
            ]
        })?;
        self.ensure_established_write_root(admitted_build_dir_key)
    }

    fn ensure_established_write_root(
        &self,
        admitted_build_dir_key: &Path,
    ) -> Result<(), Vec<Diagnostic>> {
        match std::fs::symlink_metadata(&self.build_dir) {
            Ok(metadata) if metadata.is_dir() && !metadata.file_type().is_symlink() => {}
            Ok(metadata) if metadata.file_type().is_symlink() => {
                return Err(
                    vec![Diagnostic::error(format!(
                    "build write root `{}` is a symbolic link, not the directory admission checked",
                    self.build_dir.display()
                )).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)],
                );
            }
            _ => {
                return Err(vec![
                    Diagnostic::error(format!(
                        "build write root `{}` is not a real directory",
                        self.build_dir.display()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
                ]);
            }
        }
        if overlap_key(&self.build_dir).as_path() != admitted_build_dir_key {
            return Err(
                vec![Diagnostic::error(format!(
                "build write root `{}` resolves to a different directory than admission checked",
                self.build_dir.display()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)],
            );
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn ensure_canonical_source_metadata(&self) -> Result<(), Vec<Diagnostic>> {
        if self.canonical_source_metadata_required && self.canonical_source_metadata.is_none() {
            return Err(vec![Diagnostic::error(
                "internal compiler error: package-aware build filesystem access is missing validated source metadata",
            ).with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid)]);
        }
        Ok(())
    }

    pub(crate) fn verify_required_outputs(
        &self,
        completed: &[BuildRequiredOutputSettlement],
        machine_name: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.required_outputs.is_empty() {
            return Ok(());
        }
        let sorted_completed: Vec<&[u8]> = if completed.len() > 8 {
            let mut paths: Vec<&[u8]> = completed
                .iter()
                .map(BuildRequiredOutputSettlement::relative_path)
                .collect();
            if !paths.windows(2).all(|pair| pair[0] <= pair[1]) {
                paths.sort_unstable();
            }
            paths
        } else {
            Vec::new()
        };
        let mut completed_rest = sorted_completed.as_slice();
        for name in &self.required_outputs {
            let found = if completed.len() > 8 {
                if let Some(offset) = lookup_sorted(completed_rest, &name.as_slice()) {
                    completed_rest = &completed_rest[offset + 1..];
                    true
                } else {
                    false
                }
            } else {
                completed.iter().any(|file| file.relative_path() == name)
            };
            if !found {
                return Err(vec![
                    Diagnostic::error(format!(
                        "required build output `{}` of `{machine_name}` was not produced",
                        String::from_utf8_lossy(name)
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
                ]);
            }
        }
        Ok(())
    }

    pub(crate) const fn canonical_source_metadata_identity(
        &self,
    ) -> Option<BuildCanonicalSourceMetadataIdentity> {
        match &self.canonical_source_metadata {
            Some(metadata) => Some(BuildCanonicalSourceMetadataIdentity::new(
                metadata.policy_version(),
                *metadata.source_content_commitment(),
            )),
            None => None,
        }
    }

    fn sponsor_diagnostic(
        &self,
        error: build_consent::filesystem_authority::FilesystemSponsorError,
    ) -> Vec<Diagnostic> {
        vec![
            Diagnostic::error(format!(
                "build staging rejected `{}`: {error}",
                self.build_dir.display()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::FilesystemScopeInvalid),
        ]
    }

    pub(crate) fn staged_output_tree(
        &self,
        filesystem_reachable: bool,
    ) -> Result<Option<BuildStagedOutputTree>, Vec<Diagnostic>> {
        if !filesystem_reachable {
            return Ok(Some(empty()));
        }
        let Some(sponsor) = &self.sponsor else {
            return Ok(None);
        };
        capture(&self.build_dir, sponsor).map(Some)
    }
}

fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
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

#[cfg(test)]
mod required_outputs_tests {
    use super::*;

    fn scope() -> BuildMachineFilesystemScope {
        BuildMachineFilesystemScope::for_root(
            Path::new("build.omg"),
            PathBuf::from("target/build"),
            None,
        )
    }

    #[test]
    fn with_required_outputs_sorts_canonically_and_allows_non_colliding_siblings() {
        let configured = scope()
            .with_required_outputs([
                b"dir/z.bin".to_vec(),
                b"dir-a".to_vec(),
                b"dir.b".to_vec(),
                b"dir0".to_vec(),
                b"dir/a.bin".to_vec(),
            ])
            .expect("disjoint sibling prefixes must be accepted");
        assert_eq!(
            configured.required_outputs(),
            &[
                b"dir-a".to_vec(),
                b"dir.b".to_vec(),
                b"dir/a.bin".to_vec(),
                b"dir/z.bin".to_vec(),
                b"dir0".to_vec(),
            ]
        );
    }

    #[test]
    fn with_required_outputs_rejects_duplicates_and_prefix_collisions_across_ascii_siblings() {
        let dup = scope()
            .with_required_outputs([b"b".to_vec(), b"a".to_vec(), b"b".to_vec()])
            .expect_err("duplicate outputs must be rejected");
        assert!(dup[0].message.contains("duplicates or collides with"));

        // `'-'` (45) and `'.'` (46) sort between `"dir"` and `"dir/child"` (`'/'` = 47).
        let nested_across_siblings = scope()
            .with_required_outputs([
                b"dir/child".to_vec(),
                b"dir-sibling".to_vec(),
                b"dir.sibling".to_vec(),
                b"dir".to_vec(),
            ])
            .expect_err("ancestor/descendant collision across ASCII siblings must be rejected");
        assert!(
            nested_across_siblings[0]
                .message
                .contains("duplicates or collides with"),
            "unexpected diagnostic: {}",
            nested_across_siblings[0].message
        );
    }
}

#[cfg(test)]
mod admission_key_tests {
    use super::*;
    use build_consent::filesystem_authority::FilesystemSponsorLimits;
    use platform_custody::temporary_directory::TemporaryDirectory;

    fn private_sponsor(workspace: &Path) -> FilesystemSponsor {
        FilesystemSponsor::create_private(
            workspace.join("session"),
            FilesystemSponsorLimits::COMPILER_DEFAULT,
        )
        .unwrap()
    }

    #[test]
    fn a_private_staging_child_is_admitted_under_the_key_its_live_path_resolves_to() {
        let workspace = TemporaryDirectory::create("private-admission-key", false).unwrap();
        let sponsor = private_sponsor(workspace.path());
        let session_root = sponsor.session_root().unwrap();
        let build_dir = session_root.join("source.0");
        assert!(sponsor.is_private_staging_child(&build_dir));
        assert_eq!(
            admission_key(&build_dir, Some(&sponsor)),
            overlap_key(&build_dir)
        );
        std::fs::create_dir(&build_dir).unwrap();
        assert_eq!(
            admission_key(&build_dir, Some(&sponsor)),
            overlap_key(&build_dir)
        );

        for resolved_on_disk in [
            session_root.clone(),
            build_dir.join("nested"),
            session_root.join("..").join("session"),
            workspace.path().join("elsewhere"),
        ] {
            assert!(
                !sponsor.is_private_staging_child(&resolved_on_disk),
                "{}",
                resolved_on_disk.display()
            );
        }
        sponsor.dispose_private_staging().unwrap();
        assert!(!sponsor.is_private_staging_child(&build_dir));
    }

    #[cfg(unix)]
    #[test]
    fn a_private_staging_child_redirected_after_admission_is_refused() {
        let workspace = TemporaryDirectory::create("redirected-admission-key", false).unwrap();
        let sponsor = private_sponsor(workspace.path());
        let build_dir = sponsor.session_root().unwrap().join("source.0");
        let source_root = workspace.path().join("source");
        let elsewhere = workspace.path().join("elsewhere");
        std::fs::create_dir(&source_root).unwrap();
        std::fs::create_dir(&elsewhere).unwrap();
        let scope = BuildMachineFilesystemScope::for_admitted_root(
            source_root,
            build_dir.clone(),
            Some(sponsor),
            None,
        );
        std::os::unix::fs::symlink(&elsewhere, &build_dir).unwrap();
        let refusal = scope
            .ensure_write_roots()
            .expect_err("a redirected write root must be refused");
        assert!(
            refusal[0]
                .message
                .contains("resolves to a different directory than admission checked"),
            "{}",
            refusal[0].message
        );
    }
}
