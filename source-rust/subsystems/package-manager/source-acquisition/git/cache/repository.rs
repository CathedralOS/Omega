// Retained, custody-verified bare Git repository handle (`VerifiedGitRepository`)
// for running sealed Git commands and opening the `snapshots/` collection.

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

use crate::source_acquisition::git::execution::ResolverExecutionPhase;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
};

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::lock::verify_retained_cache_parent_path;
use crate::source_acquisition::custody::platform::{
    verify_capability_cache_node_owner_and_mode, verify_macos_opened_cache_directory_acl_custody,
};
use crate::source_acquisition::custody::publication::{
    ProvisionalCacheDirectory, create_private_cache_directory, retain_private_cache_directory,
};
use crate::source_acquisition::custody::tree::{
    StorageCustodyKind, git_cache_custody_byte_limit,
    read_bounded_cache_record_from_open_directory, verify_cache_custody_from_open_root,
};
use crate::source_acquisition::git::cache::replace_canonical_git_control_file_from_open_repository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::git_command::reconciliation::reconcile_git_cache_operation_result;
use crate::source_acquisition::git::git_command::{run_git, run_git_bytes_stdout, run_git_stdout};
use crate::source_acquisition::git::request::GitExecutionTransport;
use crate::source_acquisition::limits::{
    GIT_CACHE_METADATA, GIT_CACHE_REPOSITORY, GIT_CACHE_SNAPSHOTS, GIT_CONFIG_SHA1,
    GIT_CONFIG_SHA256, LocalSourceLimits,
};
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;

use super::custody::{
    open_retained_git_directory, reject_retained_git_path,
    verify_git_repository_tree_from_open_root, verify_retained_git_directory_identity,
};
use super::identity::git_cache_metadata;
use super::snapshots::RetainedGitSnapshots;
use crate::source_acquisition::error::cache_invalid;

pub(crate) struct VerifiedGitRepository {
    // Expected paths and exact resolver-owned metadata for this cache slot.
    pub(crate) entry_root: PathBuf,
    pub(crate) repository_path: PathBuf,
    pub(crate) objects_path: PathBuf,
    pub(crate) entry_name: OsString,
    pub(crate) expected_metadata: Vec<u8>,

    // Open capability handles pinned across the repository's lifetime.
    pub(crate) cache_parent: CapabilityDirectory,
    pub(crate) entry: CapabilityDirectory,
    pub(crate) repository: CapabilityDirectory,
    pub(crate) objects: CapabilityDirectory,

    // Device/inode snapshots taken at open time to detect directory swaps.
    pub(crate) entry_identity: CapabilityMetadata,
    pub(crate) repository_identity: CapabilityMetadata,
    pub(crate) objects_identity: CapabilityMetadata,
}

// Verify handle identity both before and after launching Git so a directory
// displaced while the child ran is caught before any output is trusted.
macro_rules! cache_git {
    ($method:ident, $result:ty, $runner:ident, $phase:expr) => {
        pub(crate) fn $method<I, S>(
            &self,
            executor: &GitExecutor,
            arguments: I,
        ) -> Result<$result, SourceResolveError>
        where
            I: IntoIterator<Item = S>,
            S: AsRef<OsStr>,
        {
            self.verify_identity()?;
            let result = $runner(executor, &self.repository_path, $phase, arguments);
            reconcile_git_cache_operation_result(result, self.verify_identity(), None)
        }
    };
}

impl VerifiedGitRepository {
    pub(crate) fn open(
        cache_parent: &CapabilityDirectory,
        entry_name: &OsStr,
        entry_root: &Path,
        url: &str,
        requested_rev: &str,
        execution_transport: GitExecutionTransport,
        limits: LocalSourceLimits,
    ) -> Result<Self, SourceResolveError> {
        Self::open_with_config(
            cache_parent,
            entry_name,
            entry_root,
            url,
            requested_rev,
            execution_transport,
            limits,
        )
        .map(|(verified, _)| verified)
    }

    pub(crate) fn open_with_config(
        cache_parent: &CapabilityDirectory,
        entry_name: &OsStr,
        entry_root: &Path,
        url: &str,
        requested_rev: &str,
        execution_transport: GitExecutionTransport,
        limits: LocalSourceLimits,
    ) -> Result<(Self, &'static [u8]), SourceResolveError> {
        let (entry, entry_identity) = open_retained_git_directory(
            cache_parent,
            entry_name,
            entry_root,
            "cache entry root is not a concrete directory",
        )?;
        let repository_path = entry_root.join(GIT_CACHE_REPOSITORY);
        let (repository, repository_identity) = open_retained_git_directory(
            &entry,
            OsStr::new(GIT_CACHE_REPOSITORY),
            &repository_path,
            "repository is not a concrete directory",
        )?;
        let objects_path = repository_path.join("objects");
        let (objects, objects_identity) = open_retained_git_directory(
            &repository,
            OsStr::new("objects"),
            &objects_path,
            "Git object directory is not a concrete directory",
        )?;
        let verified = Self {
            entry_root: entry_root.to_path_buf(),
            repository_path,
            objects_path,
            entry_name: entry_name.to_os_string(),
            expected_metadata: git_cache_metadata(url, requested_rev, execution_transport),
            cache_parent: cache_parent.try_clone().at(entry_root)?,
            entry,
            repository,
            objects,
            entry_identity,
            repository_identity,
            objects_identity,
        };
        let canonical_config = verified.verify_current_config(limits)?;
        Ok((verified, canonical_config))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.repository_path
    }

    pub(crate) fn verify_identity(&self) -> Result<(), SourceResolveError> {
        let cache_root = self.entry_root.parent().ok_or_else(|| {
            cache_invalid(&self.entry_root, "Git cache entry has no retained parent")
        })?;
        verify_retained_cache_parent_path(StorageCustodyKind::Git, cache_root, &self.cache_parent)?;
        verify_retained_git_directory_identity(
            &self.cache_parent,
            &self.entry_name,
            &self.entry,
            &self.entry_identity,
            &self.entry_root,
            "cache entry root no longer identifies the retained directory",
        )?;
        verify_retained_git_directory_identity(
            &self.entry,
            OsStr::new(GIT_CACHE_REPOSITORY),
            &self.repository,
            &self.repository_identity,
            &self.repository_path,
            "repository no longer identifies the retained directory",
        )?;
        verify_retained_git_directory_identity(
            &self.repository,
            OsStr::new("objects"),
            &self.objects,
            &self.objects_identity,
            &self.objects_path,
            "Git object directory no longer identifies the retained directory",
        )
    }

    pub(crate) fn verify_current(
        &self,
        limits: LocalSourceLimits,
    ) -> Result<(), SourceResolveError> {
        self.verify_current_config(limits).map(|_| ())
    }

    pub(crate) fn verify_current_config(
        &self,
        limits: LocalSourceLimits,
    ) -> Result<&'static [u8], SourceResolveError> {
        self.verify_identity()?;
        verify_cache_custody_from_open_root(
            &self.entry_root,
            self.entry.try_clone().at(&self.entry_root)?,
            StorageCustodyKind::Git,
            git_cache_custody_byte_limit(limits),
        )?;
        let actual_metadata = read_bounded_cache_record_from_open_directory(
            StorageCustodyKind::Git,
            &self.entry,
            &self.entry_root,
            Path::new(GIT_CACHE_METADATA),
            self.expected_metadata.len(),
        )?;
        if actual_metadata != self.expected_metadata {
            return Err(cache_invalid(
                &self.entry_root,
                "resolver metadata does not match the exact source locator and revision",
            ));
        }
        verify_git_repository_tree_from_open_root(&self.repository, &self.repository_path)?;
        // Reject external object indirection so Git cannot read outside this
        // custody-verified repository directory.
        reject_retained_git_path(&self.objects, &self.objects_path, &["info", "alternates"])?;
        reject_retained_git_path(
            &self.objects,
            &self.objects_path,
            &["info", "http-alternates"],
        )?;
        reject_retained_git_path(&self.repository, &self.repository_path, &["commondir"])?;
        let canonical_config = self.read_canonical_config()?;
        self.verify_identity()?;
        Ok(canonical_config)
    }

    pub(crate) fn read_canonical_config(&self) -> Result<&'static [u8], SourceResolveError> {
        let config = read_bounded_cache_record_from_open_directory(
            StorageCustodyKind::Git,
            &self.repository,
            &self.repository_path,
            Path::new("config"),
            GIT_CONFIG_SHA256.len(),
        )?;
        if config.as_slice() == GIT_CONFIG_SHA1 {
            Ok(GIT_CONFIG_SHA1)
        } else if config.as_slice() == GIT_CONFIG_SHA256 {
            Ok(GIT_CONFIG_SHA256)
        } else {
            Err(cache_invalid(
                &self.repository_path.join("config"),
                "local Git configuration is not the exact resolver-owned canonical file",
            ))
        }
    }

    pub(crate) fn restore_canonical_config(
        &self,
        canonical_config: &[u8],
    ) -> Result<(), SourceResolveError> {
        debug_assert!(canonical_config == GIT_CONFIG_SHA1 || canonical_config == GIT_CONFIG_SHA256);
        self.verify_identity()?;
        let result = replace_canonical_git_control_file_from_open_repository(
            &self.repository,
            &self.repository_path,
            canonical_config,
        );
        reconcile_git_cache_operation_result(result, self.verify_identity(), None)
    }

    cache_git! {
        run_git, (), run_git, ResolverExecutionPhase::Fetch
    }
    cache_git! {
        run_git_stdout, String, run_git_stdout, ResolverExecutionPhase::RepositoryInspection
    }
    cache_git! {
        run_git_bytes_stdout,
        Vec<u8>,
        run_git_bytes_stdout,
        ResolverExecutionPhase::RepositoryInspection
    }

    pub(crate) fn open_or_create_snapshots(
        &self,
    ) -> Result<RetainedGitSnapshots, SourceResolveError> {
        self.verify_identity()?;
        let path = self.entry_root.join(GIT_CACHE_SNAPSHOTS);
        let name = OsStr::new(GIT_CACHE_SNAPSHOTS);
        let (directory, identity) = match self.entry.symlink_metadata(name) {
            Ok(_) => {
                let (directory, identity) = open_retained_git_directory(
                    &self.entry,
                    name,
                    &path,
                    "Git snapshot collection is not a concrete directory",
                )?;
                verify_capability_cache_node_owner_and_mode(
                    StorageCustodyKind::Git,
                    &path,
                    &identity,
                )?;
                verify_macos_opened_cache_directory_acl_custody(
                    StorageCustodyKind::Git,
                    &path,
                    &directory,
                )?;
                (directory, identity)
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                create_private_cache_directory(&self.entry, name).at(&path)?;
                let provisional = ProvisionalCacheDirectory::new(&self.entry, name);
                let directory = retain_private_cache_directory(
                    StorageCustodyKind::Git,
                    &self.entry,
                    name,
                    &path,
                )?;
                let identity = directory.dir_metadata().at(&path)?;
                provisional.disarm();
                (directory, identity)
            }
            Err(error) => return Err(io_error(&path, error)),
        };
        let snapshots = RetainedGitSnapshots {
            path,
            entry: self.entry.try_clone().at(&self.entry_root)?,
            directory,
            identity,
        };
        snapshots.verify_identity()?;
        self.verify_identity()?;
        Ok(snapshots)
    }
}
