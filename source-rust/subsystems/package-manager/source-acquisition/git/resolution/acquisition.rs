// Retained Git cache entry acquisition, reuse, error reconciliation, and lane
// custody verification.
//
// `resolve_git_source_from_retained_cache` holds the bare repository cache
// entry in the first retained lane while verifying every participating lane's
// path identity before and after the resolution (so a lane that moved mid-run
// outranks the resolution result). `with_git_repository_from_retained_cache`
// runs under a single bounded `GitExecutor` and `StorageEntryLock`: it discards
// incomplete entries when new acquisition is permitted, opens or creates the
// verified repository, delegates commit/tree inspection to `repository`, and
// preserves healthy caches on transient transport/process failures
// (`may_preserve_cache`) or offline exact-revision misses while invalidating
// entries that fail custody or object authentication.

use crate::source_acquisition::custody::lock::StorageEntryLock;
use crate::source_acquisition::custody::publication::{
    direct_cache_child_name, retained_cache_directory_exists,
};
use crate::source_acquisition::custody::tree::StorageCustodyKind;
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::cache::creation::create_git_cache_entry;
use crate::source_acquisition::git::cache::identity::git_cache_identity;
use crate::source_acquisition::git::cache::invalidation::invalidate_git_cache_entry_from_open_parent;
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::cache::retry::{discard_incomplete_entry, may_preserve_cache};
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::executable::selection::{
    PrimaryGitSelection, resolver_package_controlled_roots,
};
use crate::source_acquisition::git::git_command::reconciliation::{
    reconcile_git_cache_operation_result, reconcile_git_command_result,
};
use crate::source_acquisition::git::objects::identity::{git_object_algorithm, is_object_id};
use crate::source_acquisition::git::request::GitSourceRequest;
use crate::source_acquisition::limits::LocalSourceLimits;
use crate::source_acquisition::observations::resolved::{
    PendingResolvedGitSource, ResolvedGitSource,
};
use crate::source_acquisition::storage::RetainedStorageLane;
use platform_custody::capability::fs::Dir as CapabilityDirectory;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

use super::issuance::finalize_git_resolution;
use super::repository::inspect_verified_git_cache_entry;
use super::selection::GitRevisionSelection;
use super::{GitMaterializedSource, materialize_whole_git_source};

pub(super) fn resolve_git_source_from_retained_cache(
    primary_git: &PrimaryGitSelection,
    lanes: &[&RetainedStorageLane],
    request: &GitSourceRequest,
    limits: LocalSourceLimits,
    selection: GitRevisionSelection<'_>,
    materialize: impl FnOnce(
        &GitExecutor,
        &VerifiedGitRepository,
        &str,
        LocalSourceLimits,
    ) -> Result<GitMaterializedSource, SourceResolveError>,
) -> Result<ResolvedGitSource, SourceResolveError> {
    let (cache_lane, _) = lanes
        .split_first()
        .expect("one Git resolution retains at least one storage lane");
    let cache_dir = cache_lane.path();
    let cache_directory = cache_lane.directory();
    let package_controlled_roots = resolver_package_controlled_roots(
        &lanes.iter().map(|lane| lane.path()).collect::<Vec<_>>(),
    )?;
    verify_retained_lane_custody(lanes)?;
    let outcome = with_git_repository_from_retained_cache(
        primary_git,
        &package_controlled_roots,
        request,
        cache_dir,
        cache_directory,
        limits,
        selection,
        |executor, repository, commit, tree, limits| {
            let materialized = materialize(executor, repository, tree, limits)?;
            let pending = PendingResolvedGitSource {
                requested_locator: request.requested_locator().to_owned(),
                lineage: request.lineage().clone(),
                locator_identity: request.locator_identity().to_owned(),
                transport_profile: request.transport_profile(),
                requested_rev: request.requested_revision().to_owned(),
                object_format: git_object_algorithm(commit)?,
                commit: commit.to_owned(),
                tree: tree.to_owned(),
                materialized_tree: materialized.materialized_tree,
                snapshot_root: materialized.snapshot_root,
                local: materialized.local,
                workspace_projection: materialized.workspace_projection,
                source_limits: limits,
            };
            Ok(pending)
        },
        |pending, entry_lock, entry_root| {
            finalize_git_resolution(pending, request, entry_lock, cache_dir, entry_root, limits)
        },
    );
    verify_retained_lane_custody(lanes)?;
    outcome
}

pub(super) fn with_git_repository_from_retained_cache<Evidence, Output>(
    primary_git: &PrimaryGitSelection,
    package_controlled_roots: &[PathBuf],
    request: &GitSourceRequest,
    cache_dir: &Path,
    cache_directory: &CapabilityDirectory,
    limits: LocalSourceLimits,
    selection: GitRevisionSelection<'_>,
    inspect: impl FnOnce(
        &GitExecutor,
        &VerifiedGitRepository,
        &str,
        &str,
        LocalSourceLimits,
    ) -> Result<Evidence, SourceResolveError>,
    issue: impl FnOnce(Evidence, &StorageEntryLock, &Path) -> Result<Output, SourceResolveError>,
) -> Result<Output, SourceResolveError> {
    selection.validate_request(request)?;
    let execution_transport = request.execution_transport();
    let executor = GitExecutor::selected(
        primary_git,
        execution_transport,
        limits,
        package_controlled_roots,
    )?;
    let mut inspect = Some(inspect);
    let result = (|| {
        let requested_rev = request.requested_revision();
        let locator_identity = request.locator_identity();
        let cache_identity =
            git_cache_identity(locator_identity, requested_rev, execution_transport);
        let mut entry_name_string = String::with_capacity(4 + cache_identity.len());
        entry_name_string.push_str("git-");
        entry_name_string.push_str(&cache_identity);
        let entry_root = cache_dir.join(&entry_name_string);
        let mut lock_name_string = String::with_capacity(entry_name_string.len() + 5);
        lock_name_string.push_str(&entry_name_string);
        lock_name_string.push_str(".lock");
        let lock_name = OsString::from(lock_name_string);
        let entry_lock = StorageEntryLock::acquire_from_parent(
            cache_dir,
            cache_directory,
            &lock_name,
            &executor,
        )?;
        let _ = direct_cache_child_name(StorageCustodyKind::Git, cache_dir, &entry_root)?;
        let entry_name = OsString::from(entry_name_string);
        let mut cache_entry_existed = retained_cache_directory_exists(
            StorageCustodyKind::Git,
            entry_lock.parent(),
            &entry_name,
            &entry_root,
        )?;
        entry_lock.verify_path_identity()?;

        let permits_new_acquisition = selection.permits_new_acquisition();
        if cache_entry_existed
            && permits_new_acquisition
            && discard_incomplete_entry(
                cache_dir,
                entry_lock.parent(),
                &entry_name,
                &entry_root,
                limits,
            )?
        {
            cache_entry_existed = false;
            entry_lock.verify_path_identity()?;
        }

        if cache_entry_existed {
            let verification_result = VerifiedGitRepository::open(
                entry_lock.parent(),
                &entry_name,
                &entry_root,
                locator_identity,
                requested_rev,
                execution_transport,
                limits,
            );
            let namespace_result = entry_lock.verify_path_identity();
            if verification_result.is_err() || namespace_result.is_err() {
                let invalidation_result = invalidate_git_cache_entry_from_open_parent(
                    cache_dir,
                    entry_lock.parent(),
                    &entry_name,
                    &entry_root,
                );
                let failure = reconcile_git_cache_operation_result(
                    verification_result,
                    namespace_result,
                    Some(invalidation_result),
                );
                return Err(failure
                    .err()
                    .expect("failed cache verification must retain one failure"));
            }
        } else {
            if matches!(selection, GitRevisionSelection::Ordinary(Some(_))) {
                return Err(SourceResolveError::GitCacheInvalid {
                    path: entry_root,
                    message: "pinned Git acquisition cache entry is absent".to_owned(),
                });
            }
            if let Some(unavailable) = selection.offline_unavailable() {
                return Err(unavailable);
            }
            let creation_result = create_git_cache_entry(
                &executor,
                cache_dir,
                entry_lock.parent(),
                &entry_root,
                &entry_name,
                &cache_identity,
                locator_identity,
                request.fetch_locator(),
                requested_rev,
                execution_transport,
                limits,
                selection.known_object_algorithm(),
            );
            reconcile_git_cache_operation_result(
                creation_result,
                entry_lock.verify_path_identity(),
                None,
            )?;
        }

        let result = inspect_verified_git_cache_entry(
            &executor,
            entry_lock.parent(),
            &entry_name,
            &entry_root,
            locator_identity,
            request.fetch_locator(),
            requested_rev,
            execution_transport,
            limits,
            matches!(selection, GitRevisionSelection::Ordinary(None))
                && (!cache_entry_existed || !is_object_id(requested_rev)),
            selection,
            |executor, repository, commit, tree, limits| {
                inspect
                    .take()
                    .expect("one Git acquisition invokes one inspection")(
                    executor, repository, commit, tree, limits,
                )
            },
        );
        let namespace_result = entry_lock.verify_path_identity();
        match result {
            Ok(evidence) => {
                namespace_result?;
                issue(evidence, &entry_lock, &entry_root)
            }
            Err(error) => {
                if namespace_result.is_ok() {
                    if matches!(selection, GitRevisionSelection::Exact(_))
                        && matches!(
                            error,
                            SourceResolveError::GitExactRevisionUnavailable { .. }
                        )
                    {
                        return Err(error);
                    }
                    if may_preserve_cache(&error)
                        && VerifiedGitRepository::open(
                            entry_lock.parent(),
                            &entry_name,
                            &entry_root,
                            locator_identity,
                            requested_rev,
                            execution_transport,
                            limits,
                        )
                        .is_ok()
                    {
                        return Err(error);
                    }
                }
                let invalidation_result = invalidate_git_cache_entry_from_open_parent(
                    cache_dir,
                    entry_lock.parent(),
                    &entry_name,
                    &entry_root,
                );
                reconcile_git_cache_operation_result(
                    Err(error),
                    namespace_result,
                    Some(invalidation_result),
                )
            }
        }
    })();
    reconcile_git_command_result(result, executor.verify_budget())
}

pub(super) fn resolve_whole_git_source_from_retained_lanes(
    primary_git: &PrimaryGitSelection,
    lanes: &[&RetainedStorageLane],
    request: &GitSourceRequest,
    limits: LocalSourceLimits,
    selection: GitRevisionSelection<'_>,
) -> Result<ResolvedGitSource, SourceResolveError> {
    resolve_git_source_from_retained_cache(
        primary_git,
        lanes,
        request,
        limits.compiler_bounded(),
        selection,
        materialize_whole_git_source,
    )
}

fn verify_retained_lane_custody(lanes: &[&RetainedStorageLane]) -> Result<(), SourceResolveError> {
    for lane in lanes {
        lane.verify_path_identity()?;
    }
    Ok(())
}
