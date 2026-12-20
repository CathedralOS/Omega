// Unit tests verifying that materialized snapshot writes, cleanup, and
// publication stay bound to the retained staging directory handle.

#[cfg(unix)]
use super::open_absolute_directory_nofollow;
use super::{
    GIT_CACHE_SNAPSHOTS, PendingMaterializedSnapshot, SourceResolveError, StorageCustodyKind,
    make_tree_owner_writable, open_verified_git_repository, primed_git_cache, remove_fixture,
    temp_root, write_snapshot_file_from_open_root,
};
use crate::source_acquisition::test_support::{create_private_dir, create_private_dir_all};
use std::path::Path;

#[test]
#[cfg_attr(
    windows,
    ignore = "Windows prevents replacement while the retained snapshot-parent handle is open"
)]
fn materialized_snapshot_writes_and_cleanup_remain_bound_to_the_open_stage() {
    let root = temp_root("retained-materialized-stage");
    let snapshots = root.join("snapshots");
    let retained_parent = root.join("retained-snapshots");
    create_private_dir_all(&snapshots).expect("create snapshot parent");
    let pending = PendingMaterializedSnapshot::create(
        StorageCustodyKind::LocalSnapshot,
        &snapshots,
        ".source-test.stage",
    )
    .expect("create retained materialization stage");
    let stage_name = pending.stage_name.clone();

    std::fs::rename(&snapshots, &retained_parent).expect("replace snapshot parent path");
    create_private_dir(&snapshots).expect("create replacement snapshot parent");
    write_snapshot_file_from_open_root(
        StorageCustodyKind::LocalSnapshot,
        pending.directory().expect("retain stage directory"),
        Path::new("payload"),
        &pending.root,
        b"retained",
        false,
    )
    .expect("write through retained stage");

    assert_eq!(
        std::fs::read(retained_parent.join(&stage_name).join("payload"))
            .expect("read retained stage payload"),
        b"retained"
    );
    assert!(!snapshots.join(&stage_name).exists());
    drop(pending);
    assert!(!retained_parent.join(&stage_name).exists());
    assert!(snapshots.is_dir());
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
#[cfg_attr(
    windows,
    ignore = "Windows prevents replacement while the retained cache-entry handle is open"
)]
fn git_snapshot_bootstrap_and_staging_remain_bound_to_the_retained_entry() {
    let (repo, cache, request) = primed_git_cache("retained-snapshot-bootstrap");
    let verified = open_verified_git_repository(&cache, &request);
    let snapshots_path = verified.entry_root.join(GIT_CACHE_SNAPSHOTS);
    make_tree_owner_writable(&snapshots_path);
    std::fs::remove_dir_all(&snapshots_path).expect("remove primed snapshot collection");

    let snapshots = verified
        .open_or_create_snapshots()
        .expect("bootstrap snapshots through retained entry");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;

        assert_eq!(
            std::fs::metadata(&snapshots_path)
                .expect("read snapshot collection mode")
                .permissions()
                .mode()
                & 0o777,
            0o700
        );
    }

    let displaced_entry = verified.entry_root.with_file_name("entry.displaced");
    std::fs::rename(&verified.entry_root, &displaced_entry).expect("displace retained cache entry");
    std::fs::create_dir(&verified.entry_root).expect("create replacement cache entry");
    let pending = PendingMaterializedSnapshot::create_from_open_parent(
        StorageCustodyKind::Git,
        &snapshots.path,
        &snapshots.directory,
        ".tree-retained.stage",
    )
    .expect("stage through retained snapshots collection");
    let stage_name = pending.stage_name.clone();
    assert!(
        displaced_entry
            .join(GIT_CACHE_SNAPSHOTS)
            .join(&stage_name)
            .is_dir()
    );
    assert!(
        !verified
            .entry_root
            .join(GIT_CACHE_SNAPSHOTS)
            .join(&stage_name)
            .exists()
    );
    drop(pending);

    remove_fixture(&repo, &cache);
}

#[test]
#[cfg_attr(
    windows,
    ignore = "Windows prevents replacement while the retained snapshot-stage handle is open"
)]
fn materialized_snapshot_publication_rejects_a_replaced_stage_name() {
    let root = temp_root("replaced-materialized-stage");
    let snapshots = root.join("snapshots");
    create_private_dir_all(&snapshots).expect("create snapshot parent");
    let mut pending = PendingMaterializedSnapshot::create(
        StorageCustodyKind::Git,
        &snapshots,
        ".tree-test.stage",
    )
    .expect("create retained materialization stage");
    let displaced = snapshots.join("displaced-stage");
    std::fs::rename(&pending.root, &displaced).expect("displace retained stage name");
    create_private_dir(&pending.root).expect("create replacement stage directory");
    let replacement = pending.root.clone();
    let publication = snapshots.join("tree-test");

    let error = pending
        .publish(&snapshots, &publication)
        .expect_err("replacement stage name must not publish");

    assert!(matches!(error, SourceResolveError::GitCacheInvalid { .. }));
    assert!(pending.root.is_dir());
    assert!(!publication.exists());
    drop(pending);
    assert!(!displaced.exists());
    assert!(replacement.is_dir());
    let _ = std::fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn materialized_snapshot_write_rejects_a_nested_directory_symlink_substitution() {
    let root = temp_root("materialized-stage-nested-symlink");
    let stage = root.join("stage");
    let target = root.join("target");
    std::fs::create_dir_all(stage.join("nested")).expect("create stage directory");
    std::fs::create_dir(&target).expect("create substitution target");
    let stage_directory = open_absolute_directory_nofollow(
        &stage.canonicalize().expect("canonicalize stage directory"),
    )
    .expect("open stage directory");
    std::fs::remove_dir(stage.join("nested")).expect("remove nested stage directory");
    std::os::unix::fs::symlink(&target, stage.join("nested"))
        .expect("substitute nested directory symlink");

    let error = write_snapshot_file_from_open_root(
        StorageCustodyKind::LocalSnapshot,
        &stage_directory,
        Path::new("nested/payload"),
        &stage,
        b"must not escape",
        false,
    )
    .expect_err("nested symlink substitution must reject");

    assert!(matches!(
        error,
        SourceResolveError::LocalSnapshotInvalid { .. }
    ));
    assert!(!target.join("payload").exists());
    let _ = std::fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn retain_private_cache_directory_strips_sticky_bit_from_01700_directory() {
    use crate::source_acquisition::custody::publication::retain_private_cache_directory;
    use std::ffi::OsStr;
    use std::os::unix::fs::PermissionsExt;

    let root = temp_root("retain-private-dir-sticky-bit");
    let child = root.join("lane");
    create_private_dir_all(&child).expect("create private lane directory");
    std::fs::set_permissions(&child, std::fs::Permissions::from_mode(0o1700))
        .expect("set sticky bit on private lane directory");
    assert_eq!(
        std::fs::metadata(&child)
            .expect("read sticky lane metadata")
            .permissions()
            .mode()
            & 0o7777,
        0o1700
    );

    let parent = open_absolute_directory_nofollow(
        &root.canonicalize().expect("canonicalize temporary root"),
    )
    .expect("open temporary root");
    let _retained = retain_private_cache_directory(
        StorageCustodyKind::LocalSnapshot,
        &parent,
        OsStr::new("lane"),
        &child,
    )
    .expect("retain must tighten 0o1700 back to exact 0o700");

    assert_eq!(
        std::fs::metadata(&child)
            .expect("read tightened lane metadata")
            .permissions()
            .mode()
            & 0o7777,
        0o700
    );
    let _ = std::fs::remove_dir_all(&root);
}
