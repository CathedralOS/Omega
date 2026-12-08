// Unit tests verifying that cache custody traversal rejects symlink or
// directory identity replacements and externally writable local snapshot lanes.

use super::{
    StorageCustodyKind, LocalSourceLimits, SourceResolveError, SourceResolver,
    external_local_storage_lane, open_absolute_directory_nofollow, open_cache_custody_directory,
    resolve_local_source_snapshot, temp_root,
};
use crate::source_acquisition::PrimaryGitChoices;
use std::path::Path;

#[cfg(unix)]
#[test]
fn git_cache_custody_does_not_follow_replaced_directory_leaf() {
    assert_cache_custody_does_not_follow_replaced_directory_leaf(StorageCustodyKind::Git);
}

#[cfg(unix)]
fn assert_cache_custody_does_not_follow_replaced_directory_leaf(kind: StorageCustodyKind) {
    let cache = temp_root("cache-nofollow-replaced-directory");
    std::fs::create_dir_all(cache.join("classified")).expect("create classified directory");
    std::fs::create_dir_all(cache.join("replacement")).expect("create replacement directory");
    let canonical_cache = cache.canonicalize().expect("canonicalize cache root");
    let directory =
        open_absolute_directory_nofollow(&canonical_cache).expect("open cache root capability");
    let classified = directory
        .symlink_metadata("classified")
        .expect("classify cache directory");
    assert!(classified.is_dir());

    std::fs::remove_dir(cache.join("classified")).expect("remove classified directory");
    std::os::unix::fs::symlink("replacement", cache.join("classified"))
        .expect("replace cache directory with symlink");
    let error = open_cache_custody_directory(
        &directory,
        Path::new("classified"),
        &canonical_cache.join("classified"),
        &classified,
        kind,
    )
    .expect_err("cache custody must not follow a replacement directory symlink");
    assert!(matches!(
        (kind, error),
        (
            StorageCustodyKind::Git,
            SourceResolveError::GitCacheInvalid { .. }
        ) | (
            StorageCustodyKind::LocalSnapshot,
            SourceResolveError::LocalSnapshotInvalid { .. }
        )
    ));

    let _ = std::fs::remove_dir_all(&cache);
}

#[cfg(unix)]
#[test]
fn cache_custody_rejects_replaced_concrete_directory_identity() {
    let cache = temp_root("cache-replaced-concrete-directory");
    std::fs::create_dir_all(cache.join("classified")).expect("create classified directory");
    let canonical_cache = cache.canonicalize().expect("canonicalize cache root");
    let directory =
        open_absolute_directory_nofollow(&canonical_cache).expect("open cache root capability");
    let classified = directory
        .symlink_metadata("classified")
        .expect("classify cache directory");

    std::fs::rename(cache.join("classified"), cache.join("retained"))
        .expect("retain classified directory identity");
    std::fs::create_dir(cache.join("classified")).expect("replace with concrete directory");
    let error = open_cache_custody_directory(
        &directory,
        Path::new("classified"),
        &canonical_cache.join("classified"),
        &classified,
        StorageCustodyKind::Git,
    )
    .expect_err("cache custody must reject a different concrete directory identity");
    assert!(matches!(
        error,
        SourceResolveError::GitCacheInvalid { message, .. }
            if message.contains("changed between classification")
    ));

    let _ = std::fs::remove_dir_all(&cache);
}

#[cfg(unix)]
#[test]
fn local_snapshot_cache_rejects_group_or_other_writable_custody() {
    use std::os::unix::fs::PermissionsExt;

    let source = temp_root("local-custody-source");
    let cache = temp_root("local-custody-cache");
    std::fs::create_dir_all(&source).expect("create source");
    std::fs::write(source.join("main.omg"), b"machine main() { }").expect("write source");
    let storage = SourceResolver::for_hardened_base(&cache, PrimaryGitChoices::default())
        .expect("create retained local snapshot storage");
    resolve_local_source_snapshot(&source, &storage, LocalSourceLimits::default())
        .expect("prime local snapshot cache");
    let local_lane = external_local_storage_lane(&cache);
    std::fs::set_permissions(&local_lane, std::fs::Permissions::from_mode(0o777))
        .expect("make cache externally writable");

    let error = resolve_local_source_snapshot(&source, &storage, LocalSourceLimits::default())
        .expect_err("externally writable local cache custody must reject");
    assert!(matches!(
        error,
        SourceResolveError::LocalSnapshotInvalid { .. }
    ));

    std::fs::set_permissions(&local_lane, std::fs::Permissions::from_mode(0o700)).unwrap();
    drop(storage);
    let _ = std::fs::remove_dir_all(&source);
    let _ = std::fs::remove_dir_all(&cache);
}
