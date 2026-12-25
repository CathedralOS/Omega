// Unit tests for cache lock path-identity verification, cold-key creation race
// contention, lock wait deadlines, and namespace/invalidation error precedence.

#[cfg(unix)]
use super::{GitExecutor, cache_invalid, reconcile_git_cache_operation_result};
use super::{
    SourceResolveError, StorageCustodyKind, StorageEntryLock, create_private_dir,
    create_private_dir_all, open_absolute_directory_nofollow, temp_root,
    verify_cache_lock_path_identity, verify_cache_lock_path_identity_for_test,
};
#[cfg(unix)]
use std::path::Path;
#[cfg(unix)]
use std::time::{Duration, Instant};

#[test]
fn git_cache_rejects_a_replaced_locked_path() {
    let cache = temp_root("git-lock-replaced");
    create_private_dir_all(&cache).expect("create cache");
    let lock_path = cache.join("entry.lock");
    let displaced_path = cache.join("entry.lock.displaced");
    let file = StorageEntryLock::open_git(&lock_path).expect("open cache lock");
    file.lock().expect("lock cache entry");
    std::fs::rename(&lock_path, &displaced_path).expect("displace locked path");
    std::fs::write(&lock_path, []).expect("replace lock path");

    assert!(matches!(
        verify_cache_lock_path_identity_for_test(StorageCustodyKind::Git, &lock_path, &file),
        Err(SourceResolveError::GitCacheInvalid { .. })
    ));

    file.unlock().expect("unlock displaced cache entry");
    let _ = std::fs::remove_dir_all(&cache);
}

#[test]
#[cfg_attr(
    windows,
    ignore = "Windows prevents replacement while the retained parent handle is open"
)]
fn cache_lock_identity_rejects_a_replaced_parent_path() {
    for (name, kind) in [
        ("git", StorageCustodyKind::Git),
        ("local", StorageCustodyKind::LocalSnapshot),
    ] {
        let root = temp_root(&format!("cache-lock-parent-replaced-{name}"));
        let cache = root.join("cache");
        let retained = root.join("retained");
        create_private_dir_all(&cache).expect("create cache lock parent");
        let lock_path = cache.join("entry.lock");
        let (file, parent, lock_name) = StorageEntryLock::open_retained(kind, &lock_path)
            .expect("open lock through retained parent");
        file.lock().expect("lock retained cache entry");

        std::fs::rename(&cache, &retained).expect("replace cache lock parent path");
        create_private_dir(&cache).expect("create replacement cache lock parent");
        std::fs::write(cache.join("entry.lock"), []).expect("create replacement lock leaf");
        let error = verify_cache_lock_path_identity(kind, &lock_path, &parent, &lock_name, &file)
            .expect_err("replaced cache lock parent must reject");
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

        file.unlock().expect("unlock retained cache entry");
        let _ = std::fs::remove_dir_all(&root);
    }
}

#[test]
fn contended_cold_cache_lock_creation_admits_every_acquirer() {
    const CONTENDERS: usize = 8;
    const COLD_KEYS: usize = 32;
    let root = temp_root("cache-lock-creation-race");
    create_private_dir_all(&root).expect("create cache lock parent");
    let parent = open_absolute_directory_nofollow(&root).expect("retain cache lock parent");

    let mut failures = Vec::new();
    for key in 0..COLD_KEYS {
        let lock_name = std::ffi::OsString::from(format!("source-{key}.lock"));
        let start = std::sync::Barrier::new(CONTENDERS);
        std::thread::scope(|scope| {
            let contenders = (0..CONTENDERS)
                .map(|_| {
                    scope.spawn(|| {
                        start.wait();
                        StorageEntryLock::acquire_local_from_parent(
                            &root,
                            &parent,
                            &lock_name,
                            std::time::Duration::from_secs(30),
                        )
                        .map(drop)
                    })
                })
                .collect::<Vec<_>>();
            for contender in contenders {
                if let Err(error) = contender.join().expect("contender finished") {
                    failures.push((key, error));
                }
            }
        });
    }
    let _ = std::fs::remove_dir_all(&root);

    assert!(
        failures.is_empty(),
        "{} of {} contended cold-key acquisitions failed; first: {:?}",
        failures.len(),
        CONTENDERS * COLD_KEYS,
        failures.first()
    );
}

#[cfg(unix)]
#[test]
fn local_cache_lock_wait_has_a_fail_closed_deadline() {
    let root = temp_root("local-lock-budget");
    create_private_dir_all(&root).expect("create lock budget root");
    let lock_path = root.join("entry.lock");
    let held = StorageEntryLock::acquire_local(&lock_path, Duration::from_secs(1))
        .expect("hold local cache lock");
    let timeout = Duration::from_millis(30);
    let started = Instant::now();

    let result = StorageEntryLock::acquire_local(&lock_path, timeout);

    assert!(matches!(
        result,
        Err(SourceResolveError::LocalSnapshotLockTimedOut {
            ref path,
            timeout_millis: 30,
        }) if path == &lock_path
    ));
    assert!(
        started.elapsed() < Duration::from_secs(1),
        "bounded local cache lock acquisition must not become an indefinite wait"
    );
    drop(held);
    let _ = std::fs::remove_dir_all(root);
}

#[cfg(unix)]
#[test]
fn git_cache_lock_wait_obeys_the_whole_resolution_budget() {
    use std::os::unix::fs::PermissionsExt;

    let root = temp_root("git-lock-budget");
    create_private_dir_all(&root).expect("create lock budget root");
    let lock_path = root.join("entry.lock");
    let held = StorageEntryLock::acquire(&lock_path).expect("hold cache lock");
    let fake_git = root.join("git");
    std::fs::write(&fake_git, b"#!/bin/sh\nexit 0\n").expect("write fake Git");
    std::fs::set_permissions(&fake_git, std::fs::Permissions::from_mode(0o700))
        .expect("make fake Git executable");
    let executor = GitExecutor::open(
        &fake_git,
        crate::source_acquisition::git::executable::GitExecutorBudgets {
            maximum_launches: 1,
            timeout: Duration::from_millis(30),
            ..Default::default()
        },
    )
    .expect("capture time-bounded Git");

    assert!(matches!(
        StorageEntryLock::acquire_within(&lock_path, &executor),
        Err(SourceResolveError::GitResolutionTimedOut { .. })
    ));

    drop(held);
    let _ = std::fs::remove_dir_all(root);
}

#[cfg(unix)]
#[test]
fn cache_namespace_and_invalidation_failures_outrank_operation_failure() {
    let operation = Err::<(), _>(SourceResolveError::Git {
        operation: "test".to_owned(),
        status: Some(1),
        stderr: "operation failed".to_owned(),
    });
    let namespace = Err(cache_invalid(
        Path::new("cache"),
        "namespace reconciliation failed",
    ));
    let error = reconcile_git_cache_operation_result(operation, namespace, None)
        .expect_err("namespace custody must outrank operation failure");
    assert!(matches!(
        error,
        SourceResolveError::GitCacheInvalid { message, .. }
            if message.contains("namespace reconciliation")
    ));

    let operation = Err::<(), _>(SourceResolveError::Git {
        operation: "test".to_owned(),
        status: Some(1),
        stderr: "operation failed".to_owned(),
    });
    let invalidation = Err(cache_invalid(
        Path::new("cache"),
        "invalidation synchronization failed",
    ));
    let error = reconcile_git_cache_operation_result(operation, Ok(()), Some(invalidation))
        .expect_err("invalidation custody must outrank operation failure");
    assert!(matches!(
        error,
        SourceResolveError::GitCacheInvalid { message, .. }
            if message.contains("invalidation synchronization")
    ));
}
