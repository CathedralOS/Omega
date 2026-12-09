// Unit tests for historical local snapshot recovery, origin isolation,
// corruption rejection, and source limits.
//
// In `byte_identical_content_does_not_cross_local_origins`, we construct the
// parent-traversal path using `MAIN_SEPARATOR_STR` rather than `Path::join`:
// on Windows, `fs::canonicalize` returns a verbatim (`\\?\`) path where `/` is
// treated as a literal filename character rather than a separator, so
// `join("../source")` would miss the `ParentDir` component gate unless spelled
// with the platform separator.

use super::{
    LOCAL_CACHE_SNAPSHOTS, LocalSourceLimits, Path, SourceContentDigest,
    recover_cached_local_source_in_lane,
};
use crate::source_acquisition::PrimaryGitChoices;
use crate::source_acquisition::SourceResolver;
use crate::source_acquisition::local::resolve_local_source_snapshot;
use crate::source_acquisition::snapshot::permissions::make_tree_owner_writable;
use crate::source_acquisition::test_support::{create_private_dir_all, temp_root};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQUENCE: AtomicU64 = AtomicU64::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let root = temp_root(&format!(
            "local-baseline-cache-{}",
            SEQUENCE.fetch_add(1, Ordering::Relaxed)
        ));
        // The root is the cache base's parent, so custody checks its mode.
        create_private_dir_all(&root).unwrap();
        fs::create_dir_all(root.join("source")).unwrap();
        fs::write(root.join("source/main.omg"), "old source\n").unwrap();
        Self(fs::canonicalize(root).unwrap())
    }

    fn storage(&self) -> SourceResolver {
        SourceResolver::for_hardened_base(self.0.join("cache"), PrimaryGitChoices::default())
            .unwrap()
    }

    fn capture(
        &self,
        storage: &SourceResolver,
    ) -> crate::source_acquisition::ResolvedLocalSnapshot {
        resolve_local_source_snapshot(self.0.join("source"), storage, LocalSourceLimits::default())
            .unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        make_tree_owner_writable(&self.0);
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn historical_snapshot_survives_changed_and_deleted_live_source() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let old = fixture.capture(&storage);
    let expected = SourceContentDigest::derive(old.normalized().content_identity.as_bytes());
    fs::write(fixture.0.join("source/main.omg"), "new source\n").unwrap();
    let current = fixture.capture(&storage);
    assert_ne!(old.snapshot_root(), current.snapshot_root());
    fs::remove_dir_all(fixture.0.join("source")).unwrap();
    let recovered = recover_cached_local_source_in_lane(
        old.canonical_live_root(),
        &expected,
        storage.external_local_sources(),
        LocalSourceLimits::default(),
    )
    .unwrap()
    .unwrap();
    assert_eq!(recovered.root, old.snapshot_root());
    assert_eq!(
        fs::read(recovered.root.join("main.omg")).unwrap(),
        b"old source\n"
    );
    assert!(
        !fixture.0.join("source").exists(),
        "historical recovery recreated live source"
    );
}

#[test]
fn recovery_uses_only_the_published_origin_and_content_address() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let captured = fixture.capture(&storage);
    let origin = captured.canonical_live_root();
    let identity = &captured.normalized().content_identity;
    let expected = SourceContentDigest::derive(identity.as_bytes());
    let publication = captured.snapshot_root().parent().unwrap();

    // Park a genuine snapshot under the retired cache key. Its bytes and origin
    // still match, so this distinguishes an exact lookup from a fallback scan.
    let mut old_key = crate::source_acquisition::digest_encoder::DomainDigestEncoder::new(b"");
    old_key.bytes(b"omega-local-source-snapshot-custody-v1");
    old_key.bytes(&crate::source_acquisition::tree::filesystem::raw_os_bytes(
        origin.as_os_str(),
    ));
    old_key.bytes(identity.as_bytes());
    let name = format!(
        "source-{}",
        crate::source_acquisition::identity::digest::format_sha256(&old_key.finish())
    );
    let parked = publication.with_file_name(name);
    fs::rename(publication, &parked).unwrap();
    assert!(
        recover_cached_local_source_in_lane(
            origin,
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .unwrap()
        .is_none()
    );
    assert!(parked.is_dir());
}

#[test]
fn absent_collection_does_not_create_an_archive_or_index() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let expected = SourceContentDigest::derive(b"missing");
    assert!(
        recover_cached_local_source_in_lane(
            &fixture.0.join("source"),
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .unwrap()
        .is_none()
    );
    assert!(
        !storage
            .external_local_sources()
            .path()
            .join(LOCAL_CACHE_SNAPSHOTS)
            .exists()
    );
}

#[test]
fn byte_identical_content_does_not_cross_local_origins() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let old = fixture.capture(&storage);
    let expected = SourceContentDigest::derive(old.normalized().content_identity.as_bytes());
    let other = fixture.0.join("other-origin");
    fs::create_dir(&other).unwrap();
    fs::write(other.join("main.omg"), "old source\n").unwrap();
    assert!(
        recover_cached_local_source_in_lane(
            &other,
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .unwrap()
        .is_none()
    );
    assert!(
        recover_cached_local_source_in_lane(
            Path::new("relative"),
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .is_err()
    );
    let traversal = {
        let mut spelling = other.as_os_str().to_os_string();
        spelling.push(std::path::MAIN_SEPARATOR_STR);
        spelling.push("..");
        spelling.push(std::path::MAIN_SEPARATOR_STR);
        spelling.push("source");
        PathBuf::from(spelling)
    };
    assert!(
        recover_cached_local_source_in_lane(
            &traversal,
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .is_err()
    );
}

#[test]
fn corrupted_snapshot_is_rejected_without_repairing_it() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let old = fixture.capture(&storage);
    let expected = SourceContentDigest::derive(old.normalized().content_identity.as_bytes());
    let source = old.snapshot_root().join("main.omg");
    let permissions = fs::metadata(&source).unwrap().permissions();
    let root_permissions = fs::metadata(old.snapshot_root()).unwrap().permissions();
    make_tree_owner_writable(old.snapshot_root());
    fs::write(&source, b"tampered source\n").unwrap();
    fs::set_permissions(&source, permissions).unwrap();
    fs::set_permissions(old.snapshot_root(), root_permissions).unwrap();
    assert!(
        recover_cached_local_source_in_lane(
            old.canonical_live_root(),
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .is_err()
    );
    assert_eq!(fs::read(source).unwrap(), b"tampered source\n");
}

#[test]
fn recovery_enforces_source_byte_limit() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let old = fixture.capture(&storage);
    let expected = SourceContentDigest::derive(old.normalized().content_identity.as_bytes());
    let limits = LocalSourceLimits {
        max_bytes: 1,
        ..LocalSourceLimits::default()
    };
    assert!(
        recover_cached_local_source_in_lane(
            old.canonical_live_root(),
            &expected,
            storage.external_local_sources(),
            limits
        )
        .is_err()
    );
}

#[cfg(unix)]
#[test]
fn symlinked_collection_is_not_followed() {
    let fixture = Fixture::new();
    let storage = fixture.storage();
    let expected = SourceContentDigest::derive(b"missing");
    std::os::unix::fs::symlink(
        fixture.0.join("source"),
        storage
            .external_local_sources()
            .path()
            .join(LOCAL_CACHE_SNAPSHOTS),
    )
    .unwrap();
    assert!(
        recover_cached_local_source_in_lane(
            &fixture.0.join("source"),
            &expected,
            storage.external_local_sources(),
            LocalSourceLimits::default()
        )
        .is_err()
    );
    assert_eq!(
        fs::read(fixture.0.join("source/main.omg")).unwrap(),
        b"old source\n"
    );
}
