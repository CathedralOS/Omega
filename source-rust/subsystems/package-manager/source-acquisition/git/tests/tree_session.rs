// Staged Git workspace session tests verifying that catalog inventory and
// member declaration inspection pin exact objects without materializing
// unselected repository payloads or following submodule gitlinks.

use super::{
    create_git_source, create_private_dir_all, fixture_storage, local_git_request,
    make_tree_owner_writable, run_test_git, run_test_git_with_input, temp_root,
};
use crate::source_acquisition::git::resolution::GitWorkspaceSession;
use crate::source_acquisition::{
    GitWorkspaceDeclarationLimits, LocalSourceLimits, SourceRelativePath, SourceResolveError,
    SourceResolver,
};
use std::path::PathBuf;

#[test]
fn catalog_inventory_preserves_helpers_and_assets_without_publishing_unrelated_files() {
    let fixture = WorkspaceFixture::new();
    std::fs::write(
        fixture.repository.join("helper.omg"),
        b"ordinary helper code\n",
    )
    .unwrap();
    std::fs::write(
        fixture.repository.join("omega.lock"),
        b"project acceptance state\n",
    )
    .unwrap();
    std::fs::create_dir(fixture.repository.join("build")).unwrap();
    std::fs::write(fixture.repository.join("build/output"), b"not source\n").unwrap();
    run_test_git(&fixture.repository, ["add", "."]);
    run_test_git(
        &fixture.repository,
        ["commit", "--quiet", "-m", "catalog inputs"],
    );
    let session = fixture.open();
    let captured = session.capture_inventory(&fixture.storage).unwrap();
    assert_eq!(
        captured
            .tree()
            .read_to_string(std::path::Path::new("helper.omg"))
            .unwrap()
            .as_ref(),
        "ordinary helper code\n"
    );
    assert_eq!(
        captured
            .tree()
            .read_to_string(std::path::Path::new("unrelated/0"))
            .unwrap()
            .len(),
        2048
    );
    assert!(
        captured
            .tree()
            .read_to_string(std::path::Path::new("omega.lock"))
            .is_err()
    );
    assert!(
        captured
            .tree()
            .read_to_string(std::path::Path::new("build/output"))
            .is_err()
    );
    assert!(!captured.canonical_live_root().join("helper.omg").exists());
    let catalog = session
        .open_members(&fixture.storage, &[member("first"), member("oversized")])
        .unwrap();
    assert!(
        catalog
            .materialize(&fixture.storage, &member("first"))
            .is_ok()
    );
    assert!(matches!(
        catalog.materialize(&fixture.storage, &member("oversized")),
        Err(SourceResolveError::TooManyBytes { limit: 1024 })
    ));
}

#[test]
fn catalog_gitlinks_remain_inert_while_selected_members_refuse_them() {
    let fixture = WorkspaceFixture::new();
    std::fs::write(
        fixture.repository.join(".gitmodules"),
        b"inert catalog data\n",
    )
    .unwrap();
    run_test_git(&fixture.repository, ["add", "."]);
    let commit = run_test_git_with_input(&fixture.repository, ["rev-parse", "HEAD"], b"");
    let edge = format!("160000,{},foreign", commit.trim());
    run_test_git(
        &fixture.repository,
        ["update-index", "--add", "--cacheinfo", &edge],
    );
    let selected_edge = format!("160000,{},second/foreign", commit.trim());
    run_test_git(
        &fixture.repository,
        ["update-index", "--add", "--cacheinfo", &selected_edge],
    );
    run_test_git(
        &fixture.repository,
        ["commit", "--quiet", "-m", "inert edges"],
    );
    let session = fixture.open();
    let captured = session.capture_inventory(&fixture.storage).unwrap();
    assert!(
        captured
            .tree()
            .canonicalize(std::path::Path::new("foreign"))
            .is_err()
    );
    assert_eq!(
        captured
            .tree()
            .read_to_string(std::path::Path::new(".gitmodules"))
            .unwrap()
            .as_ref(),
        "inert catalog data\n"
    );
    let catalog = session
        .open_members(&fixture.storage, &[member("first"), member("second")])
        .unwrap();
    assert!(
        catalog
            .materialize(&fixture.storage, &member("first"))
            .is_ok()
    );
    assert!(matches!(
        catalog.materialize(&fixture.storage, &member("second")),
        Err(SourceResolveError::GitSubmodulesUnsupported { .. })
    ));
}

struct WorkspaceFixture {
    repository: PathBuf,
    storage_root: PathBuf,
    storage: SourceResolver,
}

impl WorkspaceFixture {
    fn new() -> Self {
        let (repository, _) = create_git_source("staged-workspace");
        std::fs::write(repository.join("build.omg"), b"root catalog\n").unwrap();
        for member in ["first", "second", "oversized"] {
            std::fs::create_dir_all(repository.join(member)).unwrap();
            std::fs::write(repository.join(member).join("build.omg"), member).unwrap();
            std::fs::write(
                repository.join(member).join("lib.omg"),
                b"original source\n",
            )
            .unwrap();
        }
        std::fs::write(repository.join("oversized/payload"), vec![b'x'; 2048]).unwrap();
        std::fs::create_dir_all(repository.join("unrelated")).unwrap();
        for ordinal in 0..40 {
            std::fs::write(
                repository.join(format!("unrelated/{ordinal}")),
                vec![b'z'; 2048],
            )
            .unwrap();
        }
        run_test_git(&repository, ["add", "."]);
        run_test_git(&repository, ["commit", "--quiet", "-m", "workspace"]);
        let storage_root = temp_root("staged-workspace-storage");
        create_private_dir_all(&storage_root).unwrap();
        let request = local_git_request(&repository, "HEAD");
        let storage = fixture_storage(&storage_root, &request);
        Self {
            repository,
            storage_root,
            storage,
        }
    }

    fn open(&self) -> GitWorkspaceSession {
        GitWorkspaceSession::open(
            &self.storage,
            &local_git_request(&self.repository, "HEAD"),
            None,
            LocalSourceLimits {
                max_entries: 16,
                max_bytes: 1024,
                max_depth: 8,
            },
            GitWorkspaceDeclarationLimits::new(4, 128, 512),
        )
        .unwrap()
    }
}

impl Drop for WorkspaceFixture {
    fn drop(&mut self) {
        make_tree_owner_writable(&self.storage_root);
        let _ = std::fs::remove_dir_all(&self.storage_root);
        let _ = std::fs::remove_dir_all(&self.repository);
    }
}

fn member(name: &str) -> SourceRelativePath {
    SourceRelativePath::parse(name).unwrap()
}

#[test]
fn staged_workspace_pins_catalog_and_materializes_only_selected_payloads() {
    let fixture = WorkspaceFixture::new();
    let session = fixture.open();
    let commit = session.commit().to_owned();
    assert_eq!(session.root_declaration().bytes(), b"root catalog\n");
    std::fs::write(
        fixture.repository.join("second/lib.omg"),
        b"changed source\n",
    )
    .unwrap();
    run_test_git(&fixture.repository, ["add", "."]);
    run_test_git(
        &fixture.repository,
        ["commit", "--quiet", "-m", "move HEAD"],
    );
    assert_ne!(fixture.open().commit(), commit);
    let reopened = GitWorkspaceSession::open(
        &fixture.storage,
        session.request(),
        Some(&session.acquisition_pin()),
        session.source_limits(),
        GitWorkspaceDeclarationLimits::new(4, 128, 512),
    )
    .unwrap();
    assert_eq!(reopened.commit(), commit);
    let recorded = GitWorkspaceSession::open_at_revision(
        &fixture.storage,
        session.request(),
        &crate::source_acquisition::GitCommitId::parse_hex(session.commit()).unwrap(),
        Some(&crate::source_acquisition::GitTreeId::parse_hex(session.tree()).unwrap()),
        crate::source_acquisition::git::resolution::GitExactRevisionAcquisition::Offline,
        session.source_limits(),
        GitWorkspaceDeclarationLimits::new(4, 128, 512),
    )
    .unwrap();
    assert_eq!(recorded.commit(), commit);
    let catalog = session
        .open_members(
            &fixture.storage,
            &[member("first"), member("second"), member("oversized")],
        )
        .unwrap();
    assert_eq!(catalog.member_declarations().len(), 3);
    for name in ["first", "second"] {
        let source = catalog
            .materialize(&fixture.storage, &member(name))
            .unwrap();
        assert_eq!(source.commit(), commit);
        assert_eq!(
            std::fs::read(source.snapshot_root().join("lib.omg")).unwrap(),
            b"original source\n"
        );
        assert!(!source.snapshot_root().join("unrelated").exists());
        assert_eq!(source.selected_member(), Some(&member(name)));
        assert_eq!(
            source
                .workspace_projection()
                .unwrap()
                .member_declarations()
                .len(),
            3
        );
    }
    assert!(matches!(
        catalog.materialize(&fixture.storage, &member("oversized")),
        Err(SourceResolveError::TooManyBytes { limit: 1024 })
    ));
    assert!(matches!(
        catalog.materialize(&fixture.storage, &member("unrelated")),
        Err(SourceResolveError::GitTreeInvalid { .. })
    ));
}

#[test]
fn staged_workspace_refuses_missing_duplicate_and_excess_declaration_requests() {
    let fixture = WorkspaceFixture::new();
    assert!(
        fixture
            .open()
            .open_members(&fixture.storage, &[member("missing")])
            .is_err()
    );
    assert!(matches!(
        fixture
            .open()
            .open_members(&fixture.storage, &[member("first"), member("first")]),
        Err(SourceResolveError::GitTreeInvalid { .. })
    ));
    assert!(matches!(
        fixture.open().open_members(
            &fixture.storage,
            &[
                member("first"),
                member("second"),
                member("oversized"),
                member("fourth"),
                member("fifth")
            ]
        ),
        Err(SourceResolveError::TooManyFiles { limit: 4 })
    ));
}
