// Unit tests verifying captured source reads, handle offsets, delegated staging budgets, private writes, and output custody receipts for `filesystem_scope::runtime`.

use super::*;
use build_consent::build_output::{CapturedBuildSourceInput, CapturedSourceEntry};
use build_consent::filesystem_authority::{
    CanonicalFilesystemMetadataIndex, CanonicalFilesystemMetadataRow,
    CanonicalFilesystemMetadataRowKind as Kind,
};

fn scope(root: &std::path::Path, name: &str) -> BuildMachineFilesystemScope {
    let metadata = CanonicalFilesystemMetadataIndex::version_1(
        [42; 32],
        [
            CanonicalFilesystemMetadataRow::new(b"", Kind::Directory),
            CanonicalFilesystemMetadataRow::new(
                b"asset",
                Kind::File {
                    executable: false,
                    logical_byte_length: 5,
                },
            ),
            CanonicalFilesystemMetadataRow::new(
                b"link",
                Kind::Symlink {
                    target_spelling_logical_byte_length: 5,
                },
            ),
        ],
    )
    .unwrap();
    let input = CapturedBuildSourceInput::from_capture_rows(
        metadata,
        [
            (
                b"asset".to_vec(),
                CapturedSourceEntry::file(&b"hello"[..], false),
            ),
            (
                b"link".to_vec(),
                CapturedSourceEntry::symlink(b"asset".to_vec()),
            ),
        ],
    )
    .unwrap();
    scope_with_input(root, name, input)
}

fn scope_with_input(
    root: &std::path::Path,
    name: &str,
    input: CapturedBuildSourceInput,
) -> BuildMachineFilesystemScope {
    let source_root = root.join("source");
    std::fs::create_dir_all(&source_root).unwrap();
    let sponsor = build_consent::filesystem_authority::FilesystemSponsor::create_private(
        root.join(name),
        build_consent::filesystem_authority::FilesystemSponsorLimits::COMPILER_DEFAULT,
    )
    .unwrap();
    let output = sponsor.session_root().unwrap().join("output");
    let mut scope =
        BuildMachineFilesystemScope::for_root(&source_root.join("main.omg"), output, Some(sponsor))
            .with_captured_source_input(input)
            .unwrap();
    scope.establish_filesystem_access().unwrap();
    scope
}

#[test]
fn source_capture_validates_only_the_selected_snapshot() {
    use build_consent::build_output::{SourceSnapshotEntry, SourceSnapshotError};
    let capture = |names: &[&[u8]]| {
        let rows = std::iter::once(b"".as_slice())
            .chain(names.iter().copied())
            .map(|name| CanonicalFilesystemMetadataRow::new(name, Kind::Directory));
        CapturedBuildSourceInput::from_capture_rows(
            CanonicalFilesystemMetadataIndex::version_1([42; 32], rows).unwrap(),
            names
                .iter()
                .map(|name| (name.to_vec(), CapturedSourceEntry::Directory)),
        )
        .unwrap()
    };
    let scope = |input: &CapturedBuildSourceInput| {
        BuildMachineFilesystemScope::for_admitted_root(
            ".".into(),
            "out".into(),
            None,
            Some(input.canonical_source_metadata().clone()),
        )
    };
    for path in [b"C:notes".as_slice(), b"assets/X:notes", &[0xff]] {
        let inventory = capture(&[b"assets", b"clean", path]);
        assert_eq!(
            inventory.lookup(path),
            Err(SourceSnapshotError::InvalidPath)
        );
        assert!(
            scope(&inventory)
                .with_captured_source_input(inventory.clone())
                .is_err()
        );
        scope(&inventory)
            .with_scoped_package_source_input(capture(&[b"clean"]), &inventory)
            .unwrap();
    }
    let name = "7:café".as_bytes();
    let input = capture(&[name]);
    assert_eq!(input.lookup(name), Ok(SourceSnapshotEntry::Directory));
    scope(&input).with_captured_source_input(input).unwrap();
}

#[test]
fn read_all_observes_captured_bytes_and_leaves_the_remaining_buffer_alone() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "captured-read-all",
        false,
    )
    .unwrap();
    let source = temp.path().join("source");
    std::fs::create_dir(&source).unwrap();
    std::fs::write(source.join("asset"), b"hello").unwrap();
    let captured =
        build_consent::source_acquisition::local::operations::capture_local_source_input(
            &source,
            build_consent::source_acquisition::LocalSourceLimits::default(),
        )
        .unwrap();
    let input = crate::source::source_snapshot::retained_source_input(captured.tree()).unwrap();
    let scope = scope_with_input(temp.path(), "session", input);
    std::fs::write(source.join("asset"), b"later").unwrap();
    std::fs::write(source.join("sibling"), b"unadmitted").unwrap();
    let mut runtime = scope.begin_filesystem_runtime(account()).unwrap();
    let mut buffer = [0xff; 8];

    assert_eq!(runtime.read_file(b"asset", &mut buffer, 8).unwrap(), Ok(5));
    assert_eq!(&buffer, b"hello\xff\xff\xff");
    for (path, count, expected) in [
        (b"sibling".as_slice(), 8, std::io::ErrorKind::NotFound),
        (b"../asset", 8, std::io::ErrorKind::InvalidInput),
        (b"asset", 9, std::io::ErrorKind::InvalidInput),
    ] {
        assert_eq!(
            runtime.read_file(path, &mut buffer, count).unwrap(),
            Err(expected)
        );
        assert_eq!(&buffer, b"hello\xff\xff\xff");
    }
    assert_eq!(runtime.read_file(b"asset", &mut buffer, 0).unwrap(), Ok(0));
    let effects = runtime.finish().unwrap();
    assert!(
        effects
            .attempts
            .iter()
            .all(|attempt| attempt.provider == FilesystemObservationProvider::Captured)
    );
}

#[test]
fn installed_file_handles_keep_their_backing_and_independent_offsets() {
    use super::super::runtime_directory::BuildDirectory;
    use platform_custody::{bound_directory::BoundDirectory, directory_mappings::DirectoryAccess};
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "streaming-build-files",
        false,
    )
    .unwrap();
    let mut scope = scope(temporary.path(), "session");
    let live = temporary.path().join("live");
    std::fs::create_dir(&live).unwrap();
    std::fs::write(live.join("asset"), b"world").unwrap();
    scope
        .directories
        .insert(
            "/live",
            BuildDirectory::caller(BoundDirectory::bind(&live).unwrap()),
            DirectoryAccess::ReadOnly,
        )
        .unwrap();
    scope
        .directories
        .insert(
            "/package",
            BuildDirectory::captured(scope.captured_source_input.as_ref().unwrap(), b"").unwrap(),
            DirectoryAccess::ReadOnly,
        )
        .unwrap();
    let mut runtime = scope.begin_filesystem_runtime(account()).unwrap();
    assert_eq!(
        runtime.open_file(b"/outside/asset").unwrap(),
        Err(std::io::ErrorKind::PermissionDenied)
    );
    for (path, expected) in [
        (b"asset".as_slice(), b"hello"),
        (b"/package/asset", b"hello"),
        (b"/live/asset", b"world"),
    ] {
        let first_handle = runtime.open_file(path).unwrap().unwrap();
        let second_handle = runtime.open_file(path).unwrap().unwrap();
        if path == b"/live/asset" {
            std::fs::rename(live.join("asset"), live.join("original")).unwrap();
            std::fs::write(live.join("asset"), b"other").unwrap();
        }
        let mut bytes = [0xff; 6];
        assert_eq!(
            runtime.read_handle(first_handle, &mut bytes, 2).unwrap(),
            Ok(2)
        );
        assert_eq!(&bytes[..2], &expected[..2]);
        assert_eq!(
            runtime.read_handle(second_handle, &mut bytes, 6).unwrap(),
            Ok(5)
        );
        assert_eq!(&bytes[..5], expected);
        assert_eq!(
            runtime.read_handle(first_handle, &mut bytes, 6).unwrap(),
            Ok(3)
        );
        assert_eq!(&bytes[..3], &expected[2..]);
        let after = bytes;
        assert_eq!(
            runtime.read_handle(first_handle, &mut bytes, 6).unwrap(),
            Ok(0)
        );
        assert_eq!(bytes, after);
        assert_eq!(runtime.close_handle(first_handle).unwrap(), Ok(()));
        assert_eq!(
            runtime.read_handle(first_handle, &mut bytes, 1).unwrap(),
            Err(BuildFileError::BadDescriptor)
        );
        assert_eq!(
            runtime.close_handle(first_handle).unwrap(),
            Err(BuildFileError::BadDescriptor)
        );
        assert_eq!(runtime.close_handle(second_handle).unwrap(), Ok(()));
    }
    assert_eq!(
        runtime.close_handle(u64::MAX).unwrap(),
        Err(BuildFileError::BadDescriptor)
    );
    let effects = runtime.finish().unwrap();
    assert!(effects.attempts.last().unwrap().authorized_paths.is_empty());
    assert_eq!(effects.attempts.last().unwrap().post_error, 9);
}

#[test]
fn delegated_staging_retains_the_issuing_sponsors_limits() {
    use platform_custody::directory_mappings::DirectoryAccess;
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "successor-directory-budget",
        false,
    )
    .unwrap();
    let mut child = scope(temporary.path(), "child");
    let sponsor = build_consent::filesystem_authority::FilesystemSponsor::create_private(
        temporary.path().join("parent"),
        build_consent::filesystem_authority::FilesystemSponsorLimits {
            maximum_entries: 8,
            maximum_total_logical_bytes: 2,
            maximum_object_extent: 2,
        },
    )
    .unwrap();
    let mut parent = BuildMachineFilesystemScope::for_root(
        &temporary.path().join("source/build.omg"),
        sponsor.session_root().unwrap().join("output"),
        Some(sponsor),
    )
    .with_captured_source_input(child.captured_source_input.clone().unwrap())
    .unwrap();
    parent.establish_filesystem_access().unwrap();
    let parent = parent.begin_filesystem_runtime(account()).unwrap();
    let held = parent
        .runtime_directory(BUILD_OUTPUT_ROOT_IDENTITY, b"", DirectoryAccess::ReadWrite)
        .unwrap();
    child
        .directories
        .insert("/out", held, DirectoryAccess::ReadWrite)
        .unwrap();
    drop(parent);
    let mut runtime = child.begin_filesystem_runtime(account()).unwrap();
    assert_eq!(
        runtime.write_private_file(b"/out/first", b"ok").unwrap(),
        Ok(())
    );
    let mut bytes = [0; 2];
    assert_eq!(
        runtime.read_file(b"/out/first", &mut bytes, 2).unwrap(),
        Ok(2)
    );
    assert_eq!(&bytes, b"ok");
    assert!(runtime.write_private_file(b"/out/second", b"X").is_err());
    assert_eq!(
        std::fs::read(temporary.path().join("parent/output/first")).unwrap(),
        b"ok"
    );
    assert_eq!(
        std::fs::metadata(temporary.path().join("parent/output/second"))
            .unwrap()
            .len(),
        0
    );
}

#[test]
fn private_directories_preserve_captured_entries_and_record_each_creation() {
    use std::io::ErrorKind;
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "filesystem-staging-directories",
        false,
    )
    .unwrap();
    let scope = scope(temp.path(), "session");
    let mut fs = scope.begin_filesystem_runtime(account()).unwrap();
    for (path, result) in [
        (b"asset".as_slice(), Err(ErrorKind::PermissionDenied)),
        (b"link/escape", Err(ErrorKind::PermissionDenied)),
        (b"../sibling", Err(ErrorKind::InvalidInput)),
        (b"unknown/child", Err(ErrorKind::NotFound)),
        (b"generated", Ok(())),
        (b"generated", Ok(())),
        (b"generated/sub", Ok(())),
    ] {
        assert_eq!(fs.create_directory(path).unwrap(), result);
    }
    assert_eq!(
        fs.write_private_file(b"generated/sub/input", b"R").unwrap(),
        Ok(())
    );
    assert_eq!(
        fs.create_directory(b"generated/sub/input").unwrap(),
        Err(ErrorKind::AlreadyExists)
    );
    assert!(scope.build_dir.join("generated/sub/input").is_file());
    assert!(!scope.build_dir.join("unknown").exists());
    let created = fs
        .effects
        .attempts
        .iter()
        .filter(|attempt| {
            attempt.operation_tag == FilesystemHostOperation::CreateDir.operation_tag()
                && attempt.result == FilesystemOperationResult::Scalar(0)
        })
        .count();
    assert_eq!(created, 3);
}

#[test]
fn private_file_writes_preserve_captured_inputs_and_can_read_back_sealed_bytes() {
    use std::io::ErrorKind;
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "filesystem-staging-writes",
        false,
    )
    .unwrap();
    let scope = scope(temp.path(), "session");
    let mut fs = scope.begin_filesystem_runtime(account()).unwrap();
    for (path, result) in [
        (b"asset".as_slice(), ErrorKind::PermissionDenied),
        (b"link", ErrorKind::PermissionDenied),
        (b"link/escape", ErrorKind::PermissionDenied),
        (b"../sibling", ErrorKind::InvalidInput),
        (b"no-directory/entry", ErrorKind::NotFound),
    ] {
        assert_eq!(fs.write_private_file(path, b"wrong").unwrap(), Err(result));
    }
    assert_eq!(
        fs.write_private_file(b"generated.omg", b"code").unwrap(),
        Ok(())
    );
    assert_eq!(
        fs.write_private_file(b"generated.omg", b"replace").unwrap(),
        Err(ErrorKind::AlreadyExists)
    );
    let mut buf = [0; 5];
    assert_eq!(fs.read_file(b"generated.omg", &mut buf, 5).unwrap(), Ok(4));
    assert_eq!(&buf[..4], b"code");
    assert_eq!(fs.write_staged_file(b"asset", b"shadow").unwrap(), Ok(()));
    assert_eq!(fs.read_file(b"asset", &mut buf, 5).unwrap(), Ok(5));
    assert_eq!(&buf, b"hello");
    assert!(fs.finish().is_ok());
}

#[test]
fn snapshot_open_records_why_a_path_cannot_be_read() {
    let temp =
        platform_custody::temporary_directory::TemporaryDirectory::create("snapshot-open", false)
            .unwrap();
    let scope = scope(temp.path(), "session");
    let mut runtime = scope.begin_filesystem_runtime(account()).unwrap();
    for path in [
        b"link".as_slice(),
        b"link/child",
        b"asset/child",
        b"absent/child",
    ] {
        assert_eq!(
            runtime.open(BUILD_SOURCE_ROOT_IDENTITY, path, 0).unwrap(),
            -1
        );
    }
    let effects = runtime.finish().unwrap();
    let errors: Vec<_> = effects
        .attempts
        .iter()
        .map(|attempt| attempt.post_error)
        .collect();
    // A final or intermediate symlink, an intermediate file, and a missing entry.
    assert_eq!(errors, [40, 40, 20, 2]);
}

fn account() -> EvaluationInvocationAccount {
    let limits = build_model::contracts::BuildEvaluationSponsorLimits::new(
        1_000_000, 1_000_000, 1_000_000, 1_000_000, 1_000_000, 1_000_000, 1_000_000, 1_000_000,
    )
    .unwrap();
    let sponsor = build_model::accounting::BuildEvaluationSponsor::new(limits);
    sponsor
        .begin_invocation(sponsor.measurement(), 1_000_000)
        .unwrap()
}

#[test]
fn captured_read_and_output_receipt_preserve_exact_custody() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-filesystem-custody",
        false,
    )
    .unwrap();
    let scope = scope(temporary.path(), "staging")
        .with_required_outputs([b"public/generated.omg".to_vec()])
        .unwrap();
    let mut runtime = scope.begin_filesystem_runtime(account()).unwrap();
    let reader = runtime
        .open(BUILD_SOURCE_ROOT_IDENTITY, b"asset", 0)
        .unwrap();
    let mut bytes = [0; 5];
    assert_eq!(
        runtime
            .read(BUILD_SOURCE_ROOT_IDENTITY, reader, &mut bytes, 5)
            .unwrap(),
        5
    );
    assert_eq!(&bytes, b"hello");
    runtime.close(BUILD_SOURCE_ROOT_IDENTITY, reader).unwrap();
    let obligation = runtime.require(b"public/generated.omg").unwrap();
    assert!(!runtime.can_complete(obligation, b"generated.omg").unwrap());
    let writer = runtime.create(b"generated.omg", 0).unwrap();
    runtime.write(writer, &bytes).unwrap();
    assert!(!runtime.can_complete(obligation, b"generated.omg").unwrap());
    runtime.close(BUILD_OUTPUT_ROOT_IDENTITY, writer).unwrap();
    assert!(runtime.complete_output(obligation, b"other.omg").is_err());
    runtime
        .complete_output(obligation, b"generated.omg")
        .unwrap();
    assert!(
        runtime
            .complete_output(obligation, b"generated.omg")
            .is_err()
    );
    let exported = runtime.create(b"z-export.omg", 0).unwrap();
    runtime.write(exported, b"exported").unwrap();
    runtime.close(BUILD_OUTPUT_ROOT_IDENTITY, exported).unwrap();
    let effects = runtime.finish().unwrap();
    let mut observations = crate::CapturedBuildObservations::new(&scope);
    observations.retain_filesystem_effects(effects).unwrap();
    let summary = observations.settle(true, "build").unwrap();
    assert_eq!(summary.required_output_settlements().len(), 1);
    let completed = crate::build_execution::RetainedBuildOutputs::from_observation(&summary)
        .unwrap()
        .unwrap();
    assert!(completed.files().sealed_entry(b"generated.omg").is_none());
    assert!(matches!(
        completed
            .files()
            .sealed_entry(b"public/generated.omg")
            .unwrap()
            .kind(),
        build_consent::build_output::BuildStagedOutputEntryKind::File {
            bytes: b"hello",
            ..
        }
    ));
    assert!(summary.generated_sources().is_empty());
    let tree = summary.staged_output_tree().unwrap();
    assert!(matches!(
        tree.sealed_entry(b"generated.omg").unwrap().kind(),
        build_consent::build_output::BuildStagedOutputEntryKind::File {
            bytes: b"hello",
            ..
        }
    ));

    assert!(matches!(
        tree.sealed_entry(b"z-export.omg").unwrap().kind(),
        build_consent::build_output::BuildStagedOutputEntryKind::File {
            bytes: b"exported",
            ..
        }
    ));
}

#[test]
fn an_invocation_required_name_needs_a_completed_obligation() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "required-name-without-completion",
        false,
    )
    .unwrap();
    let scope = scope(temporary.path(), "staging")
        .with_required_outputs([b"artifact".to_vec()])
        .unwrap();
    let mut runtime = scope.begin_filesystem_runtime(account()).unwrap();
    runtime
        .write_private_file(b"artifact", b"staged but unclaimed")
        .unwrap()
        .unwrap();
    let mut observations = crate::CapturedBuildObservations::new(&scope);
    observations
        .retain_filesystem_effects(runtime.finish().unwrap())
        .unwrap();
    let errors = observations.settle(true, "build").unwrap_err();
    assert!(errors.iter().any(|error| {
        error.refusal_kind
            == Some(diagnostics::RefusalKind::Build(
                diagnostics::BuildRefusalKind::FilesystemScopeInvalid,
            ))
    }));
}

#[test]
fn denied_source_write_is_recorded_and_effects_cannot_change_scope() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-filesystem-scope",
        false,
    )
    .unwrap();
    let first = scope(temporary.path(), "first");
    let second = scope(temporary.path(), "second");
    let mut runtime = first.begin_filesystem_runtime(account()).unwrap();
    assert_eq!(
        runtime
            .open(BUILD_SOURCE_ROOT_IDENTITY, b"asset", 1)
            .unwrap(),
        -1
    );
    let effects = runtime.finish().unwrap();
    assert!(effects.attempts[0].authorized_paths.is_empty());
    assert_eq!(effects.attempts[0].grant_refusals.len(), 1);
    assert_eq!(effects.attempts[0].post_error, 13);
    assert!(
        crate::CapturedBuildObservations::new(&second)
            .retain_filesystem_effects(effects)
            .is_err()
    );
}
