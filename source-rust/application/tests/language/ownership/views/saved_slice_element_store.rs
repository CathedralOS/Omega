// We verify that a saved Psi artifact carrying slice-element stores reopens
// without source, refuses stripped element facts on reload, and relies on the
// compiler rather than the wire reader to reject overlapping loans.

#[path = "../../../support/project.rs"]
mod project;
#[path = "../../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};
use std::process::Output;
use terminal_codec::{CanonicalTerminalArtifact, ClosedTerminalModule, CodecError};
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule};

fn report(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

/// Compile the fixture in one process and keep only the Psi file it saved.
/// The source directory is deleted before anything reads the file back.
fn saved_artifact(scratch: &Path) -> PathBuf {
    save_fixture(scratch, "slice_element_store", "main.omg")
}

fn save_fixture(scratch: &Path, fixture: &str, entry: &str) -> PathBuf {
    let source = scratch.join("source");
    std::fs::create_dir(&source).unwrap();
    let fixture = support::repository_root()
        .join("source-rust/application/tests/fixtures/ownership/run")
        .join(fixture);
    std::fs::copy(fixture.join("main.omg"), source.join("main.omg")).unwrap();
    if entry != "main.omg" {
        std::fs::copy(fixture.join(entry), source.join(entry)).unwrap();
    }
    let saved = scratch.join("saved");
    std::fs::create_dir(&saved).unwrap();
    let artifact = saved.join("rooms.psi");
    let emitted = project::omega(&source, &["--emit-psi", artifact.to_str().unwrap(), entry]);
    assert!(emitted.status.success(), "{}", report(&emitted));
    std::fs::remove_dir_all(&source).unwrap();
    artifact
}

/// The saved `apply_room`, where the tests below remove one fact at a time.
fn apply_room(module: &mut TerminalModule) -> &mut TerminalMachine {
    let identities = &module.identities;
    module
        .machines
        .iter_mut()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| identities.text(declaration.callable))
                .is_some_and(|identity| identity.contains("apply_room"))
        })
        .expect("the saved program keeps apply_room")
}

/// Change one fact in the saved program and read the result back.
fn reopen_with(
    artifact: &Path,
    change: impl FnOnce(&mut TerminalModule),
) -> Result<ClosedTerminalModule, CodecError> {
    let bytes = std::fs::read(artifact).unwrap();
    let saved = CanonicalTerminalArtifact::from_bytes(&bytes).expect("the saved file reopens");
    let mut module = saved.semantic_module().clone();
    change(&mut module);
    let encoded = ClosedTerminalModule::new(module).expect("the changed program still encodes");
    ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes())
}

#[test]
fn a_saved_copy_between_two_slices_reopens_without_its_source() {
    let scratch = TemporaryDirectory::create("saved-slice-element-store", false).unwrap();
    let artifact = saved_artifact(scratch.path());
    let reopened = project::observe(
        artifact.parent().unwrap(),
        &["psi", "inspect", "--artifact", "rooms.psi"],
    );
    assert!(reopened.status.success(), "{}", report(&reopened));
}

#[test]
fn a_record_store_through_a_provider_slice_reopens_without_its_source() {
    let scratch = TemporaryDirectory::create("saved-provider-slice-store", false).unwrap();
    let artifact = save_fixture(scratch.path(), "provider_slice_store", "build.omg");
    let bytes = std::fs::read(artifact).unwrap();
    let reopened = CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("a provider-backed slice element is not an inline local");
    assert!(
        reopened.to_bytes() == bytes,
        "the Psi bytes changed on reload"
    );
}

#[test]
fn the_copied_room_runs_natively_and_in_psi() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/ownership/run/slice_element_store");
    let scratch = TemporaryDirectory::create("slice-element-store-run", false).unwrap();
    std::fs::copy(project.join("main.omg"), scratch.path().join("main.omg")).unwrap();
    for command in ["run", "build"] {
        let ran = project::observe(scratch.path(), &[command, "main.omg"]);
        assert!(ran.status.success(), "{}", report(&ran));
    }
}

/// The copies claim ASCII commands because the source room's exits hold them.
/// A saved file that drops that one parameter fact must be refused where the
/// source slice is formed.
#[test]
fn a_saved_copy_is_refused_when_the_source_room_loses_its_ascii_fact() {
    let scratch = TemporaryDirectory::create("saved-slice-element-store", false).unwrap();
    let artifact = saved_artifact(scratch.path());
    assert!(reopen_with(&artifact, |_| {}).is_ok());
    let refused = reopen_with(&artifact, |module| {
        let room = &mut apply_room(module).contract.structural_parameters[0];
        assert_eq!(room.projected_qualifications.len(), 1);
        room.projected_qualifications.clear();
    });
    let Err(CodecError::MalformedOperationFoundation {
        machine, reason, ..
    }) = refused
    else {
        panic!("{:?}", refused.map(|_| ()));
    };
    assert!(machine.contains("apply_room"), "{machine}");
    assert_eq!(
        reason,
        "view element memberships do not hold for every actual source element"
    );
}

/// The reader cannot tell which exit `out_exits[0] = ...` wrote. It may keep
/// treating every exit of the destination as holding ASCII commands only
/// because each stored exit has to bring that fact with it. A saved file
/// whose first copied exit no longer claims ASCII commands must be refused
/// at the store through the slice element.
#[test]
fn a_saved_copy_is_refused_when_the_stored_exit_loses_its_ascii_fact() {
    let scratch = TemporaryDirectory::create("saved-slice-element-store", false).unwrap();
    let artifact = saved_artifact(scratch.path());
    let refused = reopen_with(&artifact, |module| {
        let copied = apply_room(module)
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find(|operation| matches!(operation.kind, OperationKind::StructuralLeafCopy { .. }))
            .expect("apply_room copies an exit out of the source slice");
        let Some(exit) = copied.result.structural_mut() else {
            panic!("{:?}", copied.result);
        };
        assert_eq!(exit.projected_qualifications.len(), 1);
        exit.projected_qualifications.clear();
    });
    let Err(CodecError::MalformedOperationFoundation {
        machine, reason, ..
    }) = refused
    else {
        panic!("{:?}", refused.map(|_| ()));
    };
    assert!(machine.contains("apply_room"), "{machine}");
    assert_eq!(
        reason,
        "structural field store does not restore the selected memberships"
    );
}

/// The twin fixture borrows the source slice from the destination room, so
/// `out_exits[0] = room_exits[0]` would write storage that `room_exits` still
/// reads. The compiler must refuse it and save nothing: the reader of a saved
/// file checks the facts in it and does not check loans.
#[test]
fn the_compiler_refuses_a_source_slice_that_borrows_the_destination_room() {
    let scratch = TemporaryDirectory::create("slice-element-store-overlap", false).unwrap();
    std::fs::copy(
        support::repository_root()
            .join("source-rust/application/tests/fixtures/borrows/fail/slice_element_store")
            .join("main.omg"),
        scratch.path().join("main.omg"),
    )
    .unwrap();
    let artifact = scratch.path().join("rooms.psi");
    let refused = project::omega(
        scratch.path(),
        &["--emit-psi", artifact.to_str().unwrap(), "main.omg"],
    );
    let refusal = report(&refused);
    assert!(!refused.status.success(), "{refusal}");
    for expected in [
        "the successor would borrow one place as both mutable and read-only",
        "in machine `apply_room` (conflicting loans)",
        "main.omg:9:14",
    ] {
        assert!(refusal.contains(expected), "{refusal}");
    }
    assert!(!artifact.exists(), "{refusal}");
}

/// The compiler's refusal above is the only one. Pointing the saved source
/// slice at the destination room writes the same overlap into the saved
/// program. No fact the reader checks changes, so it reopens the file. This
/// test records that boundary; it does not ask for the overlap to be legal.
#[test]
fn the_reader_reopens_a_saved_copy_whose_source_slice_borrows_the_destination() {
    let scratch = TemporaryDirectory::create("saved-slice-element-store", false).unwrap();
    let artifact = saved_artifact(scratch.path());
    let reopened = reopen_with(&artifact, |module| {
        let machine = apply_room(module);
        let output_room = machine.contract.structural_parameters[1].place;
        let room_exits = machine
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find_map(|operation| match &mut operation.kind {
                OperationKind::EstablishElementView { source, .. } => Some(source),
                _ => None,
            })
            .expect("apply_room forms the shared source slice");
        assert_ne!(room_exits.place, output_room);
        room_exits.place = output_room;
    });
    assert!(reopened.is_ok(), "{:?}", reopened.map(|_| ()));
}

/// Establishing a fixed byte array field in `Ascii` from a literal cast and
/// updating individual bytes with guarded ASCII values in a loop checks cleanly
/// and reopens as a saved Psi artifact.
#[test]
fn fixed_byte_array_ascii_literal_and_loop_write_emit_and_reopen_saved_psi() {
    let scratch = TemporaryDirectory::create("fixed-byte-array-ascii-loop", false).unwrap();
    std::fs::write(
        scratch.path().join("main.omg"),
        r#"use {omega}/language/core/collections/byte_observation.omg as bytes;

domain[u8; 4]::Ascii requires |bytes|::ascii_only(@self [..]);

data Holder {
    storage: [u8; 4] in Ascii;
}

machine fill(
    holder: @mutable Holder,
    index: u64,
    byte: u8
)
    requires index <= 4 && byte < 128
    terminates? {
    transition index < 4 {
        true -> fill_advance(holder, index, byte),
        false -> {}
    }

    machine fill_advance(holder: @mutable Holder, index: u64, byte: u8)
    requires index <= 4 && byte < 128
    terminates?
        requires index < 4 {
            (@mutable holder.storage as - Ascii)[index] = byte;
            fill(holder, index + 1, byte)
        }
}

machine main()
    terminates? {
    mutable holder: Holder = Holder {
        storage: [65u8, 66u8, 67u8, 68u8] as + Ascii
    };
    fill(@mutable holder, 0, 90u8);
    let _first: u8 = (holder.storage as - Ascii)[0];
}
"#,
    )
    .unwrap();
    let artifact = scratch.path().join("fixed_ascii.psi");
    let output = project::omega(
        scratch.path(),
        &["--emit-psi", artifact.to_str().unwrap(), "main.omg"],
    );
    assert!(output.status.success(), "{}", report(&output));
    let reopened = reopen_with(&artifact, |_| {});
    assert!(reopened.is_ok(), "{:?}", reopened.map(|_| ()));
}

/// A valid single-byte ASCII write (`Discharged::Preserved`) must never close
/// an already-open default-domain invariant window left by an earlier invalid write.
#[test]
fn fixed_byte_array_valid_ascii_write_does_not_close_open_window() {
    let scratch = TemporaryDirectory::create("fixed-byte-array-open-window", false).unwrap();
    std::fs::write(
        scratch.path().join("main.omg"),
        r#"use {omega}/language/core/collections/byte_observation.omg as bytes;

domain[u8; 4]::Ascii requires |bytes|::ascii_only(@self [..]);

data Holder {
    storage: [u8; 4] in Ascii;
}

machine corrupt_then_write_valid(
    holder: @mutable Holder
) -> u8 {
    (@mutable holder.storage as - Ascii)[0] = 255u8;
    (@mutable holder.storage as - Ascii)[1] = 65u8;
    (holder.storage as - Ascii)[0]
}
"#,
    )
    .unwrap();
    let output = project::omega(scratch.path(), &["--check", "main.omg"]);
    let text = report(&output);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains("inside an open default-domain invariant window"),
        "{text}"
    );
}

/// Replacing one byte of a plain `Utf8` array (without a sibling `Ascii` domain)
/// with an ASCII byte can break a multi-byte UTF-8 sequence and must be refused.
#[test]
fn fixed_byte_array_utf8_only_refuses_single_byte_ascii_overwrite() {
    let scratch = TemporaryDirectory::create("fixed-byte-array-utf8-only", false).unwrap();
    std::fs::write(
        scratch.path().join("main.omg"),
        r#"use {omega}/language/core/collections/byte_observation.omg as bytes;

domain[u8; 4]::Utf8 requires |bytes|::valid_utf8(@self [..]);

data Holder {
    storage: [u8; 4] in Utf8;
}

machine overwrite_utf8_only(
    holder: @mutable Holder
) -> u8 {
    (@mutable holder.storage as - Utf8)[0] = 65u8;
    (holder.storage as - Utf8)[0]
}
"#,
    )
    .unwrap();
    let output = project::omega(scratch.path(), &["--check", "main.omg"]);
    let text = report(&output);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains("inside an open default-domain invariant window"),
        "{text}"
    );
}

/// A fixed-array literal containing a non-ASCII byte cannot establish `Ascii`.
#[test]
fn fixed_byte_array_non_ascii_literal_cast_is_refused() {
    let scratch = TemporaryDirectory::create("fixed-byte-array-non-ascii-lit", false).unwrap();
    std::fs::write(
        scratch.path().join("main.omg"),
        r#"use {omega}/language/core/collections/byte_observation.omg as bytes;

domain[u8; 4]::Ascii requires |bytes|::ascii_only(@self [..]);

data Holder {
    storage: [u8; 4] in Ascii;
}

machine bad_literal() -> u8 {
    let holder: Holder = Holder {
        storage: [255u8, 0u8, 0u8, 0u8] as + Ascii
    };
    (holder.storage as - Ascii)[0]
}
"#,
    )
    .unwrap();
    let output = project::omega(scratch.path(), &["--check", "main.omg"]);
    let text = report(&output);
    assert!(!output.status.success(), "{text}");
}
