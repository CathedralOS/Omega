// Pins the embedded bundled core library files against the canonical
// `core_revision` identity digests recorded in `language_core`.

use bundled_declarations::bytes;
use language_core::bundled_files::{BundledFile, core_revision};

#[test]
fn saved_program_owners_match_the_producers_canonical_revisions() {
    for (file, components, expected) in [
        (
            BundledFile::CoreExtent,
            &["memory", "extent.omg"][..],
            core_revision::EXTENT,
        ),
        (
            BundledFile::CoreLayout,
            &["memory", "layout.omg"],
            core_revision::LAYOUT,
        ),
        (
            BundledFile::CoreNumericPolicy,
            &["numeric", "numeric_policy.omg"],
            core_revision::NUMERIC_POLICY,
        ),
        (
            BundledFile::CoreProgramImage,
            &["process", "program_image.omg"],
            core_revision::PROGRAM_IMAGE,
        ),
        (
            BundledFile::CoreFilesystemAuthority,
            &["authority", "filesystem_authority.omg"],
            core_revision::FILESYSTEM_AUTHORITY,
        ),
        (
            BundledFile::CoreNetworkAuthority,
            &["authority", "network_authority.omg"],
            core_revision::NETWORK_AUTHORITY,
        ),
        (
            BundledFile::CoreFloatOperations,
            &["float", "float_operations.omg"],
            core_revision::FLOAT_OPERATIONS,
        ),
        (
            BundledFile::CoreProcessAuthority,
            &["authority", "process_authority.omg"],
            core_revision::PROCESS_AUTHORITY,
        ),
        (
            BundledFile::CoreProcessExitNative,
            &["process", "process_exit_native.omg"],
            core_revision::PROCESS_EXIT_NATIVE,
        ),
        (
            BundledFile::CoreProcessExit,
            &["process", "process_exit.omg"],
            core_revision::PROCESS_EXIT,
        ),
        (
            BundledFile::CoreUefiHandoffTermination,
            &["process", "uefi_handoff_termination.omg"],
            core_revision::UEFI_HANDOFF_TERMINATION,
        ),
        (
            BundledFile::CoreWaitWake,
            &["concurrency", "wait_wake.omg"],
            core_revision::WAIT_WAKE,
        ),
        (
            BundledFile::CoreWasmPrimitives,
            &["wasm_primitives.omg"],
            core_revision::WASM_PRIMITIVES,
        ),
    ] {
        let relative: Vec<String> = components
            .iter()
            .map(|component| (*component).to_owned())
            .collect();
        let actual =
            source_provenance::toolchain_owned_identity_digest("core", relative, bytes(file))
                .unwrap();
        assert_eq!(actual, expected, "{components:?}");
    }
}
