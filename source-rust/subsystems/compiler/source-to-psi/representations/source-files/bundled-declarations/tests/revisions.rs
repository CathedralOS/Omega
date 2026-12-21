// Pins the embedded bundled core library files against the canonical
// `core_revision` identity digests recorded in `language_core`.

use bundled_declarations::bytes;
use language_core::bundled_files::{BundledFile, core_revision};
use language_core::cpu_features::{Aarch64TargetFeature, X86TargetFeature};

#[test]
fn installed_hardware_declarations_match_library_bytes_and_feature_order() {
    let installed = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/source-to-psi/representations/source-files/bundled-declarations/hardware.omg"
    ));
    let x86 = X86TargetFeature::ALL.map(X86TargetFeature::source_case);
    let arm = Aarch64TargetFeature::ALL.map(Aarch64TargetFeature::source_case);
    for (file, provider, cases) in [
        (BundledFile::CoreX86_64, "x86_64_bytes", x86.as_slice()),
        (BundledFile::CoreAarch64, "aarch64_bytes", arm.as_slice()),
    ] {
        let library = std::str::from_utf8(bytes(file)).unwrap();
        let declared = library
            .lines()
            .filter_map(|line| line.trim().strip_prefix("case ")?.strip_suffix(';'));
        assert!(
            declared.eq(cases.iter().copied()),
            "{}",
            file.core_relative_path()
        );

        // Each provider returns the complete source as one escaped literal.
        let (_, body) = installed
            .split_once(&format!("public machine {provider}("))
            .unwrap();
        let literal = body
            .lines()
            .map(str::trim)
            .find(|line| line.starts_with('"'))
            .unwrap();
        assert_eq!(
            literal,
            format!("{library:?}"),
            "{}",
            file.core_relative_path()
        );
    }
}

#[test]
fn saved_program_owners_match_the_producers_canonical_revisions() {
    for (file, components, expected) in [
        (
            BundledFile::CoreBacking,
            &["memory", "backing.omg"][..],
            core_revision::BACKING,
        ),
        (
            BundledFile::CoreExtent,
            &["memory", "extent.omg"][..],
            core_revision::EXTENT,
        ),
        (
            BundledFile::CoreRegion,
            &["memory", "region.omg"][..],
            core_revision::REGION,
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

#[test]
fn installed_numeric_sources_match_the_authenticated_library() {
    let installed = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_core.omg"
    ));
    let (paths, sources) = installed.split_once("public machine source(").unwrap();
    for file in [BundledFile::CoreNumericPolicy, BundledFile::CoreInteger] {
        let path = file.core_relative_path();
        let suffix = format!(" -> \"language/core/{path}\",");
        let slot = paths
            .lines()
            .find_map(|line| line.trim().strip_suffix(&suffix))
            .unwrap_or_else(|| panic!("missing installed path for {path}"));
        let arm = format!("{slot} ->");
        let mut lines = sources.lines().map(str::trim);
        assert!(lines.any(|line| line == arm), "missing source for {path}");
        let library = std::str::from_utf8(bytes(file)).unwrap();
        assert!(
            lines
                .next()
                .is_some_and(|line| line == format!("{library:?},")),
            "installed {path} differs from its library source"
        );
    }
}
