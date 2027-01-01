// Pins the embedded bundled core library files against the canonical
// `core_revision` identity digests recorded in `language_core`.

use bundled_declarations::{bytes, recognize_core_file};
use language_core::bundled_files::{BundledFile, core_revision};
use language_core::cpu_features::{Aarch64TargetFeature, X86TargetFeature};

#[test]
fn installed_hardware_declarations_match_library_bytes_and_feature_order() {
    let installed = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/source-to-chi/representations/source-files/bundled-declarations/hardware.omg"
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

        check_provider(installed, provider, file);
    }
}

#[test]
fn boundary_primitive_sources_match_the_authenticated_library() {
    let declarations = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/source-to-chi/representations/source-files/bundled-declarations/bundled_declarations.omg"
    ));
    for (file, provider) in [
        (BundledFile::CoreProcessExit, "process_exit_bytes"),
        (
            BundledFile::CoreProcessExitNative,
            "process_exit_native_bytes",
        ),
        (BundledFile::CoreProcessAuthority, "process_authority_bytes"),
        (BundledFile::CoreAlphaPrimitives, "alpha_primitives_bytes"),
    ] {
        check_provider(declarations, provider, file);
    }
}

// Each provider returns the complete source as one escaped literal.
fn check_provider(declarations: &str, provider: &str, file: BundledFile) {
    check_source_literal(
        declarations,
        provider,
        std::str::from_utf8(bytes(file)).unwrap(),
    );
}

#[test]
fn installed_wire_and_crypto_sources_match_the_library() {
    macro_rules! check_source {
        ($page:literal, $provider:literal, $path:literal) => {
            check_source_literal(
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/",
                    $page
                )),
                $provider,
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $path
                )),
            )
        };
    }
    check_source!(
        "installed_blake3.omg",
        "blake3_bytes",
        "cryptography/blake3.omg"
    );
    check_source!(
        "installed_wire_and_crypto.omg",
        "compact_binary_bytes",
        "wire/compact_binary.omg"
    );
    check_source!(
        "installed_wire_and_crypto.omg",
        "wire_bytes",
        "wire/wire.omg"
    );
    check_source!(
        "installed_wire_and_crypto.omg",
        "sha256_bytes",
        "cryptography/sha256.omg"
    );
    check_source!(
        "installed_wire_and_crypto.omg",
        "siphash_bytes",
        "cryptography/siphash.omg"
    );
}

fn check_source_literal(declarations: &str, provider: &str, library: &str) {
    let (_, body) = declarations
        .split_once(&format!("public machine {provider}("))
        .unwrap();
    let literal = body
        .lines()
        .map(str::trim)
        .find(|line| line.starts_with('"'))
        .unwrap();
    assert!(
        literal == format!("{library:?}"),
        "installed {provider} differs from its library source"
    );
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
            BundledFile::CoreEach,
            &["memory", "each.omg"][..],
            core_revision::EACH,
        ),
        (
            BundledFile::CoreRegion,
            &["memory", "region.omg"][..],
            core_revision::REGION,
        ),
        (
            BundledFile::CoreResident,
            &["memory", "resident.omg"][..],
            core_revision::RESIDENT,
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
            BundledFile::CoreProvider,
            &["types", "provider.omg"],
            core_revision::PROVIDER,
        ),
        (
            BundledFile::CoreFilesystemAuthority,
            &["authority", "filesystem_authority.omg"],
            core_revision::FILESYSTEM_AUTHORITY,
        ),
        (
            BundledFile::CoreNativeExecutionAuthority,
            &["authority", "native_execution_authority.omg"],
            core_revision::NATIVE_EXECUTION_AUTHORITY,
        ),
        (
            BundledFile::CoreNetworkAuthority,
            &["authority", "network_authority.omg"],
            core_revision::NETWORK_AUTHORITY,
        ),
        (
            BundledFile::CorePresentationAuthority,
            &["authority", "presentation_authority.omg"],
            core_revision::PRESENTATION_AUTHORITY,
        ),
        (
            BundledFile::CoreTimeAuthority,
            &["authority", "time_authority.omg"],
            core_revision::TIME_AUTHORITY,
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
            BundledFile::CoreTask,
            &["concurrency", "task.omg"],
            core_revision::TASK,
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
    check_installed_sources(
        installed,
        &[BundledFile::CoreNumericPolicy, BundledFile::CoreInteger],
    );
}

fn check_installed_sources(installed: &str, files: &[BundledFile]) {
    let (paths, sources) = installed.split_once("public machine source(").unwrap();
    for &file in files {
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
        let relative = std::path::Path::new(path);
        assert_eq!(
            recognize_core_file(relative, library.as_bytes()),
            Some(file)
        );
        let mut changed = library.as_bytes().to_vec();
        changed[0] ^= 1;
        assert_eq!(recognize_core_file(relative, &changed), None, "{path}");
    }
}

#[test]
fn foundation_import_digests_match_the_authenticated_library() {
    let foundation = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/source-to-chi/driver/source_batch/imports/foundation_import.omg"
    ));
    for (variant, file) in [
        ("BF_CORE_LAYOUT", BundledFile::CoreLayout),
        ("BF_CORE_UNSAFE", BundledFile::CoreUnsafe),
        ("BF_CORE_REFLECT", BundledFile::CoreReflect),
        ("BF_CORE_EXTERNAL_BINDING", BundledFile::CoreExternalBinding),
        ("BF_CORE_MEASURE", BundledFile::CoreMeasure),
        ("BF_CORE_NAT", BundledFile::CoreNat),
        ("BF_CORE_INTEGER", BundledFile::CoreInteger),
        ("BF_CORE_NUMERIC_POLICY", BundledFile::CoreNumericPolicy),
        ("BF_CORE_RESIDENT", BundledFile::CoreResident),
    ] {
        let marker = format!("|core_files|::{variant} -> {{");
        let (_, section) = foundation
            .split_once(&marker)
            .unwrap_or_else(|| panic!("missing {variant} in foundation_import.omg"));
        let (_, after_digest) = section
            .split_once("let digest: [u8; 32] = [")
            .unwrap_or_else(|| panic!("missing digest array for {variant}"));
        let (digest_body, after_array) = after_digest
            .split_once("];")
            .unwrap_or_else(|| panic!("unterminated digest array for {variant}"));
        let parsed_digest: Vec<u8> = digest_body
            .split(',')
            .map(str::trim)
            .filter(|entry| !entry.is_empty())
            .map(|entry| {
                entry
                    .strip_suffix("u8")
                    .unwrap_or_else(|| panic!("expected u8 suffix for {variant}: {entry}"))
                    .parse::<u8>()
                    .unwrap_or_else(|error| panic!("bad digest byte for {variant}: {error}"))
            })
            .collect();
        let (_, after_call) = after_array
            .split_once("recognize_core_file_by_digest(@mutable enc, relative, source, ")
            .unwrap_or_else(|| panic!("missing recognize_core_file_by_digest call for {variant}"));
        let (len_text, _) = after_call
            .split_once(',')
            .unwrap_or_else(|| panic!("missing length argument for {variant}"));
        let expected_len: usize = len_text.trim().parse().expect("valid byte length");

        let library = bytes(file);
        let expected_digest = source_provenance::source_content_digest(library);
        assert_eq!(expected_len, library.len(), "{variant} byte length drifted");
        assert_eq!(
            parsed_digest.as_slice(),
            expected_digest.as_slice(),
            "{variant} source_content_digest drifted"
        );
    }
}

#[test]
fn installed_library_core_sources_match_the_authenticated_library() {
    let installed = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_library.omg"
    ));
    check_installed_sources(
        installed,
        &[
            BundledFile::CoreFilesystemAuthority,
            BundledFile::CoreNetworkAuthority,
            BundledFile::CoreProcessAuthority,
            BundledFile::CoreUnsafe,
            BundledFile::CoreExternalBinding,
            BundledFile::CoreProcessExit,
            BundledFile::CoreProcessExitNative,
            BundledFile::CoreProgramImage,
            BundledFile::CoreUefiHandoffTermination,
            BundledFile::CoreFloatOperations,
            BundledFile::CoreWaitWake,
            BundledFile::CoreWasmPrimitives,
        ],
    );
}

#[test]
fn installed_memory_core_sources_match_the_authenticated_library() {
    let installed_lib = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_core.omg"
    ));
    let installed_mem = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_memory.omg"
    ));
    let (paths, sources) = installed_lib.split_once("public machine source(").unwrap();
    for (file, helper) in [
        (BundledFile::CoreBacking, "backing_bytes"),
        (BundledFile::CoreEach, "each_bytes"),
        (BundledFile::CoreRegion, "region_bytes"),
        (BundledFile::CoreResident, "resident_bytes"),
    ] {
        let path = file.core_relative_path();
        let suffix = format!(" -> \"language/core/{path}\",");
        let slot = paths
            .lines()
            .find_map(|line| line.trim().strip_suffix(&suffix))
            .unwrap_or_else(|| panic!("missing installed path for {path}"));
        let dispatch = format!("{slot} -> |installed_memory|::{helper}(),");
        assert!(
            sources.lines().any(|line| line.trim() == dispatch),
            "missing dispatch for {path}: {dispatch}"
        );
        let signature = format!("public machine {helper}(");
        let mut lines = installed_mem.lines().map(str::trim);
        assert!(
            lines.any(|line| line == signature),
            "missing helper {helper} for {path}"
        );
        assert_eq!(lines.next(), Some(") -> @[u8] {"));
        let library = std::str::from_utf8(bytes(file)).unwrap();
        assert_eq!(
            lines.next(),
            Some(format!("{library:?}").as_str()),
            "installed {path} differs from its library source"
        );
        let relative = std::path::Path::new(path);
        assert_eq!(
            recognize_core_file(relative, library.as_bytes()),
            Some(file)
        );
        let mut changed = library.as_bytes().to_vec();
        changed[0] ^= 1;
        assert_eq!(recognize_core_file(relative, &changed), None, "{path}");
    }
}

#[test]
fn installed_compiler_library_sources_match_the_authenticated_library() {
    use language_core::bundled_files::CompilerLibraryFile;

    let installed = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_compiler.omg"
    ));
    for (file, provider) in [
        (CompilerLibraryFile::Chi, "chi_bytes"),
        (CompilerLibraryFile::Psi, "psi_bytes"),
        (CompilerLibraryFile::Compiler, "compiler_bytes"),
    ] {
        let library = std::str::from_utf8(bundled_declarations::compiler_library_bytes(file))
            .expect("valid UTF-8 compiler library");
        check_source_literal(installed, provider, library);
    }
}
