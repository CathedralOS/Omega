//! Exact library bytes used to recognize declarations after source admission
//! establishes toolchain ownership.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We embed the exact bytes of every bundled `source/library/` file at compile
// time via `language_core::bundled_library_files!` alongside the five Build
// companion files in `build_companion_bytes`. `recognize_core_file` checks
// both package-relative path and byte-for-byte equality; `core_vocabulary` and
// `sealed_intrinsics` layer declaration-level classification on top.

// Scope boundary: matching bytes here does not establish toolchain custody on
// its own. Callers must first verify toolchain origin and confirm the file is
// outside any admitted user package graph before granting core or intrinsic
// meaning to a match.

// Provenance: canonical identity digests for the embedded core files are
// pinned against `language_core::bundled_files::core_revision` in
// `tests/revisions.rs`.

use language_core::bundled_files::{BuildCompanionFile, BundledFile, CompilerLibraryFile};

pub mod core_vocabulary;
pub mod sealed_intrinsics;

macro_rules! source_bytes {
    ($($variant:ident => $path:literal,)+) => {
        pub const fn bytes(file: BundledFile) -> &'static [u8] {
            match file {
                $(BundledFile::$variant => include_bytes!(concat!(
                    env!("CARGO_MANIFEST_DIR"), "/../../../../../../../source/library/", $path
                )),)+
            }
        }
    };
}
language_core::bundled_library_files!(source_bytes);

/// Recognize an admitted core source by its package-relative path and exact
/// bundled bytes. Callers must first verify toolchain origin and that the file
/// belongs to no admitted package graph.
pub fn recognize_core_file(relative_path: &std::path::Path, source: &[u8]) -> Option<BundledFile> {
    let file = BundledFile::from_core_relative_path(relative_path)?;
    (bytes(file) == source).then_some(file)
}

/// Check both the selected system unit and its complete installed revision.
pub fn system_boundary_file(relative: &std::path::Path, source: &[u8], trait_name: &str) -> bool {
    macro_rules! installed {
        ($path:literal) => {
            relative == std::path::Path::new($path)
                && source
                    == include_bytes!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../../../../../../../source/library/system/",
                        $path
                    ))
        };
    }
    match trait_name {
        "LinuxX64CommandLineIo" => installed!("arguments/platforms/linux/x86_64/arguments.omg"),
        "LinuxArm64CommandLineIo" => installed!("arguments/platforms/linux/arm64/arguments.omg"),
        "MacosArm64CommandLineIo" => installed!("arguments/platforms/darwin/arm64/arguments.omg"),
        "LinuxCpuTopologyIo" => installed!("cpu_topology/platforms/linux/x86_64/cpu_topology.omg"),
        _ => false,
    }
}

#[test]
fn system_entries_require_the_exact_installed_file_and_trait() {
    macro_rules! check {
        ($path:literal, $name:literal) => {{
            let path = std::path::Path::new($path);
            let bytes = include_bytes!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/",
                $path
            ));
            assert!(system_boundary_file(path, bytes, $name));
            assert!(!system_boundary_file(path, bytes, concat!("User", $name)));
            assert!(!system_boundary_file(path, &bytes[1..], $name));
            assert!(!system_boundary_file(
                std::path::Path::new("user.omg"),
                bytes,
                $name
            ));
        }};
    }
    check!(
        "arguments/platforms/linux/x86_64/arguments.omg",
        "LinuxX64CommandLineIo"
    );
    check!(
        "arguments/platforms/linux/arm64/arguments.omg",
        "LinuxArm64CommandLineIo"
    );
    check!(
        "arguments/platforms/darwin/arm64/arguments.omg",
        "MacosArm64CommandLineIo"
    );
    check!(
        "cpu_topology/platforms/linux/x86_64/cpu_topology.omg",
        "LinuxCpuTopologyIo"
    );
}

/// Exact installed bytes of a Build companion file.
pub const fn build_companion_bytes(file: BuildCompanionFile) -> &'static [u8] {
    match file {
        BuildCompanionFile::SandboxStreams => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/sandbox/streams.omg"
        )),
        BuildCompanionFile::BuildProgram => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/build/program.omg"
        )),
        BuildCompanionFile::BuildFilesystem => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/build/filesystem.omg"
        )),
        BuildCompanionFile::SandboxDatagram => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/sandbox/datagram.omg"
        )),
        BuildCompanionFile::SystemFilesystem => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/system/filesystem/filesystem.omg"
        )),
    }
}

/// Exact installed bytes of a toolchain compiler library file (`{omega}/compiler/`).
pub const fn compiler_library_bytes(file: CompilerLibraryFile) -> &'static [u8] {
    match file {
        CompilerLibraryFile::Chi => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/compiler/chi.omg"
        )),
        CompilerLibraryFile::Psi => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/compiler/psi.omg"
        )),
        CompilerLibraryFile::Compiler => include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/compiler/compiler.omg"
        )),
    }
}
