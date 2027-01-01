// Cargo build script for `language-core`: hashes the pinned bundled `core`
// source files at compile time and emits `$OUT_DIR/core_revisions.rs` so saved
// programs can verify toolchain-owned declaration revisions without needing the
// original `.omg` files on disk.

use std::fmt::Write;
use std::path::Path;

use source_provenance::toolchain_owned_identity_digest;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Saved programs carry these owners past the point where source files are available.
    let core = Path::new("../../../../../source/library/core");
    let mut constants = String::new();
    // @Volatile: keep this list in sync with `BundledFile::core_revision_digest`
    // in `src/catalogs/bundled_files.rs`; a missing entry fails to compile, while
    // an extra entry is silently unused.
    for (name, components) in [
        ("ACTIVATION", &["concurrency", "activation.omg"][..]),
        ("ALPHA_PRIMITIVES", &["alpha_primitives.omg"]),
        ("BACKING", &["memory", "backing.omg"]),
        ("EACH", &["memory", "each.omg"]),
        (
            "FILESYSTEM_AUTHORITY",
            &["authority", "filesystem_authority.omg"],
        ),
        ("FLOAT_OPERATIONS", &["float", "float_operations.omg"]),
        ("LAYOUT", &["memory", "layout.omg"]),
        (
            "NATIVE_EXECUTION_AUTHORITY",
            &["authority", "native_execution_authority.omg"],
        ),
        ("NETWORK_AUTHORITY", &["authority", "network_authority.omg"]),
        ("NUMERIC_POLICY", &["numeric", "numeric_policy.omg"]),
        (
            "PRESENTATION_AUTHORITY",
            &["authority", "presentation_authority.omg"],
        ),
        ("PROCESS_AUTHORITY", &["authority", "process_authority.omg"]),
        ("PROCESS_EXIT", &["process", "process_exit.omg"]),
        (
            "PROCESS_EXIT_NATIVE",
            &["process", "process_exit_native.omg"],
        ),
        ("PROGRAM_IMAGE", &["process", "program_image.omg"]),
        ("PROGRAM_LAUNCH", &["process", "program_launch.omg"]),
        ("PROVIDER", &["types", "provider.omg"]),
        ("REGION", &["memory", "region.omg"]),
        ("REPLY", &["concurrency", "reply.omg"]),
        ("RESIDENT", &["memory", "resident.omg"]),
        ("SECRET", &["secret.omg"]),
        ("SYNCHRONIZATION", &["concurrency", "synchronization.omg"]),
        ("TASK", &["concurrency", "task.omg"]),
        ("TIME_AUTHORITY", &["authority", "time_authority.omg"]),
        (
            "UEFI_HANDOFF_TERMINATION",
            &["process", "uefi_handoff_termination.omg"],
        ),
        ("UNSAFE", &["memory", "unsafe.omg"]),
        ("WAIT_WAKE", &["concurrency", "wait_wake.omg"]),
        ("WASM_PRIMITIVES", &["wasm_primitives.omg"]),
    ] {
        let mut path = core.to_path_buf();
        for component in components {
            path.push(component);
        }
        println!("cargo:rerun-if-changed={}", path.display());
        let source = std::fs::read(path)?;
        let relative = components
            .iter()
            .map(|component| (*component).to_owned())
            .collect();
        let revision = toolchain_owned_identity_digest("core", relative, &source)?;
        writeln!(constants, "pub const {name}: [u8; 32] = {revision:?};")?;
    }
    let output = std::env::var_os("OUT_DIR").expect("Cargo provides OUT_DIR");
    std::fs::write(Path::new(&output).join("core_revisions.rs"), constants)?;

    let compiler_library = Path::new("../../../../../source/library/compiler");
    let mut compiler_constants = String::new();
    // @Volatile: keep this list in sync with `CompilerLibraryFile::revision_digest`
    // in `src/catalogs/bundled_files.rs`.
    for (name, filename) in [
        ("CHI", "chi.omg"),
        ("PSI", "psi.omg"),
        ("COMPILER", "compiler.omg"),
    ] {
        let path = compiler_library.join(filename);
        println!("cargo:rerun-if-changed={}", path.display());
        let source = std::fs::read(path)?;
        let revision =
            toolchain_owned_identity_digest("compiler", vec![filename.to_owned()], &source)?;
        writeln!(
            compiler_constants,
            "pub const {name}: [u8; 32] = {revision:?};"
        )?;
    }
    std::fs::write(
        Path::new(&output).join("compiler_revisions.rs"),
        compiler_constants,
    )?;
    Ok(())
}
