use std::fmt::Write;
use std::path::Path;

use source_provenance::toolchain_owned_identity_digest;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Saved programs carry these owners past the point where source files are available.
    let core = Path::new("../../../../../source/library/core");
    let mut constants = String::new();
    for (name, components) in [
        ("ACTIVATION", &["activation.omg"][..]),
        ("EXTENT", &["extent.omg"]),
        ("FILESYSTEM_AUTHORITY", &["filesystem_authority.omg"]),
        ("FLOAT_OPERATIONS", &["float_operations.omg"]),
        ("LAYOUT", &["layout.omg"]),
        ("NUMERIC_POLICY", &["numeric_policy", "numeric_policy.omg"]),
        ("PROCESS_AUTHORITY", &["process_authority.omg"]),
        ("PROCESS_EXIT", &["process_exit.omg"]),
        ("PROCESS_EXIT_NATIVE", &["process_exit_native.omg"]),
        ("PROGRAM_IMAGE", &["program_image.omg"]),
        ("PROGRAM_LAUNCH", &["program_launch.omg"]),
        ("REPLY", &["reply.omg"]),
        (
            "UEFI_HANDOFF_TERMINATION",
            &["uefi_handoff_termination.omg"],
        ),
        ("UNSAFE", &["unsafe.omg"]),
        ("WAIT_WAKE", &["wait_wake.omg"]),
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
    Ok(())
}
