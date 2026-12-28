// Compiles the standalone Linux spawn trampoline (`src/linux_trampoline/main.rs`)
// into `OUT_DIR/bounded-process-trampoline` so `linux_spawn` can embed and
// `posix_spawn` it from a sealed `memfd`.
//
// @Volatile: the output filename `bounded-process-trampoline` must stay in sync
// with the `include_bytes!` path in `src/process_child/linux_spawn.rs`.

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=src/linux_trampoline/main.rs");

    if env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("linux") {
        return;
    }

    println!("cargo:rerun-if-env-changed=RUSTC");
    println!("cargo:rerun-if-env-changed=TARGET");

    let rustc = env::var_os("RUSTC").expect("Cargo must provide RUSTC");
    let target = env::var("TARGET").expect("Cargo must provide TARGET");
    let output_directory =
        PathBuf::from(env::var_os("OUT_DIR").expect("Cargo must provide OUT_DIR"));
    let output = output_directory.join("bounded-process-trampoline");

    let linker_environment = format!(
        "CARGO_TARGET_{}_LINKER",
        target.to_ascii_uppercase().replace('-', "_")
    );
    println!("cargo:rerun-if-env-changed={linker_environment}");

    // Optimize for minimum binary size with no unwind tables or debuginfo so
    // the embedded ELF adds minimal weight to the parent and keeps the
    // trampoline's own resident set around ~2 MiB when measuring child RSS.
    let mut command = Command::new(rustc);
    command
        .arg("--edition")
        .arg("2024")
        .arg("--target")
        .arg(&target)
        .arg("-C")
        .arg("opt-level=z")
        .arg("-C")
        .arg("strip=symbols")
        .arg("-C")
        .arg("panic=abort")
        .arg("-C")
        .arg("debuginfo=0")
        .arg("-o")
        .arg(&output)
        .arg("src/linux_trampoline/main.rs");

    if let Some(linker) = env::var_os(&linker_environment) {
        let mut linker_argument = std::ffi::OsString::from("linker=");
        linker_argument.push(linker);
        command.arg("-C").arg(linker_argument);
    }

    let status = command
        .status()
        .expect("invoke rustc to compile Linux spawn trampoline");
    assert!(
        status.success(),
        "compiling bounded-process Linux spawn trampoline failed with {status}"
    );
}
