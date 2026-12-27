// Build script for the `omega` binary.
//
// We bake `OMEGA_VERSION`, `OMEGA_COMMIT`, and `OMEGA_HOST` into the compiled
// executable at build time so `omega --version`, stage validator rosters, and
// complexity measurement headers can report the exact build identity without
// touching the filesystem or invoking git at runtime. Release builds supply
// `OMEGA_RELEASE_VERSION` and `OMEGA_RELEASE_COMMIT`; local builds fall back
// to `<CARGO_PKG_VERSION>-dev` and `"unrecorded"`. We also watch
// `OMEGA_RELEASE_LIBRARY_SHA256` so release packaging rebuilds when the
// bundled library digest changes.

fn main() {
    // The extended Rust bindings omit both purge option names. Use the header
    // exported by the same libmimalloc-sys that builds the allocator.
    println!("cargo:rerun-if-changed=src/mimalloc_defaults.c");
    cc::Build::new()
        .include(std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers"))
        .file("src/mimalloc_defaults.c")
        .compile("omega_mimalloc_defaults");

    for name in [
        "OMEGA_RELEASE_VERSION",
        "OMEGA_RELEASE_COMMIT",
        "OMEGA_RELEASE_LIBRARY_SHA256",
    ] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    let version = std::env::var("OMEGA_RELEASE_VERSION")
        .unwrap_or_else(|_| format!("{}-dev", std::env::var("CARGO_PKG_VERSION").unwrap()));
    let commit = std::env::var("OMEGA_RELEASE_COMMIT").unwrap_or_else(|_| "unrecorded".to_owned());
    let host = std::env::var("TARGET").unwrap();
    println!("cargo:rustc-env=OMEGA_VERSION={version}");
    println!("cargo:rustc-env=OMEGA_COMMIT={commit}");
    println!("cargo:rustc-env=OMEGA_HOST={host}");
}
