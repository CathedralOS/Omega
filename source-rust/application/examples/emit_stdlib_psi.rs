//! Explicit Format 330 bundled `omega::` stdlib `.psi` emitter.
//!
//! Usage:
//!   mbx run --release -p omega --example emit_stdlib_psi -- <output_dir> [target ...]
//!
//! When no target names are passed, emits for the host target (`TargetProfile::host()`).

use std::path::PathBuf;
use target::TargetProfile;

fn main() {
    let mut args = std::env::args().skip(1);
    let Some(out_dir) = args.next() else {
        eprintln!("usage: emit_stdlib_psi <output_dir> [target ...]");
        std::process::exit(2);
    };
    let output_dir = PathBuf::from(out_dir);
    let mut targets = Vec::new();
    for raw_target in args {
        match TargetProfile::from_canonical_target_name(&raw_target) {
            Ok(profile) => targets.push(profile),
            Err(_) => {
                eprintln!("emit_stdlib_psi: unknown target `{raw_target}`");
                std::process::exit(2);
            }
        }
    }
    if targets.is_empty() {
        targets.push(TargetProfile::host());
    }
    match omega::stdlib_bundle::emit_stdlib_bundle(&output_dir, &targets) {
        Ok(summary) => {
            for (package, path, bytes) in &summary.build_artifacts {
                println!("build\t{package}\t{bytes}\t{}", path.display());
            }
            for (target_name, package, path, bytes) in &summary.product_artifacts {
                println!(
                    "product\t{target_name}\t{package}\t{bytes}\t{}",
                    path.display()
                );
            }
        }
        Err(error) => {
            eprintln!("emit_stdlib_psi: {error}");
            std::process::exit(1);
        }
    }
}
