// Shared Omega `build.omg` manifest generators and source rewrites for CLI integration tests.
#![allow(dead_code)]

use std::fmt::Write;

/// All six hosted targets supported by `omega build`.
pub const ALL_HOSTED_TARGETS: &[&str] = &[
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "macos_x86_64",
    "windows_x86_64",
    "windows_arm64",
];

/// The primary Linux x86-64 / ARM64 cross-build pair.
pub const LINUX_PAIR_TARGETS: &[&str] = &["linux_x86_64", "linux_arm64"];

/// All three hosted x86-64 targets.
pub const X86_64_HOSTED_TARGETS: &[&str] = &["linux_x86_64", "macos_x86_64", "windows_x86_64"];

/// Render `Optimizations::enable(...)` statements for `builder_name`.
pub fn optimization_enable_statements(builder_name: &str, optimizations: &[&str]) -> String {
    let mut statements = String::new();
    for optimization_name in optimizations {
        writeln!(
            statements,
            "    Optimizations::enable(@mutable {builder_name}.optimizations, Optimization::{optimization_name});"
        )
        .unwrap();
    }
    statements
}

/// Render `Optimizations::disable(...)` statements for `builder_name`.
pub fn optimization_disable_statements(builder_name: &str, optimizations: &[&str]) -> String {
    let mut statements = String::new();
    for optimization_name in optimizations {
        writeln!(
            statements,
            "    Optimizations::disable(@mutable {builder_name}.optimizations, Optimization::{optimization_name});"
        )
        .unwrap();
    }
    statements
}

/// Keep only the `Build::bind(...)` lines matching `target_name` in an existing manifest.
pub fn filter_manifest_to_target(base_manifest: &str, target_name: &str) -> String {
    base_manifest
        .lines()
        .filter(|line| !line.contains("Build::bind(") || line.contains(target_name))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Insert `statements` immediately before the first `    Build::bind(` line.
pub fn insert_before_first_bind(base_manifest: &str, statements: &str) -> String {
    assert!(
        base_manifest.contains("    Build::bind("),
        "manifest missing `    Build::bind(` anchor:\n{base_manifest}"
    );
    let normalized = if statements.is_empty() || statements.ends_with('\n') {
        statements.to_owned()
    } else {
        format!("{statements}\n")
    };
    base_manifest.replacen(
        "    Build::bind(",
        &format!("{normalized}    Build::bind("),
        1,
    )
}

/// Render a standard `build.omg` manifest binding `entry_machine` on `targets`.
pub fn hosted_application_manifest(
    product_name: &str,
    entry_machine: &str,
    targets: &[&str],
    bundled_dependencies: &[&str],
    enabled_optimizations: &[&str],
    disabled_optimizations: &[&str],
    extra_statements: &str,
) -> String {
    let mut manifest = String::new();
    if !bundled_dependencies.is_empty() {
        writeln!(manifest, "use {{omega}}/build/dependency.omg;").unwrap();
    }
    writeln!(manifest, "use main.omg as app;").unwrap();
    writeln!(manifest).unwrap();
    writeln!(manifest, "machine build(builder: @mutable BuildPlan) {{").unwrap();
    writeln!(
        manifest,
        "    builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};"
    )
    .unwrap();
    for dependency_name in bundled_dependencies {
        writeln!(
            manifest,
            "    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: \"{dependency_name}\" }}));"
        )
        .unwrap();
    }
    manifest.push_str(&optimization_enable_statements(
        "builder",
        enabled_optimizations,
    ));
    manifest.push_str(&optimization_disable_statements(
        "builder",
        disabled_optimizations,
    ));
    if !extra_statements.is_empty() {
        manifest.push_str(extra_statements);
        if !extra_statements.ends_with('\n') {
            manifest.push('\n');
        }
    }
    for target_name in targets {
        writeln!(
            manifest,
            "    Build::bind(builder, {target_name}::ProgramEntry, {entry_machine});"
        )
        .unwrap();
    }
    writeln!(manifest, "}}").unwrap();
    manifest
}

/// Render a `build.omg` manifest with bundled `system` (`StandardInput`, `StandardOutput`,
/// `ProcessExit` services) plus optional extra bundled packages and optimization toggles.
pub fn system_services_application_manifest(
    product_name: &str,
    entry_machine: &str,
    targets: &[&str],
    extra_bundled_dependencies: &[&str],
    enabled_optimizations: &[&str],
    disabled_optimizations: &[&str],
    extra_statements: &str,
) -> String {
    let mut manifest = String::from(
        "use {omega}/build/dependency.omg;\n\
         use {omega}/language/core/process/process_exit.omg;\n\
         use {omega}/language/core/authority/process_authority.omg;\n\
         use main.omg as app;\n\n\
         machine build(builder: @mutable BuildPlan) {\n",
    );
    writeln!(
        manifest,
        "    builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};"
    )
    .unwrap();
    for dependency_name in extra_bundled_dependencies {
        writeln!(
            manifest,
            "    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: \"{dependency_name}\" }}));"
        )
        .unwrap();
    }
    manifest.push_str(
        "    let system_dependency: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n\
         \x20   let services: [BoundaryServiceReference; 3] = [\n\
         \x20       Build::service::<|process_authority|::StandardInput>(builder),\n\
         \x20       Build::service::<|process_authority|::StandardOutput>(builder),\n\
         \x20       Build::service::<|process_exit|::ProcessExit>(builder)\n\
         \x20   ];\n\
         \x20   _ = |dependency|::add(builder, system_dependency, @services[..]);\n",
    );
    manifest.push_str(&optimization_enable_statements(
        "builder",
        enabled_optimizations,
    ));
    manifest.push_str(&optimization_disable_statements(
        "builder",
        disabled_optimizations,
    ));
    if !extra_statements.is_empty() {
        manifest.push_str(extra_statements);
        if !extra_statements.ends_with('\n') {
            manifest.push('\n');
        }
    }
    for target_name in targets {
        writeln!(
            manifest,
            "    Build::bind(builder, {target_name}::ProgramEntry, {entry_machine});"
        )
        .unwrap();
    }
    writeln!(manifest, "}}").unwrap();
    manifest
}

/// Render a `BuildProduct::SharedLibrary` manifest with native export bindings.
pub fn shared_library_manifest(
    library_name: &str,
    extra_uses: &str,
    setup_statements: &str,
    export_statements: &str,
) -> String {
    let mut manifest =
        String::from("use {omega}/language/core/process/external_binding.omg as native;\n");
    if !extra_uses.is_empty() {
        manifest.push_str(extra_uses);
        if !extra_uses.ends_with('\n') {
            manifest.push('\n');
        }
    }
    writeln!(manifest).unwrap();
    writeln!(manifest, "machine build(builder: @mutable BuildPlan) {{").unwrap();
    writeln!(
        manifest,
        "    builder.product = BuildProduct::SharedLibrary {{ name: \"{library_name}\" }};"
    )
    .unwrap();
    if !setup_statements.is_empty() {
        manifest.push_str(setup_statements);
        if !setup_statements.ends_with('\n') {
            manifest.push('\n');
        }
    }
    if !export_statements.is_empty() {
        manifest.push_str(export_statements);
        if !export_statements.ends_with('\n') {
            manifest.push('\n');
        }
    }
    writeln!(manifest, "}}").unwrap();
    manifest
}

/// Render a `BuildProduct::Package` manifest with optional `use` declarations and body statements.
pub fn package_manifest(package_name: &str, extra_uses: &str, extra_statements: &str) -> String {
    let mut manifest = String::new();
    if !extra_uses.is_empty() {
        manifest.push_str(extra_uses);
        if !extra_uses.ends_with('\n') {
            manifest.push('\n');
        }
        manifest.push('\n');
    }
    writeln!(manifest, "machine build(builder: @mutable BuildPlan) {{").unwrap();
    writeln!(
        manifest,
        "    builder.product = BuildProduct::Package {{ name: \"{package_name}\" }};"
    )
    .unwrap();
    if !extra_statements.is_empty() {
        manifest.push_str(extra_statements);
        if !extra_statements.ends_with('\n') {
            manifest.push('\n');
        }
    }
    writeln!(manifest, "}}").unwrap();
    manifest
}

/// Render a `public machine main()` program that transitions to `done()` when `verdict_expression`
/// is true and crashes with `Trap` via `wrong()` otherwise.
pub fn trap_check_program(
    preamble: &str,
    main_signature_suffix: &str,
    body: &str,
    verdict_expression: &str,
) -> String {
    let mut source = String::new();
    if !preamble.is_empty() {
        source.push_str(preamble.trim_matches('\n'));
        source.push_str("\n\n");
    }
    let suffix = main_signature_suffix.trim();
    if suffix.is_empty() {
        writeln!(source, "public machine main() crashes? Trap {{").unwrap();
    } else {
        writeln!(source, "public machine main() crashes? Trap {suffix} {{").unwrap();
    }
    if !body.is_empty() {
        source.push_str(body.trim_matches('\n'));
        source.push('\n');
    }
    writeln!(
        source,
        "    transition {verdict_expression} {{\n        true -> done(),\n        false -> wrong()\n    }}\n    machine done() {{}}\n    machine wrong() crashes Trap {{ crash Trap; }}\n}}"
    )
    .unwrap();
    source
}
