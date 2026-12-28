// Deterministic build-cache and invalidation torture suite (Axis 20).
//
// Exercises a multi-package project (root application + local path dependency
// `dep` + bundled `system`) across sequential mutations while reusing the same
// `--build-dir` and `OMEGA_CACHE_DIR`:
// 1. Initial clean build + unchanged warm rebuild determinism check.
// 2. Leaf `.omg` file mutation (both dependency leaf and root leaf).
// 3. `const` value mutation in a dependency package.
// 4. `data` struct layout mutation (reordered/added fields changing size/offsets).
// 5. `trait` signature mutation (changed arity and parameter types + conformance).
// 6. `build.omg` profile switch (`--profile alt`) and `build.omg` flag mutation.
// 7. Same-size, timestamp-preserving (`mtime`-restored) byte edits in dependency
//    leaf, root leaf, and dependency `const` files.
//
// After every mutation, the warm cached rebuild into the SAME `--build-dir` and
// `OMEGA_CACHE_DIR` must produce an executable that is byte-for-byte identical
// to a fresh cold build into a brand-new `--build-dir` with an empty
// `OMEGA_CACHE_DIR`, and both executables must emit the exact expected stdout.

#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

struct ObservedBuild {
    executable_path: PathBuf,
    binary_bytes: Vec<u8>,
    stdout: String,
}

fn directory_has_files(directory: &Path) -> bool {
    let Ok(entries) = fs::read_dir(directory) else {
        return false;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_file() {
            return true;
        }
        if path.is_dir() && directory_has_files(&path) {
            return true;
        }
    }
    false
}

fn build_and_observe(
    project_root: &Path,
    build_directory: &Path,
    cache_directory: &Path,
    report_path: &Path,
    extra_arguments: &[&str],
) -> ObservedBuild {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(project_root)
        .env("OMEGA_CACHE_DIR", cache_directory)
        .arg("build")
        .arg("--build-dir")
        .arg(build_directory)
        .arg("--report-file")
        .arg(report_path)
        .args(extra_arguments)
        .arg("build.omg")
        .stdin(Stdio::null());
    let output = command.output().expect("omega build runs");
    assert!(
        output.status.success(),
        "omega build failed (extra_args={extra_arguments:?}):\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report = fs::read_to_string(report_path).expect("build report exists");
    let published = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .unwrap_or_else(|| panic!("missing published executable in build report:\n{report}"));
    let executable_path = if Path::new(published).is_absolute() {
        PathBuf::from(published)
    } else {
        project_root.join(published)
    };
    let binary_bytes = fs::read(&executable_path).unwrap_or_else(|error| {
        panic!(
            "failed to read built executable {}: {error}",
            executable_path.display()
        )
    });
    let execution = Command::new(&executable_path)
        .current_dir(project_root)
        .stdin(Stdio::null())
        .output()
        .expect("built executable runs");
    assert!(
        execution.status.success(),
        "built executable {} exited with {:?}:\nstdout:\n{}\nstderr:\n{}",
        executable_path.display(),
        execution.status,
        String::from_utf8_lossy(&execution.stdout),
        String::from_utf8_lossy(&execution.stderr)
    );
    let stdout = String::from_utf8(execution.stdout)
        .expect("executable stdout is valid UTF-8")
        .replace("\r\n", "\n");
    ObservedBuild {
        executable_path,
        binary_bytes,
        stdout,
    }
}

fn assert_warm_matches_cold(
    stage_label: &str,
    project_root: &Path,
    warm_build_directory: &Path,
    warm_cache_directory: &Path,
    report_scratch: &Path,
    extra_arguments: &[&str],
    expected_stdout: &str,
    previous_stdout: Option<&str>,
) -> ObservedBuild {
    let warm_report = report_scratch.join(format!("warm-{stage_label}.txt"));
    let warm = build_and_observe(
        project_root,
        warm_build_directory,
        warm_cache_directory,
        &warm_report,
        extra_arguments,
    );

    let cold_scratch =
        TemporaryDirectory::create(&format!("inc-cache-cold-{stage_label}"), false).unwrap();
    let cold_build_directory = cold_scratch.path().join("build-out");
    let cold_cache_directory = cold_scratch.path().join("cache");
    fs::create_dir_all(&cold_cache_directory).unwrap();
    let cold_report = cold_scratch.path().join("cold-report.txt");
    let cold = build_and_observe(
        project_root,
        &cold_build_directory,
        &cold_cache_directory,
        &cold_report,
        extra_arguments,
    );

    assert_eq!(
        warm.stdout, expected_stdout,
        "[{stage_label}] warm cached rebuild emitted unexpected stdout"
    );
    assert_eq!(
        cold.stdout, expected_stdout,
        "[{stage_label}] fresh cold build emitted unexpected stdout"
    );
    if let Some(previous) = previous_stdout {
        assert_ne!(
            warm.stdout, previous,
            "[{stage_label}] mutation did not change observed program output"
        );
    }
    assert_eq!(
        warm.binary_bytes.len(),
        cold.binary_bytes.len(),
        "[{stage_label}] warm cached binary length ({}) differs from cold binary length ({}) (warm={}, cold={})",
        warm.binary_bytes.len(),
        cold.binary_bytes.len(),
        warm.executable_path.display(),
        cold.executable_path.display()
    );
    assert_eq!(
        warm.binary_bytes,
        cold.binary_bytes,
        "[{stage_label}] warm cached binary bytes differ from fresh cold build (first diff offset: {:?})",
        warm.binary_bytes
            .iter()
            .zip(cold.binary_bytes.iter())
            .position(|(left, right)| left != right)
    );
    warm
}

/// Replaces `expected_old` with an equal-length `replacement` in `path` and
/// restores the file's original modification timestamp (`mtime`) so any cache
/// relying on `(file_size, mtime)` instead of content hashes would serve stale
/// artifacts.
fn write_same_size_preserving_mtime(path: &Path, expected_old: &str, replacement: &str) {
    assert_eq!(
        expected_old.len(),
        replacement.len(),
        "same-size edit requires equal-length strings ({expected_old:?} vs {replacement:?})"
    );
    let original_metadata = fs::metadata(path).expect("stat source file before edit");
    let original_length = original_metadata.len();
    let original_mtime = original_metadata
        .modified()
        .expect("read original mtime before edit");
    let original_text = fs::read_to_string(path).expect("read source file before edit");
    assert!(
        original_text.contains(expected_old),
        "expected {:?} in {}",
        expected_old,
        path.display()
    );
    let updated_text = original_text.replacen(expected_old, replacement, 1);
    assert_eq!(updated_text.len(), original_text.len());
    fs::write(path, updated_text.as_bytes()).expect("write same-size replacement");
    let file = OpenOptions::new()
        .write(true)
        .open(path)
        .expect("reopen edited file to restore mtime");
    file.set_modified(original_mtime)
        .expect("restore original mtime");
    drop(file);

    let after_metadata = fs::metadata(path).expect("stat source file after edit");
    assert_eq!(
        after_metadata.len(),
        original_length,
        "same-size edit changed file length for {}",
        path.display()
    );
    assert_eq!(
        after_metadata.modified().expect("read restored mtime"),
        original_mtime,
        "mtime restoration did not preserve timestamp for {}",
        path.display()
    );
}

fn render_build_omg(host_target: &str, default_uses_alt: bool) -> String {
    let default_entry = if default_uses_alt {
        "|app|::entry_alt"
    } else {
        "|app|::entry_default"
    };
    format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine register_dependencies(builder: @mutable BuildPlan) {{
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let system_reach: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    let dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    _ = Build::dependency(builder, dep);
}}

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "inc_cache_app" }};
    register_dependencies(builder);
    Build::bind(builder, {host_target}::ProgramEntry, {default_entry});
}}

machine build_profile_alt(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "inc_cache_app" }};
    register_dependencies(builder);
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry_alt);
}}
"#
    )
}

fn render_main_omg(uses_v2_layout: bool, uses_v2_trait: bool) -> String {
    let packet_expression = if uses_v2_layout {
        "|layout|::make_packet(7u8, 0x0001_0000_0000u64, 0x0005u32, 0x0003u32)"
    } else {
        "|layout|::make_packet(0x0003u32, 0x0005u32)"
    };
    let trait_expression = if uses_v2_trait {
        "root_transform(leaf_val, 0x0040u32, true)"
    } else {
        "root_transform(leaf_val)"
    };
    let root_transform_declaration = if uses_v2_trait {
        r#"machine root_transform(value: u32, bias: u32, extra: bool8) -> u32 satisfies |traits|::Transformer::apply reaches none {
    |dep_main|::apply_transform(value, bias, extra)
}"#
    } else {
        r#"machine root_transform(value: u32) -> u32 satisfies |traits|::Transformer::apply reaches none {
    |dep_main|::apply_transform(value)
}"#
    };
    format!(
        r#"use leaf.omg as root_leaf;
use {{dep}}/main.omg as dep_main;
use {{dep}}/constants.omg as constants;
use {{dep}}/layout.omg as layout;
use {{dep}}/traits.omg as traits;
use {{system}}/console/console.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/process/process_exit.omg;

{root_transform_declaration}

machine hex_digit(nibble: u32) -> u8 reaches none {{
    transition nibble {{
        0u32 -> 48u8,
        1u32 -> 49u8,
        2u32 -> 50u8,
        3u32 -> 51u8,
        4u32 -> 52u8,
        5u32 -> 53u8,
        6u32 -> 54u8,
        7u32 -> 55u8,
        8u32 -> 56u8,
        9u32 -> 57u8,
        10u32 -> 97u8,
        11u32 -> 98u8,
        12u32 -> 99u8,
        13u32 -> 100u8,
        14u32 -> 101u8,
        _ -> 102u8
    }}
}}

machine write_hex_line(prefix: u8, value: u32) reaches |process_authority|::StandardOutput {{
    let line: [u8; 10] = [
        prefix,
        58u8,
        hex_digit((value >> 28u32) & 15u32),
        hex_digit((value >> 24u32) & 15u32),
        hex_digit((value >> 20u32) & 15u32),
        hex_digit((value >> 16u32) & 15u32),
        hex_digit((value >> 12u32) & 15u32),
        hex_digit((value >> 8u32) & 15u32),
        hex_digit((value >> 4u32) & 15u32),
        hex_digit(value & 15u32)
    ];
    |console|::Console::write_line(@line[..]);
}}

machine run_report(profile_tag: u32) reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    let leaf_val: u32 = |dep_main|::dep_leaf_value() +% |root_leaf|::root_leaf_value();
    let const_val: u32 = |constants|::BASE_CONST +% |dep_main|::dep_const_value();
    let packet: |layout|::Packet = {packet_expression};
    let layout_val: u32 = |layout|::checksum(@packet);
    let trait_val: u32 = {trait_expression};
    write_hex_line(76u8, leaf_val);
    write_hex_line(67u8, const_val);
    write_hex_line(83u8, layout_val);
    write_hex_line(84u8, trait_val);
    write_hex_line(80u8, profile_tag);
    |process_exit|::ProcessExit::exit_process(0);
}}

public machine entry_default() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    run_report(0x0000_0001u32);
}}

public machine entry_alt() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    run_report(0x0000_00a1u32);
}}
"#
    )
}

fn render_dep_main_omg(uses_v2_trait: bool) -> &'static str {
    if uses_v2_trait {
        r#"use leaf.omg as leaf;
use constants.omg as constants;
use traits.omg as traits;

public machine dep_leaf_value() -> u32 reaches none {
    |leaf|::leaf_value()
}

public machine dep_const_value() -> u32 reaches none {
    |constants|::BASE_CONST +% 0x0010u32
}

public machine apply_transform(value: u32, bias: u32, extra: bool8) -> u32 satisfies |traits|::Transformer::apply reaches none {
    transition extra {
        true -> value +% bias +% 0x0200u32,
        false -> value +% bias
    }
}
"#
    } else {
        r#"use leaf.omg as leaf;
use constants.omg as constants;
use traits.omg as traits;

public machine dep_leaf_value() -> u32 reaches none {
    |leaf|::leaf_value()
}

public machine dep_const_value() -> u32 reaches none {
    |constants|::BASE_CONST +% 0x0010u32
}

public machine apply_transform(value: u32) -> u32 satisfies |traits|::Transformer::apply reaches none {
    value +% 0x0100u32
}
"#
    }
}

fn format_expected_stdout(
    leaf_value: u32,
    const_value: u32,
    layout_value: u32,
    trait_value: u32,
    profile_tag: u32,
) -> String {
    format!(
        "L:{leaf_value:08x}\nC:{const_value:08x}\nS:{layout_value:08x}\nT:{trait_value:08x}\nP:{profile_tag:08x}\n"
    )
}

#[test]
fn multi_package_warm_cache_invalidation_matches_cold_build_byte_for_byte() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host.target_name();

    let dependency_build_omg = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "dep" };
}
"#;
    let dependency_leaf_v1 =
        "public machine leaf_value() -> u32 reaches none {\n    0x1111u32\n}\n";
    let root_leaf_v1 = "public machine root_leaf_value() -> u32 reaches none {\n    0x0001u32\n}\n";
    let dependency_constants_v1 = "public const BASE_CONST: u32 = 0x2222u32;\n";
    let dependency_layout_v1 = r#"public data Packet {
    first: u32;
    second: u32;
}

public machine make_packet(first: u32, second: u32) -> Packet reaches none {
    Packet { first: first, second: second }
}

public machine checksum(packet: @Packet) -> u32 reaches none {
    (packet.first *% 256u32) +% packet.second
}
"#;
    let dependency_traits_v1 = r#"public trait Transformer {
    machine apply(value: u32) -> u32 reaches none;
}
"#;

    let build_v1 = render_build_omg(host_target, false);
    let main_v1 = render_main_omg(false, false);

    let project_scratch = project::stage(
        "inc-cache-torture-project",
        &[
            ("build.omg", &build_v1),
            ("main.omg", &main_v1),
            ("leaf.omg", root_leaf_v1),
            ("dep/build.omg", dependency_build_omg),
            ("dep/main.omg", render_dep_main_omg(false)),
            ("dep/leaf.omg", dependency_leaf_v1),
            ("dep/constants.omg", dependency_constants_v1),
            ("dep/layout.omg", dependency_layout_v1),
            ("dep/traits.omg", dependency_traits_v1),
        ],
    );
    let root = project_scratch.path();

    let warm_scratch = TemporaryDirectory::create("inc-cache-warm-state", false).unwrap();
    let warm_build_directory = warm_scratch.path().join("build-out");
    let warm_cache_directory = warm_scratch.path().join("cache");
    let report_scratch = warm_scratch.path().join("reports");
    fs::create_dir_all(&warm_cache_directory).unwrap();
    fs::create_dir_all(&report_scratch).unwrap();

    // 0. Initial clean build into warm_build_dir + warm_cache_dir vs fresh cold build.
    let expected_initial_output = format_expected_stdout(
        0x1111 + 0x0001,
        0x2222 + (0x2222 + 0x0010),
        (0x0003 << 8) + 0x0005,
        (0x1111 + 0x0001) + 0x0100,
        0x0000_0001,
    );
    let initial = assert_warm_matches_cold(
        "00-initial",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_initial_output,
        None,
    );
    assert!(
        !directory_has_files(&warm_cache_directory),
        "expected OMEGA_CACHE_DIR ({}) to remain empty without persistent disk stores",
        warm_cache_directory.display()
    );

    // 0b. Unchanged warm rebuild into the SAME --build-dir must be byte-identical.
    let unchanged = assert_warm_matches_cold(
        "00b-unchanged-warm",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_initial_output,
        None,
    );
    assert_eq!(
        initial.binary_bytes, unchanged.binary_bytes,
        "unchanged warm rebuild binary differed from initial build"
    );

    // 1a. Mutate 1 leaf `.omg` file in dependency package.
    fs::write(
        root.join("dep/leaf.omg"),
        "public machine leaf_value() -> u32 reaches none {\n    0x1119u32\n}\n",
    )
    .unwrap();
    let expected_dependency_leaf_output = format_expected_stdout(
        0x1119 + 0x0001,
        0x2222 + (0x2222 + 0x0010),
        (0x0003 << 8) + 0x0005,
        (0x1119 + 0x0001) + 0x0100,
        0x0000_0001,
    );
    let dependency_leaf_rebuild = assert_warm_matches_cold(
        "01a-dep-leaf",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_dependency_leaf_output,
        Some(&unchanged.stdout),
    );

    // 1b. Mutate 1 leaf `.omg` file in root package.
    fs::write(
        root.join("leaf.omg"),
        "public machine root_leaf_value() -> u32 reaches none {\n    0x0007u32\n}\n",
    )
    .unwrap();
    let expected_root_leaf_output = format_expected_stdout(
        0x1119 + 0x0007,
        0x2222 + (0x2222 + 0x0010),
        (0x0003 << 8) + 0x0005,
        (0x1119 + 0x0007) + 0x0100,
        0x0000_0001,
    );
    let root_leaf_rebuild = assert_warm_matches_cold(
        "01b-root-leaf",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_root_leaf_output,
        Some(&dependency_leaf_rebuild.stdout),
    );

    // 2. Mutate a `const` value in dependency package.
    fs::write(
        root.join("dep/constants.omg"),
        "public const BASE_CONST: u32 = 0x2299u32;\n",
    )
    .unwrap();
    let expected_dependency_constant_output = format_expected_stdout(
        0x1119 + 0x0007,
        0x2299 + (0x2299 + 0x0010),
        (0x0003 << 8) + 0x0005,
        (0x1119 + 0x0007) + 0x0100,
        0x0000_0001,
    );
    let dependency_constant_rebuild = assert_warm_matches_cold(
        "02-const-value",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_dependency_constant_output,
        Some(&root_leaf_rebuild.stdout),
    );

    // 3. Mutate a `data` struct layout (add `u8` + `u64`, reorder `first`/`second`).
    let dependency_layout_v2 = r#"public data Packet {
    tag: u8;
    wide: u64;
    second: u32;
    first: u32;
}

public machine make_packet(tag: u8, wide: u64, second: u32, first: u32) -> Packet reaches none {
    Packet { tag: tag, wide: wide, second: second, first: first }
}

public machine checksum(packet: @Packet) -> u32 reaches none {
    let base: u32 = (packet.second *% 256u32) +% packet.first;
    transition packet.tag == 7u8 && packet.wide == 0x0001_0000_0000u64 {
        true -> base +% 0x4000u32,
        false -> base
    }
}
"#;
    fs::write(root.join("dep/layout.omg"), dependency_layout_v2).unwrap();
    fs::write(root.join("main.omg"), render_main_omg(true, false)).unwrap();
    let expected_packet_layout_output = format_expected_stdout(
        0x1119 + 0x0007,
        0x2299 + (0x2299 + 0x0010),
        ((0x0005 << 8) + 0x0003) + 0x4000,
        (0x1119 + 0x0007) + 0x0100,
        0x0000_0001,
    );
    let packet_layout_rebuild = assert_warm_matches_cold(
        "03-data-layout",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_packet_layout_output,
        Some(&dependency_constant_rebuild.stdout),
    );

    // 4. Mutate a `trait` signature (new arity + parameter types) and conformance.
    let dependency_traits_v2 = r#"public trait Transformer {
    machine apply(value: u32, bias: u32, extra: bool8) -> u32 reaches none;
}
"#;
    fs::write(root.join("dep/traits.omg"), dependency_traits_v2).unwrap();
    fs::write(root.join("dep/main.omg"), render_dep_main_omg(true)).unwrap();
    fs::write(root.join("main.omg"), render_main_omg(true, true)).unwrap();
    let expected_trait_signature_output = format_expected_stdout(
        0x1119 + 0x0007,
        0x2299 + (0x2299 + 0x0010),
        ((0x0005 << 8) + 0x0003) + 0x4000,
        (0x1119 + 0x0007) + 0x0040 + 0x0200,
        0x0000_0001,
    );
    let trait_signature_rebuild = assert_warm_matches_cold(
        "04-trait-signature",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_trait_signature_output,
        Some(&packet_layout_rebuild.stdout),
    );

    // 5a. Switch `build.omg` profile via `--profile alt`.
    let expected_alternate_profile_output = format_expected_stdout(
        0x1119 + 0x0007,
        0x2299 + (0x2299 + 0x0010),
        ((0x0005 << 8) + 0x0003) + 0x4000,
        (0x1119 + 0x0007) + 0x0040 + 0x0200,
        0x0000_00a1,
    );
    let explicit_profile_build = assert_warm_matches_cold(
        "05a-profile-flag",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &["--profile", "alt"],
        &expected_alternate_profile_output,
        Some(&trait_signature_rebuild.stdout),
    );

    // 5b. Mutate `build.omg` itself so the default profile now binds `entry_alt`,
    // then rebuild without `--profile`.
    fs::write(root.join("build.omg"), render_build_omg(host_target, true)).unwrap();
    let default_profile_build = assert_warm_matches_cold(
        "05b-build-omg-edit",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_alternate_profile_output,
        None,
    );
    assert_eq!(
        explicit_profile_build.binary_bytes, default_profile_build.binary_bytes,
        "mutating default build.omg to match --profile alt must yield identical binary"
    );

    // 6a. Same-size, timestamp-preserving (`mtime`-restored) byte edit in `dep/leaf.omg`.
    write_same_size_preserving_mtime(&root.join("dep/leaf.omg"), "0x1119u32", "0x7777u32");
    let expected_timestamp_preserving_dependency_leaf_output = format_expected_stdout(
        0x7777 + 0x0007,
        0x2299 + (0x2299 + 0x0010),
        ((0x0005 << 8) + 0x0003) + 0x4000,
        (0x7777 + 0x0007) + 0x0040 + 0x0200,
        0x0000_00a1,
    );
    let timestamp_preserving_dependency_leaf_rebuild = assert_warm_matches_cold(
        "06a-same-size-mtime-dep-leaf",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_timestamp_preserving_dependency_leaf_output,
        Some(&default_profile_build.stdout),
    );

    // 6b. Same-size, timestamp-preserving (`mtime`-restored) byte edit in root `leaf.omg`.
    write_same_size_preserving_mtime(&root.join("leaf.omg"), "0x0007u32", "0x0055u32");
    let expected_timestamp_preserving_root_leaf_output = format_expected_stdout(
        0x7777 + 0x0055,
        0x2299 + (0x2299 + 0x0010),
        ((0x0005 << 8) + 0x0003) + 0x4000,
        (0x7777 + 0x0055) + 0x0040 + 0x0200,
        0x0000_00a1,
    );
    let timestamp_preserving_root_leaf_rebuild = assert_warm_matches_cold(
        "06b-same-size-mtime-root-leaf",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_timestamp_preserving_root_leaf_output,
        Some(&timestamp_preserving_dependency_leaf_rebuild.stdout),
    );

    // 6c. Same-size, timestamp-preserving (`mtime`-restored) byte edit in `dep/constants.omg`.
    write_same_size_preserving_mtime(&root.join("dep/constants.omg"), "0x2299u32", "0x8888u32");
    let expected_timestamp_preserving_constant_output = format_expected_stdout(
        0x7777 + 0x0055,
        0x8888 + (0x8888 + 0x0010),
        ((0x0005 << 8) + 0x0003) + 0x4000,
        (0x7777 + 0x0055) + 0x0040 + 0x0200,
        0x0000_00a1,
    );
    let _timestamp_preserving_constant_rebuild = assert_warm_matches_cold(
        "06c-same-size-mtime-dep-const",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        &expected_timestamp_preserving_constant_output,
        Some(&timestamp_preserving_root_leaf_rebuild.stdout),
    );
}

fn emit_psi_bytes(project_root: &Path, cache_directory: &Path, psi_path: &Path) -> Vec<u8> {
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project_root)
        .env("OMEGA_CACHE_DIR", cache_directory)
        .arg("--emit-psi")
        .arg(psi_path)
        .arg("build.omg")
        .stdin(Stdio::null())
        .output()
        .expect("omega --emit-psi runs");
    assert!(
        output.status.success(),
        "omega --emit-psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    fs::read(psi_path).expect("emitted psi artifact exists")
}

#[test]
fn transitive_dependency_revert_and_emit_psi_invalidation_match_cold_build() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host.target_name();

    let root_build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "transitive_cache_app" }};
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let system_reach: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    let mid: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "mid" }});
    _ = Build::dependency(builder, mid);
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry_start);
}}
"#
    );

    let root_main = r#"use {mid}/main.omg as mid;
use {system}/console/console.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;

machine hex_digit(nibble: u32) -> u8 reaches none {
    transition nibble {
        0u32 -> 48u8,
        1u32 -> 49u8,
        2u32 -> 50u8,
        3u32 -> 51u8,
        4u32 -> 52u8,
        5u32 -> 53u8,
        6u32 -> 54u8,
        7u32 -> 55u8,
        8u32 -> 56u8,
        9u32 -> 57u8,
        10u32 -> 97u8,
        11u32 -> 98u8,
        12u32 -> 99u8,
        13u32 -> 100u8,
        14u32 -> 101u8,
        _ -> 102u8
    }
}

public machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {
    let value: u32 = |mid|::forwarded_value();
    let line: [u8; 8] = [
        hex_digit((value >> 28u32) & 15u32),
        hex_digit((value >> 24u32) & 15u32),
        hex_digit((value >> 20u32) & 15u32),
        hex_digit((value >> 16u32) & 15u32),
        hex_digit((value >> 12u32) & 15u32),
        hex_digit((value >> 8u32) & 15u32),
        hex_digit((value >> 4u32) & 15u32),
        hex_digit(value & 15u32)
    ];
    |console|::Console::write_line(@line[..]);
    |process_exit|::ProcessExit::exit_process(0);
}
"#;

    let mid_build = r#"use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "mid" };
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf_pkg" });
    _ = Build::dependency(builder, leaf);
}
"#;

    let mid_main = r#"use {leaf_pkg}/main.omg as leaf;

public machine forwarded_value() -> u32 reaches none {
    |leaf|::grandchild_value() +% 0x0010u32
}
"#;

    let leaf_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "leaf_pkg" };
}
"#;

    let leaf_main_v1 =
        "public machine grandchild_value() -> u32 reaches none {\n    0x1234_0001u32\n}\n";

    let project_scratch = project::stage(
        "inc-cache-transitive-project",
        &[
            ("build.omg", &root_build),
            ("main.omg", root_main),
            ("mid/build.omg", mid_build),
            ("mid/main.omg", mid_main),
            ("leaf_pkg/build.omg", leaf_build),
            ("leaf_pkg/main.omg", leaf_main_v1),
        ],
    );
    let root = project_scratch.path();

    let warm_scratch = TemporaryDirectory::create("inc-cache-transitive-warm", false).unwrap();
    let warm_build_directory = warm_scratch.path().join("build-out");
    let warm_cache_directory = warm_scratch.path().join("cache");
    let report_scratch = warm_scratch.path().join("reports");
    fs::create_dir_all(&warm_cache_directory).unwrap();
    fs::create_dir_all(&report_scratch).unwrap();

    // A: Initial 3-package build (root -> mid -> leaf_pkg).
    let initial_build = assert_warm_matches_cold(
        "transitive-v1",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        "12340011\n",
        None,
    );
    let initial_warm_psi = emit_psi_bytes(
        root,
        &warm_cache_directory,
        &warm_scratch.path().join("warm-v1.psi"),
    );

    // B: Same-size, mtime-preserving edit in leaf_pkg only (mid and root untouched).
    write_same_size_preserving_mtime(
        &root.join("leaf_pkg/main.omg"),
        "0x1234_0001u32",
        "0x5678_0002u32",
    );
    let edited_leaf_build = assert_warm_matches_cold(
        "transitive-v2-mtime-preserved",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        "56780012\n",
        Some(&initial_build.stdout),
    );
    let edited_warm_psi = emit_psi_bytes(
        root,
        &warm_cache_directory,
        &warm_scratch.path().join("warm-v2.psi"),
    );
    let psi_cold_scratch = TemporaryDirectory::create("inc-cache-psi-cold-v2", false).unwrap();
    let psi_cold_cache = psi_cold_scratch.path().join("cache");
    fs::create_dir_all(&psi_cold_cache).unwrap();
    let edited_cold_psi = emit_psi_bytes(
        root,
        &psi_cold_cache,
        &psi_cold_scratch.path().join("cold-v2.psi"),
    );
    assert_ne!(
        initial_warm_psi, edited_warm_psi,
        "same-size mtime-preserving grandchild edit must change emitted .psi bytes"
    );
    assert_eq!(
        edited_warm_psi, edited_cold_psi,
        "warm cached --emit-psi bytes must match fresh cold --emit-psi bytes"
    );

    // A (revert): Revert leaf_pkg back to v1 with mtime preserved (A -> B -> A).
    write_same_size_preserving_mtime(
        &root.join("leaf_pkg/main.omg"),
        "0x5678_0002u32",
        "0x1234_0001u32",
    );
    let restored_leaf_build = assert_warm_matches_cold(
        "transitive-v1-reverted",
        root,
        &warm_build_directory,
        &warm_cache_directory,
        &report_scratch,
        &[],
        "12340011\n",
        Some(&edited_leaf_build.stdout),
    );
    assert_eq!(
        initial_build.binary_bytes, restored_leaf_build.binary_bytes,
        "reverting leaf_pkg to v1 must reproduce the exact initial v1 executable bytes"
    );
}
