// Deterministic build-cache and invalidation torture suite (Axis 20).
//
// Exercises a multi-package project (root application + local path dependency `dep` + bundled
// `system`) across sequential mutations while reusing the same `--build-dir` and `OMEGA_CACHE_DIR`:
// 1. Initial clean build + unchanged warm rebuild determinism check.
// 2. Leaf `.omg` file mutation (both dependency leaf and root leaf).
// 3. `const` value mutation in a dependency package.
// 4. `data` struct layout mutation (reordered/added fields changing size/offsets).
// 5. `trait` signature mutation (changed arity and parameter types + conformance).
// 6. `build.omg` profile switch (`--profile alt`) and `build.omg` flag mutation.
// 7. Same-size, timestamp-preserving (`mtime`-restored) byte edits in dependency leaf, root leaf,
//    and dependency `const` files.
//
// After every mutation, the warm cached rebuild into the SAME `--build-dir` and `OMEGA_CACHE_DIR`
// must produce an executable that is byte-for-byte identical to a fresh cold build into a
// brand-new `--build-dir` with an empty `OMEGA_CACHE_DIR`, and both executables must emit the
// exact expected stdout.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const HEX_DIGIT_MACHINE: &str = "machine hex_digit(nibble: u32) -> u8 reaches none {\n\
    transition nibble {\n\
        0u32 -> 48u8, 1u32 -> 49u8, 2u32 -> 50u8, 3u32 -> 51u8,\n\
        4u32 -> 52u8, 5u32 -> 53u8, 6u32 -> 54u8, 7u32 -> 55u8,\n\
        8u32 -> 56u8, 9u32 -> 57u8, 10u32 -> 97u8, 11u32 -> 98u8,\n\
        12u32 -> 99u8, 13u32 -> 100u8, 14u32 -> 101u8, _ -> 102u8\n\
    }\n\
}";

struct ObservedBuild {
    executable_path: PathBuf,
    binary_bytes: Vec<u8>,
    stdout: String,
}

struct WarmBuildHarness {
    _scratch_directory: TemporaryDirectory,
    warm_build_directory: PathBuf,
    warm_cache_directory: PathBuf,
    report_directory: PathBuf,
}

impl WarmBuildHarness {
    fn create(prefix: &str) -> Self {
        let scratch_directory = project::stage(prefix, &[]);
        let warm_build_directory = scratch_directory.path().join("build-out");
        let warm_cache_directory = scratch_directory.path().join("cache");
        let report_directory = scratch_directory.path().join("reports");
        fs::create_dir_all(&warm_cache_directory).unwrap();
        fs::create_dir_all(&report_directory).unwrap();
        Self {
            _scratch_directory: scratch_directory,
            warm_build_directory,
            warm_cache_directory,
            report_directory,
        }
    }

    fn root(&self) -> &Path {
        self._scratch_directory.path()
    }

    fn assert_warm_matches_cold(
        &self,
        stage_label: &str,
        project_root: &Path,
        extra_arguments: &[&str],
        expected_stdout: &str,
        previous_stdout: Option<&str>,
    ) -> ObservedBuild {
        let warm_report = self
            .report_directory
            .join(format!("warm-{stage_label}.txt"));
        let warm = build_and_observe(
            project_root,
            &self.warm_build_directory,
            &self.warm_cache_directory,
            &warm_report,
            extra_arguments,
        );

        let cold_scratch = project::stage(&format!("inc-cache-cold-{stage_label}"), &[]);
        let cold_cache_directory = cold_scratch.path().join("cache");
        fs::create_dir_all(&cold_cache_directory).unwrap();
        let cold = build_and_observe(
            project_root,
            &cold_scratch.path().join("build-out"),
            &cold_cache_directory,
            &cold_scratch.path().join("cold-report.txt"),
            extra_arguments,
        );

        assert_eq!(
            warm.stdout, expected_stdout,
            "[{stage_label}] warm stdout mismatch"
        );
        assert_eq!(
            cold.stdout, expected_stdout,
            "[{stage_label}] cold stdout mismatch"
        );
        if let Some(previous) = previous_stdout {
            assert_ne!(
                warm.stdout, previous,
                "[{stage_label}] mutation did not change stdout"
            );
        }
        assert_eq!(
            warm.binary_bytes.len(),
            cold.binary_bytes.len(),
            "[{stage_label}] warm ({}) vs cold ({}) binary lengths differ ({} vs {})",
            warm.executable_path.display(),
            cold.executable_path.display(),
            warm.binary_bytes.len(),
            cold.binary_bytes.len(),
        );
        assert_eq!(
            warm.binary_bytes,
            cold.binary_bytes,
            "[{stage_label}] warm binary differs from cold build (first diff offset: {:?})",
            warm.binary_bytes
                .iter()
                .zip(cold.binary_bytes.iter())
                .position(|(left, right)| left != right)
        );
        warm
    }
}

fn directory_has_files(directory: &Path) -> bool {
    let Ok(entries) = fs::read_dir(directory) else {
        return false;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_file() || (path.is_dir() && directory_has_files(&path)) {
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
    let build_text = build_directory.to_str().unwrap();
    let report_text = report_path.to_str().unwrap();
    let arguments = [
        &[
            "build",
            "--build-dir",
            build_text,
            "--report-file",
            report_text,
        ][..],
        extra_arguments,
        &["build.omg"],
    ]
    .concat();
    let output = project::omega_with_env(
        project_root,
        &arguments,
        &[("OMEGA_CACHE_DIR", cache_directory.to_str().unwrap())],
    );
    project::assert_output_succeeds(&output, &format!("omega build ({extra_arguments:?})"));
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
    project::assert_output_succeeds(&execution, &format!("run {}", executable_path.display()));
    let stdout = String::from_utf8(execution.stdout)
        .expect("executable stdout is valid UTF-8")
        .replace("\r\n", "\n");
    ObservedBuild {
        executable_path,
        binary_bytes,
        stdout,
    }
}

fn emit_psi_bytes(project_root: &Path, cache_directory: &Path, psi_path: &Path) -> Vec<u8> {
    let output = project::omega_with_env(
        project_root,
        &["--emit-psi", psi_path.to_str().unwrap(), "build.omg"],
        &[("OMEGA_CACHE_DIR", cache_directory.to_str().unwrap())],
    );
    project::assert_output_succeeds(&output, "omega --emit-psi");
    fs::read(psi_path).expect("emitted psi artifact exists")
}

/// Replaces `expected_old` with an equal-length `replacement` in `path` and restores the file's
/// original modification timestamp (`mtime`) so any cache relying on `(file_size, mtime)` instead
/// of content hashes would serve stale artifacts.
fn write_same_size_preserving_mtime(path: &Path, expected_old: &str, replacement: &str) {
    assert_eq!(
        expected_old.len(),
        replacement.len(),
        "same-size edit length mismatch"
    );
    let original_metadata = fs::metadata(path).expect("stat source file before edit");
    let original_length = original_metadata.len();
    let original_mtime = original_metadata.modified().expect("read original mtime");
    let original_text = fs::read_to_string(path).expect("read source file before edit");
    assert!(
        original_text.contains(expected_old),
        "expected {expected_old:?} in {}",
        path.display()
    );
    let updated_text = original_text.replacen(expected_old, replacement, 1);
    assert_eq!(updated_text.len(), original_text.len());
    fs::write(path, updated_text.as_bytes()).expect("write same-size replacement");
    let file = OpenOptions::new()
        .write(true)
        .open(path)
        .expect("reopen edited file");
    file.set_modified(original_mtime)
        .expect("restore original mtime");
    drop(file);

    let after_metadata = fs::metadata(path).expect("stat source file after edit");
    assert_eq!(
        after_metadata.len(),
        original_length,
        "same-size edit changed file length"
    );
    assert_eq!(
        after_metadata.modified().expect("read restored mtime"),
        original_mtime,
        "mtime restoration did not preserve timestamp"
    );
}

fn render_build_manifest(host_target: &str, default_uses_alt: bool) -> String {
    let default_entry = if default_uses_alt {
        "|app|::entry_alt"
    } else {
        "|app|::entry_default"
    };
    format!(
        "use main.omg as app;\n\
use {{omega}}/build/dependency.omg;\n\
use {{omega}}/language/core/authority/process_authority.omg;\n\
use {{omega}}/language/core/process/process_exit.omg;\n\
machine register_dependencies(builder: @mutable BuildPlan) {{\n\
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: \"system\" }});\n\
    let system_reach: [BoundaryServiceReference; 2] = [\n\
        Build::service::<|process_authority|::StandardOutput>(builder),\n\
        Build::service::<|process_exit|::ProcessExit>(builder)\n\
    ];\n\
    _ = |dependency|::add(builder, system, @system_reach[..]);\n\
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: \"dep\" }}));\n\
}}\n\
machine build(builder: @mutable BuildPlan) {{\n\
    builder.product = BuildProduct::Application {{ name: \"inc_cache_app\" }};\n\
    register_dependencies(builder);\n\
    Build::bind(builder, {host_target}::ProgramEntry, {default_entry});\n\
}}\n\
machine build_profile_alt(builder: @mutable BuildPlan) {{\n\
    builder.product = BuildProduct::Application {{ name: \"inc_cache_app\" }};\n\
    register_dependencies(builder);\n\
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry_alt);\n\
}}\n"
    )
}

fn render_main_source(uses_v2_layout: bool, uses_v2_trait: bool) -> String {
    let packet_expression = if uses_v2_layout {
        "|layout|::make_packet(7u8, 0x0001_0000_0000u64, 0x0005u32, 0x0003u32)"
    } else {
        "|layout|::make_packet(0x0003u32, 0x0005u32)"
    };
    let (trait_expression, root_transform_declaration) = if uses_v2_trait {
        (
            "root_transform(leaf_val, 0x0040u32, true)",
            "machine root_transform(value: u32, bias: u32, extra: bool8) -> u32 satisfies |traits|::Transformer::apply reaches none { |dep_main|::apply_transform(value, bias, extra) }",
        )
    } else {
        (
            "root_transform(leaf_val)",
            "machine root_transform(value: u32) -> u32 satisfies |traits|::Transformer::apply reaches none { |dep_main|::apply_transform(value) }",
        )
    };
    format!(
        "use leaf.omg as root_leaf;\n\
use {{dep}}/main.omg as dep_main;\n\
use {{dep}}/constants.omg as constants;\n\
use {{dep}}/layout.omg as layout;\n\
use {{dep}}/traits.omg as traits;\n\
use {{system}}/console/console.omg;\n\
use {{omega}}/language/core/authority/process_authority.omg;\n\
use {{omega}}/language/core/process/process_exit.omg;\n\
{root_transform_declaration}\n\
{HEX_DIGIT_MACHINE}\n\
machine write_hex_line(prefix: u8, value: u32) reaches |process_authority|::StandardOutput {{\n\
    let line: [u8; 10] = [\n\
        prefix, 58u8,\n\
        hex_digit((value >> 28u32) & 15u32), hex_digit((value >> 24u32) & 15u32),\n\
        hex_digit((value >> 20u32) & 15u32), hex_digit((value >> 16u32) & 15u32),\n\
        hex_digit((value >> 12u32) & 15u32), hex_digit((value >> 8u32) & 15u32),\n\
        hex_digit((value >> 4u32) & 15u32), hex_digit(value & 15u32)\n\
    ];\n\
    |console|::Console::write_line(@line[..]);\n\
}}\n\
machine run_report(profile_tag: u32) reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{\n\
    let leaf_val: u32 = |dep_main|::dep_leaf_value() +% |root_leaf|::root_leaf_value();\n\
    let const_val: u32 = |constants|::BASE_CONST +% |dep_main|::dep_const_value();\n\
    let packet: |layout|::Packet = {packet_expression};\n\
    let layout_val: u32 = |layout|::checksum(@packet);\n\
    let trait_val: u32 = {trait_expression};\n\
    write_hex_line(76u8, leaf_val);\n\
    write_hex_line(67u8, const_val);\n\
    write_hex_line(83u8, layout_val);\n\
    write_hex_line(84u8, trait_val);\n\
    write_hex_line(80u8, profile_tag);\n\
    |process_exit|::ProcessExit::exit_process(0);\n\
}}\n\
public machine entry_default() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{ run_report(0x0000_0001u32); }}\n\
public machine entry_alt() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{ run_report(0x0000_00a1u32); }}\n"
    )
}

fn render_dependency_main(uses_v2_trait: bool) -> String {
    let transform_machine = if uses_v2_trait {
        "public machine apply_transform(value: u32, bias: u32, extra: bool8) -> u32 satisfies |traits|::Transformer::apply reaches none {\n\
    transition extra { true -> value +% bias +% 0x0200u32, false -> value +% bias }\n\
}"
    } else {
        "public machine apply_transform(value: u32) -> u32 satisfies |traits|::Transformer::apply reaches none { value +% 0x0100u32 }"
    };
    format!(
        "use leaf.omg as leaf;\nuse constants.omg as constants;\nuse traits.omg as traits;\n\
public machine dep_leaf_value() -> u32 reaches none {{ |leaf|::leaf_value() }}\n\
public machine dep_const_value() -> u32 reaches none {{ |constants|::BASE_CONST +% 0x0010u32 }}\n\
{transform_machine}\n"
    )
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
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let project_scratch = project::stage(
        "inc-cache-torture-project",
        &[
            ("build.omg", &render_build_manifest(host_target, false)),
            ("main.omg", &render_main_source(false, false)),
            (
                "leaf.omg",
                "public machine root_leaf_value() -> u32 reaches none {\n    0x0001u32\n}\n",
            ),
            (
                "dep/build.omg",
                &build_manifest::package_manifest("dep", "", ""),
            ),
            ("dep/main.omg", &render_dependency_main(false)),
            (
                "dep/leaf.omg",
                "public machine leaf_value() -> u32 reaches none {\n    0x1111u32\n}\n",
            ),
            (
                "dep/constants.omg",
                "public const BASE_CONST: u32 = 0x2222u32;\n",
            ),
            (
                "dep/layout.omg",
                "public data Packet { first: u32; second: u32; }\n\
public machine make_packet(first: u32, second: u32) -> Packet reaches none { Packet { first: first, second: second } }\n\
public machine checksum(packet: @Packet) -> u32 reaches none { (packet.first *% 256u32) +% packet.second }\n",
            ),
            (
                "dep/traits.omg",
                "public trait Transformer { machine apply(value: u32) -> u32 reaches none; }\n",
            ),
        ],
    );
    let root = project_scratch.path();
    let warm = WarmBuildHarness::create("inc-cache-warm-state");

    // 0. Initial clean build + unchanged warm rebuild determinism check.
    let expected_initial = format_expected_stdout(0x1112, 0x4454, 0x0305, 0x1212, 0x0001);
    let initial = warm.assert_warm_matches_cold("00-initial", root, &[], &expected_initial, None);
    assert!(
        !directory_has_files(&warm.warm_cache_directory),
        "expected OMEGA_CACHE_DIR ({}) to remain empty without persistent disk stores",
        warm.warm_cache_directory.display()
    );
    let unchanged =
        warm.assert_warm_matches_cold("00b-unchanged-warm", root, &[], &expected_initial, None);
    assert_eq!(
        initial.binary_bytes, unchanged.binary_bytes,
        "unchanged warm rebuild differed"
    );

    // 1a. Mutate 1 leaf `.omg` file in dependency package.
    project::write(
        root,
        &[(
            "dep/leaf.omg",
            "public machine leaf_value() -> u32 reaches none {\n    0x1119u32\n}\n",
        )],
    );
    let dep_leaf_rebuild = warm.assert_warm_matches_cold(
        "01a-dep-leaf",
        root,
        &[],
        &format_expected_stdout(0x111a, 0x4454, 0x0305, 0x121a, 0x0001),
        Some(&unchanged.stdout),
    );

    // 1b. Mutate 1 leaf `.omg` file in root package.
    project::write(
        root,
        &[(
            "leaf.omg",
            "public machine root_leaf_value() -> u32 reaches none {\n    0x0007u32\n}\n",
        )],
    );
    let root_leaf_rebuild = warm.assert_warm_matches_cold(
        "01b-root-leaf",
        root,
        &[],
        &format_expected_stdout(0x1120, 0x4454, 0x0305, 0x1220, 0x0001),
        Some(&dep_leaf_rebuild.stdout),
    );

    // 2. Mutate a `const` value in dependency package.
    project::write(
        root,
        &[(
            "dep/constants.omg",
            "public const BASE_CONST: u32 = 0x2299u32;\n",
        )],
    );
    let const_rebuild = warm.assert_warm_matches_cold(
        "02-const-value",
        root,
        &[],
        &format_expected_stdout(0x1120, 0x4542, 0x0305, 0x1220, 0x0001),
        Some(&root_leaf_rebuild.stdout),
    );

    // 3. Mutate a `data` struct layout (add `u8` + `u64`, reorder `first`/`second`).
    project::write(
        root,
        &[
            (
                "dep/layout.omg",
                "public data Packet { tag: u8; wide: u64; second: u32; first: u32; }\n\
public machine make_packet(tag: u8, wide: u64, second: u32, first: u32) -> Packet reaches none {\n\
    Packet { tag: tag, wide: wide, second: second, first: first }\n\
}\n\
public machine checksum(packet: @Packet) -> u32 reaches none {\n\
    let base: u32 = (packet.second *% 256u32) +% packet.first;\n\
    transition packet.tag == 7u8 && packet.wide == 0x0001_0000_0000u64 { true -> base +% 0x4000u32, false -> base }\n\
}\n",
            ),
            ("main.omg", &render_main_source(true, false)),
        ],
    );
    let layout_rebuild = warm.assert_warm_matches_cold(
        "03-data-layout",
        root,
        &[],
        &format_expected_stdout(0x1120, 0x4542, 0x4503, 0x1220, 0x0001),
        Some(&const_rebuild.stdout),
    );

    // 4. Mutate a `trait` signature (new arity + parameter types) and conformance.
    project::write(
        root,
        &[
            (
                "dep/traits.omg",
                "public trait Transformer { machine apply(value: u32, bias: u32, extra: bool8) -> u32 reaches none; }\n",
            ),
            ("dep/main.omg", &render_dependency_main(true)),
            ("main.omg", &render_main_source(true, true)),
        ],
    );
    let trait_rebuild = warm.assert_warm_matches_cold(
        "04-trait-signature",
        root,
        &[],
        &format_expected_stdout(0x1120, 0x4542, 0x4503, 0x1360, 0x0001),
        Some(&layout_rebuild.stdout),
    );

    // 5a. Switch `build.omg` profile via `--profile alt`.
    let expected_alt = format_expected_stdout(0x1120, 0x4542, 0x4503, 0x1360, 0x00a1);
    let explicit_profile_build = warm.assert_warm_matches_cold(
        "05a-profile-flag",
        root,
        &["--profile", "alt"],
        &expected_alt,
        Some(&trait_rebuild.stdout),
    );

    // 5b. Mutate `build.omg` so the default profile binds `entry_alt`, then rebuild without `--profile`.
    project::write(
        root,
        &[("build.omg", &render_build_manifest(host_target, true))],
    );
    let default_profile_build =
        warm.assert_warm_matches_cold("05b-build-omg-edit", root, &[], &expected_alt, None);
    assert_eq!(
        explicit_profile_build.binary_bytes, default_profile_build.binary_bytes,
        "mutating default build.omg to match --profile alt must yield identical binary"
    );

    // 6a-c. Same-size, mtime-preserving byte edits in dep/leaf.omg, leaf.omg, dep/constants.omg.
    let mut previous_stdout = default_profile_build.stdout;
    for (stage_label, relative_path, old_literal, new_literal, expected_stdout) in [
        (
            "06a-same-size-mtime-dep-leaf",
            "dep/leaf.omg",
            "0x1119u32",
            "0x7777u32",
            format_expected_stdout(0x777e, 0x4542, 0x4503, 0x79be, 0x00a1),
        ),
        (
            "06b-same-size-mtime-root-leaf",
            "leaf.omg",
            "0x0007u32",
            "0x0055u32",
            format_expected_stdout(0x77cc, 0x4542, 0x4503, 0x7a0c, 0x00a1),
        ),
        (
            "06c-same-size-mtime-dep-const",
            "dep/constants.omg",
            "0x2299u32",
            "0x8888u32",
            format_expected_stdout(0x77cc, 0x11120, 0x4503, 0x7a0c, 0x00a1),
        ),
    ] {
        write_same_size_preserving_mtime(&root.join(relative_path), old_literal, new_literal);
        let rebuild = warm.assert_warm_matches_cold(
            stage_label,
            root,
            &[],
            &expected_stdout,
            Some(&previous_stdout),
        );
        previous_stdout = rebuild.stdout;
    }
}

#[test]
fn transitive_dependency_revert_and_emit_psi_invalidation_match_cold_build() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let root_build = build_manifest::system_services_application_manifest(
        "transitive_cache_app",
        "|app|::entry_start",
        &[host_profile.target_name()],
        &[],
        &[],
        &[],
        "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: \"mid\" }));",
    );
    let root_main = format!(
        "use {{mid}}/main.omg as mid;\n\
use {{system}}/console/console.omg;\n\
use {{omega}}/language/core/authority/process_authority.omg;\n\
use {{omega}}/language/core/process/process_exit.omg;\n\
{HEX_DIGIT_MACHINE}\n\
public machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{\n\
    let value: u32 = |mid|::forwarded_value();\n\
    let line: [u8; 8] = [\n\
        hex_digit((value >> 28u32) & 15u32), hex_digit((value >> 24u32) & 15u32),\n\
        hex_digit((value >> 20u32) & 15u32), hex_digit((value >> 16u32) & 15u32),\n\
        hex_digit((value >> 12u32) & 15u32), hex_digit((value >> 8u32) & 15u32),\n\
        hex_digit((value >> 4u32) & 15u32), hex_digit(value & 15u32)\n\
    ];\n\
    |console|::Console::write_line(@line[..]);\n\
    |process_exit|::ProcessExit::exit_process(0);\n\
}}\n"
    );
    let mid_build = build_manifest::package_manifest(
        "mid",
        "use {omega}/build/dependency.omg;",
        "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: \"../leaf_pkg\" }));",
    );
    let project_scratch = project::stage(
        "inc-cache-transitive-project",
        &[
            ("build.omg", &root_build),
            ("main.omg", &root_main),
            ("mid/build.omg", &mid_build),
            (
                "mid/main.omg",
                "use {leaf_pkg}/main.omg as leaf;\npublic machine forwarded_value() -> u32 reaches none { |leaf|::grandchild_value() +% 0x0010u32 }\n",
            ),
            (
                "leaf_pkg/build.omg",
                &build_manifest::package_manifest("leaf_pkg", "", ""),
            ),
            (
                "leaf_pkg/main.omg",
                "public machine grandchild_value() -> u32 reaches none {\n    0x1234_0001u32\n}\n",
            ),
        ],
    );
    let root = project_scratch.path();
    let warm = WarmBuildHarness::create("inc-cache-transitive-warm");

    // A: Initial 3-package build (root -> mid -> leaf_pkg).
    let initial_build =
        warm.assert_warm_matches_cold("transitive-v1", root, &[], "12340011\n", None);
    let initial_warm_psi = emit_psi_bytes(
        root,
        &warm.warm_cache_directory,
        &warm.root().join("warm-v1.psi"),
    );

    // B: Same-size, mtime-preserving edit in leaf_pkg only (mid and root untouched).
    write_same_size_preserving_mtime(
        &root.join("leaf_pkg/main.omg"),
        "0x1234_0001u32",
        "0x5678_0002u32",
    );
    let edited_leaf_build = warm.assert_warm_matches_cold(
        "transitive-v2-mtime-preserved",
        root,
        &[],
        "56780012\n",
        Some(&initial_build.stdout),
    );
    let edited_warm_psi = emit_psi_bytes(
        root,
        &warm.warm_cache_directory,
        &warm.root().join("warm-v2.psi"),
    );
    let psi_cold_scratch = project::stage("inc-cache-psi-cold-v2", &[]);
    let psi_cold_cache = psi_cold_scratch.path().join("cache");
    fs::create_dir_all(&psi_cold_cache).unwrap();
    let edited_cold_psi = emit_psi_bytes(
        root,
        &psi_cold_cache,
        &psi_cold_scratch.path().join("cold-v2.psi"),
    );
    assert_ne!(
        initial_warm_psi, edited_warm_psi,
        "grandchild edit must change emitted .psi bytes"
    );
    assert_eq!(
        edited_warm_psi, edited_cold_psi,
        "warm --emit-psi must match cold --emit-psi"
    );

    // A (revert): Revert leaf_pkg back to v1 with mtime preserved (A -> B -> A).
    write_same_size_preserving_mtime(
        &root.join("leaf_pkg/main.omg"),
        "0x5678_0002u32",
        "0x1234_0001u32",
    );
    let restored_leaf_build = warm.assert_warm_matches_cold(
        "transitive-v1-reverted",
        root,
        &[],
        "12340011\n",
        Some(&edited_leaf_build.stdout),
    );
    assert_eq!(
        initial_build.binary_bytes, restored_leaf_build.binary_bytes,
        "reverting leaf_pkg to v1 must reproduce the exact initial v1 executable bytes"
    );
}
