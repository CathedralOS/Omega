// Torture suite for multi-level transitive package graphs, diamond deduplication,
// requester-local alias shadowing, Build-vs-Product edge isolation, single-byte
// source and lockfile digest tamper controls, cross-package privacy and Unsafe
// boundaries, and byte-identical lockfile/audit determinism.

use super::support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};
use target::TargetProfile;

fn run_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(working_directory)
        .stdin(Stdio::null())
        .output()
        .expect("omega binary should execute")
}

fn write_file(path: &Path, contents: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, contents).unwrap();
}

fn combined_output(output: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn host_target_name() -> &'static str {
    TargetProfile::host_if_supported()
        .expect("hosted test target")
        .target_name()
}

fn build_package_file(package_name: &str, dependencies: &[(&str, &str)]) -> String {
    let mut text = String::new();
    if !dependencies.is_empty() {
        text.push_str("use {omega}/build/dependency.omg;\n");
    }
    text.push_str("machine build(plan: @mutable BuildPlan) {\n");
    text.push_str(&format!(
        "    plan.product = BuildProduct::Package {{ name: \"{package_name}\" }};\n"
    ));
    for (index, (location, alias)) in dependencies.iter().enumerate() {
        text.push_str(&format!(
            "    mutable dep_{index}: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{location}\" }});\n"
        ));
        text.push_str(&format!(
            "    |dependency|::with_alias(@mutable dep_{index}, \"{alias}\");\n"
        ));
        text.push_str(&format!("    _ = Build::dependency(plan, dep_{index});\n"));
    }
    text.push_str("}\n");
    text
}

fn build_application_file(
    application_name: &str,
    target_name: &str,
    dependencies: &[(&str, &str)],
) -> String {
    let mut text = String::from("use main.omg as app;\n");
    if !dependencies.is_empty() {
        text.push_str("use {omega}/build/dependency.omg;\n");
    }
    text.push_str("machine build(plan: @mutable BuildPlan) {\n");
    text.push_str(&format!(
        "    plan.product = BuildProduct::Application {{ name: \"{application_name}\" }};\n"
    ));
    for (index, (location, alias)) in dependencies.iter().enumerate() {
        text.push_str(&format!(
            "    mutable dep_{index}: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{location}\" }});\n"
        ));
        text.push_str(&format!(
            "    |dependency|::with_alias(@mutable dep_{index}, \"{alias}\");\n"
        ));
        text.push_str(&format!("    _ = Build::dependency(plan, dep_{index});\n"));
    }
    text.push_str(&format!(
        "    Build::bind(plan, {target_name}::ProgramEntry, |app|::main);\n"
    ));
    text.push_str("}\n");
    text
}

/// Stages a 4-level transitive chain: `app_a -> pkg_b (b_dep) -> pkg_c (c_dep) -> pkg_d (d_dep)`.
fn stage_four_level_chain(root: &Path, target_name: &str) {
    write_file(
        &root.join("pkg_d/build.omg"),
        &build_package_file("pkg_d", &[]),
    );
    write_file(
        &root.join("pkg_d/main.omg"),
        "// leaf package\npublic data Seed [copy] { base: i32; }\npublic machine leaf_seed() -> Seed\n    ensures result.base == 11\n{\n    Seed { base: 11 }\n}\npublic machine add_leaf(value: i32) -> i32\n    requires value >= 0 && value <= 1000\n    ensures result == value + 11\n{\n    value + 11\n}\n",
    );

    write_file(
        &root.join("pkg_c/build.omg"),
        &build_package_file("pkg_c", &[("../pkg_d", "d_dep")]),
    );
    write_file(
        &root.join("pkg_c/main.omg"),
        "use {d_dep}/main.omg as leaf;\npublic machine step_c() -> i32\n    ensures result == 22\n{\n    let seed: |leaf|::Seed = |leaf|::leaf_seed();\n    |leaf|::add_leaf(seed.base)\n}\n",
    );

    write_file(
        &root.join("pkg_b/build.omg"),
        &build_package_file("pkg_b", &[("../pkg_c", "c_dep")]),
    );
    write_file(
        &root.join("pkg_b/main.omg"),
        "use {c_dep}/main.omg as mid;\npublic machine step_b() -> i32\n    ensures result == 42\n{\n    |mid|::step_c() + 20\n}\n",
    );

    write_file(
        &root.join("app_a/build.omg"),
        &build_application_file("app_a", target_name, &[("../pkg_b", "b_dep")]),
    );
    write_file(
        &root.join("app_a/main.omg"),
        "use {b_dep}/main.omg as direct;\nmachine main() {\n    _ = |direct|::step_b();\n}\n",
    );
}

/// Stages a 4-level diamond with 3-level requester-local alias shadowing:
/// `app --(kit)--> left --(kit)--> mid --(kit)--> leaf`
/// `app --(wing)--> right --(shared_mid)--> mid --(kit)--> leaf`
fn stage_diamond_with_alias_shadowing(root: &Path, target_name: &str) {
    write_file(
        &root.join("leaf/build.omg"),
        &build_package_file("leaf", &[]),
    );
    write_file(
        &root.join("leaf/main.omg"),
        "public data Stamp [copy] { code: i32; }\npublic machine make_stamp(code: i32) -> Stamp { Stamp { code: code } }\npublic machine leaf_value() -> i32 ensures result == 3 { 3 }\n",
    );

    write_file(
        &root.join("mid/build.omg"),
        &build_package_file("mid", &[("../leaf", "kit")]),
    );
    write_file(
        &root.join("mid/main.omg"),
        "use {kit}/main.omg as leaf;\npublic data Badge [copy] { score: i32; }\npublic machine make_badge(extra: i32) -> Badge\n    requires extra >= 0 && extra <= 1000\n    ensures result.score == extra + 3\n{\n    Badge { score: |leaf|::leaf_value() + extra }\n}\npublic machine combine_badges(first: Badge, second: Badge) -> i32\n    requires first.score >= 0 && first.score <= 1000 && second.score >= 0 && second.score <= 1000\n{\n    first.score + second.score\n}\n",
    );

    write_file(
        &root.join("left/build.omg"),
        &build_package_file("left", &[("../mid", "kit")]),
    );
    write_file(
        &root.join("left/main.omg"),
        "use {kit}/main.omg as mid;\npublic machine left_badge() -> |mid|::Badge\n    ensures result.score == 13\n{\n    |mid|::make_badge(10)\n}\npublic machine join_pair(first: |mid|::Badge, second: |mid|::Badge) -> i32\n    requires first.score >= 0 && first.score <= 1000 && second.score >= 0 && second.score <= 1000\n{\n    |mid|::combine_badges(first, second)\n}\n",
    );

    write_file(
        &root.join("right/build.omg"),
        &build_package_file("right", &[("../mid", "shared_mid")]),
    );
    write_file(
        &root.join("right/main.omg"),
        "use {shared_mid}/main.omg as mid;\npublic machine right_badge() -> |mid|::Badge\n    ensures result.score == 23\n{\n    |mid|::make_badge(20)\n}\n",
    );

    write_file(
        &root.join("app/build.omg"),
        &build_application_file(
            "app",
            target_name,
            &[("../left", "kit"), ("../right", "wing")],
        ),
    );
    write_file(
        &root.join("app/main.omg"),
        "use {kit}/main.omg as left_pkg;\nuse {wing}/main.omg as right_pkg;\nmachine main() {\n    _ = |left_pkg|::join_pair(|left_pkg|::left_badge(), |right_pkg|::right_badge());\n}\n",
    );
}

#[test]
fn four_level_transitive_chain_enforces_direct_visibility_and_executes() {
    let target_name = host_target_name();
    let scratch = TemporaryDirectory::create("torture-four-level-chain", false).unwrap();
    stage_four_level_chain(scratch.path(), target_name);
    let application_directory = scratch.path().join("app_a");

    let update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(update.status.success(), "{}", combined_output(&update));

    let lock_text = fs::read_to_string(application_directory.join("omega.lock")).unwrap();
    for expected_package in ["app_a", "pkg_b", "pkg_c", "pkg_d"] {
        assert!(
            lock_text.contains(&format!("name \"{expected_package}\"")),
            "expected `{expected_package}` in omega.lock:\n{lock_text}"
        );
    }

    let audit = run_omega(
        &application_directory,
        &["packages", "audit", "--offline", "--target", target_name],
    );
    assert!(audit.status.success(), "{}", combined_output(&audit));

    let check = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(check.status.success(), "{}", combined_output(&check));

    let run = run_omega(
        &application_directory,
        &["run", "--target", target_name, "build.omg"],
    );
    assert!(run.status.success(), "{}", combined_output(&run));

    // Negative twins: direct import of transitive-only dependencies must fail closed.
    let original_application_main =
        fs::read_to_string(application_directory.join("main.omg")).unwrap();
    for forbidden_import in [
        "use {d_dep}/main.omg as leaked;\nmachine main() { _ = |leaked|::add_leaf(1); }\n",
        "use {pkg_d}/main.omg as leaked;\nmachine main() { _ = |leaked|::add_leaf(1); }\n",
        "use {c_dep}/main.omg as leaked;\nmachine main() { _ = |leaked|::step_c(); }\n",
    ] {
        write_file(&application_directory.join("main.omg"), forbidden_import);
        let rejected = run_omega(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
        );
        assert!(
            !rejected.status.success(),
            "transitive-only import must be refused: {forbidden_import}\n{}",
            combined_output(&rejected)
        );
    }
    write_file(
        &application_directory.join("main.omg"),
        &original_application_main,
    );

    // Intermediate package `pkg_b` also cannot bypass `pkg_c` to reach `pkg_d`.
    let package_b_main_path = scratch.path().join("pkg_b/main.omg");
    let original_package_b_main = fs::read_to_string(&package_b_main_path).unwrap();
    write_file(
        &package_b_main_path,
        "use {d_dep}/main.omg as leaked;\npublic machine step_b() -> i32 { |leaked|::add_leaf(1) }\n",
    );
    let rejected_mid = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        !rejected_mid.status.success(),
        "intermediate transitive-only import must fail closed:\n{}",
        combined_output(&rejected_mid)
    );
    write_file(&package_b_main_path, &original_package_b_main);
}

#[test]
fn four_level_diamond_and_requester_local_alias_shadowing() {
    let target_name = host_target_name();
    let scratch = TemporaryDirectory::create("torture-diamond-shadow", false).unwrap();
    stage_diamond_with_alias_shadowing(scratch.path(), target_name);
    let application_directory = scratch.path().join("app");

    let update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(update.status.success(), "{}", combined_output(&update));

    let lock_text = fs::read_to_string(application_directory.join("omega.lock")).unwrap();
    // Every package in the diamond must appear exactly once in the source table.
    let package_entry_count = lock_text.matches("\npackage\nsource\nname \"").count();
    assert_eq!(
        package_entry_count, 5,
        "diamond must deduplicate to 5 unique packages (app, left, right, mid, leaf):\n{lock_text}"
    );

    let audit = run_omega(
        &application_directory,
        &["packages", "audit", "--offline", "--target", target_name],
    );
    assert!(audit.status.success(), "{}", combined_output(&audit));

    let check = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(check.status.success(), "{}", combined_output(&check));

    let run = run_omega(
        &application_directory,
        &["run", "--target", target_name, "build.omg"],
    );
    assert!(run.status.success(), "{}", combined_output(&run));

    // Negative twin: duplicate alias inside the same requester must fail closed.
    let duplicate_scratch = TemporaryDirectory::create("torture-duplicate-alias", false).unwrap();
    stage_diamond_with_alias_shadowing(duplicate_scratch.path(), target_name);
    let duplicate_application = duplicate_scratch.path().join("app");
    write_file(
        &duplicate_application.join("build.omg"),
        &build_application_file(
            "app",
            target_name,
            &[("../left", "kit"), ("../right", "kit")],
        ),
    );
    let duplicate_update = run_omega(
        &duplicate_application,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        !duplicate_update.status.success(),
        "duplicate alias in same requester must fail closed:\n{}",
        combined_output(&duplicate_update)
    );
    let duplicate_check = run_omega(
        &duplicate_application,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(
        !duplicate_check.status.success(),
        "duplicate alias in same requester must fail closed in --check:\n{}",
        combined_output(&duplicate_check)
    );
}

#[test]
fn build_vs_product_edge_isolation() {
    let target_name = host_target_name();
    let scratch = TemporaryDirectory::create("torture-build-product-iso", false).unwrap();

    write_file(
        &scratch.path().join("build_tool/build.omg"),
        &build_package_file("build_tool", &[]),
    );
    write_file(
        &scratch.path().join("build_tool/main.omg"),
        "public machine build_flag() -> bool8 { true }\n",
    );

    write_file(
        &scratch.path().join("prod_lib/build.omg"),
        &build_package_file("prod_lib", &[]),
    );
    write_file(
        &scratch.path().join("prod_lib/main.omg"),
        "public machine product_answer() -> i32 { 77 }\n",
    );

    let application_directory = scratch.path().join("app");
    write_file(
        &application_directory.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    mutable tool_req: DependencyDescription = |dependency|::from_source(Source::Path { location: "../build_tool" });
    |dependency|::with_alias(@mutable tool_req, "tool_kit");
    _ = Build::dependency(plan, tool_req);
    plan.product = BuildProduct::InterpretedBuild { entry: "stage.omg" };
}
"#,
    );

    let valid_stage = format!(
        r#"use main.omg as app;
use {{tool_kit}}/main.omg as tool_kit;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    let ready: bool8 = |tool_kit|::build_flag();
    transition ready {{
        true -> configure(plan),
        false -> unconfigured(plan)
    }}
    machine configure(plan: @mutable BuildPlan) {{
        plan.product = BuildProduct::Application {{ name: "isolated_app" }};
        mutable prod_req: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../prod_lib" }});
        |dependency|::with_alias(@mutable prod_req, "runtime_kit");
        _ = Build::dependency(plan, prod_req);
        Build::bind(plan, {target_name}::ProgramEntry, |app|::main);
    }}
    machine unconfigured(plan: @mutable BuildPlan) {{
        plan.product = BuildProduct::Unselected;
    }}
}}
"#
    );
    let valid_main = "use {runtime_kit}/main.omg as runtime_kit;\nmachine main() {\n    _ = |runtime_kit|::product_answer();\n}\n";

    write_file(&application_directory.join("stage.omg"), &valid_stage);
    write_file(&application_directory.join("main.omg"), valid_main);

    let check = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(check.status.success(), "{}", combined_output(&check));

    let run = run_omega(
        &application_directory,
        &["run", "--target", target_name, "build.omg"],
    );
    assert!(run.status.success(), "{}", combined_output(&run));

    // Negative twin 1: Product attempting to import Build-only dependency `{tool_kit}` must fail closed.
    write_file(
        &application_directory.join("main.omg"),
        "use {tool_kit}/main.omg as leaked_tool;\nmachine main() {\n    _ = |leaked_tool|::build_flag();\n}\n",
    );
    let product_leak = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(
        !product_leak.status.success(),
        "Product must not import Build-only dependency:\n{}",
        combined_output(&product_leak)
    );
    write_file(&application_directory.join("main.omg"), valid_main);

    // Negative twin 2: Build stage attempting to import its own Product dependency `{runtime_kit}` must fail closed.
    let leaking_stage = format!(
        r#"use main.omg as app;
use {{tool_kit}}/main.omg as tool_kit;
use {{runtime_kit}}/main.omg as leaked_runtime;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    _ = |tool_kit|::build_flag();
    _ = |leaked_runtime|::product_answer();
    plan.product = BuildProduct::Application {{ name: "isolated_app" }};
    mutable prod_req: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../prod_lib" }});
    |dependency|::with_alias(@mutable prod_req, "runtime_kit");
    _ = Build::dependency(plan, prod_req);
    Build::bind(plan, {target_name}::ProgramEntry, |app|::main);
}}
"#
    );
    write_file(&application_directory.join("stage.omg"), &leaking_stage);
    let build_leak = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(
        !build_leak.status.success(),
        "Build stage must not import Product-only dependency:\n{}",
        combined_output(&build_leak)
    );
}

fn flip_one_hex_nibble(hex_token: &str) -> String {
    let mut chars: Vec<char> = hex_token.chars().collect();
    let replacement = if chars[0] == '0' { '1' } else { '0' };
    chars[0] = replacement;
    chars.into_iter().collect()
}

fn is_hex_digest_token(token: &str) -> bool {
    token.len() >= 32
        && token.len().is_multiple_of(2)
        && token
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

#[test]
fn tamper_controls_refuse_single_byte_source_and_lockfile_digest_mutations() {
    let target_name = host_target_name();
    let scratch = TemporaryDirectory::create("torture-tamper-controls", false).unwrap();
    stage_four_level_chain(scratch.path(), target_name);
    let application_directory = scratch.path().join("app_a");

    let update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(update.status.success(), "{}", combined_output(&update));

    let lock_path = application_directory.join("omega.lock");
    let original_lock_bytes = fs::read(&lock_path).unwrap();
    let original_lock_text = String::from_utf8(original_lock_bytes.clone()).unwrap();

    // Control A: 1-byte source mutation in deep transitive leaf `pkg_d/main.omg` (both code and comment).
    let leaf_main_path = scratch.path().join("pkg_d/main.omg");
    let original_leaf_main = fs::read_to_string(&leaf_main_path).unwrap();
    for (label, mutated_leaf) in [
        ("code byte flip", original_leaf_main.replacen("11", "12", 1)),
        (
            "comment byte flip",
            original_leaf_main.replacen("leaf package", "leaf packagE", 1),
        ),
    ] {
        assert_ne!(mutated_leaf, original_leaf_main);
        write_file(&leaf_main_path, &mutated_leaf);
        let check_tampered = run_omega(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
        );
        assert!(
            !check_tampered.status.success(),
            "1-byte {label} in locked transitive dependency pkg_d/main.omg must fail closed:\n{}",
            combined_output(&check_tampered)
        );
        assert_eq!(
            fs::read(&lock_path).unwrap(),
            original_lock_bytes,
            "failed --check must not modify omega.lock"
        );
    }
    write_file(&leaf_main_path, &original_leaf_main);

    // Control B: 1-byte source mutation in intermediate `pkg_b/build.omg`.
    let mid_build_path = scratch.path().join("pkg_b/build.omg");
    let original_mid_build = fs::read_to_string(&mid_build_path).unwrap();
    write_file(&mid_build_path, &format!("{original_mid_build} "));
    let check_mid_tampered = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(
        !check_mid_tampered.status.success(),
        "1-byte mutation in locked pkg_b/build.omg must fail closed:\n{}",
        combined_output(&check_mid_tampered)
    );
    write_file(&mid_build_path, &original_mid_build);

    // Control C: 1-byte flip of EVERY hex digest token in `omega.lock` must fail closed
    // under both `omega --check` and `omega packages audit`.
    let lines: Vec<&str> = original_lock_text.lines().collect();
    let mut digest_mutations_tested = 0usize;
    for (line_index, line) in lines.iter().enumerate() {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        let Some((token_index, token)) = tokens
            .iter()
            .enumerate()
            .find(|(_, candidate)| is_hex_digest_token(candidate))
        else {
            continue;
        };
        // The `decisions` section's `comparison` digest is an inert historical hash of
        // the prior diff (lockfile/decisions/mod.rs); every active integrity digest
        // (source, content, package, acceptance, compilation, compiler, decisions source)
        // must fail closed in `--check`.
        if line.trim_start().starts_with("comparison ") {
            continue;
        }
        digest_mutations_tested += 1;
        let flipped = flip_one_hex_nibble(token);
        let mut mutated_tokens = tokens.clone();
        mutated_tokens[token_index] = &flipped;
        let mutated_line = mutated_tokens.join(" ");
        let mut mutated_lines = lines.clone();
        mutated_lines[line_index] = &mutated_line;
        let mut mutated_lock = mutated_lines.join("\n");
        if original_lock_text.ends_with('\n') {
            mutated_lock.push('\n');
        }
        fs::write(&lock_path, &mutated_lock).unwrap();

        let check_tampered = run_omega(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
        );
        assert!(
            !check_tampered.status.success(),
            "1-byte lockfile digest tamper on line {line_index} (`{line}`) must fail closed in --check:\n{}",
            combined_output(&check_tampered)
        );

        let audit_tampered = run_omega(
            &application_directory,
            &["packages", "audit", "--offline", "--target", target_name],
        );
        // `packages audit` is observational across compiler upgrades (it checks fresh
        // policy against the lock even when the lock's `compiler` identity differs, while
        // `omega --check` above MUST still fail closed on any `compiler` digest tamper).
        // Every other lockfile digest (source, content, package, acceptance, decisions)
        // must fail closed in `packages audit` as well.
        if !line.trim_start().starts_with("compiler ") {
            assert!(
                !audit_tampered.status.success(),
                "1-byte lockfile digest tamper on line {line_index} (`{line}`) must fail closed in packages audit:\n{}",
                combined_output(&audit_tampered)
            );
        }
    }
    assert!(
        digest_mutations_tested >= 4,
        "expected at least 4 digest lines in omega.lock, found {digest_mutations_tested}:\n{original_lock_text}"
    );
    fs::write(&lock_path, &original_lock_bytes).unwrap();

    // Control D: a dependency's own `omega.lock` carries zero authority for its consumer.
    let package_d_directory = scratch.path().join("pkg_d");
    let lock_package_d = run_omega(
        &package_d_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        lock_package_d.status.success(),
        "{}",
        combined_output(&lock_package_d)
    );
    assert!(package_d_directory.join("omega.lock").is_file());

    let other_target = if target_name == "linux_arm64" {
        "linux_x86_64"
    } else {
        "linux_arm64"
    };
    let lock_package_d_other = run_omega(
        &package_d_directory,
        &["packages", "update", "--offline", "--target", other_target],
    );
    assert!(
        lock_package_d_other.status.success(),
        "{}",
        combined_output(&lock_package_d_other)
    );
    let check_other_on_application = run_omega(
        &application_directory,
        &[
            "--check",
            "--offline",
            "--target",
            other_target,
            "build.omg",
        ],
    );
    assert!(
        !check_other_on_application.status.success(),
        "dependency lockfile must not grant target acceptance to consumer:\n{}",
        combined_output(&check_other_on_application)
    );

    // Baseline check still passes cleanly once restored.
    let restored_check = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(
        restored_check.status.success(),
        "{}",
        combined_output(&restored_check)
    );
}

#[test]
fn privacy_controls_refuse_private_types_domains_traits_machines_and_undeclared_unsafe() {
    let target_name = host_target_name();
    let scratch = TemporaryDirectory::create("torture-privacy-controls", false).unwrap();

    write_file(
        &scratch.path().join("vault/build.omg"),
        &build_package_file("vault", &[]),
    );
    let valid_vault_main = r#"data PrivateRecord [copy] { secret: u64; }
data PrivateAlias = u64;
const PRIVATE_LEN: u64 = 4u64;
public data Token [copy] { value: u64; }
domain Token::PrivateDomain requires self.value > 0;
trait PrivateTrait {
    machine hidden_op() -> u64 { 1u64 }
}
machine private_machine() -> u64 { 99u64 }
public machine public_entry() -> u64 { 7u64 }
"#;
    write_file(&scratch.path().join("vault/main.omg"), valid_vault_main);

    let application_directory = scratch.path().join("consumer");
    write_file(
        &application_directory.join("build.omg"),
        &build_application_file("consumer", target_name, &[("../vault", "vault")]),
    );
    let valid_consumer_main =
        "use {vault}/main.omg as vault;\nmachine main() {\n    _ = |vault|::public_entry();\n}\n";
    write_file(&application_directory.join("main.omg"), valid_consumer_main);

    // Positive baseline.
    let baseline_update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        baseline_update.status.success(),
        "{}",
        combined_output(&baseline_update)
    );
    let baseline_check = run_omega(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert!(
        baseline_check.status.success(),
        "{}",
        combined_output(&baseline_check)
    );

    // Remove lock so each negative twin is checked cleanly against current source.
    fs::remove_file(application_directory.join("omega.lock")).unwrap();

    // Negative twins 1-4: consumer attempting to access private type, private domain,
    // private trait, or private machine across package boundary.
    let forbidden_consumer_cases = [
        (
            "private type",
            "use {vault}/main.omg as vault;\nmachine main() {\n    let leaked: |vault|::PrivateRecord = |vault|::PrivateRecord { secret: 1u64 };\n}\n",
        ),
        (
            "private domain",
            "use {vault}/main.omg as vault;\nmachine inspect_token(token: |vault|::Token in |vault|::Token::PrivateDomain) -> u64 { token.value }\nmachine main() {\n    _ = |vault|::public_entry();\n}\n",
        ),
        (
            "private trait",
            "use {vault}/main.omg as vault;\nLocalImpl satisfies |vault|::PrivateTrait {}\nmachine main() {\n    _ = |vault|::public_entry();\n}\n",
        ),
        (
            "private machine",
            "use {vault}/main.omg as vault;\nmachine main() {\n    _ = |vault|::private_machine();\n}\n",
        ),
        (
            "private type alias",
            "use {vault}/main.omg as vault;\nmachine main() {\n    let leaked: |vault|::PrivateAlias = 1u64;\n    _ = leaked;\n}\n",
        ),
        (
            "private const array length",
            "use {vault}/main.omg as vault;\nmachine main() {\n    let leaked: [u8; |vault|::PRIVATE_LEN] = [0u8; 4];\n    _ = leaked;\n}\n",
        ),
        (
            "private domain cast",
            "use {vault}/main.omg as vault;\nmachine main() {\n    let token = |vault|::Token { value: 1u64 };\n    let _ = token as +|vault|::Token::PrivateDomain;\n}\n",
        ),
    ];
    for (label, consumer_source) in forbidden_consumer_cases {
        write_file(&application_directory.join("main.omg"), consumer_source);
        let rejected = run_omega(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
        );
        assert!(
            !rejected.status.success(),
            "cross-package access to {label} must fail closed:\n{}",
            combined_output(&rejected)
        );
    }
    write_file(&application_directory.join("main.omg"), valid_consumer_main);

    // Negative twin 5: public API in `vault` leaking a private type in its signature must fail closed.
    write_file(
        &scratch.path().join("vault/main.omg"),
        &format!(
            "{valid_vault_main}\npublic machine leaked_signature() -> PrivateRecord {{ PrivateRecord {{ secret: 1u64 }} }}\n"
        ),
    );
    let leaked_api_update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        !leaked_api_update.status.success(),
        "public signature leaking private type across package boundary must fail closed:\n{}",
        combined_output(&leaked_api_update)
    );
    write_file(&scratch.path().join("vault/main.omg"), valid_vault_main);

    // Negative twin 6: undeclared Unsafe across package boundary must fail closed.
    let unsafe_scratch = TemporaryDirectory::create("torture-unsafe-boundary", false).unwrap();
    write_file(
        &unsafe_scratch.path().join("unsafe_dep/build.omg"),
        r#"use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/language/core/process/external_binding.omg as native;
use main.omg as dep;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "unsafe_dep" };
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(plan);
    Build::bind_native::<|dep|::RawGate::poke>(plan, linux_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "getpid", version: "GLIBC_2.2.5"
        } });
}
"#,
    );
    write_file(
        &unsafe_scratch.path().join("unsafe_dep/main.omg"),
        r#"use {omega}/language/core/memory/unsafe.omg as trust;
public boundary trait RawGate {
    machine poke() -> i32 reaches |trust|::ForeignCodeExecution;
}
public machine trigger() -> i32 reaches |trust|::ForeignCodeExecution {
    RawGate::poke()
}
"#,
    );
    let unsafe_consumer = unsafe_scratch.path().join("consumer");
    write_file(
        &unsafe_consumer.join("build.omg"),
        &build_application_file(
            "consumer",
            "linux_x86_64",
            &[("../unsafe_dep", "unsafe_dep")],
        ),
    );
    write_file(
        &unsafe_consumer.join("main.omg"),
        "use {unsafe_dep}/main.omg as unsafe_dep;\nmachine main() {\n    _ = |unsafe_dep|::trigger();\n}\n",
    );
    let rejected_unsafe_check = run_omega(
        &unsafe_consumer,
        &[
            "--check",
            "--offline",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    assert!(
        !rejected_unsafe_check.status.success(),
        "undeclared Unsafe across package boundary must fail closed in --check:\n{}",
        combined_output(&rejected_unsafe_check)
    );
    let rejected_unsafe_update = run_omega(
        &unsafe_consumer,
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
        ],
    );
    assert!(
        !rejected_unsafe_update.status.success(),
        "undeclared Unsafe across package boundary must fail closed in packages update:\n{}",
        combined_output(&rejected_unsafe_update)
    );
}

#[test]
fn packages_update_and_audit_produce_byte_identical_lockfile_and_report() {
    let target_name = host_target_name();
    let scratch = TemporaryDirectory::create("torture-lock-determinism", false).unwrap();
    stage_diamond_with_alias_shadowing(scratch.path(), target_name);
    let application_directory = scratch.path().join("app");
    let lock_path = application_directory.join("omega.lock");

    let first_update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        first_update.status.success(),
        "{}",
        combined_output(&first_update)
    );
    let lock_after_cold_first = fs::read(&lock_path).unwrap();

    // Cold re-generation from scratch (no prior lock) must be byte-identical.
    fs::remove_file(&lock_path).unwrap();
    let cold_second_update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        cold_second_update.status.success(),
        "{}",
        combined_output(&cold_second_update)
    );
    let lock_after_cold_second = fs::read(&lock_path).unwrap();
    assert_eq!(
        lock_after_cold_first, lock_after_cold_second,
        "running cold `omega packages update` twice must produce byte-identical omega.lock"
    );

    // Warm re-generation from an existing lock must stabilize and stay byte-identical
    // across repeated `omega packages update` runs.
    let warm_first_update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        warm_first_update.status.success(),
        "{}",
        combined_output(&warm_first_update)
    );
    let lock_after_warm_first = fs::read(&lock_path).unwrap();

    let warm_second_update = run_omega(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(
        warm_second_update.status.success(),
        "{}",
        combined_output(&warm_second_update)
    );
    let lock_after_warm_second = fs::read(&lock_path).unwrap();
    assert_eq!(
        lock_after_warm_first, lock_after_warm_second,
        "running warm `omega packages update` twice must produce byte-identical omega.lock"
    );

    // Running `omega packages audit` twice must be byte-identical and leave omega.lock untouched.
    let first_audit = run_omega(
        &application_directory,
        &["packages", "audit", "--offline", "--target", target_name],
    );
    assert!(
        first_audit.status.success(),
        "{}",
        combined_output(&first_audit)
    );
    let second_audit = run_omega(
        &application_directory,
        &["packages", "audit", "--offline", "--target", target_name],
    );
    assert!(
        second_audit.status.success(),
        "{}",
        combined_output(&second_audit)
    );
    assert_eq!(
        first_audit.stdout, second_audit.stdout,
        "running `omega packages audit` twice must produce byte-identical output"
    );
    assert_eq!(
        fs::read(&lock_path).unwrap(),
        lock_after_warm_second,
        "`omega packages audit` must not mutate omega.lock"
    );
}
