// Torture suite for multi-level transitive package graphs, diamond deduplication,
// requester-local alias shadowing, Build-vs-Product edge isolation, single-byte
// source and lockfile digest tamper controls, cross-package privacy and Unsafe
// boundaries, and byte-identical lockfile/audit determinism.

use super::{
    application_manifest_with_dependencies, assert_omega_with_library_fails,
    assert_omega_with_library_succeeds, package_manifest_with_dependencies, project,
    run_omega_with_library,
};

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;

fn write_file(path: &Path, contents: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, contents).unwrap();
}

/// Stages a 4-level transitive chain: `app_a -> pkg_b (b_dep) -> pkg_c (c_dep) -> pkg_d (d_dep)`.
fn stage_four_level_chain(root_directory: &Path, target_name: &str) {
    project::write(
        root_directory,
        &[
            (
                "pkg_d/build.omg",
                &package_manifest_with_dependencies("pkg_d", &[]),
            ),
            (
                "pkg_d/main.omg",
                "// leaf package\npublic data Seed [copy] { base: i32; }\npublic machine leaf_seed() -> Seed\n    ensures result.base == 11\n{\n    Seed { base: 11 }\n}\npublic machine add_leaf(value: i32) -> i32\n    requires value >= 0 && value <= 1000\n    ensures result == value + 11\n{\n    value + 11\n}\n",
            ),
            (
                "pkg_c/build.omg",
                &package_manifest_with_dependencies("pkg_c", &[("../pkg_d", "d_dep")]),
            ),
            (
                "pkg_c/main.omg",
                "use {d_dep}/main.omg as leaf;\npublic machine step_c() -> i32\n    ensures result == 22\n{\n    let seed: |leaf|::Seed = |leaf|::leaf_seed();\n    |leaf|::add_leaf(seed.base)\n}\n",
            ),
            (
                "pkg_b/build.omg",
                &package_manifest_with_dependencies("pkg_b", &[("../pkg_c", "c_dep")]),
            ),
            (
                "pkg_b/main.omg",
                "use {c_dep}/main.omg as mid;\npublic machine step_b() -> i32\n    ensures result == 42\n{\n    |mid|::step_c() + 20\n}\n",
            ),
            (
                "app_a/build.omg",
                &application_manifest_with_dependencies(
                    "app_a",
                    target_name,
                    &[("../pkg_b", "b_dep")],
                ),
            ),
            (
                "app_a/main.omg",
                "use {b_dep}/main.omg as direct;\nmachine main() {\n    _ = |direct|::step_b();\n}\n",
            ),
        ],
    );
}

/// Stages a 4-level diamond with 3-level requester-local alias shadowing:
/// `app --(kit)--> left --(kit)--> mid --(kit)--> leaf`
/// `app --(wing)--> right --(shared_mid)--> mid --(kit)--> leaf`
fn stage_diamond_with_alias_shadowing(root_directory: &Path, target_name: &str) {
    project::write(
        root_directory,
        &[
            (
                "leaf/build.omg",
                &package_manifest_with_dependencies("leaf", &[]),
            ),
            (
                "leaf/main.omg",
                "public data Stamp [copy] { code: i32; }\npublic machine make_stamp(code: i32) -> Stamp { Stamp { code: code } }\npublic machine leaf_value() -> i32 ensures result == 3 { 3 }\n",
            ),
            (
                "mid/build.omg",
                &package_manifest_with_dependencies("mid", &[("../leaf", "kit")]),
            ),
            (
                "mid/main.omg",
                "use {kit}/main.omg as leaf;\npublic data Badge [copy] { score: i32; }\npublic machine make_badge(extra: i32) -> Badge\n    requires extra >= 0 && extra <= 1000\n    ensures result.score == extra + 3\n{\n    Badge { score: |leaf|::leaf_value() + extra }\n}\npublic machine combine_badges(first: Badge, second: Badge) -> i32\n    requires first.score >= 0 && first.score <= 1000 && second.score >= 0 && second.score <= 1000\n{\n    first.score + second.score\n}\n",
            ),
            (
                "left/build.omg",
                &package_manifest_with_dependencies("left", &[("../mid", "kit")]),
            ),
            (
                "left/main.omg",
                "use {kit}/main.omg as mid;\npublic machine left_badge() -> |mid|::Badge\n    ensures result.score == 13\n{\n    |mid|::make_badge(10)\n}\npublic machine join_pair(first: |mid|::Badge, second: |mid|::Badge) -> i32\n    requires first.score >= 0 && first.score <= 1000 && second.score >= 0 && second.score <= 1000\n{\n    |mid|::combine_badges(first, second)\n}\n",
            ),
            (
                "right/build.omg",
                &package_manifest_with_dependencies("right", &[("../mid", "shared_mid")]),
            ),
            (
                "right/main.omg",
                "use {shared_mid}/main.omg as mid;\npublic machine right_badge() -> |mid|::Badge\n    ensures result.score == 23\n{\n    |mid|::make_badge(20)\n}\n",
            ),
            (
                "app/build.omg",
                &application_manifest_with_dependencies(
                    "app",
                    target_name,
                    &[("../left", "kit"), ("../right", "wing")],
                ),
            ),
            (
                "app/main.omg",
                "use {kit}/main.omg as left_pkg;\nuse {wing}/main.omg as right_pkg;\nmachine main() {\n    _ = |left_pkg|::join_pair(|left_pkg|::left_badge(), |right_pkg|::right_badge());\n}\n",
            ),
        ],
    );
}

#[test]
fn four_level_transitive_chain_enforces_direct_visibility_and_executes() {
    let target_name = project::host_target_name();
    let scratch_directory = TemporaryDirectory::create("torture-four-level-chain", false).unwrap();
    stage_four_level_chain(scratch_directory.path(), target_name);
    let application_directory = scratch_directory.path().join("app_a");

    assert_omega_with_library_succeeds(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );

    let lock_text = fs::read_to_string(application_directory.join("omega.lock")).unwrap();
    for expected_package in ["app_a", "pkg_b", "pkg_c", "pkg_d"] {
        assert!(
            lock_text.contains(&format!("name \"{expected_package}\"")),
            "expected `{expected_package}` in omega.lock:\n{lock_text}"
        );
    }

    assert_omega_with_library_succeeds(
        &application_directory,
        &["packages", "audit", "--offline", "--target", target_name],
    );
    assert_omega_with_library_succeeds(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert_omega_with_library_succeeds(
        &application_directory,
        &["run", "--target", target_name, "build.omg"],
    );

    // Negative twins: direct import of transitive-only dependencies must fail closed.
    let original_application_main =
        fs::read_to_string(application_directory.join("main.omg")).unwrap();
    for forbidden_import in [
        "use {d_dep}/main.omg as leaked;\nmachine main() { _ = |leaked|::add_leaf(1); }\n",
        "use {pkg_d}/main.omg as leaked;\nmachine main() { _ = |leaked|::add_leaf(1); }\n",
        "use {c_dep}/main.omg as leaked;\nmachine main() { _ = |leaked|::step_c(); }\n",
    ] {
        write_file(&application_directory.join("main.omg"), forbidden_import);
        assert_omega_with_library_fails(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
            &format!("transitive-only import must be refused: {forbidden_import}"),
        );
    }
    write_file(
        &application_directory.join("main.omg"),
        &original_application_main,
    );

    // Intermediate package `pkg_b` also cannot bypass `pkg_c` to reach `pkg_d`.
    let package_b_main_path = scratch_directory.path().join("pkg_b/main.omg");
    let original_package_b_main = fs::read_to_string(&package_b_main_path).unwrap();
    write_file(
        &package_b_main_path,
        "use {d_dep}/main.omg as leaked;\npublic machine step_b() -> i32 { |leaked|::add_leaf(1) }\n",
    );
    assert_omega_with_library_fails(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
        "intermediate transitive-only import must fail closed",
    );
    write_file(&package_b_main_path, &original_package_b_main);
}

#[test]
fn four_level_diamond_and_requester_local_alias_shadowing() {
    let target_name = project::host_target_name();
    let scratch_directory = TemporaryDirectory::create("torture-diamond-shadow", false).unwrap();
    stage_diamond_with_alias_shadowing(scratch_directory.path(), target_name);
    let application_directory = scratch_directory.path().join("app");

    assert_omega_with_library_succeeds(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );

    let lock_text = fs::read_to_string(application_directory.join("omega.lock")).unwrap();
    // Every package in the diamond must appear exactly once in the source table.
    let package_entry_count = lock_text.matches("\npackage\nsource\nname \"").count();
    assert_eq!(
        package_entry_count, 5,
        "diamond must deduplicate to 5 unique packages (app, left, right, mid, leaf):\n{lock_text}"
    );

    assert_omega_with_library_succeeds(
        &application_directory,
        &["packages", "audit", "--offline", "--target", target_name],
    );
    assert_omega_with_library_succeeds(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert_omega_with_library_succeeds(
        &application_directory,
        &["run", "--target", target_name, "build.omg"],
    );

    // Negative twin: duplicate alias inside the same requester must fail closed.
    let duplicate_scratch = TemporaryDirectory::create("torture-duplicate-alias", false).unwrap();
    stage_diamond_with_alias_shadowing(duplicate_scratch.path(), target_name);
    let duplicate_application = duplicate_scratch.path().join("app");
    write_file(
        &duplicate_application.join("build.omg"),
        &application_manifest_with_dependencies(
            "app",
            target_name,
            &[("../left", "kit"), ("../right", "kit")],
        ),
    );
    assert_omega_with_library_fails(
        &duplicate_application,
        &["packages", "update", "--offline", "--target", target_name],
        "duplicate alias in same requester must fail closed",
    );
    assert_omega_with_library_fails(
        &duplicate_application,
        &["--check", "--offline", "--target", target_name, "build.omg"],
        "duplicate alias in same requester must fail closed in --check",
    );
}

#[test]
fn build_vs_product_edge_isolation() {
    let target_name = project::host_target_name();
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
    let scratch_directory = project::stage(
        "torture-build-product-iso",
        &[
            (
                "build_tool/build.omg",
                &package_manifest_with_dependencies("build_tool", &[]),
            ),
            (
                "build_tool/main.omg",
                "public machine build_flag() -> bool8 { true }\n",
            ),
            (
                "prod_lib/build.omg",
                &package_manifest_with_dependencies("prod_lib", &[]),
            ),
            (
                "prod_lib/main.omg",
                "public machine product_answer() -> i32 { 77 }\n",
            ),
            (
                "app/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    mutable tool_req: DependencyDescription = |dependency|::from_source(Source::Path { location: "../build_tool" });
    |dependency|::with_alias(@mutable tool_req, "tool_kit");
    _ = Build::dependency(plan, tool_req);
    plan.product = BuildProduct::InterpretedBuild { entry: "stage.omg" };
}
"#,
            ),
            ("app/stage.omg", &valid_stage),
            ("app/main.omg", valid_main),
        ],
    );
    let application_directory = scratch_directory.path().join("app");

    assert_omega_with_library_succeeds(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
    assert_omega_with_library_succeeds(
        &application_directory,
        &["run", "--target", target_name, "build.omg"],
    );

    // Negative twin 1: Product attempting to import Build-only dependency `{tool_kit}` must fail closed.
    write_file(
        &application_directory.join("main.omg"),
        "use {tool_kit}/main.omg as leaked_tool;\nmachine main() {\n    _ = |leaked_tool|::build_flag();\n}\n",
    );
    assert_omega_with_library_fails(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
        "Product must not import Build-only dependency",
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
    assert_omega_with_library_fails(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
        "Build stage must not import Product-only dependency",
    );
}

fn flip_one_hex_nibble(hex_token: &str) -> String {
    let mut characters: Vec<char> = hex_token.chars().collect();
    characters[0] = if characters[0] == '0' { '1' } else { '0' };
    characters.into_iter().collect()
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
    let target_name = project::host_target_name();
    let scratch_directory = TemporaryDirectory::create("torture-tamper-controls", false).unwrap();
    stage_four_level_chain(scratch_directory.path(), target_name);
    let application_directory = scratch_directory.path().join("app_a");

    assert_omega_with_library_succeeds(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );

    let lock_path = application_directory.join("omega.lock");
    let original_lock_bytes = fs::read(&lock_path).unwrap();
    let original_lock_text = String::from_utf8(original_lock_bytes.clone()).unwrap();

    // Control A: 1-byte source mutation in deep transitive leaf `pkg_d/main.omg` (both code and comment).
    let leaf_main_path = scratch_directory.path().join("pkg_d/main.omg");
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
        assert_omega_with_library_fails(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
            &format!(
                "1-byte {label} in locked transitive dependency pkg_d/main.omg must fail closed"
            ),
        );
        assert_eq!(
            fs::read(&lock_path).unwrap(),
            original_lock_bytes,
            "failed --check must not modify omega.lock"
        );
    }
    write_file(&leaf_main_path, &original_leaf_main);

    // Control B: 1-byte source mutation in intermediate `pkg_b/build.omg`.
    let mid_build_path = scratch_directory.path().join("pkg_b/build.omg");
    let original_mid_build = fs::read_to_string(&mid_build_path).unwrap();
    write_file(&mid_build_path, &format!("{original_mid_build} "));
    assert_omega_with_library_fails(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
        "1-byte mutation in locked pkg_b/build.omg must fail closed",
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

        assert_omega_with_library_fails(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
            &format!(
                "1-byte lockfile digest tamper on line {line_index} (`{line}`) must fail closed in --check"
            ),
        );

        let audit_tampered = run_omega_with_library(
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
                project::combined_output(&audit_tampered)
            );
        }
    }
    assert!(
        digest_mutations_tested >= 4,
        "expected at least 4 digest lines in omega.lock, found {digest_mutations_tested}:\n{original_lock_text}"
    );
    fs::write(&lock_path, &original_lock_bytes).unwrap();

    // Control D: a dependency's own `omega.lock` carries zero authority for its consumer.
    let package_d_directory = scratch_directory.path().join("pkg_d");
    assert_omega_with_library_succeeds(
        &package_d_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert!(package_d_directory.join("omega.lock").is_file());

    let other_target = if target_name == "linux_arm64" {
        "linux_x86_64"
    } else {
        "linux_arm64"
    };
    assert_omega_with_library_succeeds(
        &package_d_directory,
        &["packages", "update", "--offline", "--target", other_target],
    );
    assert_omega_with_library_fails(
        &application_directory,
        &[
            "--check",
            "--offline",
            "--target",
            other_target,
            "build.omg",
        ],
        "dependency lockfile must not grant target acceptance to consumer",
    );

    // Baseline check still passes cleanly once restored.
    assert_omega_with_library_succeeds(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
    );
}

#[test]
fn privacy_controls_refuse_private_types_domains_traits_machines_and_undeclared_unsafe() {
    let target_name = project::host_target_name();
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
    let valid_consumer_main =
        "use {vault}/main.omg as vault;\nmachine main() {\n    _ = |vault|::public_entry();\n}\n";
    let scratch_directory = project::stage(
        "torture-privacy-controls",
        &[
            (
                "vault/build.omg",
                &package_manifest_with_dependencies("vault", &[]),
            ),
            ("vault/main.omg", valid_vault_main),
            (
                "consumer/build.omg",
                &application_manifest_with_dependencies(
                    "consumer",
                    target_name,
                    &[("../vault", "vault")],
                ),
            ),
            ("consumer/main.omg", valid_consumer_main),
        ],
    );
    let application_directory = scratch_directory.path().join("consumer");

    // Positive baseline.
    assert_omega_with_library_succeeds(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
    );
    assert_omega_with_library_succeeds(
        &application_directory,
        &["--check", "--offline", "--target", target_name, "build.omg"],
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
        assert_omega_with_library_fails(
            &application_directory,
            &["--check", "--offline", "--target", target_name, "build.omg"],
            &format!("cross-package access to {label} must fail closed"),
        );
    }
    write_file(&application_directory.join("main.omg"), valid_consumer_main);

    // Negative twin 5: public API in `vault` leaking a private type in its signature must fail closed.
    write_file(
        &scratch_directory.path().join("vault/main.omg"),
        &format!(
            "{valid_vault_main}\npublic machine leaked_signature() -> PrivateRecord {{ PrivateRecord {{ secret: 1u64 }} }}\n"
        ),
    );
    assert_omega_with_library_fails(
        &application_directory,
        &["packages", "update", "--offline", "--target", target_name],
        "public signature leaking private type across package boundary must fail closed",
    );
    write_file(
        &scratch_directory.path().join("vault/main.omg"),
        valid_vault_main,
    );

    // Negative twin 6: undeclared Unsafe across package boundary must fail closed.
    let unsafe_scratch = project::stage(
        "torture-unsafe-boundary",
        &[
            (
                "unsafe_dep/build.omg",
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
            ),
            (
                "unsafe_dep/main.omg",
                r#"use {omega}/language/core/memory/unsafe.omg as trust;
public boundary trait RawGate {
    machine poke() -> i32 reaches |trust|::ForeignCodeExecution;
}
public machine trigger() -> i32 reaches |trust|::ForeignCodeExecution {
    RawGate::poke()
}
"#,
            ),
            (
                "consumer/build.omg",
                &application_manifest_with_dependencies(
                    "consumer",
                    "linux_x86_64",
                    &[("../unsafe_dep", "unsafe_dep")],
                ),
            ),
            (
                "consumer/main.omg",
                "use {unsafe_dep}/main.omg as unsafe_dep;\nmachine main() {\n    _ = |unsafe_dep|::trigger();\n}\n",
            ),
        ],
    );
    let unsafe_consumer = unsafe_scratch.path().join("consumer");
    assert_omega_with_library_fails(
        &unsafe_consumer,
        &[
            "--check",
            "--offline",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
        "undeclared Unsafe across package boundary must fail closed in --check",
    );
    assert_omega_with_library_fails(
        &unsafe_consumer,
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
        ],
        "undeclared Unsafe across package boundary must fail closed in packages update",
    );
}

#[test]
fn packages_update_and_audit_produce_byte_identical_lockfile_and_report() {
    let target_name = project::host_target_name();
    let scratch_directory = TemporaryDirectory::create("torture-lock-determinism", false).unwrap();
    stage_diamond_with_alias_shadowing(scratch_directory.path(), target_name);
    let application_directory = scratch_directory.path().join("app");
    let lock_path = application_directory.join("omega.lock");
    let update_arguments = ["packages", "update", "--offline", "--target", target_name];

    assert_omega_with_library_succeeds(&application_directory, &update_arguments);
    let lock_after_cold_first = fs::read(&lock_path).unwrap();

    // Cold re-generation from scratch (no prior lock) must be byte-identical.
    fs::remove_file(&lock_path).unwrap();
    assert_omega_with_library_succeeds(&application_directory, &update_arguments);
    let lock_after_cold_second = fs::read(&lock_path).unwrap();
    assert_eq!(
        lock_after_cold_first, lock_after_cold_second,
        "running cold `omega packages update` twice must produce byte-identical omega.lock"
    );

    // Warm re-generation from an existing lock must stabilize and stay byte-identical
    // across repeated `omega packages update` runs.
    assert_omega_with_library_succeeds(&application_directory, &update_arguments);
    let lock_after_warm_first = fs::read(&lock_path).unwrap();
    assert_omega_with_library_succeeds(&application_directory, &update_arguments);
    let lock_after_warm_second = fs::read(&lock_path).unwrap();
    assert_eq!(
        lock_after_warm_first, lock_after_warm_second,
        "running warm `omega packages update` twice must produce byte-identical omega.lock"
    );

    // Running `omega packages audit` twice must be byte-identical and leave omega.lock untouched.
    let audit_arguments = ["packages", "audit", "--offline", "--target", target_name];
    let first_audit = assert_omega_with_library_succeeds(&application_directory, &audit_arguments);
    let second_audit = assert_omega_with_library_succeeds(&application_directory, &audit_arguments);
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
