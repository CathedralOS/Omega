// We run each `fixtures/source_obligations/` accept/reject pair through
// `omega --check` to verify that valid programs pass and invalid ones fail at
// their expected obligation.
use super::{Program, project};

fn check_twins(case_name: &str, diagnostic: &str) {
    let root = project::fixture_directory("source_obligations");
    for (tier, expected_code) in [("accept", 0), ("reject", 1)] {
        let directory = root.join(tier).join(case_name);
        let entry = if directory.join("build.omg").is_file() {
            "build.omg"
        } else {
            "main.omg"
        };
        let output = project::omega(
            &directory,
            &["--check", "--target", "windows_x86_64", entry],
        );
        let message = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(expected_code),
            "{case_name}/{tier}: {message}"
        );
        if expected_code == 1 {
            assert!(message.contains(diagnostic), "{case_name}: {message}");
        }
    }
}

#[test]
fn suspension() {
    check_twins(
        "suspension",
        "storage is changed while a conflicting reference remains live",
    );
}

#[test]
fn reviewed_reference_predicate() {
    check_twins(
        "reviewed_predicate",
        "cannot prove requires contract for call read from main",
    );
    let scratch_directory = project::stage(
        "reviewed-reference-predicate",
        &[
            (
                "build.omg",
                include_str!(
                    "../../fixtures/source_obligations/accept/reviewed_predicate/build.omg"
                ),
            ),
            (
                "main.omg",
                include_str!(
                    "../../fixtures/source_obligations/accept/reviewed_predicate/main.omg"
                ),
            ),
        ],
    );
    let output = project::omega(
        scratch_directory.path(),
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--target",
            "windows_x86_64",
        ],
    );
    // The first update can request review. Both outcomes must have checked
    // the contract and produced the review document.
    assert!(
        scratch_directory
            .path()
            .join("build/package-manager/review-windows_x86_64.txt")
            .is_file(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn qualified_field() {
    check_twins(
        "qualified_field",
        "storage is changed while a conflicting reference remains live",
    );
}

#[test]
fn indexed_address() {
    check_twins(
        "indexed_address",
        "a borrow uses one place as both mutable and read-only while local borrow `held` is still active",
    );
}

#[test]
fn owned_address() {
    check_twins(
        "owned_address",
        "address_of needs an ordinary reference to addressable storage",
    );
}

#[test]
fn projected_store() {
    check_twins("projected_store", "grants shared access only");
}

#[test]
fn write_only_reference_field() {
    check_twins(
        "write_descriptor",
        "cannot read stored contents through write-only access",
    );
}

#[test]
fn generic_dispatch() {
    check_twins(
        "generic_dispatch",
        "this dispatch does not cover case `Flag`",
    );
}

#[test]
fn generic_dispatch_result() {
    check_twins(
        "generic_dispatch_result",
        "the machine's result expects `Element` but got `u32`",
    );
}

#[test]
fn activation() {
    check_twins("activation", "grants shared access only");
}

#[test]
fn carrier() {
    check_twins(
        "carrier",
        "opaque type cannot contain fields with independent ownership or cleanup",
    );
}

// Declaration depth, generic reuse, and storage cycles are different facts.
#[test]
fn carrier_depth_and_recursion() {
    use std::fmt::Write;
    let build = include_str!("../../fixtures/source_obligations/accept/carrier/build.omg");
    let mut declarations = String::from(
        "use {omega}/language/core/memory/representation.omg;\n\
         public boundary data Token;\n\
         public data Layer<Value> { value: Value; }\n\
         public data Link0 { bits: u32; }\n",
    );
    for index in 1..=144 {
        writeln!(
            declarations,
            "public data Link{index} {{ value: Link{}; }}",
            index - 1
        )
        .unwrap();
    }
    for (field, expected_code) in [("Link144", 0), ("Storage", 1)] {
        let source = format!(
            "{declarations}public data Storage {{ value: Layer<Layer<{field}>>; }}\n\
             public TokenStorage satisfies |representation|::OpaqueRepresentation<Token, Storage> {{ }}\n\
             public machine entry() {{}}\n"
        );
        let (_, output, message) = project::stage_and_run(
            "carrier-graph",
            &[("build.omg", build), ("main.omg", &source)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(
            output.status.code(),
            Some(expected_code),
            "{field}: {message}"
        );
        if expected_code != 0 {
            assert!(
                message.contains(
                    "opaque type cannot contain fields with independent ownership or cleanup"
                ),
                "{message}"
            );
        }
    }
}

#[test]
fn carrier_selection_requires_a_named_witness_and_structural_copy() {
    let base_build = include_str!("../../fixtures/source_obligations/accept/carrier/build.omg");
    for (operand, leaf_property, expected_refusal) in [
        (
            "Storage",
            "[copy]",
            Some("must name one visible OpaqueRepresentation conformance"),
        ),
        (
            "TokenStorage",
            "",
            Some("copyable opaque type must have a structurally copyable underlying type"),
        ),
        ("TokenStorage", "[copy]", None),
    ] {
        let build = base_build.replace("::TokenStorage", &format!("::{operand}"));
        let source = format!(
            "use {{omega}}/language/core/memory/representation.omg;\n\
             public boundary data Token [copy];\n\
             public data Word {leaf_property} {{ bits: u32; }}\n\
             public data Storage [copy] {{ value: Word; }}\n\
             public TokenStorage satisfies |representation|::OpaqueRepresentation<Token, Storage> {{ }}\n\
             public machine entry() {{}}\n"
        );
        let (_, output, message) = project::stage_and_run(
            "carrier-selection",
            &[("build.omg", &build), ("main.omg", &source)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(
            output.status.code(),
            Some(i32::from(expected_refusal.is_some())),
            "{operand}: {message}"
        );
        if let Some(reason) = expected_refusal {
            assert!(message.contains(reason), "{message}");
        }
    }
}

#[test]
fn rotated_parameters_preserve_the_current_lenders() {
    let body = include_str!("../../fixtures/borrows/run/rotating_parameters/main.omg");
    Program::new(body, &[]).assert_both_return();
}

#[test]
fn rotated_parameters_cannot_lend_one_slot_twice() {
    let body = include_str!("../../fixtures/borrows/run/rotating_parameters/main.omg");
    let aliased = body.replace("finish(previous, current)", "finish(previous, previous)");
    let output = Program::new(&aliased, &[]).check();
    let diagnostic = project::combined_output(&output);
    assert_eq!(output.status.code(), Some(1), "{diagnostic}");
    assert!(diagnostic.contains("conflicting loans"), "{diagnostic}");
}
