use crate::program::{self, project};

const BORROWED: &str = include_str!("../../fixtures/dispatch/run/borrowed/main.omg");
const EVIDENCE: &str = include_str!("../../fixtures/dispatch/run/evidence/main.omg");
const SELECTORS: &str = include_str!("../../fixtures/dispatch/run/selectors/main.omg");
const SCHEMA: &str = include_str!("../../fixtures/dispatch/run/schema/main.omg");
const LINEAR: &str = include_str!("../../fixtures/callables/run/some_owned_job/linear_payload.omg");

const DISABLE_ALL_BUILD: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "dispatch" };
    Optimizations::disable_all(@mutable builder.optimizations);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

fn compare(source: &str) {
    let scratch = project::stage(
        "dispatch",
        &[
            ("main.omg", source),
            ("build_disabled.omg", DISABLE_ALL_BUILD),
        ],
    );
    let psi = project::observe(scratch.path(), &["run", "main.omg"]);
    assert_eq!(psi.status.code(), Some(0), "{psi:?}");
    assert!(psi.stdout.is_empty() && psi.stderr.is_empty(), "{psi:?}");
    for options in [
        &["--every-validator", "build_disabled.omg"][..],
        &["--every-validator", "main.omg"],
    ] {
        let native = project::build_and_run(scratch.path(), options);
        assert_eq!(
            native.status.code(),
            psi.status.code(),
            "{options:?}: {native:?}"
        );
        assert_eq!(native.stdout, psi.stdout, "{options:?}");
        assert_eq!(native.stderr, psi.stderr, "{options:?}");
    }
}

fn reject(source: &str, original: &str, replacement: &str, reason: &str) {
    assert_eq!(source.matches(original).count(), 1);
    let changed = source.replace(original, replacement);
    let (output, report) = program::invoke(&changed, &["--check", "--every-validator"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains(reason), "{report}");
    let lower = report.to_ascii_lowercase();
    for failure in [
        "panicked",
        "internal compiler error",
        "stack overflow",
        " ice:",
        "\nice:",
    ] {
        assert!(!lower.contains(failure), "{report}");
    }
}

#[test]
fn shared_seed_and_reborrowed_state_survive_two_wide_calls() {
    compare(BORROWED);
}

#[test]
fn named_generic_and_inherited_operations_keep_separate_selections() {
    compare(EVIDENCE);
}

#[test]
fn semantic_fields_and_cases_are_independent_of_physical_layout() {
    compare(SCHEMA);
}

#[test]
fn linear_owner_survives_two_indirect_transfers() {
    compare(LINEAR);
}

#[test]
fn generic_record_and_payload_selectors() {
    compare(SELECTORS);
}

#[test]
fn missing_field() {
    reject(
        SELECTORS,
        "::values)",
        "::absent)",
        "has no member `absent`",
    );
}

#[test]
fn missing_payload() {
    reject(
        SELECTORS,
        "::Present::value)",
        "::Present::absent)",
        "absent",
    );
}

const MEMBERS: &str = include_str!("../../fixtures/dispatch/run/members/main.omg");
const REQUIREMENT: &str = "machine read() -> u64 reaches none { 17 }";

#[test]
fn alternative_maps_are_legal() {
    compare(MEMBERS);
}

#[test]
fn missing_requirement() {
    reject(MEMBERS, REQUIREMENT, "", "ContractMismatch");
}

#[test]
fn duplicate_requirement() {
    reject(
        MEMBERS,
        REQUIREMENT,
        &format!("{REQUIREMENT} machine read() -> u64 reaches none {{ 19 }}"),
        "duplicate",
    );
}

const ACCESS: &str = include_str!("../../fixtures/dispatch/run/access/main.omg");

#[test]
fn shared_callable() {
    compare(ACCESS);
}

#[test]
fn shared_callable_cannot_demand_exclusive_access() {
    reject(
        ACCESS,
        "read(value: @u64)",
        "read(value: @mutable u64)",
        "TypeMismatch",
    );
}

const GENERIC: &str = include_str!("../../fixtures/dispatch/run/generic/main.omg");
const WIDE: &str = include_str!("../../fixtures/dispatch/run/wide/main.omg");

#[test]
fn generic_map_closes_the_static_requirement() {
    compare(GENERIC);
}

#[test]
fn wrong_generic_application() {
    reject(
        GENERIC,
        "Fixed<u8>",
        "Fixed<u16>",
        "does not satisfy `Read`",
    );
}

#[test]
fn linear_argument_and_live_borrows_cross_register_boundary() {
    compare(WIDE);
}

#[test]
fn discarded_callable_still_checks_access() {
    let unused = ACCESS.replace("(operation)(@value)", "value");
    reject(
        &unused,
        "read(value: @u64)",
        "read(value: @mutable u64)",
        "TypeMismatch",
    );
}

#[test]
fn incompatible_result() {
    reject(
        ACCESS,
        "machine(value: @u64) -> u64",
        "machine(value: @u64) -> bool8",
        "TypeMismatch",
    );
}

const COMPOSED: &str = include_str!("../../fixtures/dispatch/run/composed/main.omg");

#[test]
fn composed_maps_keep_distinct_explicit_selections() {
    compare(COMPOSED);
}

#[test]
fn composed_maps_require_the_selected_implementation() {
    reject(
        COMPOSED,
        "Layer<u8, Red>",
        "Layer<u8>",
        "does not satisfy `Paint`",
    );
}

#[test]
fn composed_maps_refuse_unrelated_or_differently_applied_selections() {
    let other =
        format!("trait Paper<T> {{ machine color(value: @T) -> u8 reaches none; }}\n{COMPOSED}");
    reject(
        &other,
        "Blue satisfies Paint<u8>",
        "Blue satisfies Paper<u8>",
        "wrong number of static arguments",
    );
    reject(
        COMPOSED,
        "Blue satisfies Paint<u8> {\n    machine color(\n        value: @u8",
        "Blue satisfies Paint<u16> {\n    machine color(\n        value: @u16",
        "wrong number of static arguments",
    );
}
