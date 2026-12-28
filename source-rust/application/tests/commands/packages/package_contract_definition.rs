// Verifies that package review retains core toolchain definitions and policy comparisons used in public invariants and contracts while refusing unreviewed local definitions in those positions.
use super::{package_manifest, project};

fn check_uefi_range_update(
    directory_prefix: &str,
    api_source: &str,
    expected_accepted: bool,
    expected_diagnostic: &str,
) {
    let (accepted, diagnostic) = project::check(
        directory_prefix,
        &[
            ("build.omg", &package_manifest("ranges")),
            ("range.omg", api_source),
        ],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "uefi_x86_64",
            "--project",
            ".",
        ],
    );
    assert_eq!(accepted, expected_accepted, "{diagnostic}");
    if !expected_accepted {
        assert!(diagnostic.contains(expected_diagnostic), "{diagnostic}");
    }
}

#[test]
fn review_identifies_the_owner_of_a_definition_used_by_a_public_invariant() {
    let core_declaration = "use {omega}/language/core/memory/region.omg as region;";
    let local_declaration = r#"use {omega}/language/core/proof/foundation.omg as proof;
        let no_wrap(base: address, length: u64): |proof|::Strict<0> =
            embed(base) + embed(length) <= address::Bound;"#;
    for (declaration, predicate, expected_accepted) in [
        (core_declaration, "|region|::no_wrap", true),
        (local_declaration, "no_wrap", false),
    ] {
        let api_source = format!(
            "{declaration}
             public data Span requires {predicate}(self.base, self.length) {{
                 base: address;
                 length: u64;
             }}"
        );
        check_uefi_range_update(
            "review-contract-definition",
            &api_source,
            expected_accepted,
            "a complete public contract-call signature",
        );
    }
}

/// A comparison over a policy-qualified integer is a call to a generic
/// operator the bundled library declares
/// (numeric_values.md, "Policy domains"), applied at the operand's carrier.
/// Review keeps that declaration and its type argument, so a public contract
/// may bound a `Trapping` offset. A generic machine the package declares for
/// itself has no reviewed record to name, and applying it in a public
/// contract stays refused.
#[test]
fn review_retains_a_core_policy_comparison_in_a_public_contract() {
    let core_api = "use {omega}/language/core/numeric/numeric_policy.omg;
        public machine bounded(offset: u64 in |numeric_policy|::Trapping) -> u64
        requires offset <= 8
        { offset as - |numeric_policy|::Trapping }";
    let local_api = "public machine within<T>(value: T, limit: T) -> bool8 { true }
        public machine bounded(offset: u64) -> u64
        requires within::<u64>(offset, 8)
        { offset }";
    for (api_source, expected_accepted) in [(core_api, true), (local_api, false)] {
        check_uefi_range_update(
            "review-contract-policy-comparison",
            api_source,
            expected_accepted,
            "the checked named target of a contract call",
        );
    }
}
