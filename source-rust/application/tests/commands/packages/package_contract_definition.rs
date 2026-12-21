// Verifies that package review retains core toolchain definitions and policy comparisons used in public invariants and contracts while refusing unreviewed local definitions in those positions.
use super::project;

#[test]
fn review_identifies_the_owner_of_a_definition_used_by_a_public_invariant() {
    let build = r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "ranges" }; }"#;
    let core = "use {omega}/language/core/memory/extent.omg as extent;";
    let local = r#"use {omega}/language/core/proof/foundation.omg as proof;
        let no_wrap(base: address, length: u64): |proof|::Strict<0> =
            embed(base) + embed(length) <= address::Bound;"#;
    for (declaration, predicate, expected) in
        [(core, "|extent|::no_wrap", true), (local, "no_wrap", false)]
    {
        let api = format!(
            "{declaration}
             public data Span requires {predicate}(self.base, self.length) {{
                 base: address;
                 length: u64;
             }}"
        );
        let (accepted, diagnostic) = project::check(
            "review-contract-definition",
            &[("build.omg", build), ("range.omg", &api)],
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
        assert_eq!(accepted, expected, "{diagnostic}");
        if !expected {
            assert!(
                diagnostic.contains("a complete public contract-call signature"),
                "{diagnostic}"
            );
        }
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
    let build = r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "ranges" }; }"#;
    let core = "use {omega}/language/core/numeric/numeric_policy.omg;
        public machine bounded(offset: u64 in |numeric_policy|::Trapping) -> u64
        requires offset <= 8
        { offset as - |numeric_policy|::Trapping }";
    let local = "public machine within<T>(value: T, limit: T) -> bool8 { true }
        public machine bounded(offset: u64) -> u64
        requires within::<u64>(offset, 8)
        { offset }";
    for (api, expected) in [(core, true), (local, false)] {
        let (accepted, diagnostic) = project::check(
            "review-contract-policy-comparison",
            &[("build.omg", build), ("range.omg", api)],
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
        assert_eq!(accepted, expected, "{diagnostic}");
        if !expected {
            assert!(
                diagnostic.contains("the checked named target of a contract call"),
                "{diagnostic}"
            );
        }
    }
}
