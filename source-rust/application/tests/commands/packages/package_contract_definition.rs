//! Review retains exact toolchain definitions used in public invariants.
use super::project;

#[test]
fn review_identifies_the_owner_of_a_definition_used_by_a_public_invariant() {
    let build = r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "ranges" }; }"#;
    let core = "use {omega}/language/core/extent.omg as extent;";
    let local = r#"use {omega}/language/core/foundation.omg as proof;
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
    let core = "use {omega}/language/core/numeric_policy/numeric_policy.omg;
        public machine bounded(offset: u64 in |numeric_policy|::Trapping) -> u64
        requires offset <= 8
        { offset as - |numeric_policy|::Trapping }";
    let local = "public machine within<T>(value: T, limit: T) -> bool { true }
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
                diagnostic.contains("the checked nominal target of a contract call"),
                "{diagnostic}"
            );
        }
    }
}

/// Floating-point comparisons such as `value == value && value >= 0.0 && value < 1000000000.0`
/// resolve to non-generic public operator machines in the bundled float library and carry
/// unsuffixed floating literals whose width comes from the operator's `f64` parameter.
/// Package review retains both the checked operator target and the parameter-landed literal width,
/// while still refusing a private helper called in a public contract.
#[test]
fn review_retains_float_comparisons_with_unsuffixed_literals_in_public_contracts() {
    let build = r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "floats" }; }"#;
    let public_float = "use {omega}/language/core/float_operations.omg;
        public machine bounded(value: f64) -> i32
        requires value == value && value >= 0.0 && value < 1000000000.0
        { |float_operations|::I32::from_f64(value) }";
    let private_helper = "machine hidden(value: f64) -> bool { value >= 0.0 }
        public machine bounded(value: f64) -> f64
        requires hidden(value)
        { value }";
    for (api, expected) in [(public_float, true), (private_helper, false)] {
        let (accepted, diagnostic) = project::check(
            "review-contract-float-comparison",
            &[("build.omg", build), ("float_api.omg", api)],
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
