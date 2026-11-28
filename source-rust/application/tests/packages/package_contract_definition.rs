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
