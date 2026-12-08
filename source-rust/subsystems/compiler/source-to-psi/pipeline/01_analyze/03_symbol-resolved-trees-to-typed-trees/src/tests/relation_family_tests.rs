//! A trait's relation family `R: C -> C -> |proof|::Type` types only when it is a
//! family of types, which is how the kernel declares every relation.

use diagnostics::{RefusalKind, TypingRefusalKind};

#[test]
fn a_relation_family_ends_in_core_type() {
    let source_for = |result: &str| {
        format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;
                 trait Reflexive<C, R: C -> C -> {result}> {{
                     machine reflexive(value: C) ensures R(value, value);
                 }}"
        )
    };
    let family = |source: &str| {
        super::qualified_operator_home_tests::packages_diagnostic(
            &[
                (
                    0,
                    "proof/foundation.omg",
                    include_str!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../../../../../../../source/library/core/proof/foundation.omg"
                    )),
                ),
                (31, "relation.omg", source),
            ],
            &[],
        )
    };
    family(&source_for("|proof|::Type")).expect("a family of types is a relation");
    for result in ["C", "|proof|::Type<1>"] {
        let source = source_for(result);
        let error = family(&source).expect_err("only a family of types is a relation");
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Typing(
                TypingRefusalKind::InvalidRelationFamily
            )),
            "{result}: {error:?}"
        );
        let span = error.source_span.expect("relation family span").span;
        assert_eq!(&source[span.start..span.end], "R", "{result}: {error:?}");
    }
}
