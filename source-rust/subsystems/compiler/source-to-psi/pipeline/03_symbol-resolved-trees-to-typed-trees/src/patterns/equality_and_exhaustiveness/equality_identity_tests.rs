use diagnostics::{RefusalKind, TypingRefusalKind};

#[test]
fn aliases_keep_exact_same_leaf_declarations_at_both_sides_of_equality() {
    let points = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_symbol-resolved-trees-to-typed-trees/tests/fixtures/equality/run/exact_nested_comparison/points/points.omg"
    ));
    let accepted = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_symbol-resolved-trees-to-typed-trees/tests/fixtures/equality/run/exact_nested_comparison/main.omg"
    ));
    let refused = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_symbol-resolved-trees-to-typed-trees/tests/fixtures/equality/fail/exact_nested_comparison_mismatch/main.omg"
    ));
    let check = |main| {
        crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[
            ("points/points.omg", points),
            ("main.omg", main),
        ])
    };

    assert!(check(accepted).is_ok_and(|program| !program.machines().is_empty()));
    let Some(error) = check(refused).err() else {
        panic!("Point and points::Point are different data types");
    };
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::EqualityOperandTypeMismatch
        )),
        "{error:?}"
    );
    assert!(error.source_span.is_some(), "{error:?}");
}

#[test]
fn closed_generic_fields_select_their_exact_comparison() {
    let accepted = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_symbol-resolved-trees-to-typed-trees/tests/fixtures/equality/run/closed_generic_comparison/main.omg"
    ));
    let checked = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
        "main.omg", accepted,
    )]);
    assert!(checked.is_ok(), "{checked:?}");
    let refused = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_symbol-resolved-trees-to-typed-trees/tests/fixtures/equality/fail/closed_generic_comparison_wrong_argument/main.omg"
    ));
    let error = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
        "main.omg", refused,
    )])
    .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::EqualityNotImplemented
        )),
        "{error:?}"
    );
}

#[test]
fn user_trait_names_never_grant_structural_synthesis() {
    let source = "trait Equatable<T> { machine equals(left: T, right: T) -> bool; } data Point [copy] { x: i32; } PointEquality satisfies Equatable<Point> { }";
    for name in ["Equatable", "UserComparable"] {
        let source = source.replace("Equatable", name);
        let error =
            crate::qualified_operator_home_tests::checked(&[("main.omg", &source)]).unwrap_err();
        assert!(error.contains("equals"), "{name}: {error}");
    }
}

#[test]
fn qualified_record_operands_keep_their_exact_domains() {
    let source = "use {omega}/language/core/equality.omg; data Point<T> [copy] { x: i32; } domain i32::A; domain i32::B; AEquality satisfies |equality|::Equatable<Point<i32 in A>> { } machine compare(left: Point<i32 in A>, right: Point<i32 in A>) -> bool { left == right }";
    let checked = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
        "main.omg", source,
    )]);
    assert!(checked.is_ok(), "{checked:?}");
    let wrong = source.replace("right: Point<i32 in A>", "right: Point<i32 in B>");
    let error = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
        "main.omg", &wrong,
    )])
    .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::EqualityOperandTypeMismatch
        )),
        "{error:?}"
    );
}

#[test]
fn only_payloadless_sums_have_implicit_data_equality() {
    let source =
        "data Empty { } machine compare(left: Empty, right: Empty) -> bool { left == right }";
    let error = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
        "main.omg", source,
    )])
    .unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(RefusalKind::Typing(
            TypingRefusalKind::EqualityNotImplemented
        )),
        "{error:?}"
    );
    let sum = "data Tag { case A; case B; } machine compare(left: Tag, right: Tag) -> bool { left == right }";
    let checked = crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", sum)]);
    assert!(checked.is_ok(), "{checked:?}");
}
