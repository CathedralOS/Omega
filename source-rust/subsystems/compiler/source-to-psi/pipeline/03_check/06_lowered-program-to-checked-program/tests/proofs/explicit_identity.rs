//! Contracts that compare values with `==` state the same comparison the body
//! evaluates (`wiki/spec/proofs/contracts.md`, "Data identity in facts"), and
//! only explicit evidence moves between that comparison and
//! `|proof|::Identity` ("Equality bridges and comparison facts").
//!
//! Each program is checked with the bundled `core/equality.omg` and
//! `core/foundation.omg` beside it, as the toolchain supplies them.

#[path = "../support/source_handoff.rs"]
mod source;

use source::{Program, Verdict};

const EQUALITY: &str =
    include_str!("../../../../../../../../../source/library/core/proof/equality.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

fn checked(main: &str) -> Result<Verdict, source::EarlierRefusal> {
    Program::try_of(&[
        ("core/proof/equality.omg", EQUALITY),
        ("core/proof/foundation.omg", FOUNDATION),
        ("product/main.omg", main),
    ])
    .map(|program| program.judged(|_| {}))
}

#[track_caller]
fn accepted(main: &str) {
    let verdict = checked(main);
    assert!(matches!(verdict, Ok(Verdict::Accepted)), "{verdict:?}");
}

#[track_caller]
fn call_requirement_unproved(main: &str) {
    let verdict = checked(main);
    assert!(
        format!("{verdict:?}").contains("unproved: [\"CallRequirement"),
        "{verdict:?}"
    );
}

#[track_caller]
fn refused_before_checking(main: &str, message: &str) {
    match checked(main) {
        Err(refusal) => assert!(refusal.message.contains(message), "{refusal:?}"),
        other => panic!("expected a refusal naming {message:?}, got {other:?}"),
    }
}

/// `Coin`'s selected comparison is a user row that compares one field, and
/// promises what a clause needs of an operation: no service, no crash, and
/// that it returns.
const COIN: &str = "data Coin { value: i32; year: i32; }
CoinByValue satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.value == right.value
    }
}
";

fn coin(program: &str) -> String {
    format!("{COIN}{program}")
}

#[test]
fn a_user_comparison_in_a_requirement_is_owed_by_the_same_comparison() {
    accepted(&coin(
        "machine needs(a: Coin, b: Coin) requires a == b {}
machine forward(a: Coin, b: Coin) requires a == b { needs(a, b); }
",
    ));
    accepted(&coin(
        "machine needs(a: Coin, b: Coin) requires a != b {}
machine forward(a: Coin, b: Coin) requires a != b { needs(a, b); }
",
    ));
}

#[test]
fn the_operator_and_the_selected_row_name_one_comparison() {
    accepted(&coin(
        "machine needs(a: Coin, b: Coin) requires CoinByValue::equals(@a, @b) {}
machine forward(a: Coin, b: Coin) requires a == b { needs(a, b); }
",
    ));
}

#[test]
fn a_comparison_of_shared_referents_is_owed_through_the_same_loans() {
    accepted(&coin(
        "machine needs(a: @Coin, b: @Coin) requires a == b {}
machine forward(a: @Coin, b: @Coin) requires a == b { needs(a, b); }
",
    ));
}

#[test]
fn a_comparison_of_other_values_does_not_prove_the_call() {
    call_requirement_unproved(&coin(
        "machine needs(a: Coin, b: Coin) requires a == b {}
machine forward(a: Coin, b: Coin, c: Coin) requires a == b { needs(a, c); }
",
    ));
    // A user comparison need not be symmetric.
    call_requirement_unproved(&coin(
        "machine needs(a: Coin, b: Coin) requires a == b {}
machine forward(a: Coin, b: Coin) requires a == b { needs(b, a); }
",
    ));
}

#[test]
fn equal_and_unequal_are_different_claims() {
    call_requirement_unproved(&coin(
        "machine needs(a: Coin, b: Coin) requires a != b {}
machine forward(a: Coin, b: Coin) requires a == b { needs(a, b); }
",
    ));
    call_requirement_unproved(&coin(
        "machine needs(a: Coin, b: Coin) requires a == b {}
machine forward(a: Coin, b: Coin) requires a != b { needs(a, b); }
",
    ));
}

#[test]
fn a_user_comparison_is_not_read_as_its_fields() {
    // The body compares `value`, but a clause sees only the selected
    // operation: the field fact supplies no comparison result.
    call_requirement_unproved(&coin(
        "machine needs(a: Coin, b: Coin) requires a == b {}
machine forward(a: Coin, b: Coin) requires a.value == b.value { needs(a, b); }
",
    ));
}

#[test]
fn another_implementation_for_the_same_type_is_another_operation() {
    let two = "data Coin { value: i32; year: i32; }
CoinByValue satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.value == right.value
    }
}
CoinByYear satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.year == right.year
    }
}
";
    accepted(&format!(
        "{two}machine needs(a: Coin, b: Coin) requires CoinByYear::equals(@a, @b) {{}}
machine forward(a: Coin, b: Coin) requires CoinByYear::equals(@a, @b) {{ needs(a, b); }}
"
    ));
    call_requirement_unproved(&format!(
        "{two}machine needs(a: Coin, b: Coin) requires CoinByYear::equals(@a, @b) {{}}
machine forward(a: Coin, b: Coin) requires CoinByValue::equals(@a, @b) {{ needs(a, b); }}
"
    ));
}

#[test]
fn a_comparison_that_may_not_return_is_not_a_term() {
    // `Equatable::equals` promises nothing, so the row must: proof use
    // keeps the selected invocation's termination and effect rules.
    refused_before_checking(
        "data Coin { value: i32; year: i32; }
CoinByValue satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool { left.value == right.value }
}
machine needs(a: Coin, b: Coin) requires a == b {}
",
        "clause application needs an unconditional pure and total operation",
    );
}

#[test]
fn a_mutable_loan_names_no_referent_a_clause_can_keep() {
    // The machine may write through `a` before the call; a fact about the
    // referent at entry would then describe a value the call never sees.
    refused_before_checking(
        &coin(
            "machine needs(a: @Coin, b: @Coin) requires a == b {}
machine stale(a: @mutable Coin, b: @Coin) requires $a == $b { a.value = 3i32; needs(a, b); }
",
        ),
        "Identity operand has no exact input observation",
    );
    refused_before_checking(
        "use {omega}/language/core/proof/foundation.omg as proof;
data P { x: i32; y: i32; }
machine needs(a: @P, b: @P) requires |proof|::Identity::<P>($a, $b) {}
machine stale(a: @mutable P, b: @P) requires |proof|::Identity::<P>($a, $b) { a.x = 3i32; needs(a, b); }
",
        "Identity operand has no exact input observation",
    );
}

#[test]
fn a_precondition_proves_the_same_comparison_the_body_returns() {
    accepted(&coin(
        "machine same(a: Coin, b: Coin) -> bool requires a == b ensures result { a == b }\n",
    ));
    accepted(&coin(
        "machine same(a: @Coin, b: @Coin) -> bool requires a == b ensures result { a == b }\n",
    ));
    accepted(&coin(
        "machine differ(a: Coin, b: Coin) -> bool requires a != b ensures !result { a == b }\n",
    ));
}

#[test]
fn the_body_returns_the_operation_without_a_precondition() {
    accepted(&coin(
        "machine same(a: Coin, b: Coin) -> bool ensures result == (a == b) { a == b }\n",
    ));
}

#[test]
fn congruence_needs_the_same_values() {
    call_requirement_or_ensures_unproved(&coin(
        "machine same(a: Coin, b: Coin, c: Coin) -> bool requires a == b ensures result { a == c }\n",
    ));
    call_requirement_or_ensures_unproved(&coin(
        "machine same(a: Coin, b: Coin) -> bool requires a == b ensures result { b == a }\n",
    ));
}

#[test]
fn congruence_needs_the_same_operation() {
    let two = "data Coin { value: i32; year: i32; }
CoinByValue satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.value == right.value
    }
}
CoinByYear satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.year == right.year
    }
}
";
    call_requirement_or_ensures_unproved(&format!(
        "{two}machine same(a: Coin, b: Coin) -> bool requires CoinByValue::equals(@a, @b) ensures result {{ CoinByYear::equals(@a, @b) }}\n"
    ));
    accepted(&format!(
        "{two}machine same(a: Coin, b: Coin) -> bool requires CoinByYear::equals(@a, @b) ensures result {{ CoinByYear::equals(@a, @b) }}\n"
    ));
}

#[track_caller]
fn call_requirement_or_ensures_unproved(main: &str) {
    let verdict = checked(main);
    let text = format!("{verdict:?}");
    assert!(
        text.contains("unproved: [\"CallRequirement")
            || text.contains("unproved: [\"NormalGuarantee")
            || text.contains("cannot prove ensures"),
        "{verdict:?}"
    );
}

#[test]
fn a_written_input_is_not_the_value_the_precondition_compared() {
    // `a` is written before the comparison, so its result is about another
    // value than the one `requires` compared.
    call_requirement_or_ensures_unproved(&coin(
        "machine same(a: Coin, b: Coin) -> bool requires a == b ensures result { mutable updated_a: Coin = a; updated_a.value = 3i32; updated_a == b }\n",
    ));
}

#[test]
fn the_returned_comparison_is_the_operation_on_the_same_values() {
    call_requirement_or_ensures_unproved(&coin(
        "machine same(a: Coin, b: Coin) -> bool ensures result == (a == b) { b == a }\n",
    ));
}

/// Raw `Identity<f32>` and `Identity<f64>` compare exact same-format bits
/// (`wiki/spec/terminal-psi/mathematical_values.md`, "Float equality and
/// source identity"): not IEEE `==`, and not the payload-erased meaning.
const PROOF: &str = "use {omega}/language/core/proof/foundation.omg as proof;\n";

#[test]
fn identity_keeps_the_element_type_of_a_specialized_record() {
    let source = "data Cell<T> { value: T; }
machine reflexive<T>(xs: @Cell<T>, ys: @Cell<T>) ensures |proof|::Identity::<Cell<T>>($xs, $xs) {}
machine demand(xs: @Cell<u64>, ys: @Cell<u64>) { reflexive::<u64>(xs, ys); }";
    accepted(&proof(source));
    let wrong_carrier = proof(&source.replace("Identity::<Cell<T>>", "Identity::<Cell<bool>>"));
    refused_before_checking(
        &wrong_carrier,
        "Identity operand differs from the written carrier",
    );
    let wrong = proof(&source.replace("($xs, $xs)", "($xs, $ys)"));
    assert!(
        matches!(checked(&wrong), Ok(Verdict::Rejected(_))),
        "the second cell is independent"
    );
}

fn proof(program: &str) -> String {
    format!("{PROOF}{program}")
}

#[test]
fn unbounded_integer_equality_proves_identity_and_follows_from_identity() {
    for carrier in ["i", "u"] {
        let named = |program: &str| {
            proof(&format!(
                "let same(x: {carrier}, y: {carrier}): |proof|::Type<0> = |proof|::Identity::<{carrier}>(x, y);\n{program}"
            ))
        };
        accepted(&named(&format!(
            "machine forward(x: {carrier}, y: {carrier}) requires x == y ensures same(x, y) {{}}
             machine backward(x: {carrier}, y: {carrier}) requires same(x, y) ensures x == y {{}}"
        )));
        for (given, owed) in [("x == y", "same(x, z)"), ("same(x, y)", "x == z")] {
            let wrong_subject = named(&format!(
                "machine changed(x: {carrier}, y: {carrier}, z: {carrier}) requires {given} ensures {owed} {{}}"
            ));
            assert!(!unproved(&wrong_subject).is_empty());
        }
    }
}

#[test]
fn unbounded_integer_identity_keeps_values_beyond_host_words() {
    for (carrier, prefix) in [("i", ""), ("i", "-"), ("u", "")] {
        let first = format!("{prefix}340282366920938463463374607431768211456{carrier}");
        let second = format!("{prefix}680564733841876926926749214863536422912{carrier}");
        let named = |program: &str| {
            proof(&format!(
                "let same(x: {carrier}, y: {carrier}): |proof|::Type<0> = |proof|::Identity::<{carrier}>(x, y);\n{program}"
            ))
        };
        accepted(&named(&format!(
            "machine forward(x: {carrier}) requires x == {first} ensures same(x, {first}) {{}}
             machine backward(x: {carrier}) requires same(x, {first}) ensures x == {first} {{}}
             machine reflexive() ensures same({first}, {first}) {{}}"
        )));
        for (given, owed) in [
            (format!("x == {first}"), format!("same(x, {second})")),
            (format!("same(x, {first})"), format!("x == {second}")),
        ] {
            assert!(
                !unproved(&named(&format!(
                    "machine different(x: {carrier}) requires {given} ensures {owed} {{}}"
                )))
                .is_empty()
            );
        }
    }
}

#[test]
fn raw_float_identity_is_reflexive_and_follows_exact_copies() {
    for program in [
        "machine same(x: f64) ensures |proof|::Identity::<f64>(x, x) {}",
        "machine flip(x: f64, y: f64) requires |proof|::Identity::<f64>(x, y) ensures |proof|::Identity::<f64>(y, x) {}",
        "machine flip(x: f32, y: f32) requires |proof|::Identity::<f32>(x, y) ensures |proof|::Identity::<f32>(y, x) {}",
        "machine copy(x: f64) -> f64 ensures |proof|::Identity::<f64>(result, x) { x }",
        "machine pass(x: f64, y: f64) -> f64 requires |proof|::Identity::<f64>(x, y) ensures |proof|::Identity::<f64>(result, y) { x }",
        "machine zero() -> f64 ensures |proof|::Identity::<f64>(result, 0.0f64) { 0.0f64 }",
        "machine zero() ensures |proof|::Identity::<f64>(0.0f64, 0.0f64) {}",
    ] {
        accepted(&proof(program));
    }
}

#[test]
fn signed_zeros_are_not_identical() {
    for program in [
        "machine zeros() ensures |proof|::Identity::<f64>(0.0f64, -0.0f64) {}",
        "machine zero() -> f64 ensures |proof|::Identity::<f64>(result, -0.0f64) { 0.0f64 }",
    ] {
        call_requirement_or_ensures_unproved(&proof(program));
    }
}

#[test]
fn a_record_is_identical_when_its_float_field_is() {
    accepted(&proof(
        "data P { x: f64; n: i32; }
machine same(a: P, b: P)
requires |proof|::Identity::<f64>(a.x, b.x)
requires |proof|::Identity::<i32>(a.n, b.n)
ensures |proof|::Identity::<P>(a, b) {}
",
    ));
    call_requirement_or_ensures_unproved(&proof(
        "data P { x: f64; n: i32; }
machine same(a: P, b: P)
requires |proof|::Identity::<i32>(a.n, b.n)
ensures |proof|::Identity::<P>(a, b) {}
",
    ));
}

#[test]
fn ieee_equality_and_raw_identity_do_not_stand_for_each_other() {
    // IEEE `==` relates signed zeros and never a NaN to itself, so neither
    // direction holds; a clause cannot state one to prove the other.
    refused_before_checking(
        &proof(
            "machine from_ieee(x: f64, y: f64) requires x == y ensures |proof|::Identity::<f64>(x, y) {}",
        ),
        "contract IEEE comparison without its selected declaration",
    );
    refused_before_checking(
        &proof(
            "machine to_ieee(x: f64, y: f64) requires |proof|::Identity::<f64>(x, y) ensures x == y {}",
        ),
        "contract IEEE comparison without its selected declaration",
    );
}

/// The unproved obligations of a program, in the checker's words.
fn unproved(main: &str) -> Vec<String> {
    match checked(main) {
        Ok(Verdict::Rejected(rejection)) => rejection.unproved,
        Ok(Verdict::Accepted) => Vec::new(),
        other => panic!("expected a judged program, got {other:?}"),
    }
}

/// `Coin`'s comparison of both fields, with its comparison-implies-identity
/// law. The law's body proves nothing yet, so its own obligation stays owed;
/// what a caller may do with it is checked apart from that.
const BOTH: &str = "use {omega}/language/core/proof/foundation.omg as proof;
data Coin { value: i32; year: i32; }
CoinByBoth satisfies EqualImpliesIdentity<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.value == right.value && left.year == right.year
    }
    machine identity_of_equal(left: Coin, right: Coin)
    requires equals(@left, @right)
    ensures |proof|::Identity::<Coin>(left, right) {}
}
";

#[test]
fn a_law_over_the_inherited_comparison_is_owed_by_its_body() {
    let owed = unproved(BOTH);
    assert!(
        matches!(owed.as_slice(), [only] if only.starts_with("NormalGuarantee")),
        "{owed:?}"
    );
}

#[test]
fn a_cited_law_proves_identity_from_the_same_comparison() {
    let caller = "machine same(a: Coin, b: Coin)
requires CoinByBoth::equals(@a, @b)
ensures |proof|::Identity::<Coin>(a, b) {
    CoinByBoth::identity_of_equal(a, b);
}
";
    assert_eq!(unproved(&format!("{BOTH}{caller}")), unproved(BOTH));
}

/// A caller of `BOTH`'s law whose citation is refused: it owes more than the
/// law's own body does, and what it owes is the law's premise.
#[track_caller]
fn premise_owed(caller: &str) {
    let alone = unproved(BOTH);
    let owed = unproved(&format!("{BOTH}{caller}"));
    assert!(
        owed.len() > alone.len() && owed.iter().any(|row| row.starts_with("CallRequirement")),
        "{owed:?}"
    );
}

#[test]
fn a_cited_law_owes_its_comparison_at_the_use() {
    premise_owed(
        "machine same(a: Coin, b: Coin)
ensures |proof|::Identity::<Coin>(a, b) {
    CoinByBoth::identity_of_equal(a, b);
}
",
    );
}

#[test]
fn a_law_about_both_fields_says_nothing_of_a_comparison_of_one() {
    premise_owed(
        "CoinByValue satisfies Equatable<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.value == right.value
    }
}
machine same(a: Coin, b: Coin)
requires CoinByValue::equals(@a, @b)
ensures |proof|::Identity::<Coin>(a, b) {
    CoinByBoth::identity_of_equal(a, b);
}
",
    );
}

#[test]
fn evidence_needs_a_comparison_a_clause_can_name() {
    refused_before_checking(
        "use {omega}/language/core/proof/foundation.omg as proof;
data Coin { value: i32; }
CoinByValue satisfies IdentityImpliesEqual<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool { left.value == right.value }
    machine equal_of_identity(left: Coin, right: Coin)
    requires |proof|::Identity::<Coin>(left, right)
    ensures equals(@left, @right) {}
}
",
        "clause application needs an unconditional pure and total operation",
    );
}

#[test]
fn only_equality_evidence_names_an_abstract_comparison() {
    let verdict = checked(
        "trait Law<T> {
    machine same(left: @T, right: @T) -> bool;
    machine reflexive(value: T) ensures same(@value, @value);
}
machine check<T, const L: Law<T>>(value: T) {
    L::reflexive(value);
}
",
    );
    match verdict {
        Ok(Verdict::Rejected(rejection)) => assert!(
            rejection.violations.iter().any(|violation| {
                violation
                    .contains("clause application needs an unconditional pure and total operation")
            }),
            "{rejection:?}"
        ),
        other => {
            panic!("expected a rule violation for non-evidence abstract comparison, got {other:?}")
        }
    }
}

/// A comparison that holds of every two `Flag`s, written so that its own
/// contract says so, and its identity-implies-comparison law.
fn always(contract: &str, body: &str, law: &str) -> String {
    format!(
        "use {{omega}}/language/core/proof/foundation.omg as proof;
data Flag {{ set: bool; }}
FlagAlways satisfies {law}<Flag> {{
    machine equals(left: @Flag, right: @Flag) -> bool reaches none
    {contract} {{ {body} }}
{}
}}
",
        if law == "IdentityImpliesEqual" {
            "    machine equal_of_identity(left: Flag, right: Flag)
    requires |proof|::Identity::<Flag>(left, right)
    ensures equals(@left, @right) {
        let same: bool = equals(@left, @right);
    }"
        } else {
            "    machine identity_of_equal(left: Flag, right: Flag)
    requires equals(@left, @right)
    ensures |proof|::Identity::<Flag>(left, right) {
        let same: bool = equals(@left, @right);
    }"
        }
    )
}

#[test]
fn a_law_uses_what_its_comparison_ensures_of_itself() {
    accepted(&always("ensures result", "true", "IdentityImpliesEqual"));
}

#[test]
fn a_law_cannot_read_its_comparison_body() {
    let owed = unproved(&always("", "true", "IdentityImpliesEqual"));
    assert!(!owed.is_empty(), "{owed:?}");
}

#[test]
fn the_comparison_still_owes_what_it_ensures_of_itself() {
    let owed = unproved(&always(
        "ensures result",
        "left.set == right.set",
        "IdentityImpliesEqual",
    ));
    assert!(!owed.is_empty(), "{owed:?}");
}

#[test]
fn a_comparison_that_always_holds_justifies_no_substitution() {
    let owed = unproved(&always("ensures result", "true", "EqualImpliesIdentity"));
    assert!(!owed.is_empty(), "{owed:?}");
}

#[test]
fn only_its_implementation_sees_what_a_member_ensures_of_itself() {
    let law = always("ensures result", "true", "IdentityImpliesEqual");
    let owed = unproved(&format!(
        "{law}machine both(a: Flag, b: Flag) -> bool ensures result {{
    FlagAlways::equals(@a, @b)
}}
"
    ));
    assert!(!owed.is_empty(), "{owed:?}");
}

#[test]
fn the_operator_selects_the_comparison_a_law_is_about() {
    let caller = "machine same(a: Coin, b: Coin)
requires a == b
ensures |proof|::Identity::<Coin>(a, b) {
    CoinByBoth::identity_of_equal(a, b);
}
";
    assert_eq!(unproved(&format!("{BOTH}{caller}")), unproved(BOTH));
}

#[test]
fn an_evidence_implementation_is_the_type_s_one_comparison() {
    match checked(&format!(
        "{BOTH}CoinByValue satisfies Equatable<Coin> {{
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {{
        left.value == right.value
    }}
}}
machine same(a: Coin, b: Coin) -> bool {{ a == b }}
"
    )) {
        Err(refusal) => assert!(
            refusal
                .message
                .contains("multiple Equatable implementations"),
            "{refusal:?}"
        ),
        other => panic!("expected the operator to find two comparisons, got {other:?}"),
    }
}

/// `same`, generic over its comparison evidence, cites the law through its
/// implementation parameter. Its copy for `CoinByBoth` reads `E::equals` and
/// `E::identity_of_equal` as that implementation's rows.
const THROUGH_E: &str = "machine same<T, const E: EqualImpliesIdentity<T>>(a: T, b: T)
requires E::equals(@a, @b)
ensures |proof|::Identity::<T>(a, b) {
    E::identity_of_equal(a, b);
}
";

#[test]
fn a_law_cited_through_an_implementation_parameter_proves_identity() {
    let caller = "machine use_it(a: Coin, b: Coin)
requires CoinByBoth::equals(@a, @b)
ensures |proof|::Identity::<Coin>(a, b) {
    same::<Coin, CoinByBoth>(a, b);
}
";
    assert_eq!(
        unproved(&format!("{BOTH}{THROUGH_E}{caller}")),
        unproved(BOTH)
    );
}

#[test]
fn a_law_cited_through_an_implementation_parameter_owes_its_comparison() {
    premise_owed(&format!(
        "{THROUGH_E}machine use_it(a: Coin, b: Coin)
ensures |proof|::Identity::<Coin>(a, b) {{
    same::<Coin, CoinByBoth>(a, b);
}}
"
    ));
}

/// The premise is the selected implementation's own comparison: another
/// implementation's comparison of the same values does not discharge it.
#[test]
fn a_law_cited_through_an_implementation_parameter_owes_that_implementation_s_comparison() {
    premise_owed(&format!(
        "{THROUGH_E}CoinByValue satisfies Equatable<Coin> {{
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {{
        left.value == right.value
    }}
}}
machine use_it(a: Coin, b: Coin)
requires CoinByValue::equals(@a, @b)
ensures |proof|::Identity::<Coin>(a, b) {{
    same::<Coin, CoinByBoth>(a, b);
}}
"
    ));
}

/// An implementation parameter bounded at `T` is given an implementation of
/// that trait at the type supplied for `T`, and no other.
#[test]
fn an_implementation_parameter_takes_its_trait_at_the_supplied_type() {
    let caller = "data Other { value: i32; }
machine use_it(a: Other, b: Other) {
    same::<Other, CoinByBoth>(a, b);
}
";
    let verdict = checked(&format!("{BOTH}{THROUGH_E}{caller}"));
    match verdict {
        Err(refusal) => assert!(
            refusal
                .message
                .contains("a static record operand has another declared schema"),
            "{refusal:?}"
        ),
        other => panic!("expected the call to be refused, got {other:?}"),
    }
}

/// `data` and a comparison over its fields that ensures `result ==
/// (compared)`, with the law of `kind`. The law's body calls the comparison,
/// so the comparison's own guarantee is known of that call.
fn field_law(data: &str, compared: &str, kind: &str) -> String {
    let law = if kind == "IdentityImpliesEqual" {
        "machine equal_of_identity(left: Coin, right: Coin)
    requires |proof|::Identity::<Coin>(left, right)
    ensures equals(@left, @right) {
        let same: bool = equals(@left, @right);
    }"
    } else {
        "machine identity_of_equal(left: Coin, right: Coin)
    requires equals(@left, @right)
    ensures |proof|::Identity::<Coin>(left, right) {
        let same: bool = equals(@left, @right);
    }"
    };
    format!(
        "use {{omega}}/language/core/proof/foundation.omg as proof;
data Coin {{ {data} }}
CoinByValue satisfies {kind}<Coin> {{
    machine equals(left: @Coin, right: @Coin) -> bool reaches none
    ensures result == ({compared}) {{
        {compared}
    }}
    {law}
}}
"
    )
}

#[test]
fn integer_comparison_and_a_named_identity_prove_each_other() {
    let named = |program| {
        proof(&format!(
            "let same(x: i32, y: i32): |proof|::Type<0> = |proof|::Identity::<i32>(x, y);\n{program}"
        ))
    };
    accepted(&named(
        "machine forward(x: i32, y: i32) requires x == y ensures same(x, y) {}",
    ));
    accepted(&named(
        "machine backward(x: i32, y: i32) requires same(x, y) ensures x == y {}",
    ));
    accepted(&named(
        "data Coin { value: i32; }
machine field(a: Coin, b: Coin) requires |proof|::Identity::<Coin>(a, b)
ensures same(a.value, b.value) {}",
    ));
    assert!(
        !unproved(&named(
            "machine wrong(x: i32, y: i32, z: i32) requires x == z ensures same(x, y) {}"
        ))
        .is_empty()
    );
}

#[test]
fn saved_operation_evidence_replays_the_integer_identity_premise() {
    use proof_admission::{EvidenceRoute, Obligation, ObligationClass, verify_obligation};
    use semantic_vocabulary::{
        ClauseOperand, IntegerMathTerm, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    };
    use source_compiler::test_support::checking::{RouteVerdict, judge_compilation};
    use terminal_check_tables::compilation::TerminalCompilation;

    let main = proof(
        "machine increment(x: u8) -> u8 requires |proof|::Identity::<u8>(x, 1u8) { x + 1u8 }",
    );
    let program = Program::try_of(&[
        ("core/proof/foundation.omg", FOUNDATION),
        ("product/main.omg", &main),
    ])
    .unwrap();
    let verdict = judge_compilation(TerminalCompilation::Prepared(program.lowered))
        .into_iter()
        .next()
        .unwrap()
        .unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("increment must be safe: {verdict:?}")
    };
    let published = closure.publish().unwrap();
    let received =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&published.artifact.to_bytes())
            .unwrap();
    let evidence = terminal_codec::decode_operation_evidence(
        &terminal_codec::encode_operation_evidence(&published.seals).unwrap(),
    )
    .unwrap();
    assert_eq!(evidence.module, received.view().identity());
    let module = received.view().module();
    terminal_codec::EvidenceSealValidator::new(module, &evidence.seals)
        .validate_all()
        .unwrap();
    let [seal] = evidence.seals.as_slice() else {
        panic!("the addition has one safety obligation")
    };
    let machine = module
        .machines
        .iter()
        .find(|m| m.id == seal.machine)
        .unwrap();
    let source_requirement = machine
        .requires
        .iter()
        .find(|p| matches!(p, Proposition::DeclarationIdentity(_)))
        .expect("Psi must retain the identity at the parameter's original type");
    let context = PropositionContext::from_value_types_and_places(
        machine
            .parameters
            .iter()
            .chain(machine.block_parameters())
            .chain(machine.operations().filter_map(|op| op.result.scalar_ref()))
            .map(|v| (v.id, v.scalar_type)),
        machine.structural_places.iter().map(|p| (p.id, p.kind)),
    )
    .unwrap();
    let goal = Obligation {
        id: seal.obligation,
        proposition: seal.goal.clone(),
        class: ObligationClass::Derivable,
    };
    let route = EvidenceRoute::ProofEvidenceDerived(seal.proof_evidence.clone());
    let replay = |goal: &Obligation, assumptions: &[Proposition]| {
        verify_obligation(&context, goal, assumptions, &seal.axioms, route.as_ref())
    };
    replay(&goal, &seal.assumptions).unwrap();

    let Proposition::IntegerMathLessOrEqual(sum, _) = &goal.proposition else {
        panic!("expected a bound on the sum");
    };
    let wrong_goal = Obligation {
        proposition: Proposition::IntegerMathLessOrEqual(
            sum.clone(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(254)),
        ),
        ..goal.clone()
    };
    let message = replay(&wrong_goal, &seal.assumptions)
        .unwrap_err()
        .to_string();
    assert!(message.contains("requested ("), "{message}");
    assert!(
        message.contains(" <= 254; proof evidence proves ("),
        "{message}"
    );
    assert!(message.ends_with(" <= 255"), "{message}");

    let index = seal
        .assumptions
        .iter()
        .position(|p| p == source_requirement)
        .unwrap();
    let mut assumptions = seal.assumptions.clone();
    let Proposition::DeclarationIdentity(identity) = &mut assumptions[index] else {
        unreachable!()
    };
    let ClauseOperand::Scalar(rhs) = &mut identity.values[identity.right as usize].operand else {
        panic!("expected a scalar")
    };
    let (ty, required) = rhs.integer_value().unwrap();
    assert_eq!(required, IntegerValue::Unsigned(1));
    *rhs = ScalarTerm::integer(ty, IntegerValue::Unsigned(2)).unwrap();
    let id = machine.parameters[0].id.get();
    assert_eq!(
        replay(&goal, &assumptions).unwrap_err().to_string(),
        format!(
            "proof evidence: assumption {index}: proof requires Identity<u8>(%{id}, 1); supplied Identity<u8>(%{id}, 2)"
        )
    );
    let without_identity = |inputs: &[Proposition]| {
        inputs
            .iter()
            .map(|p| {
                if matches!(p, Proposition::DeclarationIdentity(_)) {
                    Proposition::Truth
                } else {
                    p.clone()
                }
            })
            .collect::<Vec<_>>()
    };
    assert!(
        verify_obligation(
            &context,
            &goal,
            &without_identity(&seal.assumptions),
            &without_identity(&seal.axioms),
            route.as_ref()
        )
        .is_err()
    );
}

/// contracts.md, "Equality bridges and comparison facts": "a proof that
/// builtin `x == y` is true establishes `|proof|::Identity::<T>(x, y)`."
#[test]
fn a_true_field_comparison_proves_the_record_s_identity() {
    accepted(&field_law(
        "value: i32;",
        "left.value == right.value",
        "EqualImpliesIdentity",
    ));
    accepted(&field_law(
        "value: u8;",
        "left.value == right.value",
        "EqualImpliesIdentity",
    ));
}

/// "Conversely, that identity establishes that the same comparison is true."
#[test]
fn the_record_s_identity_proves_its_field_comparison_true() {
    accepted(&field_law(
        "value: i32;",
        "left.value == right.value",
        "IdentityImpliesEqual",
    ));
}

#[test]
fn a_comparison_of_some_fields_proves_no_identity() {
    let owed = unproved(&field_law(
        "value: i32; year: i32;",
        "left.value == right.value",
        "EqualImpliesIdentity",
    ));
    assert!(!owed.is_empty(), "{owed:?}");
}

#[test]
fn another_integer_relation_proves_no_identity() {
    for compared in [
        "left.value != right.value",
        "left.value <= right.value",
        "left.value == left.value",
    ] {
        let owed = unproved(&field_law("value: i32;", compared, "EqualImpliesIdentity"));
        assert!(!owed.is_empty(), "{compared}: {owed:?}");
    }
}

/// IEEE `==` is not raw identity: `0.0 == -0.0` and `NaN != NaN`.
#[test]
fn an_ieee_field_comparison_proves_no_identity() {
    let verdict = checked(&field_law(
        "value: f64;",
        "left.value == right.value",
        "EqualImpliesIdentity",
    ));
    assert!(!matches!(verdict, Ok(Verdict::Accepted)), "{verdict:?}");
}

/// An empty evidence block for `data` with the law of `kind`: its `equals`
/// is the synthesized structural comparison and its law is synthesized
/// beside it, then proved from the evidence of each field.
fn synthesized(data: &str, kind: &str, program: &str) -> String {
    format!(
        "use {{omega}}/language/core/proof/foundation.omg as proof;
data Coin {{ {data} }}
CoinEq satisfies {kind}<Coin> {{ }}
{program}"
    )
}

/// contracts.md, "Equality bridges and comparison facts": "Authorized core
/// synthesis proves each direction only when the corresponding component
/// laws justify it." Integer and Boolean fields, and a field whose own
/// synthesized evidence covers it, justify both.
#[test]
fn a_synthesized_comparison_proves_both_laws_from_its_fields() {
    for kind in ["EqualImpliesIdentity", "IdentityImpliesEqual"] {
        for data in [
            "value: i32;",
            "value: i32; year: u8;",
            "set: bool; count: u64;",
        ] {
            accepted(&synthesized(data, kind, ""));
        }
        accepted(&format!(
            "data Inner {{ value: i32; }}
InnerEq satisfies {kind}<Inner> {{ }}
{}",
            synthesized("inner: Inner; year: i32;", kind, "")
        ));
    }
}

/// A clause that names the synthesized comparison states its field
/// comparisons, however it names it.
#[test]
fn a_synthesized_law_is_cited_for_the_comparison_it_is_about() {
    for premise in ["a == b", "CoinEq::equals(@a, @b)"] {
        accepted(&synthesized(
            "value: i32; year: u8;",
            "EqualImpliesIdentity",
            &format!(
                "machine use_it(a: Coin, b: Coin)
requires {premise}
ensures |proof|::Identity::<Coin>(a, b) {{
    CoinEq::identity_of_equal(a, b);
}}
"
            ),
        ));
    }
    call_requirement_unproved(&synthesized(
        "value: i32; year: u8;",
        "EqualImpliesIdentity",
        "machine use_it(a: Coin, b: Coin) requires a.value == b.value {
    CoinEq::identity_of_equal(a, b);
}
",
    ));
}

#[test]
fn a_synthesized_comparison_can_borrow_the_same_record_twice() {
    let check = |goal| {
        synthesized(
            "value: i32;",
            "EqualImpliesIdentity",
            &format!("machine compare(a: Coin, b: Coin) ensures CoinEq::equals(@a, @{goal}) {{}}"),
        )
    };
    accepted(&check("a"));
    assert!(!unproved(&check("b")).is_empty());
}

/// The copy of a machine generic over the evidence reads `E::equals` as the
/// synthesized comparison, so a comparison of one field does not discharge
/// its premise.
#[test]
fn a_synthesized_law_through_an_implementation_parameter_owes_its_comparison() {
    call_requirement_unproved(&synthesized(
        "value: i32; year: u8;",
        "EqualImpliesIdentity",
        &format!(
            "{THROUGH_E}machine use_it(a: Coin, b: Coin) requires a.value == b.value {{
    same::<Coin, CoinEq>(a, b);
}}
"
        ),
    ));
}

#[test]
fn comparing_sum_fields_preserves_their_selected_cases() {
    let compare = |case| {
        format!(
            "data Side {{ case Heads; case Tails; }}
data Coin {{ side: Side; }}
machine compare(a: Coin, b: Coin)
requires a.side == b.side, a.side in Side::Heads
ensures b.side in Side::{case} {{}}"
        )
    };
    accepted(&compare("Heads"));
    assert!(!unproved(&compare("Tails")).is_empty());
}

#[test]
fn a_synthesized_record_comparison_preserves_its_sum_fields_case() {
    let program = |result| {
        format!(
            "data Side {{ case Heads; case Tails; }}
data Coin {{ side: Side; }}
CoinEq satisfies Equatable<Coin> {{ }}
machine same_side(a: Coin, b: Coin)
requires a == b, a.side in Side::Heads
ensures b.side in Side::{result} {{}}"
        )
    };
    accepted(&program("Heads"));
    assert!(!unproved(&program("Tails")).is_empty());
}

#[test]
fn the_selected_field_law_proves_the_enclosing_structural_law() {
    for kind in ["EqualImpliesIdentity", "IdentityImpliesEqual"] {
        let inner =
            field_law("value: i32;", "left.value == right.value", kind).replace("Coin", "Inner");
        let outer = synthesized("inner: Inner;", kind, "").replace(
            "use {omega}/language/core/proof/foundation.omg as proof;",
            "",
        );
        accepted(&format!("{inner}\n{outer}"));
    }
    let inner = field_law(
        "value: i32; ignored: i32;",
        "left.value == right.value",
        "IdentityImpliesEqual",
    )
    .replace("Coin", "Inner");
    let outer = synthesized("inner: Inner;", "EqualImpliesIdentity", "").replace(
        "use {omega}/language/core/proof/foundation.omg as proof;",
        "",
    );
    assert!(!unproved(&format!("{inner}\n{outer}")).is_empty());
}

#[test]
fn a_component_theorem_tracks_the_compared_field_after_a_write() {
    let inner = field_law(
        "value: i32;",
        "left.value == right.value",
        "EqualImpliesIdentity",
    )
    .replace("Coin", "Inner")
    .replace("data Inner {", "data Inner [copy] {");
    let check = |written| {
        format!(
            "{inner}
data Pair {{ compared: Inner; other: Inner; }}
machine need(a: Inner, b: Inner) requires |proof|::Identity::<Inner>(a, b) {{}}
machine use_it(first: Pair, b: Pair)
requires InnerByValue::equals(@first.compared, @b.compared) {{
    mutable a: Pair = first;
    InnerByValue::identity_of_equal(a.compared, b.compared);
    a.{written}.value = 9i32;
    need(a.compared, b.compared);
}}"
        )
    };
    accepted(&check("other"));
    call_requirement_unproved(&check("compared"));
}

#[test]
fn a_record_comparison_proves_both_identity_laws_for_a_payload_free_sum() {
    for kind in ["EqualImpliesIdentity", "IdentityImpliesEqual"] {
        let cases = "data Side { case Heads; case Tails; case Edge; }";
        accepted(&format!(
            "{cases}\n{}",
            synthesized("side: Side;", kind, "")
        ));
    }
}

fn template(body: &str) -> String {
    format!(
        "use {{omega}}/language/core/proof/foundation.omg as proof;\nmachine entry() {{}}\n{body}"
    )
}

#[test]
fn an_uninstantiated_template_distinguishes_evidence_for_the_same_type() {
    let comparison = |target| {
        format!(
            "machine forward<T [copy], const E: EqualImpliesIdentity<T>, const F: EqualImpliesIdentity<T>>(a: T, b: T) requires E::equals(@a, @b) ensures {target}::equals(@a, @b) {{}}"
        )
    };
    accepted(&template(&comparison("E")));
    assert!(!unproved(&template(&comparison("F"))).is_empty());
}

#[test]
fn an_uninstantiated_template_owes_its_own_equality_law() {
    accepted(&template(THROUGH_E));
    let copy = THROUGH_E.replace("same<T,", "same<T [copy],");
    accepted(&template(&copy));
    let missing = copy.replace("    E::identity_of_equal(a, b);", "");
    assert!(!unproved(&template(&missing)).is_empty());
    let other = THROUGH_E
        .replace(
            "const E: EqualImpliesIdentity<T>>",
            "const E: EqualImpliesIdentity<T>, const F: EqualImpliesIdentity<T>>",
        )
        .replace("    E::identity_of_equal", "    F::identity_of_equal");
    call_requirement_unproved(&template(&other));
}

/// A field compared by a user comparison without evidence of its own
/// justifies no law: its comparison of one field says nothing of the other.
#[test]
fn a_field_without_evidence_justifies_no_synthesized_law() {
    let owed = unproved(&format!(
        "data Inner {{ value: i32; year: i32; }}
InnerByValue satisfies Equatable<Inner> {{
    machine equals(left: @Inner, right: @Inner) -> bool reaches none {{
        left.value == right.value
    }}
}}
{}",
        synthesized("inner: Inner;", "EqualImpliesIdentity", "")
    ));
    assert!(!owed.is_empty(), "{owed:?}");
}

/// IEEE `==` relates signed zeros and no NaN to itself, so a float field,
/// directly or inside a component the comparison inlines, refuses the
/// synthesized law.
#[test]
fn a_float_field_refuses_a_synthesized_law() {
    for kind in ["EqualImpliesIdentity", "IdentityImpliesEqual"] {
        refused_before_checking(
            &synthesized("value: i32; weight: f64;", kind, ""),
            "field `weight` is a float",
        );
    }
    refused_before_checking(
        &format!(
            "data Inner {{ weight: f32; }}
InnerEq satisfies Equatable<Inner> {{ }}
{}",
            synthesized("inner: Inner;", "EqualImpliesIdentity", "")
        ),
        "field `inner.weight` is a float",
    );
}

/// Only a block that leaves `equals` to synthesis receives the law: an
/// authored comparison still owes the law it is evidence for.
#[test]
fn an_authored_comparison_receives_no_synthesized_law() {
    refused_before_checking(
        "data Coin { value: i32; }
CoinByValue satisfies EqualImpliesIdentity<Coin> {
    machine equals(left: @Coin, right: @Coin) -> bool reaches none {
        left.value == right.value
    }
}
",
        "missing `EqualImpliesIdentity::identity_of_equal`",
    );
}

/// Each law selects its own implementation although both operations have
/// exactly the same runtime parameter and result types.
#[test]
fn a_received_identity_names_the_selected_operation() {
    use semantic_vocabulary::{ClauseDeclaration, ClauseOperand, Proposition};
    use source_compiler::test_support::checking::{RouteVerdict, judge_compilation};
    use terminal_check_tables::compilation::TerminalCompilation;
    use terminal_codec::ClosedTerminalModule;
    let program = Program::try_of(&[
        ("core/proof/equality.omg", EQUALITY),
        ("core/proof/foundation.omg", FOUNDATION),
        (
            "product/main.omg",
            include_str!("../fixtures/selected_clause_operation/positive/law.omg"),
        ),
    ])
    .unwrap();
    let mut forms =
        judge_compilation(TerminalCompilation::Prepared(program.lowered.clone())).into_iter();
    let RouteVerdict::Accepted(closure) = forms.next().unwrap().unwrap() else {
        panic!("concrete operation laws must check")
    };
    for form in forms {
        assert!(matches!(form.unwrap(), RouteVerdict::Accepted(_)));
    }
    let published = closure.prepare_publication().unwrap();
    let closed = ClosedTerminalModule::new(published.module().clone()).unwrap();
    let received = ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes()).unwrap();
    let (same, inverse) = (
        program.position("Same::law"),
        program.position("Inverse::law"),
    );
    let selected = |position: usize| {
        let Proposition::DeclarationIdentity(law) =
            &received.module().machines[position].contract.ensures[0].proposition
        else {
            panic!("expected operation identity")
        };
        let ClauseOperand::Application {
            declaration: ClauseDeclaration::Selected(key),
            ..
        } = law.values[law.left as usize].operand
        else {
            panic!("expected selected operation")
        };
        key
    };
    let first = selected(same);
    assert_ne!(first, selected(inverse));
    let reject = |module, expected: &str| {
        let closed = ClosedTerminalModule::new(module).unwrap();
        let reason =
            ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes()).unwrap_err();
        assert!(format!("{reason:?}").contains(expected), "{reason:?}");
    };
    let change_law = |change: &dyn Fn(&mut semantic_vocabulary::ClauseIdentity), reason| {
        let mut module = received.module().clone();
        let Proposition::DeclarationIdentity(law) =
            &mut module.machines[same].contract.ensures[0].proposition
        else {
            unreachable!()
        };
        change(law);
        reject(module, reason);
    };
    change_law(
        &|law| {
            let ClauseOperand::Application { arguments, .. } =
                &mut law.values[law.left as usize].operand
            else {
                unreachable!()
            };
            arguments.clear();
        },
        "selected clause operation has another arity",
    );
    change_law(
        &|law| {
            use semantic_vocabulary::{
                ClauseCarrier, IntegerType, IntegerValue, ScalarTerm, ScalarType,
            };
            let ClauseOperand::Application { arguments, .. } =
                &law.values[law.left as usize].operand
            else {
                unreachable!()
            };
            let input = arguments[0] as usize;
            let ty = IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32).unwrap();
            law.values[input].carrier = ClauseCarrier::Scalar(ScalarType::Integer(ty));
            law.values[input].operand =
                ClauseOperand::Scalar(ScalarTerm::integer(ty, IntegerValue::Signed(0)).unwrap());
        },
        "selected clause operation argument has another carrier",
    );
    change_law(
        &|law| {
            let ty =
                semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                    .unwrap();
            for endpoint in [law.left, law.right] {
                law.values[endpoint as usize].carrier = semantic_vocabulary::ClauseCarrier::Scalar(
                    semantic_vocabulary::ScalarType::Integer(ty),
                );
            }
        },
        "selected clause operation result has another carrier",
    );
    let declaration = |position: usize| {
        received.module().machines[position]
            .declaration
            .as_ref()
            .unwrap()
            .clone()
    };
    let same_body = program.position("Same::evaluate");
    let inverse_body = program.position("Inverse::evaluate");
    let mut no_frame = received.module().clone();
    assert_eq!(
        no_frame.machines[same_body]
            .contract
            .published_writes
            .take(),
        Some(Vec::new())
    );
    reject(
        no_frame,
        "selected clause operation must be unconditionally pure and total",
    );
    let mut may_block = received.module().clone();
    let operation = &mut may_block.machines[same_body].contract;
    operation.declared_blocking = Some(true);
    operation.published_may_block = true;
    reject(
        may_block,
        "selected clause operation must be unconditionally pure and total",
    );
    let same_callable =
        terminal_psi::TargetMachineCallable::Machine(received.module().machines[same_body].id);
    let inverse_callable =
        terminal_psi::TargetMachineCallable::Machine(received.module().machines[inverse_body].id);
    let inverse_declaration = declaration(inverse_body);
    let mut mismatched = received.module().clone();
    let mut changed = 0;
    for application in &mut mismatched.proofs.closed_conformance_applications {
        let mut swapped = false;
        for callable in &mut application.realization_callables {
            if callable.callable == same_callable {
                callable.callable = inverse_callable;
                callable.source_callable_identity = inverse_declaration.callable;
                swapped = true;
            }
        }
        if swapped {
            for method in &mut application.static_applications {
                if method.callable == same_callable {
                    method.callable = inverse_callable;
                    method.source_callable_identity = inverse_declaration.callable;
                }
            }
            application.commitment = terminal_psi::closed_conformance_application_commitment(
                &mismatched.identities,
                application,
            );
            application.report_fingerprint =
                terminal_psi::closed_conformance_application_report_fingerprint(
                    &mismatched.identities,
                    application,
                );
            changed += 1;
        }
    }
    assert!(changed > 0);
    reject(
        mismatched,
        "selected clause operation names a different implementation",
    );

    // All three operations have the same physical signature. One change
    // replaces the supplier and the other replaces the member of this supplier.
    for foreign in [inverse, program.position("Same::alternate_law")] {
        change_law(
            &|law| {
                for value in &mut law.values {
                    if let ClauseOperand::Application { declaration, .. } = &mut value.operand {
                        *declaration = ClauseDeclaration::Selected(selected(foreign));
                    }
                }
            },
            "clause operation has no matching closed conformance member",
        );
    }

    let mut invalid = closed.semantic_bytes().to_vec();
    let offset = invalid
        .windows(first.len())
        .position(|bytes| bytes == first)
        .unwrap();
    invalid[offset..offset + first.len()].fill(0);
    let refused = ClosedTerminalModule::from_semantic_bytes(&invalid).unwrap_err();
    assert!(
        format!("{refused:?}")
            .contains("clause operation has no matching closed conformance member"),
        "{refused:?}"
    );
}

#[test]
fn an_identity_definition_keeps_its_result_sort_through_named_calls() {
    let definitions = "use {omega}/language/core/proof/foundation.omg as proof;
machine main() {}
let equal(a: bool, b: bool): |proof|::Type<0> = |proof|::Identity::<bool>(a, b);
let through(a: bool, b: bool): |proof|::Type<0> = equal(a, b);
";
    accepted(&format!(
        "{definitions}machine demand(a: bool, b: bool) requires equal(a, b) {{}}
machine forward(a: bool, b: bool) requires through(a, b) {{ demand(a, b); }}"
    ));
    let arrow = "(p: P) -> (q: P) -> |proof|::Identity::<P>(p, q)";
    accepted(&format!(
        "{definitions}let mere(P: |proof|::Type<0>): |proof|::Type<0> = {arrow};"
    ));
    refused_before_checking(
        &format!("{definitions}let wrong(P: |proof|::Type<0>): |proof|::Strict<0> = {arrow};"),
        "mathematical expression has sort",
    );
    for body in [
        "|proof|::Identity::<bool>(a, b)",
        "equal(a, b)",
        "through(a, b)",
    ] {
        refused_before_checking(
            &format!("{definitions}let wrong(a: bool, b: bool): |proof|::Strict<0> = {body};"),
            "mathematical expression has sort",
        );
    }
}

#[test]
fn boxing_and_squashing_change_the_declared_sort() {
    let definitions = "use {omega}/language/core/proof/foundation.omg as proof;
machine main() {}
let equal(a: bool, b: bool): |proof|::Type<0> = |proof|::Identity::<bool>(a, b);
let squashed(a: bool, b: bool): |proof|::Strict<0> = |proof|::Squash::<equal(a, b)>;
";
    accepted(&format!(
        "{definitions}let boxed(a: bool, b: bool): |proof|::Type<0> = |proof|::Box::<squashed(a, b)>;"
    ));
    for (sort, body) in [
        ("Strict", "|proof|::Box::<squashed(a, b)>"),
        ("Type", "|proof|::Squash::<equal(a, b)>"),
        ("Type", "squashed(a, b)"),
        ("Type", "|proof|::Box::<equal(a, b)>"),
        ("Strict", "|proof|::Squash::<squashed(a, b)>"),
        ("Type", "|proof|::Box::<|proof|::Box::<squashed(a, b)>>"),
    ] {
        refused_before_checking(
            &format!("{definitions}let wrong(a: bool, b: bool): |proof|::{sort}<0> = {body};"),
            "mathematical expression has sort",
        );
    }
}

#[test]
fn an_open_result_level_is_checked_under_its_binders() {
    use source_compiler::test_support::checking::RouteVerdict;

    let preamble = "use {omega}/language/core/proof/foundation.omg as proof;
machine main() {}
";
    accepted(&format!(
        "{preamble}let same<u: |proof|::Level, A: |proof|::Type<u>>(a: A, b: A): |proof|::Type<u> = |proof|::Identity::<A>(a, b);"
    ));
    for definition in [
        "let wrong<u: |proof|::Level>(a: bool, b: bool): |proof|::Type<u> = |proof|::Identity::<bool>(a, b);",
        "let wrong<u: |proof|::Level>(P: |proof|::Type<u>): |proof|::Strict<u> = (p: P) -> (q: P) -> |proof|::Identity::<P>(p, q);",
    ] {
        let main = format!("{preamble}{definition}");
        let program = Program::try_of(&[
            ("core/proof/foundation.omg", FOUNDATION),
            ("product/main.omg", &main),
        ])
        .expect("the declaration lowers to a kernel judgment");
        let verdicts = program.judged_all_with_policy(Default::default(), |_| {});
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict, Ok(RouteVerdict::UnprovedLaws(laws)) if laws.iter().any(|law|
                    law.statement.contains("wrong") && law.detail.contains("TypeMismatch"))
            )),
            "{verdicts:?}",
        );
    }
}
