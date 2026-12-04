//! `address::Bound` in a contract clause, read from source as a Build program.
//!
//! counts_and_addresses.md: establishing valid geometry proves
//! `embed(region.base) + embed(region.length) <= address::Bound` "in unbounded
//! proof integers". The bound is one past the largest address: a
//! mathematical integer, which no carrier holds. The lowered form gives
//! `address` one carrier, so a clause reads the bound as that carrier's, and a
//! literal that large is a literal like any other.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

/// `accepted`, `rejected`, or the refusal's text.
fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected { .. }) => "rejected".to_owned(),
        other => panic!("{other:?}"),
    }
}

/// A machine may require the address width it was written for, and a caller
/// owes it like any clause: true at the width the route gives `address`, false
/// at any other.
#[test]
fn a_clause_states_the_address_bound_as_a_mathematical_integer() {
    let requiring = |bound: &str| {
        format!(
            "machine sized() requires address::Bound == {bound} {{ }}
machine build_entry() {{ sized(); }}"
        )
    };
    assert_eq!(verdict(&requiring("18446744073709551616")), "accepted");
    assert_eq!(verdict(&requiring("4294967296")), "rejected");
}

/// A name that is no bound is still a runtime value, which a mathematical
/// term takes only through `embed`.
#[test]
fn a_runtime_value_in_a_mathematical_term_still_needs_embed() {
    assert_eq!(
        verdict(
            "machine sized(limit: u64) requires embed(limit) + limit == 3 { }
machine build_entry() { sized(1); }"
        ),
        "contract runtime value in a mathematical term without embed while reading the signature of \
         `sized`"
    );
}

/// counts_and_addresses.md: an `address` is "interpreted under the selected
/// target's address model" and "grants no storage or access authority". A
/// value of it is carried and compared like any scalar. Exact subtraction
/// has its separate count/address signature and fit proof. Address addition
/// to another address remains refused.
#[test]
fn address_comparisons_keep_unlicensed_arithmetic_refused() {
    let using = |body: &str| {
        format!(
            "machine probe(base: address, limit: address) -> bool {{ {body} }}
machine build_entry(base: address, limit: address) {{ let seen: bool = probe(base, limit); }}"
        )
    };
    assert_eq!(verdict(&using("base == limit")), "accepted");
    assert_eq!(
        verdict(&using("let held: address = base; held < limit")),
        "accepted"
    );
    assert_eq!(verdict(&using("base == 64")), "accepted");
    assert_eq!(
        verdict(&using("(base + limit) == limit")),
        "expression arithmetic on an address while reading the body of `probe`"
    );
}

/// The count operand and the address distance keep their separate carriers,
/// including when the offset is an anonymous literal in an address context.
#[test]
fn exact_address_subtraction_keeps_address_and_count_results() {
    assert_eq!(
        verdict(
            "machine build_entry() {
    let a: address = 4096;
    let b: address = 4000;
    let back: address = a - 16;
    let typed_count: u64 = 16;
    let back_again: address = a - typed_count;
    let typed_literal_back: address = a - 16u64;
    let distance: u64 = a - b;
}"
        ),
        "accepted"
    );
}

#[test]
fn exact_address_addition_keeps_counts_in_both_operand_orders() {
    let observed = verdict(
        "machine build_entry() {
    let base: address = 4096;
    let count: u64 = 17;
    let forward: address = base + count;
    let reversed: address = count + base;
    let anonymous_right: address = base + 17;
    let anonymous_left: address = 17 + base;
    let explicit_right: address = base + 17u64;
    let explicit_left: address = 17u64 + base;
    let distance: u64 = forward - base;
}",
    );
    assert_eq!(observed, "accepted");
}

#[test]
fn exact_address_addition_uses_the_parameters_fit_contract() {
    let source = "machine advance(base: address, count: u64) -> address
requires embed(base) + embed(count) < address::Bound
{ base + count }
machine reversed(count: u64, base: address) -> address
requires embed(base) + embed(count) < address::Bound
{ count + base }
machine build_entry() {
    let base: address = 4096;
    let count: u64 = 17;
    let forward: address = advance(base, count);
    let backward_order: address = reversed(count, base);
}";
    assert_eq!(verdict(source), "accepted");
    let insufficient = judge_build(
        "machine advance(base: address, count: u64) -> address
requires embed(base) + embed(count) <= address::Bound
{ base + count }
machine build_entry() {
    let base: address = 18446744073709551615;
    let beyond: address = advance(base, 1u64);
}",
    );
    let Ok(RouteVerdict::Rejected { unproved, .. }) = insufficient else {
        panic!("an inclusive bound cannot prove the offset fits: {insufficient:?}");
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::OperationSafety { .. }),
        "{unproved:?}"
    );
}

/// The endpoint identity describes a completed add. It cannot establish that
/// the operands fit before that operation executes.
#[test]
fn a_correlated_endpoint_identity_keeps_its_independent_address_fit() {
    let source = "machine advance(base: address, capacity: u64, requested: u64) -> address
requires embed(base) + embed(capacity) <= address::Bound, requested < capacity
ensures embed(result) == embed(base) + embed(requested)
{
    let endpoint: address = base + requested;
    endpoint
}
machine build_entry() {
    let advanced: address = advance(4096, 32u64, 17u64);
}";
    let missing_fit = source.replace("embed(base) + embed(capacity) <= address::Bound, ", "");
    assert_ne!(source, missing_fit);
    let observed = [judge_build(source), judge_build(&missing_fit)];
    assert!(
        matches!(&observed[0], Ok(RouteVerdict::Accepted(_))),
        "{:?}",
        observed[0]
    );
    let Ok(RouteVerdict::Rejected {
        formations,
        violations,
        unproved,
        ..
    }) = &observed[1]
    else {
        panic!(
            "the endpoint identity cannot form its own address addition: {:?}",
            observed[1]
        );
    };
    assert!(
        formations.is_empty() && violations.is_empty(),
        "{:?}",
        observed[1]
    );
    assert!(
        unproved.iter().any(|failure| matches!(
            failure.kind,
            ObligationKind::OperationSafety { .. }
        ) && failure.statement.contains("local `endpoint`")),
        "{unproved:?}"
    );
}

#[test]
fn exact_address_addition_keeps_fit_and_operand_restrictions() {
    let invalid = [
        (
            "wrong count",
            "machine probe(base: address, count: u32) -> address { base + count }
machine build_entry() {}",
        ),
        (
            "two addresses",
            "machine probe(base: address, other: address) -> address { base + other }
machine build_entry() {}",
        ),
        (
            "wrapping",
            "machine build_entry() { let base: address = 4096; let next: address = base +% 17u64; }",
        ),
    ]
    .map(|(name, source)| (name, verdict(source)));
    let qualified_count = crate::tests::boundary_calls::try_typed(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine probe(base: address, count: u64 in |numeric_policy|::Trapping) -> address { base + count }
machine build_entry() {}",
    )
    .expect_err("a qualified Trapping count must be refused for address addition");
    assert!(
        qualified_count
            .message
            .contains("requires unqualified operands")
            || qualified_count.message.contains("arithmetic on an address"),
        "{}",
        qualified_count.message
    );
    let overflow = judge_build(
        "machine build_entry() {
    let base: address = 18446744073709551615;
    let beyond: address = base + 1u64;
}",
    );
    for (name, observed) in invalid {
        assert!(
            observed.contains("arithmetic on an address"),
            "{name}: {observed}"
        );
    }
    let Ok(RouteVerdict::Rejected { unproved, .. }) = overflow else {
        panic!("the exact overflow must fail its fit proof: {overflow:?}");
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::OperationSafety { .. }),
        "{unproved:?}"
    );
}

#[test]
fn exact_address_subtraction_refuses_wrong_count_carriers_and_underflow() {
    let wrong_count = verdict(
        "machine probe(base: address, count: u32) -> address { base - count }
machine build_entry() {}",
    );
    assert!(
        wrong_count.contains("operand types") || wrong_count.contains("arithmetic on an address"),
        "{wrong_count}"
    );
    assert_eq!(
        verdict(
            "machine build_entry() {
    let base: address = 0;
    let back: address = base - 1;
}"
        ),
        "rejected"
    );
    let wrapping = verdict(
        "machine build_entry() {
    let base: address = 4096;
    let back: address = base -% 16;
}",
    );
    assert!(wrapping.contains("arithmetic on an address"), "{wrapping}");
    let qualified_count = crate::tests::boundary_calls::try_typed(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine probe(base: address, count: u64 in |numeric_policy|::Trapping) -> address { base - count }
machine build_entry() {}",
    )
    .expect_err("a qualified Trapping count must be refused for address subtraction");
    assert!(
        qualified_count
            .message
            .contains("requires unqualified operands")
            || qualified_count.message.contains("arithmetic on an address"),
        "{}",
        qualified_count.message
    );
}

/// Transparent declarations use the same address carrier and exclusive bound
/// as an ordinary clause. Removing the caller's geometry does not establish it.
#[test]
fn a_transparent_predicate_keeps_ordinary_address_geometry() {
    let source = |input_contract: &str| {
        format!(
            "use {{omega}}/language/core/foundation.omg as proof;

public let no_wrap(base: address, length: u64): |proof|::Strict<0> =
    embed(base) + embed(length) <= address::Bound;
machine consume(base: address, length: u64) requires no_wrap(base, length) {{ }}
machine build_entry(base: address, length: u64) {input_contract} {{ consume(base, length); }}"
        )
    };
    assert_eq!(
        verdict(&source(
            "requires embed(base) + embed(length) <= address::Bound"
        )),
        "accepted"
    );
    // Without the caller's bound, this call has an unproved requirement.
    // The compiler need not prove the proposition false to refuse the call.
    let unproved = match judge_build(&source("")) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
        }
        other => panic!("missing address geometry must refuse the call: {other:?}"),
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::CallRequirement { .. })
            && unproved[0].statement.contains("no_wrap(base, length)"),
        "{unproved:?}",
    );
}

/// A transparent definition's body is a clause like any other, so its
/// mathematical terms are read by the same reader as a machine's. Anonymous
/// arithmetic there is the exact integer it computes: `4 * 1024` is 4096.
/// The twin's caller only knows `length <= 4097`, which leaves the premise
/// unproved.
#[test]
fn a_transparent_definition_reads_anonymous_arithmetic_as_an_exact_integer() {
    const FITS: &str = include_str!(
        "../../../tests/fixtures/transparent_definition/pass/anonymous_bound/build.omg"
    );
    const EXCEEDS: &str = include_str!(
        "../../../tests/fixtures/transparent_definition/fail/anonymous_bound_exceeded/build.omg"
    );
    assert_eq!(verdict(FITS), "accepted");
    let unproved = match judge_build(EXCEEDS) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
        }
        other => panic!("a bound past 4096 must leave the premise unproved: {other:?}"),
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::CallRequirement { .. })
            && unproved[0].statement.contains("fits(length)"),
        "{unproved:?}",
    );
}

/// A transparent definition may take value binders, which a use writes as
/// static arguments: mathematical_bindings.md, "Generic arguments are
/// resolved first under their own binder rules". `below::<10>(value)`
/// unfolds to `value < 10`, which proves `result < 10`. The twin promises
/// `result < 9`, one input apart, and its guarantee is unproved.
#[test]
fn a_transparent_definition_takes_a_value_binder_from_its_static_argument() {
    const BELOW: &str =
        include_str!("../../../tests/fixtures/transparent_definition/pass/value_binder/build.omg");
    const TOO_TIGHT: &str = include_str!(
        "../../../tests/fixtures/transparent_definition/fail/value_binder_too_tight/build.omg"
    );
    let body = |source: &str| {
        source
            .lines()
            .filter(|line| !line.starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(
        body(TOO_TIGHT),
        body(BELOW).replace("ensures result < 10", "ensures result < 9")
    );
    assert_eq!(verdict(BELOW), "accepted");
    let unproved = match judge_build(TOO_TIGHT) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
        }
        other => panic!("a guarantee past the binder's bound must be unproved: {other:?}"),
    };
    assert!(
        unproved.iter().any(|failure| failure
            .statement
            .starts_with("cannot prove ensures contract for exit from check")),
        "{unproved:?}",
    );
    // A machine's own binder stands for its input in the definition's.
    assert_eq!(
        verdict(
            "use {omega}/language/core/foundation.omg as proof;

let below<Limit: u64>(value: u64): |proof|::Strict<0> = value < Limit;
machine check<Bound: u64>(value: u64) -> u64 requires below::<Bound>(value) && Bound <= 10
ensures result < 10 { value }
machine build_entry() { let checked: u64 = check::<10>(3); }"
        ),
        "accepted"
    );
    // A type binder (`<T: core\Type<0>>` or `<T>`) is bound as a type
    // parameter and unfolds at its static type argument.
    assert_eq!(
        verdict(
            "use {omega}/language/core/foundation.omg as proof;

let holds<T: |proof|::Type<0>>(value: u64): |proof|::Strict<0> = value < 10;
machine check(value: u64) -> u64 requires holds::<u64>(value) ensures result < 10 { value }
machine build_entry() { let checked: u64 = check(3); }"
        ),
        "accepted"
    );
    assert_eq!(
        verdict(
            "use {omega}/language/core/foundation.omg as proof;

let holds<T>(value: u64): |proof|::Strict<0> = value < 10;
machine check(value: u64) -> u64 requires holds::<u64>(value) ensures result < 10 { value }
machine build_entry() { let checked: u64 = check(3); }"
        ),
        "accepted"
    );
    let tight = judge_build(
        "use {omega}/language/core/foundation.omg as proof;

let holds<T>(value: u64): |proof|::Strict<0> = value < 10;
machine check(value: u64) -> u64 requires holds::<u64>(value) ensures result < 9 { value }
machine build_entry() { let checked: u64 = check(3); }",
    );
    assert!(
        matches!(
            tight,
            Ok(RouteVerdict::Incomplete(_)) | Ok(RouteVerdict::Rejected { .. })
        ),
        "too-tight guarantee over type-bound definition must not accept: {tight:?}"
    );
    // Forwarding a const binder through an alias unfolds cleanly, and the
    // negative twin with an out-of-range argument is still rejected.
    let const_alias = |argument: &str| {
        format!(
            "use {{omega}}/language/core/foundation.omg as proof;

let below<const Limit: u64>(value: u64): |proof|::Strict<0> = value < Limit;
let below_alias<const Limit: u64>(value: u64): |proof|::Strict<0> = below::<Limit>(value);
machine check(value: u64) -> u64 requires below_alias::<10>(value) ensures result < 10 {{ value }}
machine build_entry() {{ let checked: u64 = check({argument}); }}"
        )
    };
    assert_eq!(verdict(&const_alias("3")), "accepted");
    let over = judge_build(&const_alias("10"));
    assert!(
        matches!(
            over,
            Ok(RouteVerdict::Incomplete(_)) | Ok(RouteVerdict::Rejected { .. })
        ),
        "const-alias argument past bound must not accept: {over:?}"
    );
    // Generic type + const parameters forwarded through an alias work across
    // multiple concrete scalar instantiations and reject unmet contracts.
    assert_eq!(
        verdict(
            "use {omega}/language/core/foundation.omg as proof;

let same_under<T, const Limit: u32>(left: T, right: T): |proof|::Strict<0> =
    Limit == 7 && left == right;
let same_under_alias<T, const Limit: u32>(left: T, right: T): |proof|::Strict<0> =
    same_under::<T, Limit>(left, right);
machine check_i32(a: i32, b: i32) -> i32
requires same_under_alias::<i32, 7>(a, b)
ensures result == b
{ a }
machine check_u64(a: u64, b: u64) -> u64
requires same_under_alias::<u64, 7>(a, b)
ensures result == b
{ a }
machine build_entry() {
    let x: i32 = check_i32(7i32, 7i32);
    let y: u64 = check_u64(9u64, 9u64);
}"
        ),
        "accepted"
    );
    let bad_value = judge_build(
        "use {omega}/language/core/foundation.omg as proof;

let same_under<T, const Limit: u32>(left: T, right: T): |proof|::Strict<0> =
    Limit == 7 && left == right;
let same_under_alias<T, const Limit: u32>(left: T, right: T): |proof|::Strict<0> =
    same_under::<T, Limit>(left, right);
machine check_i32(a: i32, b: i32) -> i32
requires same_under_alias::<i32, 7>(a, b)
ensures result == b
{ a }
machine build_entry() {
    let x: i32 = check_i32(7i32, 8i32);
}",
    );
    assert!(
        matches!(
            bad_value,
            Ok(RouteVerdict::Incomplete(_)) | Ok(RouteVerdict::Rejected { .. })
        ),
        "generic let alias with unequal arguments must not accept: {bad_value:?}"
    );
    let bad_const = judge_build(
        "use {omega}/language/core/foundation.omg as proof;

let same_under<T, const Limit: u32>(left: T, right: T): |proof|::Strict<0> =
    Limit == 7 && left == right;
let same_under_alias<T, const Limit: u32>(left: T, right: T): |proof|::Strict<0> =
    same_under::<T, Limit>(left, right);
machine check_i32(a: i32, b: i32) -> i32
requires same_under_alias::<i32, 8>(a, b)
ensures result == b
{ a }
machine build_entry() {
    let x: i32 = check_i32(7i32, 7i32);
}",
    );
    assert!(
        matches!(
            bad_const,
            Ok(RouteVerdict::Incomplete(_)) | Ok(RouteVerdict::Rejected { .. })
        ),
        "generic let alias with wrong const argument must not accept: {bad_const:?}"
    );
}

/// A named proposition over plain numbers unfolds wherever a clause applies
/// it, as the `let` spelling of the same formula does. `value >= 0` gives
/// the reader no expected type for `value`, and the reader used to look the
/// parameter up among the machine's own slots there instead of taking the
/// argument written for it. The alias applies `bounded` to its own
/// parameter inside a sum, so both substitutions chain. The twin calls
/// with 11, one input apart, and its premise is unproved.
#[test]
fn a_named_proposition_over_numbers_unfolds_at_its_arguments() {
    let program = |argument: &str| {
        format!(
            "proposition bounded(value: i32) = value >= 0 && value <= 10;
proposition bounded_alias(value: i32) = bounded(value + 0);
machine check(input: i32) -> i32 requires bounded_alias(input) ensures bounded(result) {{ input }}
machine build_entry() {{ let checked: i32 = check({argument}); }}"
        )
    };
    assert_eq!(verdict(&program("7")), "accepted");
    let unproved = match judge_build(&program("11")) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
        }
        other => panic!("an argument past the bound must leave the premise unproved: {other:?}"),
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::CallRequirement { .. })
            && unproved[0].statement.contains("bounded_alias(11)"),
        "{unproved:?}",
    );
}

/// Adjoining address ranges share a mathematical endpoint. Its checked
/// equality remains available beneath a sum, including at a one-past bound.
#[test]
fn a_translated_endpoint_equality_preserves_the_original_bound() {
    let check = |shared_endpoint: &str| {
        judge_build(&format!(
            "machine build_entry(a: address, x: u64, b: address, y: u64)
requires embed(b) + embed(y) <= address::Bound{shared_endpoint}
ensures embed(a) + (embed(x) + embed(y)) <= address::Bound
{{}}"
        ))
        .unwrap()
    };
    for equality in [
        "embed(a) + embed(x) == embed(b)",
        "embed(b) == embed(a) + embed(x)",
    ] {
        let RouteVerdict::Accepted(accepted) = check(&format!(", {equality}")) else {
            panic!("the original bound should follow through {equality}");
        };
        accepted.publish_invocation().unwrap();
    }
    for unrelated in ["", ", embed(a) == embed(b) + embed(x)"] {
        let verdict = check(unrelated);
        assert!(
            matches!(verdict, RouteVerdict::Incomplete(ref unproved) | RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
            "{verdict:?}"
        );
    }
}

/// Concrete field observations establish both orders of the mathematical
/// endpoint. An endpoint one byte beyond it satisfies only one order.
#[test]
fn mathematical_equality_joins_the_two_proved_endpoint_orders() {
    let check = |base| {
        judge_build(&format!(
            "data Region {{ base: address; length: u64; }}
machine build_entry(a: @Region, b: @Region)
requires a.base == 10, a.length == 16, b.base == {base}
ensures embed(b.base) == embed(a.base) + embed(a.length)
{{}}"
        ))
        .unwrap()
    };
    let RouteVerdict::Accepted(accepted) = check(26) else {
        panic!("the two endpoint bounds should establish equality");
    };
    accepted.publish_invocation().unwrap();
    for base in [25, 27] {
        let verdict = check(base);
        assert!(
            matches!(verdict, RouteVerdict::Incomplete(ref unproved) | RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
            "{verdict:?}"
        );
    }
}

#[test]
fn a_nonpositive_displacement_preserves_a_shared_upper_endpoint() {
    let check = |guard| {
        judge_build(&format!(
            "machine build_entry(a: address, x: u64) -> u64
ensures embed(a) == embed(a) + embed(result)
{{ match x == {guard} {{ true -> x, false -> 0, }} }}"
        ))
        .unwrap()
    };
    let RouteVerdict::Accepted(accepted) = check(0) else {
        panic!("each return displaces the address by zero");
    };
    accepted.publish_invocation().unwrap();
    let rejected = check(1);
    assert!(
        matches!(rejected, RouteVerdict::Incomplete(ref unproved) | RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{rejected:?}"
    );
}

#[test]
fn an_integer_disjunct_can_establish_a_conditional_address_guarantee() {
    let check = |empty_base| {
        judge_build(&format!(
            "machine build_entry(base: address, requested: u64, length: u64) -> address
requires requested <= length, embed(base) + embed(length) <= address::Bound
ensures requested != 0 || result == base {{
    match requested == 0 || requested == length {{
        true -> {empty_base},
        false -> base + requested,
    }}
}}"
        ))
        .unwrap()
    };
    let RouteVerdict::Accepted(checked) = check("base") else {
        panic!("the interior arm proves the displacement is nonzero");
    };
    checked.publish_invocation().unwrap();
    let wrong = check("0");
    assert!(
        matches!(wrong, RouteVerdict::Incomplete(ref failed) | RouteVerdict::Rejected { unproved: ref failed, .. }
            if failed.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{wrong:?}"
    );
}

#[test]
fn runtime_address_distance_from_zero_proves_u64_fit_and_rejects_unbounded_minuend_or_nonzero_origin()
 {
    let positive = "machine address_offset(value: address) -> u64
requires address::Bound == 18446744073709551616
{
    let origin: address = 0;
    value - origin
}
machine build_entry(value: address) { let _: u64 = address_offset(value); }";
    assert_eq!(verdict(positive), "accepted");

    // Negative twin: subtracting a runtime address without proving `origin <= value` must reject.
    let unchecked_origin = judge_build(
        "machine address_distance(value: address, origin: address) -> u64
requires address::Bound == 18446744073709551616
{ value - origin }
machine build_entry(value: address, origin: address) {
    let _: u64 = address_distance(value, origin);
}",
    );
    let Ok(RouteVerdict::Rejected { unproved, .. }) = unchecked_origin else {
        panic!("unordered runtime address subtraction must reject: {unchecked_origin:?}");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })),
        "{unproved:?}"
    );
}

/// counts_and_addresses.md: "Interpreting a count as address geometry requires
/// an occurrence-specific fit proof", and "Exact narrowing requires positive
/// evidence that the value fits". `as` between a fixed-width integer and
/// `address` is that exact conversion. The checker owes the destination's
/// range at the cast, judged against the one carrier the lowered form gives
/// `address`. Each refused twin drops or weakens the one fact its accepted
/// twin proves the fit from.
#[test]
fn an_exact_cast_between_a_count_and_an_address_owes_its_fit() {
    let twins = [
        (
            "a signed count is not negative",
            "machine convert(value: i64) -> address requires value >= 0 { value as address }
machine build_entry(value: i64) requires value >= 0 { let seen: address = convert(value); }",
            "requires value >= 0 { value as address }",
            "requires value >= -1 { value as address }",
            "to `address`",
        ),
        (
            "a wider count is below the address bound",
            "machine convert(value: u128) -> address
requires embed(value) < address::Bound { value as address }
machine build_entry(value: u128) requires embed(value) < address::Bound {
    let seen: address = convert(value);
}",
            "requires embed(value) < address::Bound { value as address }",
            "requires embed(value) <= address::Bound { value as address }",
            "to `address`",
        ),
        (
            "a wider count is below an address witness",
            "machine convert(value: u128, witness: address) -> address
requires embed(value) < embed(witness) { value as address }
machine build_entry(value: u128, witness: address) requires embed(value) < embed(witness) {
    let seen: address = convert(value, witness);
}",
            "requires embed(value) < embed(witness) { value as address }",
            "requires embed(value) <= embed(witness) + 1 { value as address }",
            "to `address`",
        ),
        (
            "an address fits a narrower count",
            "machine convert(value: address) -> u32 requires value <= 4096 { value as u32 }
machine build_entry(value: address) requires value <= 4096 { let seen: u32 = convert(value); }",
            "requires value <= 4096 { value as u32 }",
            "requires value <= 4294967296 { value as u32 }",
            "to `u32`",
        ),
        (
            "an address equals a signed witness",
            "machine convert(value: address, witness: i64) -> i64
requires embed(value) == embed(witness) { value as i64 }
machine build_entry(value: address, witness: i64) requires embed(value) == embed(witness) {
    let seen: i64 = convert(value, witness);
}",
            "requires embed(value) == embed(witness) { value as i64 }",
            "requires embed(value) >= embed(witness) { value as i64 }",
            "to `i64`",
        ),
        (
            "the converted field still holds the proved value",
            "data Cell { value: u128; }
machine convert(cell: @mutable Cell) -> address requires cell.value <= 4096 {
    let saved: u128 = cell.value;
    cell.value = 18446744073709551616;
    saved as address
}
machine build_entry() {
    let mutable cell: Cell = Cell { value: 4096 };
    let seen: address = convert(@mutable cell);
}",
            "saved as address",
            "cell.value as address",
            "to `address`",
        ),
    ];
    for (name, accepted, proved, weakened, destination) in twins {
        let refused = accepted.replace(proved, weakened);
        assert_ne!(accepted, refused, "{name}");
        assert_eq!(verdict(accepted), "accepted", "{name}");
        let judged = judge_build(&refused);
        let Ok(RouteVerdict::Rejected { unproved, .. }) = judged else {
            panic!("{name}: the cast must fail its fit proof: {judged:?}");
        };
        assert!(
            unproved.iter().any(|failure| matches!(
                failure.kind,
                ObligationKind::OperationSafety { .. }
            ) && failure.statement.starts_with("Exact integer cast")
                && failure.statement.contains(destination)),
            "{name}: {unproved:?}"
        );
    }
}

/// A count and an address of the lowered form's one address carrier convert
/// in both directions, and the converted value is the operand's: the round
/// trip proves the entry's guarantee.
#[test]
fn an_exact_address_cast_keeps_the_value() {
    let judged = judge_build(
        "machine round_trip(value: u64) -> u64 ensures result == value {
    let held: address = value as address;
    held as u64
}
machine build_entry(value: u64) { let seen: u64 = round_trip(value); }",
    );
    assert!(
        matches!(judged, Ok(RouteVerdict::Accepted(_))),
        "{judged:?}"
    );
}

/// An exact conversion reaches `address` only from a fixed-width integer.
/// domains.md, "Carrier casts": `as` is "exact widening, or narrowing with
/// representability proved", and neither a Boolean nor an unbounded integer
/// has such a conversion to `address`.
#[test]
fn an_address_cast_takes_only_a_fixed_width_integer() {
    let converting = |parameter: &str| {
        format!(
            "machine probe(value: {parameter}) -> address {{ value as address }}
machine build_entry() {{}}"
        )
    };
    assert_eq!(
        verdict(&converting("bool")),
        "expression cast to or from an address while reading the body of `probe`"
    );
    assert_eq!(
        verdict(&converting("u")),
        "expression cast with no exact conversion while reading the body of `probe`"
    );
    assert_eq!(
        verdict(
            "machine probe(value: address) -> u { value as u }
machine build_entry() {}"
        ),
        "expression cast with no exact conversion while reading the body of `probe`"
    );
}
