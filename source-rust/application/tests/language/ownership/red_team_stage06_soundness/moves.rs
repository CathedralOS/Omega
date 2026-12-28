// Category 2: Use-after-move, double-move, and linear obligation drops across
// `match`/`transition` arms and early returns.

use super::{assert_all_evil_rejected, assert_all_evil_with_prelude, assert_all_legal_twins};

const TOKEN_PRELUDE: &str =
    "data Token { id: u64; }\nmachine consume(token: Token) -> u64 { token.id }";
const INNER_OUTER_AFFINE: &str = "data Inner { id: u64; }\ndata Outer { a: Inner; b: Inner; }";

#[test]
fn evil_moves_double_and_partial_moves() {
    assert_all_evil_with_prelude(
        TOKEN_PRELUDE,
        &[
            (
                "double_move_affine_record",
                "machine main() {\n    let token: Token = Token { id: 1u64 };\n    let first: u64 = consume(token);\n    let second: u64 = consume(token);\n    let _: u64 = first +% second;\n}",
            ),
            (
                "use_field_after_whole_affine_move",
                "machine main() {\n    let token: Token = Token { id: 7u64 };\n    let _: u64 = consume(token);\n    let leaked: u64 = token.id;\n    let _: u64 = leaked;\n}",
            ),
            (
                "move_affine_into_first_arg_and_reuse_in_second_arg",
                "machine pair(a: Token, b: Token) -> u64 { a.id +% b.id }\nmachine main() { let token: Token = Token { id: 5u64 }; let _: u64 = pair(token, token); }",
            ),
        ],
    );
    assert_all_evil_with_prelude(
        INNER_OUTER_AFFINE,
        &[
            (
                "partial_move_field_then_reuse_field",
                "machine consume(x: Inner) -> u64 { x.id }\nmachine main() {\n    let outer: Outer = Outer { a: Inner { id: 1u64 }, b: Inner { id: 2u64 } };\n    let _: u64 = consume(outer.a); let _: u64 = consume(outer.a);\n}",
            ),
            (
                "partial_move_field_then_move_whole",
                "machine consume_inner(x: Inner) -> u64 { x.id }\nmachine consume_outer(x: Outer) -> u64 { x.b.id }\nmachine main() {\n    let outer: Outer = Outer { a: Inner { id: 1u64 }, b: Inner { id: 2u64 } };\n    let _: u64 = consume_inner(outer.a); let _: u64 = consume_outer(outer);\n}",
            ),
        ],
    );
    assert_all_evil_rejected(&[
        (
            "double_move_mutable_reference",
            "machine main() {\n    mutable cell: i64 = 1;\n    let r1: @mutable i64 = @mutable cell;\n    let r2: @mutable i64 = r1; let r3: @mutable i64 = r1;\n    $r2 = 2; $r3 = 3;\n}",
        ),
        (
            "pass_same_mutable_reference_twice_to_helper",
            "machine write_both(a: @mutable i64, b: @mutable i64) { $a = 10; $b = 20; }\nmachine main() { mutable cell: i64 = 1; let r: @mutable i64 = @mutable cell; write_both(r, r); }",
        ),
    ]);
}

#[test]
fn evil_moves_branches_sums_and_linear() {
    assert_all_evil_with_prelude(
        TOKEN_PRELUDE,
        &[
            (
                "conditional_move_in_match_then_use",
                "machine attack(flag: bool8) -> u64 {\n    let token: Token = Token { id: 3u64 };\n    match flag { true -> { let consumed: u64 = consume(token); _ = consumed; }, false -> {}, };\n    consume(token)\n}\nmachine main() { let _: u64 = attack(true); }",
            ),
            (
                "conditional_move_in_transition_then_use",
                "machine attack(flag: bool8) -> u64 {\n    let token: Token = Token { id: 3u64 };\n    let _: u64 = match flag { true -> consume(token), false -> 0u64, };\n    transition flag { true -> 1u64, false -> consume(token) }\n}\nmachine main() { let _: u64 = attack(false); }",
            ),
            (
                "move_in_match_arm_then_use_in_same_arm",
                "machine attack(flag: bool8) -> u64 {\n    let token: Token = Token { id: 9u64 };\n    let outcome: u64 = match flag { true -> { let a: u64 = consume(token); let b: u64 = consume(token); a +% b }, false -> 0u64, };\n    outcome\n}\nmachine main() { let _: u64 = attack(true); }",
            ),
            (
                "move_sum_payload_then_use_whole_sum",
                "data MaybeToken { case None; case Some(token: Token); }\nmachine consume_maybe(m: MaybeToken) -> u64 { transition m { MaybeToken::Some { token } -> token.id, MaybeToken::None -> 0u64, } }\nmachine main() {\n    let m: MaybeToken = MaybeToken::Some { token: Token { id: 4u64 } };\n    let _: u64 = match m { MaybeToken::Some { token } -> consume(token), MaybeToken::None -> 0u64, };\n    let _: u64 = consume_maybe(m);\n}",
            ),
            (
                "move_sum_payload_twice_in_arm",
                "data MaybeToken { case None; case Some(token: Token); }\nmachine main() {\n    let m: MaybeToken = MaybeToken::Some { token: Token { id: 4u64 } };\n    let _: u64 = match m { MaybeToken::Some { token } -> { let a: u64 = consume(token); let b: u64 = consume(token); a +% b }, MaybeToken::None -> 0u64, };\n}",
            ),
            (
                "move_affine_before_transition_then_use_in_arm",
                "machine attack(flag: bool8) -> u64 {\n    let token: Token = Token { id: 6u64 };\n    let a: u64 = consume(token);\n    transition flag { true -> a, false -> consume(token) }\n}\nmachine main() { let _: u64 = attack(false); }",
            ),
        ],
    );
    assert_all_evil_rejected(&[
        (
            "linear_dropped_without_consumption",
            "data Lease [linear] { id: u64; }\nmachine main() { let lease: Lease = Lease { id: 1u64 }; }",
        ),
        (
            "linear_dropped_on_early_transition_arm",
            "data Lease [linear] { id: u64; }\nmachine release(lease: Lease) -> u64 { let Lease { id } = lease; id }\nmachine attack(flag: bool8) -> u64 {\n    let lease: Lease = Lease { id: 11u64 };\n    transition flag { true -> 0u64, false -> release(lease) }\n}\nmachine main() { let _: u64 = attack(true); }",
        ),
        (
            "unselected_sum_payload_access",
            "data Found [copy] { case Missing; case Present(value: i64); }\nmachine inspect(item: Found) -> i64 { transition item { Found::Present { value } -> value, Found::Missing -> item.value } }\nmachine main() { let _: i64 = inspect(Found::Missing); }",
        ),
    ]);
}

#[test]
fn legal_move_twins_match_psi_and_native() {
    assert_all_legal_twins(&[
        (
            "legal_move_affine_in_disjoint_transition_arms",
            "data Token { id: u64; }\nmachine consume(token: Token) -> u64 { token.id }\nmachine run_case(flag: bool8) -> u64 {\n    let token: Token = Token { id: 12u64 };\n    let outcome: u64 = match flag { true -> consume(token), false -> consume(token) +% 1u64 };\n    outcome\n}\nmachine main() crashes? Trap { match run_case(true) == 12u64 && run_case(false) == 13u64 { true -> {}, false -> { crash Trap; }, }; }",
        ),
        (
            "legal_linear_consumed_in_both_arms",
            "data Lease [linear] { id: u64; }\nmachine release(lease: Lease) -> u64 { let Lease { id } = lease; id }\nmachine run_case(flag: bool8) -> u64 {\n    let lease: Lease = Lease { id: 11u64 };\n    let outcome: u64 = match flag { true -> release(lease) +% 1u64, false -> release(lease) };\n    outcome\n}\nmachine main() crashes? Trap { match run_case(true) == 12u64 && run_case(false) == 11u64 { true -> {}, false -> { crash Trap; }, }; }",
        ),
        (
            "legal_partial_move_disjoint_affine_fields",
            "data Inner { id: u64; }\ndata Outer { a: Inner; b: Inner; }\nmachine consume(x: Inner) -> u64 { x.id }\nmachine main() crashes? Trap {\n    let outer: Outer = Outer { a: Inner { id: 3u64 }, b: Inner { id: 4u64 } };\n    let first: u64 = consume(outer.a); let second: u64 = consume(outer.b);\n    transition first +% second == 7u64 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
    ]);
}
