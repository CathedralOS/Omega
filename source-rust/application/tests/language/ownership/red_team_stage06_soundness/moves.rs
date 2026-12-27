// Category 2: Use-after-move, double-move, and linear obligation drops across
// `match`/`transition` arms and early returns.

use super::{assert_evil_rejected, assert_legal_twin};

#[test]
fn evil_moves_double_and_partial_moves() {
    // 25. Simple double-move of affine record
    assert_evil_rejected(
        "double_move_affine_record",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine main() {
    let token: Token = Token { id: 1u64 };
    let first: u64 = consume(token);
    let second: u64 = consume(token);
    let _: u64 = first +% second;
}",
    );

    // 26. Read field after whole affine record moved
    assert_evil_rejected(
        "use_field_after_whole_affine_move",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine main() {
    let token: Token = Token { id: 7u64 };
    let _: u64 = consume(token);
    let leaked: u64 = token.id;
    let _: u64 = leaked;
}",
    );

    // 27. Partial move of affine field then reuse same field
    assert_evil_rejected(
        "partial_move_field_then_reuse_field",
        r"data Inner { id: u64; }
data Outer { a: Inner; b: Inner; }
machine consume(x: Inner) -> u64 { x.id }
machine main() {
    let outer: Outer = Outer { a: Inner { id: 1u64 }, b: Inner { id: 2u64 } };
    let _: u64 = consume(outer.a);
    let _: u64 = consume(outer.a);
}",
    );

    // 28. Partial move of affine field then move whole record
    assert_evil_rejected(
        "partial_move_field_then_move_whole",
        r"data Inner { id: u64; }
data Outer { a: Inner; b: Inner; }
machine consume_inner(x: Inner) -> u64 { x.id }
machine consume_outer(x: Outer) -> u64 { x.b.id }
machine main() {
    let outer: Outer = Outer { a: Inner { id: 1u64 }, b: Inner { id: 2u64 } };
    let _: u64 = consume_inner(outer.a);
    let _: u64 = consume_outer(outer);
}",
    );

    // 29. Double move of `@mutable` reference
    assert_evil_rejected(
        "double_move_mutable_reference",
        r"machine main() {
    mutable cell: i64 = 1;
    let r1: @mutable i64 = @mutable cell;
    let r2: @mutable i64 = r1;
    let r3: @mutable i64 = r1;
    $r2 = 2;
    $r3 = 3;
}",
    );

    // 30. Pass same `@mutable` reference twice to a helper call
    assert_evil_rejected(
        "pass_same_mutable_reference_twice_to_helper",
        r"machine write_both(a: @mutable i64, b: @mutable i64) {
    $a = 10;
    $b = 20;
}
machine main() {
    mutable cell: i64 = 1;
    let r: @mutable i64 = @mutable cell;
    write_both(r, r);
}",
    );

    // 31. Move affine local into first call argument and reuse in second argument
    assert_evil_rejected(
        "move_affine_into_first_arg_and_reuse_in_second_arg",
        r"data Token { id: u64; }
machine pair(a: Token, b: Token) -> u64 { a.id +% b.id }
machine main() {
    let token: Token = Token { id: 5u64 };
    let _: u64 = pair(token, token);
}",
    );
}

#[test]
fn evil_moves_branches_sums_and_linear() {
    // 32. Conditional move in one arm of `match`, then use after join
    assert_evil_rejected(
        "conditional_move_in_match_then_use",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine attack(flag: bool8) -> u64 {
    let token: Token = Token { id: 3u64 };
    match flag {
        true -> { let consumed: u64 = consume(token); _ = consumed; },
        false -> {},
    };
    consume(token)
}
machine main() { let _: u64 = attack(true); }",
    );

    // 33. Conditional move in one arm of `match`, then use in `transition`
    assert_evil_rejected(
        "conditional_move_in_transition_then_use",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine attack(flag: bool8) -> u64 {
    let token: Token = Token { id: 3u64 };
    let _: u64 = match flag {
        true -> consume(token),
        false -> 0u64,
    };
    transition flag {
        true -> 1u64,
        false -> consume(token)
    }
}
machine main() { let _: u64 = attack(false); }",
    );

    // 34. Move in `match` arm then use again in the same arm
    assert_evil_rejected(
        "move_in_match_arm_then_use_in_same_arm",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine attack(flag: bool8) -> u64 {
    let token: Token = Token { id: 9u64 };
    let outcome: u64 = match flag {
        true -> {
            let a: u64 = consume(token);
            let b: u64 = consume(token);
            a +% b
        },
        false -> 0u64,
    };
    outcome
}
machine main() { let _: u64 = attack(true); }",
    );

    // 35. Move owned sum payload then use whole sum
    assert_evil_rejected(
        "move_sum_payload_then_use_whole_sum",
        r"data Token { id: u64; }
data MaybeToken { case None; case Some(token: Token); }
machine consume(token: Token) -> u64 { token.id }
machine consume_maybe(m: MaybeToken) -> u64 {
    transition m {
        MaybeToken::Some { token } -> token.id,
        MaybeToken::None -> 0u64,
    }
}
machine main() {
    let m: MaybeToken = MaybeToken::Some { token: Token { id: 4u64 } };
    let _: u64 = match m {
        MaybeToken::Some { token } -> consume(token),
        MaybeToken::None -> 0u64,
    };
    let _: u64 = consume_maybe(m);
}",
    );

    // 36. Move owned sum payload twice in same match arm
    assert_evil_rejected(
        "move_sum_payload_twice_in_arm",
        r"data Token { id: u64; }
data MaybeToken { case None; case Some(token: Token); }
machine consume(token: Token) -> u64 { token.id }
machine main() {
    let m: MaybeToken = MaybeToken::Some { token: Token { id: 4u64 } };
    let _: u64 = match m {
        MaybeToken::Some { token } -> {
            let a: u64 = consume(token);
            let b: u64 = consume(token);
            a +% b
        },
        MaybeToken::None -> 0u64,
    };
}",
    );

    // 37. Move affine before `transition` early-return split, then use in arm
    assert_evil_rejected(
        "move_affine_before_transition_then_use_in_arm",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine attack(flag: bool8) -> u64 {
    let token: Token = Token { id: 6u64 };
    let a: u64 = consume(token);
    transition flag {
        true -> a,
        false -> consume(token)
    }
}
machine main() { let _: u64 = attack(false); }",
    );

    // 38. Linear value silently dropped without consumption
    assert_evil_rejected(
        "linear_dropped_without_consumption",
        r"data Lease [linear] { id: u64; }
machine main() {
    let lease: Lease = Lease { id: 1u64 };
}",
    );

    // 39. Linear value dropped on early-return `transition` arm
    assert_evil_rejected(
        "linear_dropped_on_early_transition_arm",
        r"data Lease [linear] { id: u64; }
machine release(lease: Lease) -> u64 {
    let Lease { id } = lease;
    id
}
machine attack(flag: bool8) -> u64 {
    let lease: Lease = Lease { id: 11u64 };
    transition flag {
        true -> 0u64,
        false -> release(lease)
    }
}
machine main() { let _: u64 = attack(true); }",
    );

    // 40. Unselected sum variant payload access after `transition`
    assert_evil_rejected(
        "unselected_sum_payload_access",
        r"data Found [copy] { case Missing; case Present(value: i64); }
machine inspect(item: Found) -> i64 {
    transition item {
        Found::Present { value } -> value,
        Found::Missing -> item.value
    }
}
machine main() { let _: i64 = inspect(Found::Missing); }",
    );
}

#[test]
fn legal_move_twins_match_psi_and_native() {
    // Disjoint move in both transition arms
    assert_legal_twin(
        "legal_move_affine_in_disjoint_transition_arms",
        r"data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine run_case(flag: bool8) -> u64 {
    let token: Token = Token { id: 12u64 };
    let outcome: u64 = match flag {
        true -> consume(token),
        false -> consume(token) +% 1u64
    };
    outcome
}
machine main() crashes? Trap {
    match run_case(true) == 12u64 && run_case(false) == 13u64 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );

    // Linear consumed in both arms
    assert_legal_twin(
        "legal_linear_consumed_in_both_arms",
        r"data Lease [linear] { id: u64; }
machine release(lease: Lease) -> u64 {
    let Lease { id } = lease;
    id
}
machine run_case(flag: bool8) -> u64 {
    let lease: Lease = Lease { id: 11u64 };
    let outcome: u64 = match flag {
        true -> release(lease) +% 1u64,
        false -> release(lease)
    };
    outcome
}
machine main() crashes? Trap {
    match run_case(true) == 12u64 && run_case(false) == 11u64 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );

    // Partial move of disjoint affine fields
    assert_legal_twin(
        "legal_partial_move_disjoint_affine_fields",
        r"data Inner { id: u64; }
data Outer { a: Inner; b: Inner; }
machine consume(x: Inner) -> u64 { x.id }
machine main() crashes? Trap {
    let outer: Outer = Outer { a: Inner { id: 3u64 }, b: Inner { id: 4u64 } };
    let first: u64 = consume(outer.a);
    let second: u64 = consume(outer.b);
    transition first +% second == 7u64 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );
}
