// We test `take`, `write`, and `swap` on placed stable fields and arrays, enforcing per-element occupancy, linear custody, restoration before handback, and independent access permissions.

use super::program;

const PLACED_STABLE_ARRAY_TRANSFER: &str =
    include_str!("../../../fixtures/layout/run/placed_stable_array_transfer/main.omg");
const PLACED_STABLE_TRANSFER: &str =
    include_str!("../../../fixtures/layout/run/placed_stable_transfer/main.omg");

#[test]
fn placed_stable_take_refill_and_swap_transfer_the_complete_resource() {
    program::assert_silent_return(PLACED_STABLE_TRANSFER);
}

#[test]
fn placed_stable_array_elements_keep_their_own_occupancy() {
    program::assert_silent_return(PLACED_STABLE_ARRAY_TRANSFER);
}

#[test]
fn a_final_swap_keeps_its_lender_live_through_the_access() {
    let (declarations, _) = PLACED_STABLE_ARRAY_TRANSFER
        .split_once("machine main()")
        .unwrap();
    let source = declarations.to_owned()
        + r#"machine main() crashes? Trap {
    mutable value: Value = Value { numbers: [17, 31] };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let displaced: u64 = |layout|::swap::<|layout|::Accessor<u64>, u64>(@mutable view.numbers[1], 47u64);
    transition displaced == 31 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(&source);
}

#[test]
fn runtime_indexed_lenders_keep_their_existing_scalar_read() {
    let (declarations, _) = PLACED_STABLE_ARRAY_TRANSFER
        .split_once("machine main()")
        .unwrap();
    let source = declarations.to_owned()
        + r#"machine main() crashes? Trap { examine(0u64); }
machine examine(index: u64) requires index < 2u64 crashes? Trap {
    mutable rows: [Value; 2] = [Value { numbers: [2, 3] }, Value { numbers: [5, 7] }];
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable rows[index]);
    let received: u64 = view.numbers[0];
}"#;
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(output.status.success(), "{report}");
}

#[test]
fn placed_stable_transfer_refuses_an_empty_field_or_missing_permission() {
    let refill = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });";
    let duplicate = format!(
        "let duplicate: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);\n    drop_token(duplicate);\n    {refill}"
    );
    for (old, new, reason) in [
        (
            refill,
            duplicate.as_str(),
            "owned storage is used after its value was transferred or consumed",
        ),
        ("swap: true", "swap: false", "does not permit swap"),
        (
            "swap::<|layout|::Accessor<Token>, Token>",
            "swap::<|layout|::Accessor<Token>, u64>",
            "placed accessor requires Accessor<Value> and its exact value type",
        ),
    ] {
        assert!(PLACED_STABLE_TRANSFER.contains(old));
        let (output, report) = program::invoke(&PLACED_STABLE_TRANSFER.replace(old, new), &["run"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains(reason) && !report.contains("defect of the checker"),
            "{report}"
        );
    }
}

#[test]
fn placed_swap_and_take_are_independent_permissions() {
    let (declarations, _) = PLACED_STABLE_TRANSFER.split_once("machine main()").unwrap();
    let swap_only = declarations.replace("take: true, write: true", "take: false, write: false")
        + r#"machine main() crashes? Trap {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let displaced: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
    let correct: bool8 = displaced.guard == 101 && value.number.guard == 202;
    drop_token(displaced);
    let Value { number as installed } = move value;
    drop_token(installed);
    transition correct { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(&swap_only);
    let take_only = swap_only
        .replace("take: false", "take: true")
        .replace("swap: true", "swap: false");
    let (output, report) = program::invoke(&take_only, &["run"]);
    assert!(
        !output.status.success() && report.contains("does not permit swap"),
        "{report}"
    );
}

#[test]
fn placed_stable_write_cannot_discard_an_occupied_resource() {
    let (declarations, _) = PLACED_STABLE_TRANSFER.split_once("machine main()").unwrap();
    let source = declarations
        .replace("take: true", "take: false")
        .replace("swap: true", "swap: false")
        + r#"machine main() {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
}"#;
    let (output, report) = program::invoke(&source, &["run"]);
    assert!(
        !output.status.success()
            && report.contains("whole-value replacement cannot implicitly discard a linear value"),
        "{report}"
    );
}

#[test]
fn placed_take_must_restore_the_lender_before_handback() {
    let (declarations, _) = PLACED_STABLE_TRANSFER.split_once("machine main()").unwrap();
    let source = declarations.to_owned()
        + r#"machine remove_without_refill(value: @mutable Value) -> Token {
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(value);
    |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number)
}
machine main() {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let removed: Token = remove_without_refill(@mutable value);
    drop_token(removed);
}"#;
    let (output, report) = program::invoke(&source, &["run"]);
    assert!(
        !output.status.success()
            && report.contains(
                "the place does not hold a value again where the machine returns the borrow"
            ),
        "{report}"
    );
}

const PURE_LINEAR_PLACED_TRANSFER: &str = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Token [linear] { id: u64; guard: u64; }
machine consume_token(token: Token) { let Token { id as _, guard as _ } = move token; }
public data Value { number: Token; }
public domain Value::Placed access ValueAccess;
public data ValueStorage = |layout|::LayoutStorage<Value, ValueLayout>;

public ValueLayout satisfies |layout|::Layout<Value> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 }
    }
}

public ValueAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Value::number),
            |layout|::FieldAccess::Stable { read: false, take: true, write: true, swap: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

machine main() crashes? Trap {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
    let displaced: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 43, guard: 303 });
    let observed: bool8 = original.id == 17 && original.guard == 101
        && displaced.id == 29 && displaced.guard == 202
        && value.number.id == 43 && value.number.guard == 303;
    consume_token(original);
    consume_token(displaced);
    let Value { number as installed } = move value;
    consume_token(installed);
    transition observed { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

#[test]
fn placed_pure_linear_field_take_refill_and_swap_preserve_displaced_resources() {
    program::assert_silent_return(PURE_LINEAR_PLACED_TRANSFER);
}

#[test]
fn placed_pure_linear_field_rejects_second_take_swap_before_refill_and_leaks() {
    let refill = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });";
    let second_take = format!(
        "let duplicate: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);\n    consume_token(duplicate);\n    {refill}"
    );
    let swap_while_vacant = "let premature: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });\n    consume_token(premature);";
    let overwrite_occupied = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 19, guard: 109 });\n    let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);";
    for (name, old, new, reason) in [
        (
            "second take before refill",
            refill,
            second_take.as_str(),
            "owned storage is used after its value was transferred or consumed",
        ),
        (
            "swap before refill",
            refill,
            swap_while_vacant,
            "owned storage is used after its value was transferred or consumed",
        ),
        (
            "overwrite occupied linear field",
            "let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);",
            overwrite_occupied,
            "whole-value replacement cannot implicitly discard a linear value",
        ),
        (
            "leak taken linear resource",
            "    consume_token(original);\n",
            "",
            "linear",
        ),
        (
            "leak swapped displaced linear resource",
            "    consume_token(displaced);\n",
            "",
            "linear",
        ),
    ] {
        assert!(
            PURE_LINEAR_PLACED_TRANSFER.contains(old),
            "case `{name}` did not match template"
        );
        let source = PURE_LINEAR_PLACED_TRANSFER.replace(old, new);
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(
            !output.status.success(),
            "case `{name}` unexpectedly succeeded:\n{report}"
        );
        assert!(
            report.to_ascii_lowercase().contains(reason)
                && !report.contains("defect of the checker"),
            "case `{name}` did not report `{reason}`:\n{report}"
        );
    }
}

#[test]
fn placed_linear_siblings_and_arrays_preserve_displaced_custody_independently() {
    let siblings = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Token [linear] { id: u64; guard: u64; }
machine consume_token(token: Token) { let Token { id as _, guard as _ } = move token; }
public data Pair { first: Token; second: Token; }
public domain Pair::Placed access PairAccess;
public data PairStorage = |layout|::LayoutStorage<Pair, PairLayout>;

public PairLayout satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 16 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 32, size_is_dynamic: false, align: 8 }
    }
}

public PairAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Pair::first),
            |layout|::FieldAccess::Stable { read: false, take: true, write: true, swap: true, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(Pair::second),
            |layout|::FieldAccess::Stable { read: false, take: true, write: true, swap: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

machine main() crashes? Trap {
    mutable pair: Pair = Pair {
        first: Token { id: 11, guard: 111 },
        second: Token { id: 22, guard: 222 },
    };
    let view: @mutable PairStorage in Pair::Placed = |access|::view_mut::<Pair, PairStorage in Pair::Placed>(@mutable pair);
    let taken_first: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.first);
    let swapped_second: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.second, Token { id: 33, guard: 333 });
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 44, guard: 444 });
    let swapped_first: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 55, guard: 555 });
    let Pair { first as final_first, second as final_second } = move pair;
    let ok: bool8 = taken_first.id == 11 && taken_first.guard == 111
        && swapped_second.id == 22 && swapped_second.guard == 222
        && swapped_first.id == 44 && swapped_first.guard == 444
        && final_first.id == 55 && final_first.guard == 555
        && final_second.id == 33 && final_second.guard == 333;
    consume_token(taken_first);
    consume_token(swapped_second);
    consume_token(swapped_first);
    consume_token(final_first);
    consume_token(final_second);
    transition ok { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(siblings);

    let unrefilled_move = siblings
        .replace(
            "    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 44, guard: 444 });\n",
            "",
        )
        .replace(
            "    let swapped_first: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 55, guard: 555 });\n",
            "",
        )
        .replace("        && swapped_first.id == 44 && swapped_first.guard == 444\n", "")
        .replace("    consume_token(swapped_first);\n", "");
    let (output, report) = program::invoke(&unrefilled_move, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("decomposition source is not a complete live value")
            && !report.contains("defect of the checker"),
        "{report}"
    );

    program::assert_silent_return(PLACED_LINEAR_ARRAY);

    let refill_first_slot = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0], Token { id: 53, guard: 404 });";
    let duplicate_first_slot = format!(
        "let duplicate0: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0]);\n    consume_token(duplicate0);\n    {refill_first_slot}"
    );
    let (output, report) = program::invoke(
        &PLACED_LINEAR_ARRAY.replace(refill_first_slot, &duplicate_first_slot),
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("owned storage is used after its value was transferred or consumed")
            && !report.contains("defect of the checker"),
        "{report}"
    );
}

const PLACED_LINEAR_ARRAY: &str = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Token [linear] { id: u64; guard: u64; }
machine consume_token(token: Token) { let Token { id as _, guard as _ } = move token; }
public data Pair { tokens: [Token; 2]; }
public domain Pair::Placed access PairAccess;
public data PairStorage = |layout|::LayoutStorage<Pair, PairLayout>;

public PairLayout satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 32, size_is_dynamic: false, align: 8 }
    }
}

public PairAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Pair::tokens),
            |layout|::FieldAccess::Stable { read: false, take: true, write: true, swap: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

machine main() crashes? Trap {
    mutable pair: Pair = Pair {
        tokens: [Token { id: 17, guard: 101 }, Token { id: 31, guard: 202 }],
    };
    let view: @mutable PairStorage in Pair::Placed = |access|::view_mut::<Pair, PairStorage in Pair::Placed>(@mutable pair);
    let taken0: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0]);
    let swapped1: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[1], Token { id: 47, guard: 303 });
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0], Token { id: 53, guard: 404 });
    let Pair { tokens } = move pair;
    let final0: Token = move tokens[0];
    let final1: Token = move tokens[1];
    let ok: bool8 = taken0.id == 17 && taken0.guard == 101
        && swapped1.id == 31 && swapped1.guard == 202
        && final0.id == 53 && final0.guard == 404
        && final1.id == 47 && final1.guard == 303;
    consume_token(taken0);
    consume_token(swapped1);
    consume_token(final0);
    consume_token(final1);
    transition ok { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

#[test]
fn placed_linear_transfers_restore_the_runtime_selected_element() {
    let (declarations, _) = PLACED_LINEAR_ARRAY.split_once("machine main()").unwrap();
    let body = r#"machine examine(index: u64, wanted: u64, guard: u64) requires index < 2u64 crashes? Trap {
    mutable pair: Pair = Pair { tokens: [Token { id: 17, guard: 101 }, Token { id: 31, guard: 202 }] };
    let view: @mutable PairStorage in Pair::Placed = |access|::view_mut::<Pair, PairStorage in Pair::Placed>(@mutable pair);
    let taken: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index]);
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index], Token { id: 47, guard: 303 });
    let swapped: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index], Token { id: 53, guard: 404 });
    let Pair { tokens } = move pair;
    let a: Token = move tokens[0];
    let b: Token = move tokens[1];
    let correct: bool8 = taken.id == wanted && taken.guard == guard && swapped.id == 47 && swapped.guard == 303 && ((index == 0u64 && a.id == 53 && a.guard == 404 && b.id == 31 && b.guard == 202)
        || (index == 1u64 && b.id == 53 && b.guard == 404 && a.id == 17 && a.guard == 101));
    consume_token(taken);
    consume_token(swapped); consume_token(a); consume_token(b);
    transition correct { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine main() crashes? Trap { examine(0u64, 17u64, 101u64); examine(1u64, 31u64, 202u64); }
"#;
    let source = [declarations, body].concat();
    program::assert_silent_return(&source);

    let take = "let taken: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index]);";
    let twice = source.replace(
        take,
        &format!(
            "{take}\n    {}\n    consume_token(duplicate);",
            take.replace("let taken:", "let duplicate:")
        ),
    );
    let (output, report) = program::invoke(&twice, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("owned storage is used after its value was transferred or consumed"),
        "{report}"
    );
}
