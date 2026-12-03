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
    let mutable value: Value = Value { numbers: [17, 31] };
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
    let mutable rows: [Value; 2] = [Value { numbers: [2, 3] }, Value { numbers: [5, 7] }];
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
    let mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let displaced: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
    let correct: bool = displaced.guard == 101 && value.number.guard == 202;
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
    let mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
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
    let mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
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
