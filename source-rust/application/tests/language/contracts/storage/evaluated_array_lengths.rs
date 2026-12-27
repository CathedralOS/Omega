// We verify that `.length` on a fixed array still evaluates its receiver once, checks its preconditions, and runs temporary-owner cleanup.

use super::program;

const COUNTER: &str = r#"data Counter { value: u64; }
machine make(counter: @mutable Counter) -> [u8; 3] {
    counter.value = counter.value +% 1u64;
    [21u8, 34u8, 55u8]
}
machine main() crashes? Trap {
    mutable counter: Counter = Counter { value: 0u64 };
    let count: u64 = make(@mutable counter).length;
    transition count == 3u64 && counter.value == 1u64 { true -> {}, false -> { crash Trap; }, }
}
"#;

#[test]
fn the_length_of_a_returned_array_runs_its_producer_once() {
    program::assert_silent_return(COUNTER);
}

#[test]
fn a_known_length_does_not_waive_the_producers_precondition() {
    let source = "machine make(key: u64) -> [u8; 2] requires key == 17u64 { [3u8, 5u8] }\n\
                  machine measured(key: u64) -> u64 { make(key).length }\n\
                  machine main() { let count: u64 = measured(9u64); }";
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call make from measured") && report.contains("key == 17"),
        "{report}"
    );
}

#[test]
fn measuring_an_indexed_row_evaluates_its_selector_once() {
    program::assert_silent_return(
        r#"data Counter { value: u64; }
machine first(counter: @mutable Counter) -> u64 ensures result == 0u64 {
    counter.value = counter.value +% 1u64; 0u64
}
machine main() crashes? Trap {
    let rows: [[u8; 2]; 2] = [[13u8, 21u8], [34u8, 55u8]];
    mutable counter: Counter = Counter { value: 0u64 };
    let count: u64 = rows[first(@mutable counter)].length;
    transition count == 2u64 && counter.value == 1u64 { true -> {}, false -> { crash Trap; }, }
}
"#,
    );
}

#[test]
fn the_selected_case_supplies_its_fixed_array() {
    program::assert_silent_return(
        r#"data Choice { case Empty; case Filled(slots: [u8; 4]); }
machine width(choice: @Choice) -> u64 { transition choice {
    Choice::Filled { .. } -> choice.slots.length, Choice::Empty -> 0u64,
} }
machine main() crashes? Trap {
    let held: Choice = Choice::Filled { slots: [1u8,2u8,3u8,4u8] };
    match width(@held) == 4u64 { true -> {}, false -> { crash Trap; }, };
}
"#,
    );
}

#[test]
fn measuring_a_field_finishes_its_temporary_owner() {
    program::assert_silent_return(
        r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Counter { value: u64; }
data Envelope<'view> access |layout|::DroppedBy<|reflect|::callable(finish)> { counter: @'view mutable Counter; rows: [u8; 2]; }
machine finish(envelope: Envelope) {
    let { counter, rows as _ } = move envelope;
    counter.value = 19u64;
}
machine make<'view>(counter: @'view mutable Counter) -> Envelope<'view> {
    Envelope { counter: counter, rows: [13u8,21u8] }
}
machine main() crashes? Trap {
    mutable counter: Counter = Counter { value: 0u64 };
    let count: u64 = make(@mutable counter).rows.length;
    transition count == 2u64 && counter.value == 19u64 { true -> {}, false -> { crash Trap; }, }
}
"#,
    );
}
