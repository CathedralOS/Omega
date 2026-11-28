//! Fixed-array length evaluates the receiver and checks its ordinary obligations.
use super::program;

const COUNTER: &str = r#"data Counter { value: u64; }
machine make(counter: @mutable Counter) -> [u8; 3] {
    counter.value = counter.value +% 1u64;
    [21u8, 34u8, 55u8]
}
machine main() crashes Trap {
    let mutable counter: Counter = Counter { value: 0u64 };
    let count: u64 = make(@mutable counter).length;
    match count == 3u64 && counter.value == 1u64 { true -> {}, false -> { crash Trap; }, }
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
