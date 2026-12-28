// We check that copied reader fields dispatch with their own reader's existential state and refuse repacking a callback from an unrelated reader.

use super::program;

const READERS: &str = include_str!("../../fixtures/callables/run/copied_reader_fields/main.omg");

#[test]
fn copied_fields_dispatch_with_their_own_readers_state() {
    program::assert_silent_return(READERS);
}

#[test]
fn a_callback_from_an_unrelated_reader_cannot_be_repacked() {
    let original_assignment = "let copy: Reader<'a> = reader;";
    assert_eq!(READERS.matches(original_assignment).count(), 1);
    let crossed_reader_source =
        READERS.replace(original_assignment, "let copy: Reader<'a> = other;");
    let (output, report) = program::invoke(&crossed_reader_source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("conflicting generic arguments"), "{report}");
}
