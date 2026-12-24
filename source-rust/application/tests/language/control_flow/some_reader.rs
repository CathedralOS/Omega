// We test existential `some S` reader packages across heterogeneous arrays, local element borrows, and runtime-indexed slices, verifying dispatch and rejecting mismatched, expired, or escaping openings.

use super::program;

const SOURCE: &str = include_str!("../../fixtures/callables/run/some_reader/main.omg");

fn assert_refused_at_change(before: &str, after: &str, diagnostic: &str) {
    assert_eq!(SOURCE.matches(before).count(), 1);
    let line = SOURCE
        .lines()
        .position(|text| text.contains(before))
        .unwrap()
        + 1;
    let source = SOURCE.replace(before, after);
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains(&format!("main.omg:{line}:")), "{report}");
    assert!(report.contains(diagnostic), "{report}");
}

#[test]
fn different_reader_types_share_one_array_and_call_their_own_machines() {
    // Only the Socket callback turns its stored 41 into 42. Even if the target
    // lays out both byte fields alike, calling the wrong machine traps in main.
    program::assert_silent_return(SOURCE);
}

#[test]
fn scalar_and_record_readers_dispatch_from_adjacent_array_elements() {
    program::assert_silent_return(include_str!(
        "../../fixtures/callables/run/some_reader_scalar_record/main.omg"
    ));
}

#[test]
fn a_reader_rejects_a_callback_for_a_different_state() {
    assert_refused_at_change(
        "read: read_file",
        "read: read_socket",
        "conflicting generic arguments",
    );
}

#[test]
fn one_open_reader_cannot_supply_another_readers_state() {
    assert_refused_at_change(
        "invoke read(left.state)",
        "invoke read(right.state)",
        "typing argument types while reading the local binding of `read_pair::entry::first`",
    );
}

const LOCAL_ELEMENT_SOURCE: &str = r#"data File { byte: u8; unused: u8; }
data Socket { unused: u8; byte: u8; }

data Read<S> = machine(state: @mutable S) -> u8 reaches none;
data Reader<'a, some S> {
    state: @'a mutable S;
    read: Read<S>;
}

machine read_file(state: @mutable File) -> u8 reaches none { state.byte }
machine read_socket(state: @mutable Socket) -> u8 reaches none {
    transition state.byte == 41u8 { true -> 42u8, false -> 0u8 }
}

machine read_first(readers: @mutable [Reader; 2]) -> u8 {
    let reader: @mutable Reader<some S> = @mutable readers[0];
    let read: Read<S> = reader.read;
    invoke read(reader.state)
}

machine main() crashes? Trap {
    mutable file: File = File { byte: 17u8, unused: 91u8 };
    mutable socket: Socket = Socket { unused: 93u8, byte: 41u8 };
    mutable readers: [Reader; 2] = [
        Reader { state: @mutable file, read: read_file },
        Reader { state: @mutable socket, read: read_socket }
    ];
    let first: u8 = read_first(@mutable readers);
    transition first == 17u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

#[test]
fn named_opening_on_a_local_element_borrow_dispatches_its_typed_callback() {
    program::assert_silent_return(LOCAL_ELEMENT_SOURCE);
}

#[test]
fn named_opening_refuses_different_element_expired_opening_escape_and_ordinary_binder() {
    let cases = [
        (
            "different element",
            LOCAL_ELEMENT_SOURCE.replace("invoke read(reader.state)", "invoke read(readers[1].state)"),
            "typing argument types",
        ),
        (
            "expired opening via dereference",
            LOCAL_ELEMENT_SOURCE
                .replace(
                    "machine read_first(readers: @mutable [Reader; 2]) -> u8 {",
                    "machine read_first(readers: @mutable [Reader; 2], next: Reader) -> u8 {",
                )
                .replace(
                    "invoke read(reader.state)",
                    "$reader = next;\n    invoke read(reader.state)",
                )
                .replace(
                    "read_first(@mutable readers)",
                    "read_first(@mutable readers, Reader { state: @mutable socket, read: read_socket })",
                ),
            "replacing the whole package invalidates a live dependent projection",
        ),
        (
            "expired opening via element write",
            LOCAL_ELEMENT_SOURCE
                .replace(
                    "machine read_first(readers: @mutable [Reader; 2]) -> u8 {",
                    "machine read_first(readers: @mutable [Reader; 2], next: Reader) -> u8 {",
                )
                .replace(
                    "invoke read(reader.state)",
                    "readers[0] = next;\n    invoke read(reader.state)",
                )
                .replace(
                    "read_first(@mutable readers)",
                    "read_first(@mutable readers, Reader { state: @mutable socket, read: read_socket })",
                ),
            "replacing the whole package invalidates a live dependent projection",
        ),
        (
            "escaping witness",
            format!(
                "{LOCAL_ELEMENT_SOURCE}\nmachine leak(reader: @mutable Reader<some S>) -> @mutable S {{ reader.state }}\n"
            ),
            "return type exposes a hidden type outside its opened package",
        ),
        (
            "binder on ordinary generic argument",
            LOCAL_ELEMENT_SOURCE.replace("let read: Read<S> = reader.read;", "let read: Read<some S> = reader.read;"),
            "a named opening must occupy a declared `some` slot",
        ),
    ];

    for (label, source, expected) in cases {
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{label}: {report}");
        assert!(report.contains(expected), "{label}: {report}");
    }
}

const SLICE_ELEMENT_SOURCE: &str = r#"data File { byte: u8; unused: u8; }
data Socket { unused: u8; byte: u8; }

data ReadInto<S> = machine(state: @mutable S, output: @mutable [u8]) -> u64
    ensures result <= output.length
    reaches none
;

data Reader<'a, some S> {
    state: @'a mutable S;
    read: ReadInto<S>;
}

machine read_file(state: @mutable File, output: @mutable [u8]) -> u64
ensures result <= output.length
reaches none
{
    transition output.length > 0u64 {
        true -> write_file(state, output),
        false -> 0u64
    }
    machine write_file(state: @mutable File, output: @mutable [u8]) -> u64
    requires output.length > 0u64
    ensures result <= output.length
    {
        output[0] = state.byte;
        1u64
    }
}

machine read_socket(state: @mutable Socket, output: @mutable [u8]) -> u64
ensures result <= output.length
reaches none
{
    transition output.length > 0u64 {
        true -> check_socket(state, output),
        false -> 0u64
    }
    machine check_socket(state: @mutable Socket, output: @mutable [u8]) -> u64
    requires output.length > 0u64
    ensures result <= output.length
    {
        transition state.byte == 41u8 {
            true -> write_byte(output, 42u8),
            false -> write_byte(output, 0u8)
        }
    }
    machine write_byte(output: @mutable [u8], value: u8) -> u64
    requires output.length > 0u64
    ensures result <= output.length
    {
        output[0] = value;
        1u64
    }
}

machine read_at(readers: @mutable [Reader], i: u64, output: @mutable [u8]) -> u64
requires i < readers.length
ensures result <= output.length
{
    let reader: @mutable Reader<some S> = @mutable readers[i];
    let read: ReadInto<S> = reader.read;
    invoke read(reader.state, output)
}

machine check_index(i: u64, expected: u8) crashes? Trap
requires i < 2u64
{
    mutable file: File = File { byte: 17u8, unused: 91u8 };
    mutable socket: Socket = Socket { unused: 93u8, byte: 41u8 };
    mutable readers: [Reader; 2] = [
        Reader { state: @mutable file, read: read_file },
        Reader { state: @mutable socket, read: read_socket }
    ];
    mutable output: [u8; 2] = [0u8, 0u8];
    let count: u64 = read_at(@mutable readers[..], i, @mutable output[..]);
    let byte: u8 = output[0];
    transition count == 1u64 && byte == expected {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}

machine main() crashes? Trap {
    check_index(0u64, 17u8);
    check_index(1u64, 42u8);
}
"#;

#[test]
fn named_opening_on_a_runtime_indexed_slice_element_dispatches_its_typed_callback() {
    program::assert_silent_return(SLICE_ELEMENT_SOURCE);
}

#[test]
fn runtime_indexed_slice_opening_refuses_different_element_and_expired_opening() {
    let cases = [
        (
            "different runtime element",
            SLICE_ELEMENT_SOURCE
                .replace(
                    "machine read_at(readers: @mutable [Reader], i: u64, output: @mutable [u8]) -> u64\nrequires i < readers.length",
                    "machine read_at(readers: @mutable [Reader], i: u64, j: u64, output: @mutable [u8]) -> u64\nrequires i < readers.length && j < readers.length",
                )
                .replace("invoke read(reader.state, output)", "invoke read(readers[j].state, output)")
                .replace("read_at(@mutable readers[..], i, @mutable output[..])", "read_at(@mutable readers[..], i, 1u64, @mutable output[..])"),
            "typing argument types",
        ),
        (
            "expired opening via slice element write",
            SLICE_ELEMENT_SOURCE
                .replace(
                    "machine read_at(readers: @mutable [Reader], i: u64, output: @mutable [u8]) -> u64",
                    "machine read_at(readers: @mutable [Reader], i: u64, next: Reader, output: @mutable [u8]) -> u64",
                )
                .replace(
                    "invoke read(reader.state, output)",
                    "readers[i] = next;\n    invoke read(reader.state, output)",
                )
                .replace(
                    "read_at(@mutable readers[..], i, @mutable output[..])",
                    "read_at(@mutable readers[..], i, Reader { state: @mutable socket, read: read_socket }, @mutable output[..])",
                ),
            "replacing the whole package invalidates a live dependent projection",
        ),
        (
            "expired opening via dereference",
            SLICE_ELEMENT_SOURCE
                .replace(
                    "machine read_at(readers: @mutable [Reader], i: u64, output: @mutable [u8]) -> u64",
                    "machine read_at(readers: @mutable [Reader], i: u64, next: Reader, output: @mutable [u8]) -> u64",
                )
                .replace(
                    "invoke read(reader.state, output)",
                    "$reader = next;\n    invoke read(reader.state, output)",
                )
                .replace(
                    "read_at(@mutable readers[..], i, @mutable output[..])",
                    "read_at(@mutable readers[..], i, Reader { state: @mutable socket, read: read_socket }, @mutable output[..])",
                ),
            "replacing the whole package invalidates a live dependent projection",
        ),
    ];

    for (label, source, expected) in cases {
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{label}: {report}");
        assert!(report.contains(expected), "{label}: {report}");
    }
}
