use super::program;

const SOURCE: &str = include_str!("../fixtures/callables/run/some_reader/main.omg");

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
        "../fixtures/callables/run/some_reader_scalar_record/main.omg"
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
        "(read)(left.state)",
        "(read)(right.state)",
        "typing argument types while reading the local binding of `read_pair::entry::first`",
    );
}

const LOCAL_ELEMENT_SOURCE: &str = r#"data File { byte: u8; unused: u8; }
data Socket { unused: u8; byte: u8; }

data Read<S> = machine(state: @mutable S) -> u8 reaches none crashes none;
data Reader<'a, some S> {
    state: @'a mutable S;
    read: Read<S>;
}

machine read_file(state: @mutable File) -> u8 reaches none crashes none { state.byte }
machine read_socket(state: @mutable Socket) -> u8 reaches none crashes none {
    transition state.byte == 41u8 { true -> 42u8, false -> 0u8 }
}

machine read_first(readers: @mutable [Reader; 2]) -> u8 {
    let reader: @mutable Reader<some S> = @mutable readers[0];
    let read: Read<S> = reader.read;
    (read)(reader.state)
}

machine main() crashes Trap {
    let mutable file: File = File { byte: 17u8, unused: 91u8 };
    let mutable socket: Socket = Socket { unused: 93u8, byte: 41u8 };
    let mutable readers: [Reader; 2] = [
        Reader { state: @mutable file, read: read_file },
        Reader { state: @mutable socket, read: read_socket }
    ];
    let first: u8 = read_first(@mutable readers);
    transition first == 17u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() { crash Trap; }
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
            LOCAL_ELEMENT_SOURCE.replace("(read)(reader.state)", "(read)(readers[1].state)"),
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
                    "(read)(reader.state)",
                    "$reader = next;\n    (read)(reader.state)",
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
                    "(read)(reader.state)",
                    "readers[0] = next;\n    (read)(reader.state)",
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
            "the declared result exposes a witness outside its package opening",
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
