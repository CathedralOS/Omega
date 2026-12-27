// We verify nested references (`@@T`), raw reads and writes of reference slots,
// view reborrowing across matches and loops, and explicit reference-layer
// preservation at calls, bindings, fields, and returns.
use super::{Program, READ, UPGRADE};

const INDEXED_LABEL: &str = r#"
public data Name { bytes: [u8; 4]; length: u64; }
public data Row { case Named(name: Name); case Empty; }
public data Table { rows: [Row; 2]; }

machine label(row: @Row) -> @[u8] {
    transition row {
        Row::Named { name } -> as_bytes(@name),
        Row::Empty -> ("")
    }
    machine as_bytes(name: @Name) -> @[u8] {
        transition name.length <= 4 {
            true -> (@name.bytes[0..name.length]),
            false -> (@name.bytes[0..4])
        }
    }
}

machine first(bytes: @[u8]) -> u8 {
    transition bytes.length > 0 {
        true -> (bytes[0]),
        false -> (0)
    }
}
"#;

#[test]
fn a_returned_literal_or_field_view_preserves_the_selected_row() {
    let select = r#"
machine select(table: @Table, index: u64) -> u8 {
    let outcome: u8 = match index < 2 {
        true -> first(label(@table.rows[index])),
        false -> (0)
    };
    outcome
}

machine main() crashes? Trap {
    mutable table: Table;
    table.rows[0] = Row::Empty;
    table.rows[1] = Row::Named { name: Name { bytes: [71, 29, 0, 0], length: 2 } };
    match select(@table, 1) == 71 && select(@table, 0) == 0 {
        true -> {},
        false -> { crash Trap; }
    };
}"#;
    let program = Program::new(&[INDEXED_LABEL, select].concat(), &[]);
    program.assert_psi_returns();
    program.assert_native_returns();
}

#[test]
fn a_literal_alternative_does_not_release_the_borrowed_row() {
    let replace = r#"
machine check(index: u64) crashes? Trap
    requires index < 2
{
    mutable table: Table;
    table.rows[1] = Row::Named { name: Name { bytes: [71, 29, 0, 0], length: 2 } };
    let window: @[u8] = label(@table.rows[index]);
    table.rows[1] = Row::Empty;
    match first(window) == 71 {
        true -> {},
        false -> { crash Trap; }
    };
}

machine main() crashes? Trap {
    check(1)
}"#;
    let refused = Program::new(&[INDEXED_LABEL, replace].concat(), &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success() && diagnostic.contains("conflicting loans"),
        "{diagnostic}"
    );
}

#[test]
fn a_field_window_keeps_the_row_selected_on_this_iteration() {
    let body = r#"
use {omega}/language/core/math/nat.omg;

data Row { bytes: [u8; 4]; length: u64; }
data Table { rows: [Row; 2]; }

machine label(row: @Row) -> @[u8] {
    transition row.length <= 4 {
        true -> (@row.bytes[0..row.length]),
        false -> (@row.bytes[0..4])
    }
}

machine first(bytes: @[u8]) -> u8 {
    transition bytes.length > 0 {
        true -> (bytes[0]),
        false -> (0)
    }
}

machine find(table: @mutable Table, index: u64) -> bool8
    terminates by (index, 2u64) -> |nat|::Nat::BoundedDistance
{
    let found: bool8 = match index < 2 {
        true -> {
            let row: @Row = @table.rows[index];
            let bytes: @[u8] = label(row);
            EDIT
            first(bytes) == 71
        },
        false -> false
    };
    transition {
        found -> true,
        index < 2 -> find(table, index + 1),
        _ -> false
    }
}

machine main() crashes? Trap {
    mutable table: Table;
    table.rows[1] = Row { bytes: [71, 29, 0, 0], length: 2 };
    match find(@mutable table, 0) && !find(@mutable table, 2) {
        true -> {},
        false -> { crash Trap; }
    };
}"#;
    let program = Program::new(&body.replace("EDIT", ""), &[]);
    program.assert_psi_returns();
    program.assert_native_returns();

    let edit = body.replace("EDIT", "table.rows[index].bytes[0] = 0;");
    let refused = Program::new(&edit, &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success() && diagnostic.contains("conflicting loans"),
        "{diagnostic}"
    );
}

#[test]
fn a_view_returned_through_a_selected_row_keeps_its_backing() {
    let program = Program::new(
        r#"
public data Name { bytes: [u8; 4]; length: u64; }
public data Row { tag: u64; name: Name; }
public data Table { rows: [Row; 2]; }

machine row(table: @Table, index: u64) -> @Row {
    transition index < 2 {
        true -> (@table.rows[index]),
        false -> (@table.rows[0])
    }
}

machine as_bytes(name: @Name) -> @[u8] {
    transition name.length <= 4 {
        true -> (@name.bytes[0..name.length]),
        false -> (@name.bytes[0..4])
    }
}

machine label(table: @Table, index: u64) -> @[u8] {
    let selected: @Row = row(table, index);
    as_bytes(@selected.name)
}

machine main() crashes? Trap {
    mutable table: Table;
    table.rows[0].name.bytes[0] = 37;
    table.rows[0].name.length = 1;
    table.rows[1].name.bytes[0] = 71;
    table.rows[1].name.bytes[1] = 29;
    table.rows[1].name.length = 2;
    let first: @[u8] = label(@table, 9);
    let second: @[u8] = label(@table, 1);
    transition first.length == 1 && first[0] == 37
        && second.length == 2 && second[0] == 71 && second[1] == 29 {
        true -> {},
        false -> { crash Trap; }
    }
}"#,
        &[],
    );
    program.assert_psi_returns();
    program.assert_native_returns();
}

#[test]
fn copying_through_incoming_references_selects_each_named_field() {
    let program = Program::new(
        r#"
public data Pair<'a> { left: @'a u16; right: @'a u16; }
public data Choices<'a> { first: @'a Pair<'a>; second: @'a Pair<'a>; }

public data Envelope<'a> { choices: @'a Choices<'a>; }

machine selected<'a>(input: @Envelope<'a>) -> u16 {
    let value: @'a u16 = input.choices.second.right;
    $value
}
machine main() crashes? Trap {
    let first: u16 = 11;
    let other: u16 = 23;
    let expected: u16 = 37;
    let a: Pair = Pair { left: @first, right: @other };
    let b: Pair = Pair { left: @other, right: @expected };
    let choices: Choices = Choices { first: @a, second: @b };
    let envelope: Envelope = Envelope { choices: @choices };
    match selected(@envelope) == 37 { true -> {}, false -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#,
        &[],
    );
    program.assert_psi_returns();
    program.assert_native_returns();
}

#[test]
fn a_loop_carried_borrow_can_lend_an_embedded_referent_to_a_call() {
    let program = Program::new(
        r#"
public data Payload { value: u64; }
public data Envelope<'a> { tag: u64; payload: @'a Payload; }

machine read(input: @Payload) -> u64 { input.value }

machine select<'a>(first: @mutable Envelope<'a>, turns: u64) -> u64 {
    walk(first, turns)

    machine walk(left: @mutable Envelope<'a>, n: u64) -> u64
        terminates by n
    {
        transition n > 0 {
            true -> walk(left, n - 1),
            false -> walk_finish(left, n)
        }

        machine walk_finish(left: @mutable Envelope<'a>, n: u64) -> u64
        terminates by n
            requires n <= 0 {
                let answer: u64 = read(left.payload);
                answer
            }
    }
}

machine main() crashes? Trap {
    let a: Payload = Payload { value: 11 };
    let b: Payload = Payload { value: 23 };
    mutable left: Envelope = Envelope { tag: 7, payload: @a };
    mutable right: Envelope = Envelope { tag: 9, payload: @b };
    let first: u64 = select(@mutable left, 3);
    let second: u64 = select(@mutable right, 4);
    transition first == 11 && second == 23 { true -> {}, false -> { crash Trap; } }
}"#,
        &[],
    );
    program.assert_psi_returns();
    program.assert_native_returns();
}

fn inspect(formation: &str, grants: &[&str]) -> Program {
    let source = format!(
        r#"
machine inspect<'a>(input: @'a u8) -> u8 {{
    let stored: @'a u8 = input;
    {formation}
    let inner: @'a u8 = $nested;
    $inner
}}
machine main() crashes? Trap {{
    let value: u8 = 19u8;
    match inspect(@value) == 19u8 {{ true -> done(), _ -> wrong() }};
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"#
    );
    Program::new(&source, grants)
}

#[test]
fn an_explicit_borrow_can_lend_a_slot_holding_a_reference() {
    let program = inspect("let nested: @@'a u8 = @stored;", &[]);
    program.assert_psi_returns();
    program.assert_native_returns();
}

#[test]
fn upgrading_the_outer_borrow_preserves_the_inner_reference() {
    let program = inspect(
        "let nested: @mutable @'a u8 = |native|::upgrade_mutability::<@'a u8>(@stored);",
        &[UPGRADE],
    );
    program.assert_psi_returns();
    program.assert_native_returns();
}

#[test]
fn a_raw_read_from_a_reference_slot_recovers_its_stored_reference() {
    for address in [
        "let location: address = address_of(@stored);",
        "let outer: @@'a u8 = @stored; let location: address = address_of(outer);",
    ] {
        let formation =
            format!("{address} let nested: @@'a u8 = |native|::borrow_at::<@'a u8>(location);");
        inspect(&formation, &[READ]).assert_native_returns();
    }
}

fn replacement(action: &str, formation: &str, grants: &[&str]) -> Program {
    let code = format!(
        r#"
machine inspect<'a>(left: @'a u8, right: @'a u8) -> u8 {{
    mutable stored: @'a u8 = left;
    {formation}
    {action}
    $stored
}}
machine main() crashes? Trap {{
    let first: u8 = 19u8;
    let second: u8 = 31u8;
    let result: u8 = inspect(@first, @second);
    transition result == 31u8 && first == 19u8 && second == 31u8 {{
        true -> done(), _ -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"#
    );
    Program::new(&code, grants)
}

const UPGRADE_SLOT: &str =
    "let edit: @mutable @'a u8 = |native|::upgrade_mutability::<@'a u8>(@stored);";

#[test]
fn replacing_a_reference_through_an_upgrade_changes_only_the_slot() {
    let program = replacement("$edit = right;", UPGRADE_SLOT, &[UPGRADE]);
    program.assert_native_returns();
    program.assert_psi_returns();
}

#[test]
fn an_exclusive_slot_cannot_write_through_its_shared_inner_reference() {
    let program = replacement(
        "let inner: @'a u8 = $edit;\n    $inner = 31u8;",
        UPGRADE_SLOT,
        &[UPGRADE],
    );
    let output = program.check();
    assert!(!output.status.success());
    let message = super::report(&output);
    assert!(message.contains("grants shared access only"), "{message}");
}

#[test]
fn replacing_a_reference_through_its_native_address_changes_only_the_slot() {
    let formation = "let location: address = address_of(@stored);\n    let edit: @mutable @'a u8 = |native|::borrow_mutable_at::<@'a u8>(location);";
    replacement("$edit = right;", formation, &[READ, super::WRITE]).assert_native_returns();
}

#[test]
fn a_helper_reads_an_initialized_reference_cell_through_its_address() {
    let source = r#"
machine load<'a>(location: address) -> u8 {
    let view: @@'a u8 = |native|::borrow_at::<@'a u8>(location);
    let stored: @'a u8 = $view;
    $stored
}
machine inspect<'a>(source: @'a u8) -> u8 {
    let slot: @'a u8 = source;
    load(address_of(@slot))
}
machine main() crashes? Trap {
    let first: u8 = 19u8;
    let second: u8 = 31u8;
    match inspect(@first) == 19u8 && inspect(@second) == 31u8 {
        true -> {}, false -> wrong()
    };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    let program = Program::new(source, &[READ]);
    program.assert_native_returns();
    assert_addressed_cell_survives_call(&program);
    let denied = source.replace("    $stored\n", "    $stored = 7u8;\n    $stored\n");
    let result = Program::new(&denied, &[READ]).check();
    let diagnostic = super::report(&result);
    assert!(
        !result.status.success() && diagnostic.contains("grants shared access only"),
        "{diagnostic}"
    );
}

/// A native stack slot may still contain its old pointer after its loan ends.
/// Check the saved program as well as the bytes the executable returns.
fn assert_addressed_cell_survives_call(program: &Program) {
    use terminal_psi::OperationKind;
    let published = program
        .command(&[
            "--emit-psi",
            "cell.psi",
            "--target",
            super::host_profile(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(published.status.success(), "{}", super::report(&published));
    let bytes = std::fs::read(program.0.path().join("cell.psi")).unwrap();
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = saved.semantic_module();
    let caller = module
        .machines
        .iter()
        .find(|body| {
            body.declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.callable))
                .is_some_and(|name| name.contains("inspect"))
        })
        .expect("saved calling machine");
    let mut operations = caller.operations();
    let (address, cell) = operations
        .find_map(|operation| {
            let OperationKind::StorageAddress { source } = &operation.kind else {
                return None;
            };
            let (temporary, _) = caller.producing_operation(source.place)?;
            let OperationKind::EstablishReference { source: cell, .. } = &temporary.kind else {
                return None;
            };
            Some((operation.result.as_scalar()?.id, cell.place))
        })
        .expect("the caller exposes its reference cell");
    for operation in operations {
        match &operation.kind {
            OperationKind::Call { arguments, .. } if arguments.contains(&address) => return,
            OperationKind::ReleaseReference { source, path }
                if *source == cell && path.is_empty() =>
            {
                panic!("the caller released its reference cell before passing the address to load")
            }
            _ => {}
        }
    }
    panic!("the caller never passed the cell address to load");
}

#[test]
fn a_helper_updates_the_callers_reference_slot_through_its_address() {
    let source = r#"
machine load<'a>(location: address, replacement: @'a u8) -> u8 {
    let view: @mutable @'a u8 = |native|::borrow_mutable_at::<@'a u8>(location);
    $view = replacement;
    let restored: @'a u8 = $view;
    $restored
}
machine inspect<'a>(source: @'a u8, replacement: @'a u8) -> bool8 {
    mutable slot: @'a u8 = source;
    let loaded: u8 = load(address_of(@slot), replacement);
    loaded == 31u8 && $slot == 31u8 && $source == 19u8 && $replacement == 31u8
}
machine main() crashes? Trap {
    let a: u8 = 19u8;
    let b: u8 = 31u8;
    match inspect(@a, @b) { true -> {}, false -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    Program::new(source, &[READ, super::WRITE]).assert_native_returns();
    let denied = source.replace("    $restored\n", "    $restored = 7u8;\n    $restored\n");
    let output = Program::new(&denied, &[READ, super::WRITE]).check();
    let message = super::report(&output);
    assert!(
        !output.status.success() && message.contains("grants shared access only"),
        "{message}"
    );
}

#[test]
fn the_inner_lifetime_cannot_extend_a_native_borrow_of_the_local_slot() {
    let code = r#"
machine leave<'a>(arg: @'a u8) -> @'a @'a u8 {
    let stored: @'a u8 = arg;
    |native|::borrow_at::<@'a u8>(address_of(@stored))
}
machine main() crashes? Trap {
    let value: u8 = 19u8;
    let outer: @@u8 = leave(@value);
    let inner: @u8 = $outer;
    transition $inner == 19u8 { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    let output = Program::new(code, &[READ]).check();
    assert!(!output.status.success());
    let message = super::report(&output);
    assert!(
        message.contains("outlive its local backing storage"),
        "{message}"
    );
}

#[test]
fn borrowing_a_fresh_reference_keeps_both_layers_until_the_last_use() {
    for formation in ["@@owned", "@share(@owned)"] {
        let program = Program::new(
            &format!(
                r#"
machine share<'a>(source: @'a u8) -> @'a u8 {{ source }}
machine main() crashes? Trap {{
    let owned: u8 = 37u8;
    let outer: @@u8 = {formation};
    let inner: @u8 = $outer;
    transition $inner == 37u8 {{ true -> done(), _ -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"#
            ),
            &[],
        );
        program.assert_native_returns();
        program.assert_psi_returns();
    }
}

#[test]
fn a_reference_to_a_temporary_descriptor_cannot_escape() {
    let program = Program::new(
        r#"
machine escape<'a>(source: @'a u8) -> @'a @'a u8 { @@$source }
machine main() crashes? Trap {
    let owned: u8 = 37u8;
    let outer: @@u8 = escape(@owned);
    let inner: @u8 = $outer;
    transition $inner == 37u8 { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}"#,
        &[],
    );
    let output = program.check();
    let message = super::report(&output);
    assert!(
        !output.status.success() && message.contains("local storage cannot establish"),
        "{message}"
    );
}

#[test]
fn an_explicit_borrow_keeps_its_layer_at_a_named_call() {
    const BODY: &str = r#"
data Pair { value: u8 }
machine read(pair: @Pair) -> u8 { pair.value }
machine relay(pair: @Pair) -> u8 { read(ARGUMENT) }
machine main() crashes? Trap {
    let owned: Pair = Pair { value: 43u8 };
    match relay(@owned) == 43u8 { true -> {}, _ -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    let refused = Program::new(&BODY.replace("ARGUMENT", "@pair"), &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success()
            && diagnostic.contains("adds a reference layer beyond the destination type")
            && !diagnostic.contains("not supported yet"),
        "{diagnostic}"
    );
    for expression in ["pair", "@$pair"] {
        let program = Program::new(&BODY.replace("ARGUMENT", expression), &[]);
        program.assert_psi_returns();
        program.assert_native_returns();
    }
}

#[test]
fn forwarding_an_existing_reference_preserves_its_inner_reference() {
    let body = r#"
machine read<'a>(view: @@'a u8) -> u8 {
    let inner: @'a u8 = $view;
    $inner
}
machine relay<'a>(view: @@'a u8) -> u8 { read(view) }
machine inspect<'a>(source: @'a u8) -> u8 {
    let slot: @'a u8 = source;
    let view: @@'a u8 = FORMATION;
    relay(view)
}
machine main() crashes? Trap {
    let value: u8 = 53u8;
    match inspect(@value) == 53u8 { true -> {}, false -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    let ordinary = Program::new(&body.replace("FORMATION", "@slot"), &[]);
    ordinary.assert_psi_returns();
    ordinary.assert_native_returns();
    let native = body.replace(
        "FORMATION",
        "|native|::borrow_at::<@'a u8>(address_of(@slot))",
    );
    Program::new(&native, &[READ]).assert_native_returns();

    let mutable_cell = native.replace("let slot:", "mutable slot:");
    let replace = "let edit: @mutable @'a u8 = |native|::borrow_mutable_at::<@'a u8>(address_of(@slot)); $edit = source;";
    let grants = &[READ, super::WRITE];
    let before = mutable_cell.replace("    let view:", &format!("    {replace}\n    let view:"));
    Program::new(&before, grants).assert_native_returns();
    let overlapping = mutable_cell.replace(
        "    relay(view)",
        &format!("    {replace}\n    relay(view)"),
    );
    let refused = Program::new(&overlapping, grants).check();
    let message = super::report(&refused);
    assert!(
        !refused.status.success()
            && message.contains("storage is changed while a conflicting reference remains live"),
        "{message}"
    );
}

#[test]
fn a_nested_reference_argument_keeps_each_written_layer() {
    let body = r#"
machine read(value: @@u8) -> u8 { $$value }
machine main() crashes? Trap {
    let owned: u8 = 53u8;
    let slot: @u8 = @owned;
    match read(ARGUMENT) == 53u8 { true -> {}, _ -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    let refused = Program::new(&body.replace("ARGUMENT", "@@slot"), &[]).check();
    let message = super::report(&refused);
    assert!(
        !refused.status.success()
            && message.contains("adds a reference layer beyond the destination type"),
        "{message}"
    );
    for argument in ["@slot", "@@owned"] {
        let program = Program::new(&body.replace("ARGUMENT", argument), &[]);
        program.assert_psi_returns();
        program.assert_native_returns();
    }
}

#[test]
fn a_binding_field_or_return_checks_the_same_written_borrow_as_a_call() {
    let source = r#"
data Pair { value: u8 }
data Holder<'a> { pair: @'a Pair }
machine read(pair: @Pair) -> u8 { pair.value }
DECLARATION
machine main() crashes? Trap {
    let owned: Pair = Pair { value: 39u8 };
    match RESULT == 39u8 { true -> {}, false -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    for (declaration, result) in [
        (
            "machine relay(pair: @Pair) -> u8 { let stored: @Pair = FORM; read(stored) }",
            "relay(@owned)",
        ),
        (
            "machine relay<'a>(pair: @'a Pair) -> u8 { let holder: Holder<'a> = Holder { pair: FORM }; read(holder.pair) }",
            "relay(@owned)",
        ),
        (
            "machine relay<'a>(pair: @'a Pair) -> @'a Pair { FORM }",
            "read(relay(@owned))",
        ),
    ] {
        let body = source
            .replace("DECLARATION", declaration)
            .replace("RESULT", result);
        let refused = Program::new(&body.replace("FORM", "@pair"), &[]).check();
        let diagnostic = super::report(&refused);
        assert!(
            !refused.status.success()
                && diagnostic.contains("adds a reference layer beyond the destination type"),
            "{declaration}: {diagnostic}"
        );
        let valid = Program::new(&body.replace("FORM", "@$pair"), &[]);
        valid.assert_psi_returns();
        valid.assert_native_returns();
    }
}

#[test]
fn sibling_windows_of_a_returned_view_release_independently() {
    let body = r#"
machine trim(text: @[u8]) -> @[u8] { @text[0..text.length] }

machine parse(raw: @[u8], colon: u64) -> bool8 {
    let text: @[u8] = trim(raw);
    let result: bool8 = match colon > 0 && colon < text.length {
        true -> typed(ARGUMENTS),
        false -> typed("", text)
    };
    result
}

machine typed(name: @[u8], value: @[u8]) -> bool8 {
    name.length == 1 && value.length == 1 && name[0] == 65 && value[0] == 66
}

machine main() crashes? Trap {
    match parse("A:B", 1) { true -> {}, false -> { crash Trap; } };
}
"#;
    for arguments in [
        "@text[0..colon], @text[(colon + 1)..text.length]",
        "trim(@text[0..colon]), trim(@text[(colon + 1)..text.length])",
    ] {
        let program = Program::new(&body.replace("ARGUMENTS", arguments), &[]);
        program.assert_psi_returns();
        program.assert_native_returns();
    }

    let nested = r#"
machine trim(text: @[u8]) -> @[u8] { @text[0..text.length] }

machine typed(name: @[u8], value: @[u8]) -> bool8 {
    name.length == 1 && value.length == 1 && name[0] == 65 && value[0] == 66
}

machine main() crashes? Trap {
    mutable values: [u8; 3] = [65, 58, 66];
    let text: @[u8] = trim(@values[0..3]);
    match text.length == 3 {
        true -> {
            let left: @[u8] = @text[0..1];
            let right: @[u8] = @text[2..3];
            WRITE
            match typed(left, right) { true -> {}, false -> { crash Trap; } };
        },
        false -> { crash Trap; }
    };
}
"#;
    let valid = Program::new(&nested.replace("WRITE", ""), &[]);
    valid.assert_psi_returns();
    valid.assert_native_returns();

    let refused = Program::new(&nested.replace("WRITE", "values[0] = 90;"), &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success() && diagnostic.contains("conflicting loans"),
        "{diagnostic}"
    );
}

#[test]
fn a_literal_fallback_keeps_the_incoming_view_loan_at_calls() {
    let direct = Program::new(
        r#"
machine pair(name: @[u8], layout: @[u8]) -> bool8 {
    name.length == 1 && name[0] == 65 && layout.length == 0
}

machine check(name: @[u8], layout: @[u8], first: bool8, second: bool8) -> bool8 {
    let left: @[u8] = match first { true -> name, false -> "A" };
    let right: @[u8] = match second { true -> layout, false -> "" };
    pair(left, right)
}

machine main() crashes? Trap {
    match check("A", "B", true, false) && check("B", "", false, true) {
        true -> {},
        false -> { crash Trap; }
    };
}"#,
        &[],
    );
    direct.assert_psi_returns();
    direct.assert_native_returns();

    let relay = r#"
machine relay(text: @[u8]) -> @[u8] { text }

machine choose(text: @[u8], present: bool8) -> @[u8] {
    let selected: @[u8] = match present { true -> text, false -> "none" };
    relay(selected)
}

machine main() crashes? Trap {
    mutable bytes: [u8; 1] = [65];
    let value: @[u8] = choose(@bytes[0..1], true);
    WRITE
    transition value.length == 1 && value[0] == 65 {
        true -> {},
        false -> { crash Trap; }
    }
}"#;
    let valid = Program::new(&relay.replace("WRITE", ""), &[]);
    valid.assert_psi_returns();
    valid.assert_native_returns();
    let refused = Program::new(&relay.replace("WRITE", "bytes[0] = 5;"), &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success() && diagnostic.contains("conflicting loans"),
        "{diagnostic}"
    );
}

#[test]
fn a_returned_view_and_a_literal_keep_the_selected_borrow_live() {
    let returned = Program::new(
        r#"
machine view(bytes: @[u8; 2]) -> @[u8] { @bytes[0..1] }

machine matches(value: @[u8], present: bool8) -> bool8 {
    transition present {
        true -> (value.length == 1 && value[0] == 65),
        false -> (value.length == 0)
    }
}

machine check(bytes: @[u8; 2], present: bool8) -> bool8 {
    let slice: @[u8] = view(bytes);
    let chosen: @[u8] = match present { true -> slice, false -> "" };
    matches(chosen, present)
}

machine main() crashes? Trap {
    let bytes: [u8; 2] = [65, 66];
    match check(@bytes, true) && check(@bytes, false) {
        true -> {},
        false -> { crash Trap; }
    };
}"#,
        &[],
    );
    returned.assert_psi_returns();
    returned.assert_native_returns();

    let local = r#"
machine view(bytes: @[u8; 2]) -> @[u8] { @bytes[0..1] }

machine matches(value: @[u8], present: bool8) -> bool8 {
    transition present {
        true -> (value.length == 1 && value[0] == 65),
        false -> (value.length == 0)
    }
}

machine check(present: bool8) -> bool8 {
    mutable bytes: [u8; 2] = [65, 66];
    let slice: @[u8] = view(@bytes);
    let chosen: @[u8] = match present { true -> slice, false -> "" };
    WRITE
    matches(chosen, present)
}

machine main() crashes? Trap {
    match check(true) && check(false) {
        true -> {},
        false -> { crash Trap; }
    };
}"#;
    let valid = Program::new(&local.replace("WRITE", ""), &[]);
    valid.assert_psi_returns();
    valid.assert_native_returns();
    let refused = Program::new(&local.replace("WRITE", "bytes[0] = 5;"), &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success() && diagnostic.contains("conflicting loans"),
        "{diagnostic}"
    );
}

#[test]
fn literal_suffix_preserves_the_selected_bytes_and_requires_a_bound() {
    let source = include_str!("../../fixtures/literal_suffix/native/checked/main.omg");
    let program = Program::new(source, &[]);
    program.assert_psi_returns();
    program.assert_native_returns();

    let unproved = source.replace("offset >= bytes.length", "offset >= bytes.length +| 2");
    let refused = Program::new(&unproved, &[]).check();
    let diagnostic = super::report(&refused);
    assert!(
        !refused.status.success() && diagnostic.contains("cannot prove subslice range"),
        "{diagnostic}"
    );
}
