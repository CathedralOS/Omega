//! A byte view stored in a record is a byte field of that record, not a
//! nested value of a view type. structural_access.md, "Store vocabulary":
//! `StructuralByteViewFieldStore` replaces "the descriptor of one shared
//! borrowed-view field", and "Zero-initialized storage holds the empty shared
//! view, which borrows nothing". Read from source, as a Build program: the
//! toolchain's `Build` stores `identifier: @'storage [u8]`.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;
use terminal_psi::{
    ByteSequenceCarrier, OperationKind, StructuralAccess, StructuralFieldType, StructuralTypeShape,
};

fn accepted(build: &str) -> crate::AcceptedClosure {
    match judge_build(build).unwrap() {
        RouteVerdict::Accepted(accepted) => *accepted,
        other => panic!("{other:?}"),
    }
}

fn refusal(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        // A program the compiler rejects reads as its one violation.
        Ok(RouteVerdict::Rejected { violations, .. }) if violations.len() == 1 => {
            violations[0].statement.clone()
        }
        other => panic!("{other:?}"),
    }
}

/// How each record field of the lowered module that is no scalar is
/// declared: `true` for a byte field holding a shared view.
fn stored_fields(accepted: &crate::AcceptedClosure) -> Vec<bool> {
    let shared = ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    };
    accepted
        .elaboration
        .module
        .types
        .structural_types
        .iter()
        .filter_map(|declared| match &declared.shape {
            StructuralTypeShape::Record { fields, .. } => Some(fields),
            _ => None,
        })
        .flatten()
        .filter(|field| !matches!(field.field_type, StructuralFieldType::Scalar(_)))
        .map(|field| field.field_type == StructuralFieldType::ByteSequence(shared))
        .collect()
}

fn operations(accepted: &crate::AcceptedClosure) -> Vec<&OperationKind> {
    accepted
        .elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| &machine.blocks)
        .flat_map(|block| &block.operations)
        .map(|operation| &operation.kind)
        .collect()
}

const VIEW_ASSIGNMENT: &str = r#"
data Session<'storage> { ready: bool; name: @'storage [u8]; }
machine build_entry<'shared>(session: @mutable Session<'shared>, other: @Session<'shared>) {
    session.name = other.name;
    session.ready = true;
}
"#;

/// Assigning the record's byte field replaces its view descriptor. The
/// two formals name one region, so one can hold the other's view.
#[test]
fn an_assigned_view_replaces_the_descriptor_of_its_byte_field() {
    let accepted = accepted(VIEW_ASSIGNMENT);
    assert_eq!(stored_fields(&accepted), [true]);
    let operations = operations(&accepted);
    assert_eq!(
        operations
            .iter()
            .filter(|kind| matches!(
                kind,
                OperationKind::StructuralByteViewFieldStore {
                    path,
                    field: Some(_),
                    predicate_obligation: None,
                    ..
                } if path.is_empty()
            ))
            .count(),
        1
    );
    assert!(
        !operations
            .iter()
            .any(|kind| matches!(kind, OperationKind::StoreStructuralField { .. }))
    );
    accepted.publish_invocation().unwrap();
}

/// The twin with both lifetimes elided: each formal is then at a region of
/// its own, and a view of `other`'s cannot be stored where `session` keeps
/// it, which may outlive `other`'s backing. lifetimes.md: "A signature does
/// not authorize returning unrelated storage merely because its type has the
/// same lifetime spelling".
#[test]
fn a_view_of_an_unrelated_formal_is_not_stored() {
    assert_eq!(
        refusal(
            r#"
data Session<'storage> { ready: bool; name: @'storage [u8]; }
machine build_entry(session: @mutable Session, other: @Session) {
    session.name = other.name;
}
"#
        ),
        "this view is of the region of another lifetime of the machine than the place it is assigned to names: nothing relates two lifetimes of one machine while reading the body of `build_entry`"
    );
}

/// The twin: the same store through a formal the machine holds shared. The
/// view store needs the exclusive custody a scalar field store needs.
#[test]
fn a_view_is_not_stored_through_a_shared_formal() {
    let source = r#"
data Session<'storage> { ready: bool; name: @'storage [u8]; }
machine build_entry(session: @Session, other: @Session) {
    session.name = other.name;
}
"#;
    let shared = VIEW_ASSIGNMENT.replace("session: @mutable", "session: @");
    for build in [source, shared.as_str()] {
        let verdict = judge_build(build);
        let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
            panic!("a shared formal cannot replace this field: {verdict:?}");
        };
        let [violation] = violations.as_slice() else {
            panic!("expected one access violation: {violations:?}");
        };
        assert_eq!(
            violation.statement,
            "this place requires mutable source access, and the reference it is reached through grants \
             shared access only: a reference admits no child with access it does not itself hold \
             while reading the body of `build_entry`"
        );
        let start = build.find("session.name = other.name;").unwrap() + "session.".len();
        assert_eq!(
            violation.site,
            Some(source_text::SourceSpan::new(
                source_text::SourceId(1),
                source_text::Span::new(start, start + "name".len())
            ))
        );
    }
}

/// A record literal takes the view as its field's operand, a local declared
/// without an initializer holds the empty shared view, a view nested in a
/// member record is replaced beneath that member's path, and the record that
/// holds a view is still replaced whole as a record.
#[test]
fn a_stored_view_is_established_by_a_literal_and_by_zero() {
    const SOURCE: &str = r#"
data Inner<'held> { count: u32; name: @'held [u8]; }
data Session<'storage> { ready: bool; inner: Inner<'storage>; }
machine build_entry(session: @mutable Session) {
    mutable zeroed: Session;
    let made: Inner = Inner { count: 1, name: "made" };
    zeroed.inner.name = made.name;
    session.inner.name = made.name;
    session.inner = zeroed.inner;
}
"#;
    let accepted = accepted(SOURCE);
    // `Inner.name` is the byte field; `Session.inner` stays a nested record.
    assert_eq!(stored_fields(&accepted), [true, false]);
    let operations = operations(&accepted);
    assert_eq!(
        operations
            .iter()
            .filter(|kind| matches!(
                kind,
                OperationKind::StructuralByteViewFieldStore { path, .. } if path.len() == 1
            ))
            .count(),
        2
    );
    assert_eq!(
        operations
            .iter()
            .filter(|kind| matches!(kind, OperationKind::EstablishRecord { .. }))
            .count(),
        1
    );
    accepted.publish_invocation().unwrap();

    let executable = format!(
        r#"{SOURCE}
machine entry() crashes? Trap {{
    mutable session: Session;
    build_entry(@mutable session);
    transition session.inner.name.length == 4 {{
        true -> done(),
        _ -> bad()
    }}
    machine done() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    assert_eq!(
        crate::tests::stored_references::run(&executable),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
}

/// Exclusive byte views retain affine descriptor custody as structural fields;
/// only shared views use the inline byte-field representation.
#[test]
fn an_exclusive_view_is_a_structural_field() {
    let accepted = accepted(
        r#"
        data Session<'storage> { ready: bool; name: @'storage mutable [u8]; }
        machine build_entry(session: @mutable Session) { session.ready = true; }
    "#,
    );
    assert_eq!(stored_fields(&accepted), [false]);
    accepted.publish_invocation().unwrap();
}

#[test]
fn a_record_copied_from_a_slice_keeps_each_fields_original_loan() {
    let program = r#"
data Kept<'left, 'right> [copy] {
    first: @'left [u8];
    second: @'right [u8];
}
machine read(bytes: @[u8]) -> u8 {
    transition bytes.length > 0u64 { true -> first(bytes), _ -> (0u8) }
    machine first(bytes: @[u8]) -> u8 requires bytes.length > 0u64 { bytes[0] }
}
machine entry() crashes? Trap {
    mutable left: [u8; 2] = [1u8, 2u8];
    mutable right: [u8; 2] = [3u8, 4u8];
    let rows: [Kept; 1] = [Kept { first: @left[..], second: @right[..] }];
    let cursor: @[Kept] = @rows[..];
    let kept: Kept = cursor[0];
    BEFORE
    let seen: u8 = read(kept.second);
    AFTER
    transition seen == 3u8 && CHANGED[0] == 7u8 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}"#;
    let run = |before: &str, after: &str, changed: &str| {
        let source = program
            .replace("BEFORE", before)
            .replace("AFTER", after)
            .replace("CHANGED", changed);
        crate::tests::stored_references::run(&source)
    };
    for (before, after, changed) in [
        ("", "right[0] = 7u8;", "right"),
        ("left[0] = 7u8;", "", "left"),
    ] {
        assert_eq!(
            run(before, after, changed),
            Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )),
            "{before} / {after}"
        );
    }
    let refusal = run("right[0] = 7u8;", "", "right")
        .expect_err("the copied second field still borrows right");
    assert!(refusal.contains("ChangeWhileBorrowed"), "{refusal}");
}

#[test]
fn a_mutable_slice_keeps_its_descriptor_backing_across_indexed_calls() {
    let program = r#"
data Field { x: u8; }
data Holder { fields: [Field; 2]; count: u64; }

machine write_one(f: @Field, out: @mutable [u8], pos: u64)
    requires pos < out.length
{
    out[pos] = f.x;
}

machine fill_all(this: @Holder, out: @mutable [u8])
    requires out.length >= 2u64
{
    transition { _ -> step(this, 0u64, 2u64, out) }
    machine step(this: @Holder, pos: u64, remaining: u64, out: @mutable [u8])
        requires out.length >= 2u64
        terminates by remaining
    {
        transition remaining > 0u64 && pos < this.count && pos < 2u64 {
            true -> write(this, pos, remaining, out),
            false -> done()
        }
    }
    machine write(this: @Holder, pos: u64, remaining: u64, out: @mutable [u8])
        requires remaining > 0u64 && pos < 2u64 && out.length >= 2u64
        terminates by remaining
    {
        write_one(@this.fields[pos], out, pos);
        transition { _ -> step(this, pos + 1u64, remaining - 1u64, out) }
    }
    machine done() {}
}

machine entry() crashes? Trap {
    let holder: Holder = Holder { fields: [Field { x: 11u8 }, Field { x: 22u8 }], count: 2u64 };
    mutable buf: [u8; 2] = [0u8, 0u8];
    let slice: @mutable [u8] = @mutable buf[0..2];
    fill_all(@holder, slice);
    MID_WRITE
    write_one(@holder.fields[1u64], slice, 0u64);
    transition buf[0] == 22u8 && buf[1] == 22u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}"#;
    let positive = program.replace("MID_WRITE", "");
    assert_eq!(
        crate::tests::stored_references::run(&positive),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let negative = program.replace("MID_WRITE", "buf[0] = 99u8;");
    let refusal = crate::tests::stored_references::run(&negative)
        .expect_err("buf is still exclusively borrowed by slice across fill_all");
    assert!(refusal.contains("ChangeWhileBorrowed"), "{refusal}");
}

#[test]
fn a_mutable_slice_of_lifetime_bearing_elements_keeps_its_descriptor_across_element_calls() {
    let program = r#"
data Item<'a> {
    tag: u8;
}

machine set_tag<'a>(item: @mutable Item<'a>, next: u8) {
    item.tag = next;
}

machine update_all<'a>(items: @mutable [Item<'a>], tag_bytes: @'a [u8]) {
    let total: u64 = items.length;
    transition { _ -> walk(items, tag_bytes, 0u64, total) }
    machine walk(items: @mutable [Item<'a>], tag_bytes: @'a [u8], pos: u64, remaining: u64)
        terminates by remaining
    {
        transition remaining > 0u64 && pos < items.length && pos < tag_bytes.length {
            true -> step(items, tag_bytes, pos, remaining),
            false -> done()
        }
    }
    machine step(items: @mutable [Item<'a>], tag_bytes: @'a [u8], pos: u64, remaining: u64)
        requires remaining > 0u64 && pos < items.length && pos < tag_bytes.length
        terminates by remaining
    {
        set_tag(@mutable items[pos], tag_bytes[pos]);
        transition { _ -> walk(items, tag_bytes, pos + 1u64, remaining - 1u64) }
    }
    machine done() {}
}

machine entry() crashes? Trap {
    let tags: [u8; 2] = [7u8, 9u8];
    mutable items: [Item; 2] = [Item { tag: 1u8 }, Item { tag: 2u8 }];
    let view: @mutable [Item] = @mutable items[0..2];
    let tag_view: @[u8] = @tags[0..2];
    update_all(view, tag_view);
    MID_WRITE
    set_tag(@mutable view[0u64], tag_view[1u64]);
    transition items[0].tag == 9u8 && items[1].tag == 9u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}"#;
    let positive = program.replace("MID_WRITE", "");
    assert_eq!(
        crate::tests::stored_references::run(&positive),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let negative = program.replace("MID_WRITE", "items[0].tag = 55u8;");
    let refusal = crate::tests::stored_references::run(&negative)
        .expect_err("items is still exclusively borrowed by view across update_all");
    assert!(refusal.contains("ChangeWhileBorrowed"), "{refusal}");
}

#[test]
fn a_view_returned_from_an_indexed_slice_element_keeps_its_incoming_origin() {
    let program = r#"
data Entry {
    name: [u8; 4];
    len: u64;
}

data NameCopy {
    first: u8;
}

machine get_name(e: @Entry) -> @[u8] {
    transition e.len <= 4u64 {
        true -> slice_len(e),
        false -> (@e.name[0..4])
    }
    machine slice_len(e: @Entry) -> @[u8] requires e.len <= 4u64 {
        @e.name[0..e.len]
    }
}

machine copy_name(bytes: @[u8]) -> NameCopy {
    transition bytes.length > 0u64 {
        true -> pick(bytes),
        false -> NameCopy { first: 0u8 }
    }
    machine pick(bytes: @[u8]) -> NameCopy requires bytes.length > 0u64 {
        NameCopy { first: bytes[0u64] }
    }
}

machine fill_all(entries: @[Entry], out: @mutable [NameCopy]) {
    let total: u64 = entries.length;
    transition { _ -> fill(entries, out, 0u64, total) }
    machine fill(entries: @[Entry], out: @mutable [NameCopy], i: u64, rem: u64)
        terminates by rem
    {
        transition rem > 0u64 && i < entries.length && i < out.length {
            true -> store(entries, out, i, rem),
            false -> done()
        }
    }
    machine store(entries: @[Entry], out: @mutable [NameCopy], i: u64, rem: u64)
        requires rem > 0u64 && i < entries.length && i < out.length
        terminates by rem
    {
        let name: @[u8] = get_name(@entries[i]);
        out[i] = copy_name(name);
        transition { _ -> fill(entries, out, i + 1u64, rem - 1u64) }
    }
    machine done() {}
}

machine entry() crashes? Trap {
    mutable entries: [Entry; 2] = [
        Entry { name: [65u8, 66u8, 0u8, 0u8], len: 2u64 },
        Entry { name: [67u8, 68u8, 0u8, 0u8], len: 2u64 }
    ];
    mutable out: [NameCopy; 2] = [NameCopy { first: 0u8 }, NameCopy { first: 0u8 }];
    let view: @[Entry] = @entries[0..2];
    fill_all(view, @mutable out[0..2]);
    MID_WRITE
    fill_all(view, @mutable out[0..2]);
    transition out[0].first == 65u8 && out[1].first == 67u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}"#;
    let positive = program.replace("MID_WRITE", "");
    assert_eq!(
        crate::tests::stored_references::run(&positive),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let negative = program.replace("MID_WRITE", "entries[0].len = 1u64;");
    let refusal = crate::tests::stored_references::run(&negative)
        .expect_err("entries is still shared-borrowed by view across fill_all");
    assert!(refusal.contains("ChangeWhileBorrowed"), "{refusal}");
}

#[test]
fn a_mutable_view_inside_an_incoming_reference_field_passes_to_nested_states() {
    let program = r#"
data Level<'c> {
    items: @'c mutable [u64];
    count: u64;
}

data Collector<'l, 'c> {
    level: @'l mutable Level<'c>;
}

machine push_item<'c>(level: @mutable Level<'c>, value: u64) {
    let pos: u64 = level.count;
    transition pos < level.items.length {
        true -> write(level, pos, value),
        false -> done()
    }
    machine write(level: @mutable Level<'c>, pos: u64, value: u64)
        requires pos < level.items.length
    {
        level.items[pos] = value;
        level.count = pos + 1u64;
    }
    machine done() {}
}

machine visit<'l, 'c>(collector: @mutable Collector<'l, 'c>, value: u64) {
    push_item(collector.level, value);
}

machine scan_region<'l, 'c>(collector: @mutable Collector<'l, 'c>, value: u64) {
    transition { _ -> run(collector, value) }
    machine run(collector: @mutable Collector<'l, 'c>, value: u64) {
        visit(collector, value);
    }
}

machine entry() crashes? Trap {
    mutable buf: [u64; 2] = [0u64, 0u64];
    mutable level: Level = Level { items: @mutable buf[0..2], count: 0u64 };
    mutable collector: Collector = Collector { level: @mutable level };
    scan_region(@mutable collector, 42u64);
    MID_WRITE
    let count: u64 = level.count;
    transition count == 1u64 && buf[0] == 42u64 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}"#;
    let positive = program.replace("MID_WRITE", "");
    assert_eq!(
        crate::tests::stored_references::run(&positive),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let negative = program.replace(
        "MID_WRITE",
        "buf[0] = 7u64;\n    scan_region(@mutable collector, 99u64);",
    );
    let refusal = crate::tests::stored_references::run(&negative).expect_err(
        "buf is still exclusively borrowed by collector.level.items across scan_region",
    );
    assert!(refusal.contains("ChangeWhileBorrowed"), "{refusal}");
}

#[test]
fn local_array_view_forwarded_across_states_in_outer_loop() {
    let source = r#"
machine each(pattern: @mutable [u8], n: u64) -> u64 {
    transition n > 0 {
        true -> plain_token(pattern, 10),
        false -> 0
    }
    machine plain_token(pattern: @mutable [u8], remaining: u64) -> u64
        requires remaining > 0
        terminates by remaining
    {
        mutable element: [u8; 16];
        element[0] = 7u8;
        transition { _ -> plain_append(pattern, remaining, @element[..]) }
    }
    machine plain_append(pattern: @mutable [u8], remaining: u64, element: @[u8]) -> u64
        requires remaining > 0
        terminates by remaining
    {
        transition element.length > 0 && pattern.length > 0 {
            true -> plain_write(pattern, remaining, element),
            false -> next_index(pattern, remaining)
        }
    }
    machine plain_write(pattern: @mutable [u8], remaining: u64, element: @[u8]) -> u64
        requires remaining > 0 && element.length > 0 && pattern.length > 0
        terminates by remaining
    {
        pattern[0] = element[0];
        transition { _ -> next_index(pattern, remaining) }
    }
    machine next_index(pattern: @mutable [u8], remaining: u64) -> u64
        requires remaining > 0
        terminates by remaining
    {
        transition remaining > 1 {
            true -> plain_token(pattern, remaining - 1),
            false -> 1
        }
    }
}

machine entry() crashes? Trap {
    mutable out: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let _r: u64 = each(@mutable out[..], 1u64);
    transition out[0] == 7u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    // Negative twin 1: lending `@mutable element[..]` alongside `@element[..]` on
    // the same loop-state transition must still be refused as a borrow conflict.
    let negative_alias = source.replace(
        "plain_append(pattern, remaining, @element[..])",
        "plain_append(@mutable element[..], remaining, @element[..])",
    );
    let alias_refusal = crate::tests::stored_references::run(&negative_alias).expect_err(
        "passing both `@mutable element[..]` and `@element[..]` to plain_append must conflict",
    );
    assert!(
        alias_refusal.contains("ExclusiveAndShared"),
        "{alias_refusal}"
    );
    // Negative twin 2: keeping `element` live across `next_index` back into
    // `plain_token` while re-establishing `mutable element: [u8; 16]` must
    // still be refused with `ChangeWhileBorrowed`.
    let negative_escape = r#"
machine each(pattern: @mutable [u8], seed: @[u8], n: u64) -> u64 {
    transition n > 0 {
        true -> plain_token(pattern, 10, seed),
        false -> 0
    }
    machine plain_token(pattern: @mutable [u8], remaining: u64, carried: @[u8]) -> u64
        requires remaining > 0
        terminates by remaining
    {
        mutable element: [u8; 16];
        element[0] = carried.length as u8;
        transition { _ -> plain_append(pattern, remaining, @element[..]) }
    }
    machine plain_append(pattern: @mutable [u8], remaining: u64, element: @[u8]) -> u64
        requires remaining > 0
        terminates by remaining
    {
        transition element.length > 0 && pattern.length > 0 {
            true -> plain_write(pattern, remaining, element),
            false -> next_index(pattern, remaining, element)
        }
    }
    machine plain_write(pattern: @mutable [u8], remaining: u64, element: @[u8]) -> u64
        requires remaining > 0 && element.length > 0 && pattern.length > 0
        terminates by remaining
    {
        pattern[0] = element[0];
        transition { _ -> next_index(pattern, remaining, element) }
    }
    machine next_index(pattern: @mutable [u8], remaining: u64, element: @[u8]) -> u64
        requires remaining > 0
        terminates by remaining
    {
        transition remaining > 1 {
            true -> plain_token(pattern, remaining - 1, element),
            false -> 1
        }
    }
}

machine entry() crashes? Trap {
    mutable out: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let seed: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _r: u64 = each(@mutable out[..], @seed[..], 1u64);
    transition out[0] == 7u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let escape_refusal = crate::tests::stored_references::run(negative_escape).expect_err(
        "keeping a view of loop-local `element` live across the back-edge must conflict",
    );
    assert!(
        escape_refusal.contains("ChangeWhileBorrowed"),
        "{escape_refusal}"
    );
}

#[test]
fn local_array_view_carried_through_inner_loop_inside_outer_loop() {
    let source = r#"
machine each(pattern: @mutable [u8], n: u64) -> u64 terminates? {
    transition n > 0 {
        true -> plain_token(pattern, 3),
        false -> 0
    }
    machine plain_token(pattern: @mutable [u8], remaining: u64) -> u64
        requires remaining > 0
        terminates?
    {
        mutable element: [u8; 4];
        element[0] = 7u8;
        element[1] = 8u8;
        element[2] = 9u8;
        element[3] = 10u8;
        transition { _ -> plain_append(pattern, remaining, @element[..], 4u64) }
    }
    machine plain_append(pattern: @mutable [u8], remaining: u64, element: @[u8], count: u64) -> u64
        requires remaining > 0
        terminates?
    {
        transition count <= element.length && count <= pattern.length {
            true -> plain_copy(pattern, remaining, element, count, 0u64),
            false -> next_index(pattern, remaining)
        }
    }
    machine plain_copy(pattern: @mutable [u8], remaining: u64, element: @[u8], count: u64, at: u64) -> u64
        requires remaining > 0 && count <= element.length && count <= pattern.length && at <= count
        terminates?
    {
        transition at < count {
            true -> plain_write(pattern, remaining, element, count, at),
            false -> next_index(pattern, remaining)
        }
    }
    machine plain_write(pattern: @mutable [u8], remaining: u64, element: @[u8], count: u64, at: u64) -> u64
        requires remaining > 0 && count <= element.length && count <= pattern.length && at < count
        terminates?
    {
        pattern[at] = element[at];
        transition { _ -> plain_copy(pattern, remaining, element, count, at + 1u64) }
    }
    machine next_index(pattern: @mutable [u8], remaining: u64) -> u64
        requires remaining > 0
        terminates?
    {
        transition remaining > 1 {
            true -> plain_token(pattern, remaining - 1),
            false -> 1
        }
    }
}

machine entry() terminates? crashes? Trap {
    mutable out: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let _r: u64 = each(@mutable out[..], 1u64);
    transition out[0] == 7u8 && out[3] == 10u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let negative = source.replace(
        "plain_append(pattern, remaining, @element[..], 4u64)",
        "plain_append(@mutable element[..], remaining, @element[..], 4u64)",
    );
    let refusal = crate::tests::stored_references::run(&negative).expect_err(
        "passing both `@mutable element[..]` and `@element[..]` into inner-loop plain_append must conflict",
    );
    assert!(refusal.contains("ExclusiveAndShared"), "{refusal}");
}

#[test]
fn local_array_view_reborrowed_into_callee_inside_outer_loop() {
    let source = r#"
machine copy_bytes(source: @[u8], dest: @mutable [u8], count: u64) -> bool
    requires count <= source.length && count <= dest.length
    terminates?
{
    transition { _ -> step(source, dest, count, 0u64) }
    machine step(source: @[u8], dest: @mutable [u8], count: u64, at: u64) -> bool
        requires count <= source.length && count <= dest.length && at <= count
        terminates?
    {
        transition at < count {
            true -> write(source, dest, count, at),
            false -> true
        }
    }
    machine write(source: @[u8], dest: @mutable [u8], count: u64, at: u64) -> bool
        requires count <= source.length && count <= dest.length && at < count
        terminates?
    {
        dest[at] = source[at];
        transition { _ -> step(source, dest, count, at + 1u64) }
    }
}

machine each(pattern: @mutable [u8], n: u64) -> u64 terminates? {
    transition n > 0 {
        true -> plain_token(pattern, 3),
        false -> 0
    }
    machine plain_token(pattern: @mutable [u8], remaining: u64) -> u64
        requires remaining > 0
        terminates?
    {
        mutable element: [u8; 4];
        element[0] = 7u8;
        element[1] = 8u8;
        element[2] = 9u8;
        element[3] = 10u8;
        transition { _ -> plain_append(pattern, remaining, @element[..], 4u64) }
    }
    machine plain_append(pattern: @mutable [u8], remaining: u64, element: @[u8], count: u64) -> u64
        requires remaining > 0
        terminates?
    {
        transition count <= element.length && count <= pattern.length {
            true -> plain_write_token(pattern, remaining, element, count),
            false -> next_index(pattern, remaining)
        }
    }
    machine plain_write_token(pattern: @mutable [u8], remaining: u64, element: @[u8], count: u64) -> u64
        requires remaining > 0 && count <= element.length && count <= pattern.length
        terminates?
    {
        let _copied: bool = copy_bytes(element, pattern, count);
        transition { _ -> next_index(pattern, remaining) }
    }
    machine next_index(pattern: @mutable [u8], remaining: u64) -> u64
        requires remaining > 0
        terminates?
    {
        transition remaining > 1 {
            true -> plain_token(pattern, remaining - 1),
            false -> 1
        }
    }
}

machine entry() terminates? crashes? Trap {
    mutable out: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let _r: u64 = each(@mutable out[..], 1u64);
    transition out[0] == 7u8 && out[3] == 10u8 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let negative_conflict = source.replace(
        "plain_append(pattern, remaining, @element[..], 4u64)",
        "plain_append(@mutable element[..], remaining, @element[..], 4u64)",
    );
    let refusal = crate::tests::stored_references::run(&negative_conflict).expect_err(
        "passing both `@mutable element[..]` and `@element[..]` into plain_append must conflict",
    );
    assert!(refusal.contains("ExclusiveAndShared"), "{refusal}");
}
