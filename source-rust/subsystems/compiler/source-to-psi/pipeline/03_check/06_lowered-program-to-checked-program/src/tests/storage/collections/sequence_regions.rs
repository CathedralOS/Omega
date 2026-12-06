//! Erased sequence storage can be shared across lifetimes, but each value
//! still carries the outer view region and every region of its elements.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

const SOURCE: &str = r#"
data Cell<'storage> { bytes: @'storage [u8]; }
machine echo<'storage>(items: @'storage [Cell<'storage>]) -> @'storage [Cell<'storage>] { items }
machine consume<'storage>(items: @'storage [Cell<'storage>]) { }
machine owned<'storage>(items: [Cell<'storage>]) -> [Cell<'storage>] { items }
machine build_entry<'left, 'right>(
    left: @'left [Cell<'left>], right: @'right [Cell<'right>], items: [Cell<'left>]
) {
    consume(echo(left));
    consume(echo(right));
    let moved: [Cell<'left>] = owned(items);
}
"#;

#[test]
fn sequence_calls_keep_outer_and_element_regions_on_one_erased_row() {
    let result = judge_build(SOURCE).unwrap();
    let RouteVerdict::Accepted(accepted) = result else {
        panic!("{result:?}")
    };
    let views = accepted
        .elaboration
        .module
        .types
        .structural_types
        .iter()
        .filter(|row| {
            matches!(
                row.shape,
                terminal_psi::StructuralTypeShape::ElementView {
                    access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    ..
                }
            )
        })
        .count();
    assert_eq!(views, 1, "lifetimes do not select separate storage rows");
    accepted.publish_invocation().unwrap();

    // Nested covariant shared views (`@'left [Cell<'right>]`) now intersect at
    // `echo(right)` and pass into `consume`, while returning that intersected
    // result under either `'left` or `'right` must still reject.
    let changed = SOURCE.replace(
        "right: @'right [Cell<'right>]",
        "right: @'left [Cell<'right>]",
    );
    let intersected = judge_build(&changed).unwrap();
    let RouteVerdict::Accepted(accepted) = intersected else {
        panic!("nested covariant shared views must intersect at the call: {intersected:?}");
    };
    accepted.publish_invocation().unwrap();

    for return_type in ["@'left [Cell<'left>]", "@'right [Cell<'right>]"] {
        let escaping = format!(
            r#"
data Cell<'storage> {{ bytes: @'storage [u8]; }}
machine echo<'storage>(items: @'storage [Cell<'storage>]) -> @'storage [Cell<'storage>] {{ items }}
machine build_entry<'left, 'right>(right: @'left [Cell<'right>]) -> {return_type} {{
    let joined: @[Cell] = echo(right);
    joined
}}
"#
        );
        let verdict = judge_build(&escaping);
        assert!(
            matches!(verdict, Ok(RouteVerdict::Rejected { .. })),
            "returning a nested intersection as `{return_type}` must reject: {verdict:?}"
        );
    }
}

#[test]
fn call_site_shared_view_lifetime_intersection_and_exact_controls() {
    // 1. Independent covariant shared views across arguments (including a
    //    `git::dependency`-shaped record result) intersect cleanly and keep
    //    every contributing loan active.
    let positive = r#"
data Description<'storage> {
    alias: @'storage [u8];
    repository: @'storage [u8];
    revision: @'storage [u8];
}
data Cell<'storage> { bytes: @'storage [u8]; }
machine pick_cell<Item>(left: Item, right: Item) -> Item { left }
machine dependency<'storage>(
    alias: @'storage [u8],
    repository: @'storage [u8],
    tracking: @[u8],
    revision: @'storage [u8]
) -> Description<'storage> {
    Description { alias: alias, repository: repository, revision: revision }
}
machine pick<'storage>(left: @'storage [u8], right: @'storage [u8]) -> @'storage [u8] { left }
machine consume<'storage>(bytes: @'storage [u8]) -> u64 { bytes.length }
machine build_entry<'left, 'right>(left: @'left [u8], right: @'right [u8]) -> u64 {
    let _direct: u64 = consume(pick(left, right));
    let elided: @[u8] = pick(left, right);
    let _from_elided: u64 = consume(elided);
    mutable local_rev: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let desc: Description = dependency(left, right, "main", @local_rev[..]);
    let _desc_len: u64 = desc.alias.length;
    let _rev_len: u64 = desc.revision.length;
    local_rev[0u64] = 9u8;
    let same: Cell<'left> = pick_cell::<Cell<'left>>(Cell { bytes: left }, Cell { bytes: left });
    same.bytes.length
}
"#;
    let accepted = judge_build(positive).unwrap();
    let RouteVerdict::Accepted(accepted) = accepted else {
        panic!("covariant call-site lifetime intersection must accept: {accepted:?}");
    };
    accepted.publish_invocation().unwrap();

    // 2. Both contributing loans stay active while the returned view is live.
    for (label, mutate_which) in [
        ("mutating first contributing loan", "left[0u64] = 9u8;"),
        ("mutating second contributing loan", "right[0u64] = 9u8;"),
    ] {
        let active_loan_conflict = format!(
            r#"
machine pick<'storage>(first: bool, left: @'storage [u8], right: @'storage [u8]) -> @'storage [u8] {{
    match first {{ true -> left, false -> right }}
}}
machine build_entry(first: bool) -> u64 {{
    mutable left: [u8; 2] = [1u8, 2u8];
    mutable right: [u8; 2] = [3u8, 4u8];
    let chosen: @[u8] = pick(first, @left[..], @right[..]);
    {mutate_which}
    chosen.length
}}
"#
        );
        let verdict = judge_build(&active_loan_conflict);
        assert!(
            matches!(verdict, Ok(RouteVerdict::Rejected { .. })),
            "{label} while intersected result is live must reject: {verdict:?}"
        );
    }

    // 3. Returning or storing an intersected view under one input's lifetime rejects,
    //    and non-covariant positions (explicit static lifetime arguments, writable
    //    referents, and contravariant callback parameters) still require exact match.
    for (label, source) in [
        (
            "direct return under 'left",
            r#"
machine pick<'storage>(left: @'storage [u8], right: @'storage [u8]) -> @'storage [u8] { left }
machine build_entry<'left, 'right>(left: @'left [u8], right: @'right [u8]) -> @'left [u8] {
    pick(left, right)
}
"#,
        ),
        (
            "indirect return through elided local under 'left",
            r#"
machine pick<'storage>(left: @'storage [u8], right: @'storage [u8]) -> @'storage [u8] { left }
machine build_entry<'left, 'right>(left: @'left [u8], right: @'right [u8]) -> @'left [u8] {
    let chosen: @[u8] = pick(left, right);
    chosen
}
"#,
        ),
        (
            "explicit static lifetime argument mismatch",
            r#"
data Cell<'storage> { bytes: @'storage [u8]; }
machine pick_cell<Item>(left: Item, right: Item) -> Item { left }
machine build_entry<'left, 'right>(left: @'left [u8], right: @'right [u8]) {
    let _chosen: Cell = pick_cell::<Cell<'left>>(Cell { bytes: left }, Cell { bytes: right });
}
"#,
        ),
        (
            "writable @mutable referent requires exact match",
            r#"
data Cell<'storage> { bytes: @'storage [u8]; }
machine store<'storage>(dst: @'storage mutable Cell<'storage>, src: @'storage [u8]) {
    dst.bytes = src;
}
machine build_entry<'left, 'right>(dst: @'left mutable Cell<'left>, src: @'right [u8]) {
    store(dst, src);
}
"#,
        ),
        (
            "writable @write referent requires exact match",
            r#"
data Cell<'storage> { bytes: @'storage [u8]; }
machine init<'storage>(dst: @'storage write Cell<'storage>, src: @'storage [u8]) {
    $dst = Cell { bytes: src };
}
machine build_entry<'left, 'right>(dst: @'left write Cell<'left>, src: @'right [u8]) {
    init(dst, src);
}
"#,
        ),
        (
            "writable @mutable slice destination requires exact match",
            r#"
machine touch<'storage>(dst: @'storage mutable [u8], src: @'storage [u8]) -> u64 {
    dst.length + src.length
}
machine build_entry<'left, 'right>(dst: @'left mutable [u8], src: @'right [u8]) -> u64 {
    touch(dst, src)
}
"#,
        ),
        (
            "contravariant runtime callback parameter requires exact match",
            r#"
data Measure<'storage> = machine(bytes: @'storage [u8]) -> u64 reaches none;
machine apply<'storage>(measure: Measure<'storage>, left: @'storage [u8], right: @'storage [u8]) -> u64 {
    measure(left) + measure(right)
}
machine build_entry<'left, 'right>(measure: Measure<'left>, left: @'left [u8], right: @'right [u8]) -> u64 {
    apply(measure, left, right)
}
"#,
        ),
    ] {
        let verdict = judge_build(source);
        assert!(
            matches!(verdict, Ok(RouteVerdict::Rejected { .. })),
            "{label} must reject: {verdict:?}"
        );
    }
}

/// Moving two exclusive view carriers into a record retains their actual
/// source loans. Distinct fields do not make overlapping backing disjoint.
#[test]
fn mutable_sequence_fields_preserve_each_backing_loan() {
    let source = r#"
        data Cell [copy] { value: u32; }
        data Pair<'left, 'right> {
            first: @'left mutable [Cell];
            second: @'right mutable [Cell];
        }
        machine update(pair: @mutable Pair) {
            transition pair.first.length > 0u64 && pair.second.length > 0u64 {
                true -> fill(pair),
                _ -> done()
            }
            machine fill(pair: @mutable Pair)
            requires pair.first.length > 0u64 && pair.second.length > 0u64
            {
                pair.first[0u64].value = 7u32;
                pair.second[0u64].value = 9u32;
            }
            machine done() {}
        }
        machine build_entry() -> u32 {
            mutable left: [Cell; 1] = [Cell { value: 1u32 }];
            mutable right: [Cell; 1] = [Cell { value: 2u32 }];
            mutable pair: Pair = Pair {
                first: @mutable left[..], second: @mutable right[..]
            };
            update(@mutable pair);
            match left[0u64].value == 7u32 && right[0u64].value == 9u32 {
                true -> 16u32,
                false -> 0u32
            }
        }
    "#;
    let whole = source
        .replace(
            "pair.first[0u64].value = 7u32;",
            "pair.first[0u64] = Cell { value: 7u32 };",
        )
        .replace(
            "pair.second[0u64].value = 9u32;",
            "pair.second[0u64] = Cell { value: 9u32 };",
        );
    for program in [source, whole.as_str()] {
        let positive = judge_build(program).unwrap();
        let RouteVerdict::Accepted(accepted) = positive else {
            panic!("{positive:?}")
        };
        // Equal lengths do not let a foreign artifact substitute a different
        // descriptor for the one whose selected element the edge captures.
        let mut forged = accepted.elaboration.module.clone();
        let body = forged
            .machines
            .iter_mut()
            .find(|machine| {
                machine.blocks.iter().any(|block| {
                    block.terminator.storage_uses().iter().any(|projection| {
                        projection
                            .path
                            .iter()
                            .any(|segment| segment.runtime_index().is_some())
                    })
                })
            })
            .unwrap();
        let wrong = body
            .operations()
            .filter_map(|operation| match &operation.kind {
                terminal_psi::OperationKind::ElementViewLength { source } => Some(source.clone()),
                _ => None,
            })
            .nth(1)
            .unwrap();
        let first = body
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find_map(|operation| match &mut operation.kind {
                terminal_psi::OperationKind::ElementViewLength { source } => Some(source),
                _ => None,
            })
            .unwrap();
        *first = wrong;
        assert!(
            terminal_codec::EvidenceSealValidator::new(&forged, &accepted.seals)
                .validate_all()
                .is_err(),
            "the receiver must reject a count from another descriptor"
        );
        assert_integer_result(*accepted, 16);
    }
    let outside = source.replace("pair.first[0u64].value =", "pair.first[1u64].value =");
    let negative = judge_build(&outside).unwrap();
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|failure| failure.statement.contains("storage index bounds"))),
        "{negative:?}"
    );
    let overlapping = source.replace("second: @mutable right[..]", "second: @mutable left[..]");
    let negative = judge_build(&overlapping).unwrap();
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref conflicts, .. } if !conflicts.is_empty()),
        "{negative:?}"
    );
}

#[test]
fn mutable_view_inputs_can_be_retained_in_a_local_context() {
    let source = r#"
        data Cell [copy] { value: u32; }
        data Context<'bytes, 'fields> {
            bytes: @'bytes mutable [u8];
            fields: @'fields mutable [Cell];
        }
        machine byte(output: @mutable [u8]) requires output.length > 0u64 {
            output[0u64] = 11u8;
        }
        machine cells(fields: @mutable [Cell]) requires fields.length > 0u64 {
            fields[0u64].value = 22u32;
        }
        machine touch_bytes(bytes: @mutable [u8]) {}
        machine touch_fields(fields: @mutable [Cell]) {}
        machine populate(bytes: @mutable [u8], fields: @mutable [Cell]) {
            mutable context: Context = Context { bytes: bytes, fields: fields };
            transition context.bytes.length > 0u64 && context.fields.length > 0u64 {
                true -> fill(@mutable context),
                false -> done()
            }
            machine fill(context: @mutable Context)
            requires context.bytes.length > 0u64 && context.fields.length > 0u64 {
                byte(context.bytes);
                context.fields[0u64].value = 22u32;
            }
            machine done() {}
        }
        machine build_entry() -> u32 {
            mutable bytes: [u8; 1] = [0u8];
            mutable fields: [Cell; 1] = [Cell { value: 0u32 }];
            populate(@mutable bytes[..], @mutable fields[..]);
            match bytes[0u64] == 11u8 && fields[0u64].value == 22u32 {
                true -> 1u32,
                false -> 0u32
            }
        }
    "#;
    let ranged = source.replace("byte(context.bytes)", "byte(@mutable context.bytes[..])");
    let typed_ranged = ranged.replace(
        "context.fields[0u64].value = 22u32;",
        "cells(@mutable context.fields[..]);",
    );
    assert_ne!(source, ranged);
    assert_ne!(ranged, typed_ranged);
    let typed = crate::tests::boundary_calls::typed(source);
    let context = typed
        .data_definitions()
        .iter()
        .find(|data| data.name.as_str() == "Context")
        .unwrap();
    for member in typed.data_members(context) {
        if let crate::source_state::data::DataMember::Field(field) = member {
            assert_eq!(
                typed
                    .type_reference_table
                    .operand_lifetime_owner(field.type_reference),
                context.symbol,
                "a stored view keeps the declaration that owns its lifetime"
            );
        }
    }
    for program in [source, ranged.as_str(), typed_ranged.as_str()] {
        let positive = judge_build(program).unwrap();
        let RouteVerdict::Accepted(accepted) = positive else {
            panic!("{positive:?}")
        };
        assert_integer_result(*accepted, 1);
    }
    for competing in ["touch_bytes(bytes);", "touch_fields(fields);"] {
        let constructor = "mutable context: Context = Context { bytes: bytes, fields: fields };";
        let conflicting = source.replace(constructor, &format!("{constructor} {competing}"));
        let negative = judge_build(&conflicting).unwrap();
        assert!(
            matches!(negative, RouteVerdict::Rejected { ref conflicts, .. } if !conflicts.is_empty()),
            "{competing}: {negative:?}"
        );
    }
}

#[test]
fn indexed_view_loans_capture_noncopy_elements_with_their_own_bounds() {
    let source = r#"
        data Cell { value: u32; }
        machine get(value: @u32) -> u32 { $value }
        machine fetch(items: @[Cell]) -> u32 {
            transition items.length > 0u64 { true -> selected(items), false -> 0u32 }
            machine selected(items: @[Cell]) -> u32 requires items.length > 0u64 {
                get(@items[0u64].value)
            }
        }
        machine build_entry() -> u32 {
            let items: [Cell; 1] = [Cell { value: 17u32 }];
            fetch(@items[..])
        }
    "#;
    let positive = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}")
    };
    assert_integer_result(*accepted, 17);

    let mutable = source
        .replace(
            "machine get(value: @u32) -> u32 { $value }",
            "machine get(value: @mutable u32) -> u32 { $value = 17u32; $value }",
        )
        .replace("items: @[Cell]", "items: @mutable [Cell]")
        .replace("get(@items[", "get(@mutable items[")
        .replace(
            "let items: [Cell; 1] = [Cell { value: 17u32 }]",
            "mutable items: [Cell; 1] = [Cell { value: 3u32 }]",
        )
        .replace("fetch(@items[..])", "fetch(@mutable items[..])");
    let positive = judge_build(&mutable).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}")
    };
    assert_integer_result(*accepted, 17);

    let outside = source.replace("items[0u64]", "items[1u64]");
    let negative = judge_build(&outside).unwrap();
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|proof| proof.statement.contains("storage index bounds"))),
        "{negative:?}"
    );

    // Reading one field of a non-copy element copies only that field.
    let field = source.replace("get(@items[0u64].value)", "items[0u64].value");
    let positive = judge_build(&field).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}")
    };
    assert_integer_result(*accepted, 17);

    // Reading the whole non-copy element would copy it out of the view.
    let whole = source
        .replace(
            "machine get(value: @u32) -> u32 { $value }",
            "machine take(cell: Cell) -> u32 { cell.value }",
        )
        .replace("get(@items[0u64].value)", "take(items[0u64])");
    let negative = judge_build(&whole).unwrap();
    assert!(
        format!("{negative:?}")
            .contains("copying a slice element requires a copyable element type"),
        "{negative:?}"
    );
}

#[test]
fn a_returned_slice_element_keeps_the_region_of_its_backing_array() {
    let source = r#"
        data Cell { value: u32; }
        data Row { cells: [Cell; 1]; }
        machine first(row: @mutable Row) -> @mutable Cell {
            let cells: @mutable [Cell] = @mutable row.cells[..];
            @mutable cells[0]
        }
        machine build_entry() -> u32 {
            mutable row: Row = Row { cells: [Cell { value: 3u32 }] };
            let child: @mutable Cell = first(@mutable row);
            child.value = 17u32;
            row.cells[0].value
        }
    "#;
    let positive = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}")
    };
    assert_integer_result(*accepted, 17);

    let out_of_range = source.replace("@mutable cells[0]", "@mutable cells[1]");
    let negative_index = judge_build(&out_of_range).unwrap();
    assert!(
        matches!(
            negative_index,
            RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CollectionRequirement { .. }))
        ),
        "{negative_index:?}"
    );

    let local = source.replace(
        "let cells: @mutable [Cell] = @mutable row.cells[..]",
        "mutable local: [Cell; 1] = [Cell { value: 3u32 }]; let cells: @mutable [Cell] = @mutable local[..]",
    );
    let negative = judge_build(&local).unwrap();
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref violations, .. }
            if violations.iter().any(|failure| failure.statement.contains("local storage cannot establish"))),
        "{negative:?}"
    );
}

#[test]
fn each_selector_returns_only_the_child_created_on_its_own_arm() {
    let source = include_str!(
        "../../../../../../../../../../../samples/spec/resources/case_selected_slice_reference/main.omg"
    )
    .replace("machine main()", "machine build_entry()");
    let wrong = source.replace("alternate[0].value == 11", "alternate[0].value == 12");
    for (program, expect_trap) in [(&source, false), (&wrong, true)] {
        let verdict = judge_build(program).unwrap();
        let RouteVerdict::Accepted(accepted) = verdict else {
            panic!("{verdict:?}")
        };
        let status = execute(*accepted, 10_000);
        if expect_trap {
            assert!(
                matches!(status, terminal_interpreter::TerminalExecutionStatus::Crashed(ref crash)
                    if crash.cause == semantic_vocabulary::CrashCause::Trap),
                "{status:?}"
            );
        } else {
            assert!(
                matches!(
                    status,
                    terminal_interpreter::TerminalExecutionStatus::Complete(
                        terminal_interpreter::TerminalExecutionResult::Unit
                    )
                ),
                "{status:?}"
            );
        }
    }
}

#[test]
fn a_later_argument_cannot_retarget_a_borrowed_slice_element() {
    let source = r#"
        data Cell { value: u64; }
        data Row { cells: [Cell; 2]; }
        data Cursor { index: u64; }
        machine advance(cursor: @mutable Cursor) -> u64 {
            cursor.index = 1u64;
            19u64
        }
        machine write(cell: @mutable Cell, value: u64) { cell.value = value; }
        machine fill(row: @mutable Row, cursor: @mutable Cursor) requires cursor.index < 2u64 {
            let cells: @mutable [Cell] = @mutable row.cells[..];
            write(@mutable cells[cursor.index], advance(cursor));
        }
        machine build_entry() -> u32 {
            mutable row: Row = Row { cells: [Cell { value: 3u64 }, Cell { value: 7u64 }] };
            mutable cursor: Cursor = Cursor { index: 0u64 };
            fill(@mutable row, @mutable cursor);
            transition row.cells[0].value == 19u64 && row.cells[1].value == 7u64
                && cursor.index == 1u64 { true -> 47u32, false -> 0u32 }
        }
    "#;
    let result = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = result else {
        panic!("{result:?}")
    };
    assert_integer_result(*accepted, 47);
}

#[test]
fn bare_ranges_lend_shared_element_views_of_noncopy_records() {
    // expressions.md, "Borrowed range access": a bare range forms a shared
    // view when a call receives it as a reference, exactly as `@items[..]`.
    let source = r#"
        data Cell { value: u32; }
        machine first(items: @[Cell]) -> u32 {
            transition items.length > 0u64 { true -> read(items), false -> 0u32 }
            machine read(items: @[Cell]) -> u32 requires items.length > 0u64 {
                items[0u64].value
            }
        }
        machine build_entry() -> u32 {
            let items: [Cell; 3] = [Cell { value: 1u32 }, Cell { value: 7u32 }, Cell { value: 9u32 }];
            let suffix: u32 = first(items[1u64..]);
            let whole: u32 = first(items[..]);
            transition whole == 1u32 { true -> suffix, false -> 0u32 }
        }
    "#;
    let positive = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}")
    };
    assert_integer_result(*accepted, 7);

    // An expected `@mutable [T]` never inserts the mutable borrow.
    let mutable = source
        .replace("items: @[Cell]", "items: @mutable [Cell]")
        .replace("let items: [Cell; 3]", "mutable items: [Cell; 3]");
    let negative = judge_build(&mutable);
    assert!(
        !matches!(negative, Ok(RouteVerdict::Accepted(_))),
        "{negative:?}"
    );
}

#[test]
fn inferred_array_extent_is_retained_in_a_lexical_child() {
    let source = r#"
        machine extent<const N: u64>(items: @[u8; N]) -> u64 {
            finish(items)
            machine finish(items: @[u8; N]) -> u64 { N }
        }
        machine build_entry() -> u64 {
            let items: [u8; 3] = [1u8, 2u8, 3u8];
            extent(@items)
        }
    "#;
    let typed = crate::tests::build_purpose::frontier_of("machine product_entry() {}", source);
    let typed = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "build_entry");
    let mut verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[Some(crate::tests::build_purpose::package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    let positive = verdicts.remove(0).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}")
    };
    assert_integer_result(*accepted, 3);
}

fn execute(
    accepted: crate::AcceptedClosure,
    budget: u64,
) -> terminal_interpreter::TerminalExecutionStatus {
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(budget))
        .unwrap()
}

fn assert_integer_result(accepted: crate::AcceptedClosure, expected: u128) {
    let status = execute(accepted, 1_000);
    assert!(
        matches!(status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(actual), ..
                    }
                )
            ) if actual == expected
        ),
        "{status:?}"
    );
}

#[test]
fn match_joins_references_without_explicit_lifetimes() {
    let source = r#"
        data View<'a> { slice: @'a [u32]; }
        machine join_unannotated_expr(flag: bool, left: @mutable [u32], right: @mutable [u32]) -> u64 {
            (match flag { true -> left, false -> right, }).length
        }
        machine join_annotated(flag: bool, left: @mutable [u32], right: @mutable [u32], value: u32) -> u64
        requires left.length > 1u64 requires right.length > 1u64 {
            let chosen: @mutable [u32] = match flag { true -> left, false -> right, };
            chosen[1u64] = value;
            chosen.length
        }
        machine join_shared(flag: bool, left: @[u32], right: @[u32], expected: u32, reversed: u32) -> bool
        requires left.length > 1u64 requires right.length > 1u64 {
            let annotated: @[u32] = match flag { true -> right, false -> left, };
            let direct: u32 = (match flag { true -> left, false -> right, })[1u64];
            direct == expected && annotated[1u64] == reversed
        }
        machine join_three(tag: u32, a: @mutable [u32], b: @mutable [u32], c: @mutable [u32], value: u32) -> u64
        requires a.length > 0u64 requires b.length > 0u64 requires c.length > 0u64 {
            let chosen: @mutable [u32] = match tag {
                0u32 -> a,
                1u32 -> b,
                _ -> c,
            };
            chosen[0u64] = value;
            chosen.length
        }
        machine join_formal_and_local(flag: bool, left: @mutable [u32], value: u32) -> u32
        requires left.length > 0u64 {
            mutable local: [u32; 2] = [10u32, 20u32];
            let chosen: @mutable [u32] = match flag { true -> left, false -> @mutable local[..], };
            chosen[0u64] = value;
            local[0u64]
        }
        machine join_scalar_refs(flag: bool, left: @mutable u32, right: @mutable u32, value: u32) -> u32 {
            let chosen: @mutable u32 = match flag { true -> left, false -> right, };
            $chosen = value;
            $chosen
        }
        machine join_view_records<'a, 'b>(flag: bool, left: View<'a>, right: View<'b>) -> u64 {
            let chosen: View = match flag { true -> left, false -> right, };
            chosen.slice.length
        }
        machine build_entry() -> u32 {
            mutable a: [u32; 3] = [1u32, 2u32, 3u32];
            mutable b: [u32; 4] = [4u32, 5u32, 6u32, 7u32];
            mutable c: [u32; 2] = [8u32, 9u32];
            let len_u: u64 = join_unannotated_expr(true, @mutable a[..], @mutable b[..]);
            let len_a: u64 = join_annotated(true, @mutable a[..], @mutable b[..], 41u32);
            let len_b: u64 = join_annotated(false, @mutable a[..], @mutable b[..], 52u32);
            let left_first: bool = join_shared(true, @a[..], @b[..], 41u32, 52u32);
            let right_first: bool = join_shared(false, @a[..], @b[..], 52u32, 41u32);
            let len_c: u64 = join_three(2u32, @mutable a[..], @mutable b[..], @mutable c[..], 88u32);
            let kept_local: u32 = join_formal_and_local(true, @mutable a[..], 11u32);
            let updated_local: u32 = join_formal_and_local(false, @mutable a[..], 77u32);
            mutable x: u32 = 1u32;
            mutable y: u32 = 2u32;
            let rx: u32 = join_scalar_refs(true, @mutable x, @mutable y, 13u32);
            let ry: u32 = join_scalar_refs(false, @mutable x, @mutable y, 29u32);
            let vlen: u64 = join_view_records(false, View { slice: @a[..] }, View { slice: @b[..] });
            match len_u == 3u64 && len_a == 3u64 && len_b == 4u64 && left_first && right_first && len_c == 2u64
                && a[0u64] == 11u32 && a[1u64] == 41u32 && b[1u64] == 52u32 && c[0u64] == 88u32
                && kept_local == 10u32 && updated_local == 77u32
                && rx == 13u32 && ry == 29u32 && x == 13u32 && y == 29u32 && vlen == 4u64 {
                true -> 1u32,
                false -> 0u32,
            }
        }
    "#;
    let positive = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("expected acceptance: {positive:?}");
    };
    assert_integer_result(*accepted, 1);

    // Negative twin: mismatched mutability (`@[u32]` vs `@mutable [u32]`).
    let bad_mutability = r#"
        machine build_entry(flag: bool, left: @[u32], right: @mutable [u32]) -> u64 {
            let chosen: @[u32] = match flag { true -> left, false -> right, };
            chosen.length
        }
    "#;
    assert!(
        !matches!(judge_build(bad_mutability), Ok(RouteVerdict::Accepted(_))),
        "mismatched mutability must reject"
    );

    // Negative twin: mismatched mutability in an unannotated match expression.
    let bad_mutability_expr = r#"
        machine build_entry(flag: bool, left: @[u32], right: @mutable [u32]) -> u64 {
            (match flag { true -> left, false -> right, }).length
        }
    "#;
    assert!(
        !matches!(
            judge_build(bad_mutability_expr),
            Ok(RouteVerdict::Accepted(_))
        ),
        "mismatched mutability in unannotated match must reject"
    );

    // Negative twin: mismatched element type (`@[u32]` vs `@[u64]`).
    let bad_element = r#"
        machine build_entry(flag: bool, left: @[u32], right: @[u64]) -> u64 {
            let chosen: @[u32] = match flag { true -> left, false -> right, };
            chosen.length
        }
    "#;
    assert!(
        !matches!(judge_build(bad_element), Ok(RouteVerdict::Accepted(_))),
        "mismatched element type must reject"
    );

    // Negative twin: returning a match-joined reference of distinct lifetimes as `'a`.
    let bad_return = r#"
        machine build_entry<'a, 'b>(flag: bool, left: @'a [u32], right: @'b [u32]) -> @'a [u32] {
            let chosen: @[u32] = match flag { true -> left, false -> right, };
            chosen
        }
    "#;
    assert!(
        !matches!(judge_build(bad_return), Ok(RouteVerdict::Accepted(_))),
        "returning a view joined from distinct lifetimes as one of them must reject"
    );

    // Negative twin: escaping a joined reference when one arm borrows local storage.
    let bad_local_escape = r#"
        machine build_entry<'a>(flag: bool, left: @'a [u32]) -> @'a [u32] {
            let local: [u32; 2] = [1u32, 2u32];
            let chosen: @[u32] = match flag { true -> left, false -> @local[..], };
            chosen
        }
    "#;
    assert!(
        !matches!(judge_build(bad_local_escape), Ok(RouteVerdict::Accepted(_))),
        "escaping a local borrow through a match join must reject"
    );

    // Negative twin: joining references with distinct invariant inner lifetimes behind `@mutable`.
    let bad_invariant = r#"
        data Slot<'x> { items: @'x [u32]; }
        machine build_entry<'a, 'b>(
            flag: bool,
            left: @mutable Slot<'a>,
            right: @mutable Slot<'b>
        ) -> u64 {
            let chosen: @mutable Slot = match flag { true -> left, false -> right, };
            chosen.items.length
        }
    "#;
    assert!(
        !matches!(judge_build(bad_invariant), Ok(RouteVerdict::Accepted(_))),
        "distinct inner lifetimes behind @mutable are invariant and must reject"
    );
}

#[test]
fn writing_through_a_match_joined_mutable_view_checks_bounds_and_conflicts_on_all_backings() {
    let source = r#"
        machine helper(items: @mutable [u32], value: u32) requires items.length > 1u64 {
            items[1u64] = value;
        }
        machine edit_explicit<'a>(
            flag: bool,
            left: @'a mutable [u32],
            right: @'a mutable [u32],
            value: u32
        ) -> u64
        requires left.length > 1u64 requires right.length > 1u64 {
            let chosen: @'a mutable [u32] = match flag { true -> left, false -> right, };
            chosen[1u64] = value;
            chosen.length
        }
        machine edit_via_helper_and_subslice(
            flag: bool,
            left: @mutable [u32],
            right: @mutable [u32],
            value: u32
        ) -> u32
        requires left.length > 1u64 requires right.length > 1u64 requires value < 1000u32 {
            mutable chosen: @mutable [u32] = match flag { true -> left, false -> right, };
            helper(chosen, value);
            let tail: @mutable [u32] = @mutable chosen[1u64..];
            tail[0u64] = value + 1u32;
            chosen[1u64]
        }
        machine edit_then_read_originals(
            flag: bool,
            left: @mutable [u32],
            right: @mutable [u32],
            value: u32
        ) -> u32
        requires left.length > 1u64 requires right.length > 1u64 {
            let chosen: @mutable [u32] = match flag { true -> left, false -> right, };
            chosen[1u64] = value;
            match left[1u64] == 91u32 && right[1u64] == 75u32 {
                true -> 166u32,
                false -> 0u32,
            }
        }
        machine build_entry() -> u32 {
            mutable short: [u32; 3] = [1u32, 2u32, 3u32];
            mutable long: [u32; 5] = [10u32, 20u32, 30u32, 40u32, 50u32];
            let l1: u64 = edit_explicit(true, @mutable short[..], @mutable long[..], 40u32);
            let l2: u64 = edit_explicit(false, @mutable short[..], @mutable long[..], 70u32);
            let written: u32 = edit_via_helper_and_subslice(true, @mutable short[..], @mutable long[..], 90u32);
            let sum: u32 = edit_then_read_originals(false, @mutable short[..], @mutable long[..], 75u32);
            match l1 == 3u64 && l2 == 5u64 && written == 91u32 && sum == 166u32
                && short[0u64] == 1u32 && short[1u64] == 91u32 && short[2u64] == 3u32
                && long[0u64] == 10u32 && long[1u64] == 75u32 && long[2u64] == 30u32 {
                true -> 1u32,
                false -> 0u32,
            }
        }
    "#;
    let positive = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("expected acceptance: {positive:?}");
    };
    assert_integer_result(*accepted, 1);

    // Negative twin: bounds proved for only one arm (`left.length > 1u64`, missing `right`).
    let missing_right_bound = r#"
        machine build_entry<'a>(
            flag: bool,
            left: @'a mutable [u32],
            right: @'a mutable [u32],
            value: u32
        ) requires left.length > 1u64 {
            let chosen: @'a mutable [u32] = match flag { true -> left, false -> right, };
            chosen[1u64] = value;
        }
    "#;
    let verdict = judge_build(missing_right_bound).unwrap();
    assert!(
        matches!(
            verdict,
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|proof| proof.statement.contains("storage index bounds"))
        ),
        "missing bound on one possible backing must reject: {verdict:?}"
    );

    // Negative twins: competing reads or writes to either `left` or `right`
    // while `chosen` is still live must reject as loan conflicts.
    for competing in [
        "let _r: u32 = left[0u64];",
        "let _r: u32 = right[0u64];",
        "left[0u64] = 0u32;",
        "right[0u64] = 0u32;",
    ] {
        let program = format!(
            r#"
            machine build_entry<'a>(
                flag: bool,
                left: @'a mutable [u32],
                right: @'a mutable [u32],
                value: u32
            ) -> u32
            requires left.length > 1u64 requires right.length > 1u64 {{
                let chosen: @'a mutable [u32] = match flag {{ true -> left, false -> right, }};
                {competing}
                chosen[1u64] = value;
                chosen[0u64]
            }}
            "#
        );
        let verdict = judge_build(&program).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Rejected { ref conflicts, .. } if !conflicts.is_empty()),
            "competing `{competing}` while joined view is live must reject with loan conflict: {verdict:?}"
        );
    }

    // Negative twin: passing both `chosen` and `left` (or `right`) as mutable arguments.
    for alias in ["left", "right"] {
        let program = format!(
            r#"
            machine pair(a: @mutable [u32], b: @mutable [u32]) {{}}
            machine build_entry<'a>(
                flag: bool,
                left: @'a mutable [u32],
                right: @'a mutable [u32]
            ) {{
                let chosen: @'a mutable [u32] = match flag {{ true -> left, false -> right, }};
                pair(chosen, {alias});
            }}
            "#
        );
        let verdict = judge_build(&program).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Rejected { ref conflicts, .. } if !conflicts.is_empty()),
            "passing joined view alongside `{alias}` must reject with loan conflict: {verdict:?}"
        );
    }
}

#[test]
fn simultaneous_element_loans_require_the_predicate_to_exclude_equality() {
    let samples = [
        (
            include_str!(
                "../../../../../../../../../../../samples/spec/verification/checked_predicate_disjoint_loans/local/main.omg"
            ),
            true,
        ),
        (
            include_str!(
                "../../../../../../../../../../../samples/spec/verification/checked_predicate_disjoint_loans/invalid_local/main.omg"
            ),
            false,
        ),
    ];
    for (source, distinct) in samples {
        let verdict =
            judge_build(&source.replace("machine main()", "machine build_entry()")).unwrap();
        match verdict {
            RouteVerdict::Accepted(_) if distinct => {}
            RouteVerdict::Rejected { ref conflicts, .. }
                if !distinct
                    && conflicts.iter().any(|conflict| {
                        conflict.conflict == crate::LoanConflict::TwiceExclusive
                            && conflict
                                .statement
                                .contains("while local borrow `first` is still active")
                    }) => {}
            other => panic!("distinct={distinct}: {other:?}"),
        }
    }
}
