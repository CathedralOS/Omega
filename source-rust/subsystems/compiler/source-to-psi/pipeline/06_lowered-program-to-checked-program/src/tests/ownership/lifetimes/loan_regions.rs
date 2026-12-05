//! One lifetime given the loans of two places. Read from source and run in
//! the Psi interpreter: the products of `samples/cli/facts/extended/
//! build_activation_borrow` choose between two cells their caller lent
//! separately, `selected<'storage>(left: @'storage mutable Cell, right: @'storage
//! mutable Cell, first)`.
//!
//! A loan is formed where the program forms it and lives within the storage
//! it lends (loans.md: a loan resource has its "captured place" and its
//! "parent lifetime"), so its region is some region inside the lent place's.
//! Two loans given to one lifetime share a region inside both places, and
//! lifetimes.md, "Returned views", keeps both as sources: "every reference
//! leaf carrying the selected lifetime remains a possible source". No named
//! region is ordered against another by this: a loan passes for a named
//! lifetime only when that lifetime is the lent place's own.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

const CELLS: &str = r#"
data Cell { before: u64; value: u64; after: u64; }
data Carrier<'storage> { cell: @'storage mutable Cell; }
data View<'storage> { cell: @'storage Cell; }
"#;

/// The sample's chooser: a carrier of whichever cell `first` selects.
const SELECTED: &str = r#"
machine selected<'storage>(left: @'storage mutable Cell, right: @'storage mutable Cell, first: bool) -> Carrier<'storage> {
    transition first {
        true -> Carrier { cell: left },
        false -> Carrier { cell: right }
    }
}
"#;

/// The entry every program here ends with: two cells with distinct
/// neighbours, `journey` run once for each choice, and a trap unless each
/// run wrote 73 to the cell it chose and nothing else changed. An inverted
/// choice, a write to the other cell, or a write confined to a copy takes
/// the trapping arm.
const ENTRY: &str = r#"
machine entry() crashes? Trap {
    mutable left: Cell = Cell { before: 11, value: 5, after: 17 };
    mutable right: Cell = Cell { before: 23, value: 9, after: 29 };
    journey(@mutable left, @mutable right, true);
    let first_correct: bool = left.value == 73 && right.value == 9
        && left.before == 11 && left.after == 17 && right.before == 23 && right.after == 29;
    journey(@mutable left, @mutable right, false);
    transition first_correct && left.value == 73 && right.value == 73
        && left.before == 11 && left.after == 17 && right.before == 23 && right.after == 29 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

/// The Product `text` judged from its `entry`, published and run: `Ok` with
/// how it ended, or the refusal's text.
fn run(text: &str) -> Result<terminal_interpreter::TerminalExecutionStatus, String> {
    let typed = crate::tests::boundary_calls::typed(text);
    let entry = crate::tests::boundary_calls::entry(&typed);
    let elaborated = crate::lowering::elaborate_for(
        &typed,
        crate::lowering::Compilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
            calling: None,
            providers: None,
        },
        terminal_codec::TerminalPublication::Invocation,
    );
    let accepted = match crate::judge(elaborated) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        Ok(RouteVerdict::FallBack(refusal)) | Err(refusal) => return Err(refusal.detail),
        Ok(other) => return Err(format!("{other:?}")),
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    Ok(instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap())
}

#[test]
fn a_forwarded_view_element_keeps_its_lender_and_actual_value() {
    let source = r#"
data Cell [copy] { value: u32; }
data Pair { cells: [Cell; 2]; }

machine forward(cells: @[Cell]) -> @Cell
requires cells.length == 2u64 {
    transition { _ -> second(cells) }

    machine second(cells: @[Cell]) -> @Cell
    requires cells.length == 2u64 {
        transition { _ -> @cells[1u64] }
    }
}

machine entry() crashes? Trap {
    mutable pair: Pair;
    pair.cells[0u64].value = 7u32;
    pair.cells[1u64].value = 34u32;
    let selected: @Cell = forward(@pair.cells[..]);
    transition selected.value == 34u32 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_eq!(
        run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let conflict = source.replace(
        "    transition selected.value",
        "    pair.cells[1u64].value = 11u32;\n    transition selected.value",
    );
    let refused = run(&conflict).unwrap_err();
    assert!(refused.contains("ChangeWhileBorrowed"), "{refused}");
}

fn completes(journey: &str) {
    assert_eq!(
        run(&format!("{CELLS}{journey}{ENTRY}")),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        )),
        "{journey}"
    );
}

/// What the checker says of the Build program `build`: `accepted`, or the
/// refusal's text.
fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        // A program the compiler rejects reads as its one violation.
        Ok(RouteVerdict::Rejected { violations, .. }) if violations.len() == 1 => {
            violations[0].statement.clone()
        }
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        other => panic!("{other:?}"),
    }
}

/// The caller's two formals elide their lifetimes, so they are two regions,
/// and the call gives `'storage` a loan of each. The callee writes both
/// cells, and the entry sees both writes in the cells it lent.
#[test]
fn a_call_gives_one_lifetime_the_loans_of_two_places() {
    completes(
        r#"
machine both<'storage>(left: @'storage mutable Cell, right: @'storage mutable Cell, first: bool) {
    transition first {
        true -> write(left),
        false -> write(right)
    }
    machine write(cell: @mutable Cell) { cell.value = 73; }
}
machine journey(left: @mutable Cell, right: @mutable Cell, first: bool) {
    both(left, right, first);
}
"#,
    );
}

/// A reference field given a loan of one formal holds a loan of that
/// formal's region only when the two are stated to be one region: elided,
/// the holder's region is its own and the loan is within the other formal's.
/// lifetimes.md: "A signature does not authorize returning unrelated storage
/// merely because its type has the same lifetime spelling".
#[test]
fn a_loan_is_stored_only_where_its_place_region_is_the_holders() {
    let stashed = |binders: &str, holder: &str, cell: &str| {
        format!(
            r#"{CELLS}
machine build_entry{binders}(holder: @mutable View{holder}, cell: @{cell}Cell) {{
    holder.cell = cell;
}}
"#
        )
    };
    assert_eq!(
        verdict(&stashed("", "", "")),
        "this view is of the region of another lifetime of the machine than the place it is assigned to names: nothing relates two lifetimes of one machine while reading the body of `build_entry`"
    );
    // Stated as one region the store is typed and checked through the
    // callee's verified output-loan correspondence.
    assert_eq!(verdict(&stashed("<'s>", "<'s>", "'s ")), "accepted");
}

#[test]
fn caller_storage_stored_effects_retain_borrowed_inputs() {
    let stash_base = format!(
        r#"{CELLS}
data MutView<'a> {{ cell: @'a mutable Cell; }}
data Outer {{ cell: Cell; other: u64; }}
machine stash<'s>(holder: @mutable View<'s>, cell: @'s Cell) {{
    holder.cell = cell;
}}
machine relay<'s>(holder: @mutable View<'s>, cell: @'s Cell) {{
    stash(holder, cell);
}}
machine stash_mut<'s>(holder: @mutable MutView<'s>, cell: @'s mutable Cell) {{
    holder.cell = cell;
}}
machine stash_field<'s>(holder: @mutable View<'s>, outer: @'s Outer) {{
    holder.cell = @outer.cell;
}}
machine build_entry() -> u64 {{
    mutable c1: Cell = Cell {{ before: 1, value: 10, after: 2 }};
    mutable c2: Cell = Cell {{ before: 3, value: 20, after: 4 }};
    mutable holder: View = View {{ cell: @c1 }};
    relay(@mutable holder, @c2);
    c1.value = 99;
    holder.cell.value + c1.value
}}
"#
    );
    assert_eq!(verdict(&stash_base), "accepted");

    // Negative twin 1: mutating `c2` while `holder.cell` retains it through `relay`/`stash`.
    let conflict_c2 = stash_base.replace("    c1.value = 99;", "    c2.value = 99;");
    let result = judge_build(&conflict_c2);
    assert!(
        matches!(
            &result,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "mutating a cell retained in caller storage must conflict: {result:?}"
    );

    // Positive + negative twin 2: mutable reference stored into caller storage
    // authorizes writes through `holder.cell` and forbids bypassing through `c2`.
    let mut_ok = format!(
        r#"{CELLS}
data MutView<'a> {{ cell: @'a mutable Cell; }}
machine stash_mut<'s>(holder: @mutable MutView<'s>, cell: @'s mutable Cell) {{
    holder.cell = cell;
}}
machine build_entry() -> u64 {{
    mutable c1: Cell = Cell {{ before: 1, value: 10, after: 2 }};
    mutable c2: Cell = Cell {{ before: 3, value: 20, after: 4 }};
    mutable holder: MutView = MutView {{ cell: @mutable c1 }};
    stash_mut(@mutable holder, @mutable c2);
    c1.value = 7;
    holder.cell.value = 42;
    holder.cell.value + c1.value
}}
"#
    );
    assert_eq!(verdict(&mut_ok), "accepted");
    let mut_bypass = mut_ok.replace(
        "    holder.cell.value = 42;",
        "    c2.value = 42;\n    holder.cell.value = 43;",
    );
    let result = judge_build(&mut_bypass);
    assert!(
        matches!(
            &result,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "bypassing a stored mutable reference in caller storage must conflict: {result:?}"
    );

    // Positive + negative twin 3: narrower field stored into caller storage
    // keeps `outer.cell` borrowed while allowing writes to sibling `outer.other`.
    let field_ok = format!(
        r#"{CELLS}
data Outer {{ cell: Cell; other: u64; }}
machine stash_field<'s>(holder: @mutable View<'s>, outer: @'s Outer) {{
    holder.cell = @outer.cell;
}}
machine build_entry() -> u64 {{
    mutable c1: Cell = Cell {{ before: 1, value: 10, after: 2 }};
    mutable outer: Outer = Outer {{ cell: Cell {{ before: 3, value: 20, after: 4 }}, other: 5 }};
    mutable holder: View = View {{ cell: @c1 }};
    stash_field(@mutable holder, @outer);
    outer.other = 8;
    holder.cell.value + outer.other
}}
"#
    );
    assert_eq!(verdict(&field_ok), "accepted");
    let field_conflict = field_ok.replace("    outer.other = 8;", "    outer.cell.value = 8;");
    let result = judge_build(&field_conflict);
    assert!(
        matches!(
            &result,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "mutating a narrower field retained in caller storage must conflict: {result:?}"
    );

    // Positive twin 4: passing an intermediate local reference `r2` into a
    // unit-returning stored-effect call delays releasing `r2` until `holder` ends.
    let parent_release = format!(
        r#"{CELLS}
machine stash<'s>(holder: @mutable View<'s>, cell: @'s Cell) {{
    holder.cell = cell;
}}
machine build_entry() -> u64 {{
    mutable c1: Cell = Cell {{ before: 1, value: 10, after: 2 }};
    mutable c2: Cell = Cell {{ before: 3, value: 20, after: 4 }};
    let r2: @Cell = @c2;
    mutable holder: View = View {{ cell: @c1 }};
    stash(@mutable holder, r2);
    holder.cell.value
}}
"#
    );
    assert_eq!(verdict(&parent_release), "accepted");
}

/// What the shared region is not: it is no named lifetime of the machine. A
/// view that may hold a loan of `right` is not returned as a view of
/// `left`'s lifetime.
#[test]
fn a_shared_loan_region_is_no_named_lifetime_of_the_machine() {
    assert_eq!(
        verdict(&format!(
            r#"{CELLS}
machine pick<'a, 'b>(left: @'a Cell, right: @'b Cell) -> View<'a> {{
    mutable view: View = View {{ cell: left }};
    view.cell = right;
    view
}}
machine build_entry(left: @Cell, right: @Cell) {{
    let view: View = pick(left, right);
}}
"#
        )),
        "this view may borrow from an input with a different lifetime than the one declared for the machine's result. Every possible source must outlive the declared lifetime while reading the body of `pick`"
    );
}

/// A loan of a local is within that local's storage, which no lifetime of
/// the machine names: it is not returned for one.
#[test]
fn a_loan_of_a_local_is_not_returned_for_a_lifetime_of_the_machine() {
    let source = format!(
        r#"{CELLS}
machine leak<'a>(cell: @'a Cell) -> View<'a> {{
    let local: Cell = Cell {{ before: 1, value: 2, after: 3 }};
    View {{ cell: @local }}
}}
machine build_entry(cell: @Cell) {{
    let view: View = leak(cell);
    let observed: bool = view.cell.value == 2;
}}
"#,
    );
    let judged = judge_build(&source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = judged else {
        panic!("expected a lifetime rejection: {judged:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one lifetime violation: {violations:?}");
    };
    let borrow = source.find("@local").unwrap();
    assert_eq!(
        violation.site,
        Some(source_text::SourceSpan::new(
            source_text::SourceId(1),
            source_text::Span::new(borrow, borrow + 1),
        ))
    );
    assert_eq!(
        violation.statement,
        "the field it initializes \
         requires one of the machine's declared lifetimes. Storage for `local` does not outlive the call, so local storage cannot establish that \
         promise while reading the body of `leak`"
    );
    assert_eq!(verdict(&source.replacen("@local", "cell", 1)), "accepted");
}

#[test]
fn a_call_cannot_borrow_a_local_for_the_returned_lifetime() {
    let source = format!(
        r#"{CELLS}
machine wrap<'v>(cell: @'v Cell) -> View<'v> {{
    View {{ cell: cell }}
}}
machine leak<'a>(cell: @'a Cell) -> View<'a> {{
    let local: Cell = Cell {{ before: 1, value: 2, after: 3 }};
    wrap(@local)
}}
machine build_entry(cell: @Cell) {{
    let view: View = leak(cell);
}}
"#,
    );
    let judged = judge_build(&source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = &judged else {
        panic!("expected a lifetime rejection: {judged:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one lifetime violation: {violations:?}");
    };
    assert!(
        violation
            .statement
            .contains("Storage for `local` does not outlive the call"),
        "{violation:?}"
    );
    let borrow = source.find("@local").unwrap();
    assert_eq!(
        violation.site,
        Some(source_text::SourceSpan::new(
            source_text::SourceId(1),
            source_text::Span::new(borrow, borrow + 1)
        ))
    );
    assert_eq!(
        verdict(&source.replace("wrap(@local)", "wrap(cell)")),
        "accepted"
    );
}

#[test]
fn a_specialized_machine_cannot_return_local_bytes_for_its_declared_lifetime() {
    let source = r#"
machine view<'input, const N: u64>(input: @'input [u8; N]) -> @'input [u8] {
    let local: [u8; 2] = [99u8, 100u8];
    @local[..]
}
machine build_entry() {
    let bytes: [u8; 2] = [31u8, 47u8];
    let borrowed: @[u8] = view(@bytes);
}
"#;
    let Ok(RouteVerdict::Rejected { violations, .. }) = judge_build(source) else {
        panic!("expected rejection for returning a view of local bytes");
    };
    assert!(violations.iter().any(|violation| {
        violation
            .statement
            .contains("Storage for `local` does not outlive the call")
    }));
    assert_eq!(
        verdict(&source.replace("@local[..]", "@input[..]")),
        "accepted"
    );
}

/// Returning the carrier keeps both possible input loans. At execution the
/// write follows the chosen one, as for a selection inside the caller.
#[test]
fn a_returned_reference_can_borrow_either_of_two_inputs() {
    let returned = run(&format!(
        r#"{CELLS}{SELECTED}
machine journey(left: @mutable Cell, right: @mutable Cell, first: bool) {{
    mutable carrier: Carrier = selected(left, right, first);
    carrier.cell.value = 73;
}}
{ENTRY}"#
    ));
    assert_eq!(
        returned,
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let joined = run(&format!(
        r#"{CELLS}
machine journey(left: @mutable Cell, right: @mutable Cell, first: bool) {{
    mutable carrier: Carrier = match first {{
        true -> Carrier {{ cell: left }},
        false -> Carrier {{ cell: right }}
    }};
    carrier.cell.value = 73;
}}
{ENTRY}"#
    ));
    assert_eq!(
        joined,
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
}

#[test]
fn neither_candidate_can_be_written_behind_its_live_returned_borrow() {
    for competing in ["left", "right"] {
        let source = format!(
            r#"{CELLS}{SELECTED}
machine journey(left: @mutable Cell, right: @mutable Cell, first: bool) {{
    mutable carrier: Carrier = selected(left, right, first);
    {competing}.value = 19;
    carrier.cell.value = 73;
}}
{ENTRY}"#
        );
        let refused = run(&source).expect_err("both possible lenders must stay borrowed");
        assert!(refused.contains("ChangeWhileBorrowed"), "{refused}");
    }
}

#[test]
fn sum_store_changes_only_the_element_selected_by_a_returned_loan() {
    let text = r#"
data Tag [copy] { case Empty; case Present; }
data Room { value: Tag; }
data Level { rooms: [Room; 2]; }

machine select(level: @mutable Level, second: bool) -> @mutable Room {
    let rooms: @mutable [Room] = @mutable level.rooms[..];
    transition second { true -> @mutable rooms[1], false -> @mutable rooms[0] }
}
machine change(level: @mutable Level, second: bool) {
    let room: @mutable Room = select(level, second);
    room.value = Tag::Present;
}
machine entry() crashes? Trap {
    mutable level: Level;
    change(@mutable level, true);
    let preserved: bool = level.rooms[0].value == Tag::Empty;
    let changed: bool = level.rooms[1].value == Tag::Present;
    transition preserved && changed { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_eq!(
        run(text),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
    let conflict = text
        .replace(
            "    change(@mutable level, true);",
            "    let held: @Room = @level.rooms[1];\n    change(@mutable level, true);",
        )
        .replace(
            "let changed: bool = level.rooms[1].value",
            "let changed: bool = held.value",
        );
    let refused = run(&conflict).unwrap_err();
    assert!(refused.contains("ChangeWhileBorrowed"), "{refused}");
}

#[test]
fn a_returned_case_keeps_its_payloads_input_lifetime() {
    let source = r#"
data Found<'a> { bytes: @'a [u8]; }
data Maybe<T> { case Present(value: T); case Missing; }
machine relay<'a, 'b>(first: Maybe<Found<'a>>, second: Maybe<Found<'b>>) -> Maybe<Found<'a>> {
    first
}
machine build_entry() {}
"#;
    assert_eq!(verdict(source), "accepted");
    let wrong = source.replace("    first\n", "    second\n");
    assert!(verdict(&wrong).contains("another lifetime of the machine than its result names"));
}

#[test]
fn choosing_a_nested_shared_borrow_keeps_both_lenders_until_the_last_read() {
    let source = r#"
data Inner<'s> { word: @'s u16; }
data Outer<'s> { inner: @'s Inner<'s>; }
machine choose<'s>(first: bool, left: @'s Outer<'s>, right: @'s Outer<'s>) -> @'s Outer<'s> {
    transition first { true -> left, false -> right }
}
machine read(outer: @Outer) -> u16 {
    let word: @u16 = outer.inner.word;
    $word
}
machine exercise(flag: bool, expected: u16) crashes? Trap {
    let a: u16 = 3;
    let b: u16 = 9;
    let first: Inner = Inner { word: @a };
    let second: Inner = Inner { word: @b };
    mutable left: Outer = Outer { inner: @first };
    mutable right: Outer = Outer { inner: @second };
    let selected: @Outer = choose(flag, @left, @right);
    let observed: u16 = read(selected);
    transition observed == expected { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine entry() crashes? Trap {
    exercise(true, 3u16);
    exercise(false, 9u16);
}
"#;
    let complete = Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
        terminal_interpreter::TerminalExecutionResult::Unit,
    ));
    assert_eq!(run(source), complete);
    // A call with a known guard can select its one lender before the next read.
    let known = source
        .replace("choose(flag,", "choose(false,")
        .replace("exercise(true, 3u16);", "exercise(true, 9u16);");
    assert_eq!(run(&known), complete);
    let write_other = known.replace(
        "let observed: u16",
        "left.inner = @second; let observed: u16",
    );
    assert_eq!(run(&write_other), complete);
    for owner in ["left", "right"] {
        let write = format!("{owner}.inner = @first;");
        let read = "let observed: u16 = read(selected);";
        let before = source.replace(read, &format!("{write} {read}"));
        let error = run(&before).expect_err("both potential lenders must stay borrowed");
        assert!(error.contains("ChangeWhileBorrowed"), "{error}");
        let after = source.replace(read, &format!("{read} {write}"));
        assert_eq!(run(&after), complete);
    }
}
