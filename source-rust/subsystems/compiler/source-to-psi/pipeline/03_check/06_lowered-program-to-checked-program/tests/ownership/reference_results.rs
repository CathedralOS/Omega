//! Stage 05 must say which input a returned reference comes from, through
//! which path, and release each reference a dying record still holds. The
//! lowered-form checker relies on that origin when it judges what the
//! caller's loan covers. These tests lower programs whose twins return or
//! keep the same-typed sibling, assert the origin stage 05 published, and
//! change only that origin in the lowered program.
//!
//! The spec rules: "Source and result claims keep their provenance through
//! calls, terminal transfers, wrappers, and generic substitutions"
//! (`wiki/spec/language/ownership.md`, "Paths and control flow"); checking
//! "checks the result mapping against the returned carrier", and
//! "`ReleaseReference` names an owned carrier root and its exact finite
//! field/fixed-index path ... It neither crosses a reference nor disposes
//! the referent" (`wiki/spec/terminal-psi/structural_access.md`).

#[path = "../support/source_handoff.rs"]
mod program;

use program::{Program, operation_mut, the_operation};
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::{
    OperationKind, ReferenceOriginProjection, StructuralAccess, StructuralPathSegment,
    StructuralReferenceOrigin, TerminalMachine, TerminalMachineResult,
};

fn formal(machine: &TerminalMachine, position: u32) -> PlaceId {
    machine
        .structural_places
        .iter()
        .find(|place| place.kind == StructuralPlaceKind::Parameter { position })
        .unwrap_or_else(|| panic!("no structural formal at {position}"))
        .id
}

fn steps(program: &Program, path: &[StructuralPathSegment]) -> Vec<String> {
    path.iter()
        .map(|segment| match segment {
            StructuralPathSegment::Field(field) => program
                .elaboration()
                .module
                .identities
                .text(*field)
                .unwrap()
                .to_owned(),
            StructuralPathSegment::Referent => "*".to_owned(),
            other => format!("{other:?}"),
        })
        .collect()
}

/// The one origin `machine` publishes for its returned reference: the
/// formal, the path from it and the access.
fn returned_origin(
    program: &Program,
    machine: &TerminalMachine,
) -> (PlaceId, Vec<String>, StructuralAccess) {
    let TerminalMachineResult::Structural(result) = &machine.contract.result else {
        panic!(
            "the machine returns a reference: {:?}",
            machine.contract.result
        )
    };
    let [returned] = result.reference_sources.as_slice() else {
        panic!("one returned reference: {:?}", result.reference_sources)
    };
    let [StructuralReferenceOrigin::Parameter(origin)] = returned.sources.as_slice() else {
        panic!("one input origin: {:?}", returned.sources)
    };
    let path: Vec<_> = origin
        .path
        .iter()
        .map(|projection| match projection {
            ReferenceOriginProjection::Exact(segment) => segment.clone(),
            other => panic!("an exact path: {other:?}"),
        })
        .collect();
    (origin.place, steps(program, &path), origin.access)
}

const CELL: &str = "data Cell { value: u8; }";

/// The checker recomputes a returned reference's origin from the borrow
/// the body returns and refuses a published origin that differs.
const REFERENCE_ORIGIN: &str = "reference result origins do not match its actual returned backing";

/// Each reference a record holds must be released or moved by name where
/// the record dies.
const DEAD_REFERENCE: &str = "a dead stored reference has no explicit last-use disposition";

/// A formed view must match the loan row stage 05 recorded for it.
const LOAN_ROW: &str = "reference formation has no exact Loan occurrence row";

/// `@a.value` borrows that field of formal `a` and the result publishes it
/// as its origin; the twin `@b.value` names `b`. Publishing `b` as the
/// origin of a result that borrows `a` is refused.
#[test]
fn a_returned_borrow_names_the_formal_and_field_it_borrows() {
    let mut lowered = Vec::new();
    for (position, name) in [(0, "a"), (1, "b")] {
        let program = Program::of(&format!(
            "{CELL} machine select<'r>(a: @'r Cell, b: @'r Cell) -> @'r u8 {{ @{name}.value }}"
        ));
        let select = program.machine("select");
        let borrow = the_operation(select, |kind| {
            matches!(kind, OperationKind::EstablishReference { .. })
        });
        let OperationKind::EstablishReference { source, .. } = &borrow.kind else {
            unreachable!()
        };
        assert_eq!(
            (source.place, steps(&program, &source.path), source.access),
            (
                formal(select, position),
                vec!["value".to_owned()],
                StructuralAccess::SharedBorrow
            )
        );
        assert_eq!(
            returned_origin(&program, select),
            (
                formal(select, position),
                vec!["value".to_owned()],
                StructuralAccess::SharedBorrow
            )
        );
        program.judged(|_| {}).accepted();
        lowered.push(program);
    }
    let b = formal(lowered[0].machine("select"), 1);
    let refusal = lowered[0]
        .judged_in("select", |machine| {
            let TerminalMachineResult::Structural(result) = &mut machine.contract.result else {
                unreachable!()
            };
            let StructuralReferenceOrigin::Parameter(origin) =
                &mut result.reference_sources[0].sources[0]
            else {
                unreachable!()
            };
            origin.place = b;
        })
        .refused();
    assert!(refusal.detail.contains(REFERENCE_ORIGIN), "{refusal:?}");
}

const NODE: &str = "data Leaf { v: u8; } \
    data Node<'a> { next: @'a mutable Leaf; other: @'a mutable Leaf; }";

/// Returning `x.next` from an owned `Node` moves the stored exclusive
/// reference out of that field, releases the sibling `other`, and the
/// result names `x.next`'s referent as its origin. The twin `x.other`
/// swaps the moved and the released field.
#[test]
fn returning_a_stored_exclusive_reference_moves_it_and_releases_the_sibling() {
    for (returned, released) in [("next", "other"), ("other", "next")] {
        let program = Program::of(&format!(
            "{NODE} machine read<'a>(x: Node<'a>) -> @'a mutable Leaf {{ x.{returned} }}"
        ));
        let read = program.machine("read");
        let x = formal(read, 0);
        let moved = the_operation(read, |kind| {
            matches!(kind, OperationKind::MoveStructuralValue { .. })
        });
        let OperationKind::MoveStructuralValue { source } = &moved.kind else {
            unreachable!()
        };
        assert_eq!(
            (source.place, steps(&program, &source.path)),
            (x, vec![returned.to_owned()])
        );
        let release = the_operation(read, |kind| {
            matches!(kind, OperationKind::ReleaseReference { .. })
        });
        let OperationKind::ReleaseReference { source, path } = &release.kind else {
            unreachable!()
        };
        assert_eq!(
            (*source, steps(&program, path)),
            (x, vec![released.to_owned()])
        );
        assert_eq!(
            returned_origin(&program, read),
            (
                x,
                vec![returned.to_owned(), "*".to_owned()],
                StructuralAccess::MutableBorrow
            )
        );
        program.judged(|_| {}).accepted();

        // The lowered machine releases the field it returned instead.
        let (id, moved_path) = (release.id, source_path(&moved.kind));
        let refusal = program
            .judged_in("read", |machine| {
                let OperationKind::ReleaseReference { path, .. } =
                    &mut operation_mut(machine, id).kind
                else {
                    unreachable!()
                };
                *path = moved_path.clone();
            })
            .refused();
        assert!(refusal.detail.contains(DEAD_REFERENCE), "{refusal:?}");
    }
}

fn source_path(kind: &OperationKind) -> Vec<StructuralPathSegment> {
    let OperationKind::MoveStructuralValue { source } = kind else {
        unreachable!()
    };
    source.path.clone()
}

/// An owned record that dies holding two references releases each one at
/// its own field, whether the reference is exclusive or shared, and runs no
/// cleanup of the referents. Leaving one release out is refused.
#[test]
fn a_dying_record_releases_each_reference_it_holds() {
    for first in ["@'a mutable Token", "@'a Token"] {
        let program = Program::of(&format!(
            "data Token {{ v: u8; }} data Holder<'a> {{ r: {first}; s: @'a Token; }} \
             machine finish<'a>(h: Holder<'a>) {{}}"
        ));
        let finish = program.machine("finish");
        let h = formal(finish, 0);
        let released: Vec<_> = finish
            .operations()
            .filter_map(|operation| match &operation.kind {
                OperationKind::ReleaseReference { source, path } => {
                    Some((operation.id, *source, steps(&program, path)))
                }
                _ => None,
            })
            .collect();
        assert_eq!(
            released
                .iter()
                .map(|(_, place, path)| (*place, path.clone()))
                .collect::<Vec<_>>(),
            [(h, vec!["r".to_owned()]), (h, vec!["s".to_owned()])],
            "{first}"
        );
        program.judged(|_| {}).accepted();

        let dropped = released[0].0;
        let refusal = program
            .judged_in("finish", |machine| {
                for block in &mut machine.blocks {
                    block.operations.retain(|operation| operation.id != dropped);
                }
            })
            .refused();
        assert!(refusal.detail.contains(DEAD_REFERENCE), "{refusal:?}");
    }
}

/// The same declared member can have different storage coordinates in Link<File>
/// and Link<S>. The destination releases each of its own members, including when
/// the Link is stored inside an array.
#[test]
fn a_package_releases_each_borrow_in_its_nominal_fields() {
    for (fields, stored, argument, expected) in [
        (
            "first: @'a T; second: @'a T;",
            "Link<'a, S>",
            "Link<'a, File>",
            ["link.first", "link.second"],
        ),
        (
            "target: @'a T;",
            "[Link<'a, S>; 2]",
            "[Link<'a, File>; 2]",
            ["link.FixedIndex(0).target", "link.FixedIndex(1).target"],
        ),
    ] {
        let program = Program::of(&format!(
            "data File {{ n: u8; }}
             data Link<'a, T> {{ {fields} }}
             data Reader<'a, some S> {{ link: {stored}; tag: u8; }}
             machine inspect<'a>(input: {argument}) -> u8 {{
                 let p: Reader<'a> = Reader {{ link: input, tag: 42u8 }};
                 p.tag
             }}"
        ));
        let releases: Vec<_> = program
            .machine("inspect")
            .operations()
            .filter_map(|op| {
                let OperationKind::ReleaseReference { path, .. } = &op.kind else {
                    return None;
                };
                let name = steps(&program, path).join(".");
                name.starts_with("link.").then_some((op.id, path, name))
            })
            .collect();
        let [(_, first, left), (id, _, right)] = releases.as_slice() else {
            panic!("expected two nested releases: {releases:?}")
        };
        let mut paths = [left.as_str(), right.as_str()];
        paths.sort();
        assert_eq!(paths, expected);
        program.judged(|_| {}).accepted();

        // Redirect one release to its already released sibling.
        let refusal = program
            .judged_in("inspect", |machine| {
                let OperationKind::ReleaseReference { path, .. } =
                    &mut operation_mut(machine, *id).kind
                else {
                    unreachable!()
                };
                path.clone_from(first);
            })
            .refused();
        assert!(refusal.detail.contains(DEAD_REFERENCE), "{refusal:?}");
    }
}

/// `let chosen = left;` on `left: @mutable [u32]` forms a new exclusive
/// view of `left` for the local, and `chosen.length` measures the local;
/// the twin `let chosen = right;` forms it from `right`. Forming the
/// local's view from the other formal is refused.
#[test]
fn a_local_exclusive_view_is_formed_from_the_formal_it_names() {
    for (position, name) in [(0, "left"), (1, "right")] {
        let program = Program::of(&format!(
            "machine pick(left: @mutable [u32], right: @mutable [u32]) -> u64 \
             {{ let chosen: @mutable [u32] = {name}; chosen.length }}"
        ));
        let pick = program.machine("pick");
        let view = the_operation(pick, |kind| {
            matches!(kind, OperationKind::EstablishMutableElementView { .. })
        });
        let OperationKind::EstablishMutableElementView { source, .. } = &view.kind else {
            unreachable!()
        };
        assert_eq!(
            (source.place, source.access),
            (formal(pick, position), StructuralAccess::MutableBorrow)
        );
        program.judged(|_| {}).accepted();

        let other = formal(pick, 1 - position);
        let id = view.id;
        let refusal = program
            .judged_in("pick", |machine| {
                let OperationKind::EstablishMutableElementView { source, .. } =
                    &mut operation_mut(machine, id).kind
                else {
                    unreachable!()
                };
                source.place = other;
            })
            .refused();
        assert!(refusal.detail.contains(LOAN_ROW), "{refusal:?}");
    }
}

/// A mutable slice selected by a match keeps the loan of the input that
/// supplied it. Redirecting the reborrow to the other input must fail even
/// when both inputs have the same type and lifetime.
#[test]
fn a_join_rejects_a_reborrow_changed_to_the_other_input() {
    let program = Program::of(
        "machine pick<'a>(flag: bool, left: @'a mutable [u32], right: @'a mutable [u32]) \
         -> u64 { let chosen: @'a mutable [u32] = match flag { true -> left, false -> right, }; \
         chosen.length }",
    );
    program.judged(|_| {}).accepted();
    let pick = program.machine("pick");
    for position in [0, 1] {
        let input = formal(pick, position);
        let other = formal(pick, 1 - position);
        let view = the_operation(pick, |kind| {
            matches!(kind, OperationKind::EstablishMutableElementView { source, .. }
                if source.place == input)
        });
        let refusal = program
            .judged_in("pick", |machine| {
                let OperationKind::EstablishMutableElementView { source, .. } =
                    &mut operation_mut(machine, view.id).kind
                else {
                    unreachable!()
                };
                source.place = other;
            })
            .refused();
        assert!(refusal.detail.contains(LOAN_ROW), "{refusal:?}");
    }
}

#[test]
fn a_reference_returned_through_a_type_parameter_keeps_its_original_loan() {
    let source = r"
data File { byte: u8; }
machine borrow<'a, T>(state: @'a T) -> @'a T { state }
machine main() crashes? Trap {
    mutable file: File = File { byte: 17u8 };
    mutable other: File = File { byte: 3u8 };
    let state: @File = borrow(@file);
    other.byte = 23u8;
    transition state.byte == 17u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}";

    Program::of(source).judged(|_| {}).accepted();
    let overlapping = source.replace("other.byte = 23u8", "file.byte = 23u8");
    let rejection = Program::of(&overlapping).judged(|_| {}).rejected();
    assert!(!rejection.conflicts.is_empty());
}

#[test]
fn a_returned_borrow_of_a_record_preserves_its_field_loan() {
    let source = r"
data File { byte: u8; }
data Socket<'a> { file: @'a File; }
machine pass<'outer, 'inside>(socket: @'outer Socket<'inside>) -> @'outer Socket<'inside> { socket }
machine main() crashes? Trap {
    mutable other: File = File { byte: 8u8 };
    mutable file: File = File { byte: 17u8 };
    mutable socket: Socket = Socket { file: @file };
    let r: @Socket = pass(@socket);
    other.byte = 7u8;
    transition r.file.byte == 17u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}";
    Program::of(source).judged(|_| {}).accepted();
    let overlapping = source.replace("other.byte = 7u8", "file.byte = 7u8");
    assert!(
        !Program::of(&overlapping)
            .judged(|_| {})
            .rejected()
            .conflicts
            .is_empty()
    );
}

#[test]
fn a_slice_of_an_indexed_field_keeps_the_returned_row_borrowed() {
    let source = r#"
        data Label { bytes: [u8; 8]; length: u64; }
        data Row { labels: [Label; 2]; }
        data Table { rows: [Row; 2]; }
        machine row_at(table: @Table, row: u64) -> @Row {
            transition row < 2 {
                true -> @table.rows[row],
                false -> @table.rows[0]
            }
        }
        machine label_text(label: @Label) -> @[u8] {
            transition label.length <= 8 {
                true -> @label.bytes[0..label.length],
                false -> @label.bytes[0..0]
            }
        }
        machine first(bytes: @[u8]) -> u8 {
            transition bytes.length > 0 {
                true -> bytes[0],
                false -> 0
            }
        }
        machine read_cell(table: @mutable Table, row: u64, column: u64) -> u8 {
            let selected: @Row = row_at(table, row);
            transition column < 2 {
                true -> {
                    let text: @[u8] = label_text(@selected.labels[column]);
                    first(text)
                },
                false -> 0
            }
        }
        machine main() {
            mutable table: Table;
            _ = read_cell(@mutable table, 1, 1);
        }
    "#;
    Program::of(source).judged(|_| {}).accepted();

    let overlapping = source.replace(
        "first(text)",
        "table.rows[0].labels[0].bytes[0] = 42; first(text)",
    );
    match Program::of(&overlapping).judged(|_| {}) {
        program::Verdict::Refused(refusal) => assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Conflict
        ),
        program::Verdict::Rejected(rejection) => assert!(!rejection.conflicts.is_empty()),
        other => panic!("expected the selected bytes to remain borrowed, got {other:?}"),
    }
}

#[test]
fn an_indexed_borrow_only_holds_the_owner_through_its_last_use() {
    let source = r#"
        data Item { value: i32; }
        machine clear_one(cell: @mutable Item) { cell.value = 1; }
        machine main() crashes? Trap {
            mutable items: [Item; 2] = [Item { value: 0 }, Item { value: 0 }];
            let view: @mutable [Item] = @mutable items[..];
            clear_one(@mutable view[0]);
            clear_one(@mutable items[0]);
        }
    "#;
    Program::of(source).judged(|_| {}).accepted();

    let retained = source.replace(
        "clear_one(@mutable items[0]);",
        "clear_one(@mutable items[0]); clear_one(@mutable view[0]);",
    );
    match Program::of(&retained).judged(|_| {}) {
        program::Verdict::Refused(refusal) => assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Conflict
        ),
        program::Verdict::Rejected(rejection) => assert!(!rejection.conflicts.is_empty()),
        other => panic!("expected overlapping exclusive loans, got {other:?}"),
    }
}

#[test]
fn a_reference_in_a_generic_case_keeps_its_input_loan() {
    let mutable = "data Cell { value: u32; } data Wrapped<T> { case Ready(value: T); case Empty; }
        machine keep<'a, 'b>(first: @'a mutable Cell, second: @'b mutable Cell) -> Wrapped<@'a mutable Cell> {
            Wrapped::Ready { value: first }
        }";
    for (source, access) in [
        (mutable.to_owned(), StructuralAccess::MutableBorrow),
        (
            mutable.replace("mutable Cell", "Cell"),
            StructuralAccess::SharedBorrow,
        ),
    ] {
        let program = Program::of(&source);
        program.judged(|_| {}).accepted();
        let keep = program.machine("keep");
        let (place, _, published_access) = returned_origin(&program, keep);
        assert_eq!(place, formal(keep, 0));
        assert_eq!(published_access, access);

        let other = formal(keep, 1);
        let refusal = program
            .judged_in("keep", |machine| {
                let TerminalMachineResult::Structural(result) = &mut machine.contract.result else {
                    unreachable!()
                };
                let StructuralReferenceOrigin::Parameter(origin) =
                    &mut result.reference_sources[0].sources[0]
                else {
                    unreachable!()
                };
                origin.place = other;
            })
            .refused();
        assert!(refusal.detail.contains(REFERENCE_ORIGIN), "{refusal:?}");

        let wrong = source.replace("value: first", "value: second");
        let refusal = Program::try_of(&[("product/main.omg", &wrong)])
            .err()
            .expect("unrelated input lifetime");
        assert!(refusal.message.contains("another lifetime"), "{refusal:?}");
    }
}

#[test]
fn forwarding_an_applied_sum_preserves_its_occurrence_lifetime() {
    let source = "data Cell { value: u32; } data Wrapped<T> { case Ready(value: T); case Empty; }
        machine forward<'a, 'b>(left: Wrapped<@'a mutable Cell>, right: Wrapped<@'b mutable Cell>)
            -> Wrapped<@'a mutable Cell> { left }";
    Program::of(source).judged(|_| {}).accepted();
    let wrong = source.replace("{ left }", "{ right }");
    let refusal = Program::try_of(&[("product/main.omg", &wrong)])
        .err()
        .expect("different occurrence lifetime");
    assert!(refusal.message.contains("another lifetime"), "{refusal:?}");
}

#[test]
fn a_returned_mutable_reference_keeps_the_input_selected_by_the_callee() {
    let source = "machine choose<'storage>(left: @'storage mutable u64, right: @'storage mutable u64, pick: bool) -> @'storage mutable u64 {
        transition pick { true -> left, false -> right }
    }
    machine overwrite(slot: @mutable u64) { $slot = 9; }
    machine read(flag: bool) -> u8 {
        mutable left: u64 = 0;
        mutable right: u64 = 1;
        let bytes: [u8; 4] = [4, 7, 8, 9];
        overwrite(choose(@mutable left, @mutable right, true));
        bytes[right]
    }";
    Program::of(source).judged(|_| {}).accepted();

    for other in [
        source.replace("@mutable right, true)", "@mutable right, false)"),
        source.replace("@mutable right, true)", "@mutable right, flag)"),
        source.replace(
            "true -> left, false -> right",
            "true -> right, false -> left",
        ),
    ] {
        let rejection = Program::of(&other).judged(|_| {}).rejected();
        assert!(!rejection.unproved.is_empty(), "{rejection:?}");
    }
}

#[test]
fn reference_in_alternative_payloads_retains_its_input_after_a_call() {
    let source = r#"data Ticket<'input> { anchor: @'input u8; }
data Outcome<'input> {
    case Held(ticket: Ticket<'input>);
    case Released(ticket: Ticket<'input>);
}
machine partition<'input>(ready: bool, ticket: Ticket<'input>) -> Outcome<'input> {
    match ready {
        false -> Outcome::Held { ticket: move ticket },
        true -> Outcome::Released { ticket: move ticket }
    }
}
machine take<'input>(ready: bool, incoming: Ticket<'input>, other: Ticket<'input>) -> Ticket<'input> {
    match partition(ready, move incoming) {
        Outcome::Held { ticket } -> move ticket,
        Outcome::Released { ticket } -> move ticket
    }
}"#;
    let program = Program::of(source);
    program.judged(|_| {}).accepted();
    let take = program.machine("take");
    let (input, path, access) = returned_origin(&program, take);
    assert_eq!(input, formal(take, 0));
    assert_eq!(path, ["anchor", "*"]);
    assert_eq!(access, StructuralAccess::SharedBorrow);

    let other = formal(take, 1);
    let refused = program
        .judged_in("take", |machine| {
            let TerminalMachineResult::Structural(result) = &mut machine.contract.result else {
                unreachable!()
            };
            let StructuralReferenceOrigin::Parameter(origin) =
                &mut result.reference_sources[0].sources[0]
            else {
                unreachable!()
            };
            origin.place = other;
        })
        .refused();
    assert!(refused.detail.contains(REFERENCE_ORIGIN), "{refused:?}");
}

/// Ending a retained mutable loan (such as consuming `Pending<'source>` in a
/// foreign completion call) invalidates pre-completion scalar facts about the
/// borrowed field, while preserving facts on a sibling field and on a retained
/// shared loan.
#[test]
fn retained_mutable_loan_invalidates_only_its_borrowed_field_on_completion() {
    let program = |assertion: &str| {
        format!(
            r#"data Buffer {{ value: u64; }}
data Pair {{ first: Buffer; second: Buffer; }}
data Pending<'source> [linear] {{ slot: u64; }}

boundary trait Writer {{
    machine register<'source>(buffer: @'source mutable Buffer) -> Pending<'source>
    reaches none
    ensures buffer.value == 41;
    machine complete<'source>(pending: Pending<'source>) reaches none;
}}

boundary trait Reader {{
    machine register<'source>(buffer: @'source Buffer) -> Pending<'source> reaches none;
    machine complete<'source>(pending: Pending<'source>) reaches none;
}}

machine require41(value: u64) requires value == 41 {{}}
machine require99(value: u64) requires value == 99 {{}}

machine exercise() reaches Writer, Reader {{
    mutable pair: Pair = Pair {{
        first: Buffer {{ value: 37 }},
        second: Buffer {{ value: 99 }}
    }};
    let mut_pending: Pending = Writer::register(@mutable pair.first);
    let shared_pending: Pending = Reader::register(@pair.second);
    Writer::complete(mut_pending);
    Reader::complete(shared_pending);
    {assertion}
}}"#
        )
    };

    // Positive: the sibling field behind the retained shared loan keeps its
    // pre-registration value fact after both registrations complete.
    Program::of(&program("require99(pair.second.value);"))
        .judged(|_| {})
        .accepted();

    // Negative twin: the field behind the retained mutable loan cannot reuse
    // `Writer::register`'s `buffer.value == 41` fact after `Writer::complete`.
    let rejection = Program::of(&program("require41(pair.first.value);"))
        .judged(|_| {})
        .rejected();
    assert!(
        rejection
            .unproved
            .iter()
            .any(|reason| reason.contains("CallRequirement")),
        "expected stale mutable-loan CallRequirement refusal, got: {rejection:?}"
    );
}

#[test]
fn parent_slice_backing_an_affine_array_container_releases_after_branch_discard() {
    let source = r#"
data Segment<'input> {
    case Missing;
    case Bytes(values: @'input [u8]);
}
machine use_seg(s: @[Segment; 1]) -> bool { true }
machine main() {
    mutable storage: [u8; 7] = [99, 1, 2, 3, 4, 5, 77];
    let segs: [Segment; 1] = [Segment::Bytes { values: @storage[1..3] }];
    let flag: bool = use_seg(@segs);
    transition flag {
        true -> done_true(),
        false -> done_false()
    }
    machine done_true() {}
    machine done_false() {}
}
"#;
    let program = Program::of(source);
    program.judged(|_| {}).accepted();

    // Negative twin 1: dropping the follow-up ReleaseReference installed after
    // branch-edge DiscardRoot leaves a dead stored parent slice without
    // explicit disposition.
    let refusal = program
        .judged_in("main", |machine| {
            let mut removed = false;
            for block in &mut machine.blocks {
                if block.id != machine.entry
                    && let Some(pos) = block
                        .operations
                        .iter()
                        .position(|op| matches!(op.kind, OperationKind::ReleaseReference { .. }))
                {
                    block.operations.remove(pos);
                    removed = true;
                    break;
                }
            }
            assert!(
                removed,
                "expected a follow-up ReleaseReference in a branch successor block"
            );
        })
        .refused();
    assert!(refusal.detail.contains(DEAD_REFERENCE), "{refusal:?}");

    // Negative twin 2: mutating an element inside `@storage[1..3]` while `segs`
    // still borrows it through the subslice is rejected as a loan conflict.
    let conflict = source.replace(
        "let flag: bool = use_seg(@segs);",
        "storage[1] = 1; let flag: bool = use_seg(@segs);",
    );
    match Program::of(&conflict).judged(|_| {}) {
        program::Verdict::Refused(refusal) => assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Conflict
        ),
        program::Verdict::Rejected(rejection) => assert!(!rejection.conflicts.is_empty()),
        other => panic!("expected overlapping loan conflict, got {other:?}"),
    }
}
