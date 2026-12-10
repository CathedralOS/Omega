// Low-level receiver tests also judge independently produced or previously
// saved bodies. Some hand-built bodies here overwrite an incoming slot. A
// source program expresses the same calculation by updating a separate local.
//
//     machine step(input: u32) -> u32 requires input <= 10 {
//         mutable x: u32 = input; x = x + 1; x + 1
//     }
//
// An entry fact describes the original scalar or field. After a write,
// later reads and proofs must use the value that the slot now holds.

use crate::tests::references::{
    Lending, accepted, field, invoke, lend, lower_lending, named, pair, pair_of, store, unit,
};
use crate::tests::*;
use language_core::ReferenceAccess;
use semantic_vocabulary::CanonicalStructuralPathSegment;

/// The largest addend that keeps `value + addend` inside `u32` when
/// `value <= limit`.
fn headroom(limit: u128) -> Expression {
    unsigned(u128::from(u32::MAX) - limit)
}

fn route_accepts(machines: Vec<Machine>) {
    match judge(lower(machines)).unwrap() {
        RouteVerdict::Accepted(_) => {}
        verdict => panic!("the program must be accepted: {verdict:?}"),
    }
}

/// How many obligations of a program the route must reject are unproved,
/// each of which must be an operation's safety.
pub(in crate::tests) fn unsafe_operations(verdict: RouteVerdict) -> usize {
    match verdict {
        RouteVerdict::Rejected {
            unproved,
            unestablished,
            conflicts,
            ..
        } if unestablished.is_empty() && conflicts.is_empty() => {
            assert!(
                unproved
                    .iter()
                    .all(|entry| matches!(entry.kind, ObligationKind::OperationSafety { .. })),
                "{unproved:?}"
            );
            unproved.len()
        }
        verdict => panic!("the program must be rejected for an operation: {verdict:?}"),
    }
}

#[test]
fn an_assigned_scalar_formal_is_judged_by_the_value_it_was_assigned() {
    // For an incoming slot bounded by 10, the body computes `x = x + 1`:
    // the second add reads the assigned value, which is at most 11.
    let step = |addend: Expression| Machine {
        requires: vec![at_most(1, 10)],
        ..machine(
            vec![u32_type()],
            vec![
                Statement::Bind {
                    slot: 0,
                    value: strict(Strict::Add, slot(0, u32_type()), unsigned(1)),
                },
                returns(strict(Strict::Add, slot(0, u32_type()), addend)),
            ],
        )
    };
    let (elaboration, result) = run(vec![step(headroom(11))]);
    let safeties = verdicts(&elaboration, &result, 1, safety);
    assert_eq!(safeties.len(), 2);
    for (obligation, verdict) in safeties {
        assert_kernel_checked(&elaboration, 1, obligation, proof_evidence(verdict));
    }
    // The entry bound is no longer the formal's: the addend that fits a
    // value of at most 10 does not fit the assigned one.
    assert_eq!(
        unsafe_operations(judge(lower(vec![step(headroom(10))])).unwrap()),
        1
    );
}

#[test]
fn an_entry_fact_does_not_follow_a_scalar_formal_through_an_assignment() {
    // After the slot initially bounded by 10 receives `y`,
    // `x <= 10` was true of the argument, and `x` now holds `y`. Without
    // the assignment the same add is safe.
    let body = |assigned: bool| {
        let mut statements = Vec::new();
        if assigned {
            statements.push(Statement::Bind {
                slot: 0,
                value: slot(1, u32_type()),
            });
        }
        statements.push(returns(strict(
            Strict::Add,
            slot(0, u32_type()),
            headroom(10),
        )));
        Machine {
            requires: vec![at_most(1, 10)],
            ..machine(vec![u32_type(), u32_type()], statements)
        }
    };
    route_accepts(vec![body(false)]);
    assert_eq!(
        unsafe_operations(judge(lower(vec![body(true)])).unwrap()),
        1
    );
}

#[test]
fn an_assigned_local_fixed_by_a_closed_term_meets_a_callee_bound() {
    // `main() { mutable total = 20; total = total + 11;
    //            let product = scaled(total); check(product) }`
    // with `scaled(value: u32) requires value <= 1000 { value * 3 }` and
    // `check(value: u32) requires value <= <limit>`. The caller knows the
    // product from `scaled`'s result guarantee, `product == total * 3`, and
    // transport rewrites it into the closed term `(20 + 11) * 3`, whose
    // value 93 is the bound the requirement is proved through. The kernel
    // chains order steps through an exactly equal middle, so the proof must
    // reach the literal 93 itself, not stop at the closed term.
    let main = || Machine {
        locals: vec![u32_type(), u32_type()],
        ..machine(
            Vec::new(),
            vec![
                Statement::Bind {
                    slot: 0,
                    value: unsigned(20),
                },
                Statement::Bind {
                    slot: 0,
                    value: strict(Strict::Add, slot(0, u32_type()), unsigned(11)),
                },
                Statement::Bind {
                    slot: 1,
                    value: call(2, vec![slot(0, u32_type())]),
                },
                returns(call(3, vec![slot(1, u32_type())])),
            ],
        )
    };
    let ScalarType::Integer(integer) = u32_type() else {
        unreachable!()
    };
    let scaled = || Machine {
        requires: vec![at_most(1, 1000)],
        ensures: vec![Proposition::Equal(
            formal(2, u32_type()),
            ScalarTerm::exact_integer_multiply(
                integer,
                formal(1, u32_type()),
                bound(u32_type(), IntegerValue::Unsigned(3)),
            )
            .unwrap(),
        )],
        ..machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::Multiply,
                slot(0, u32_type()),
                unsigned(3),
            ))],
        )
    };
    let check = |limit| Machine {
        requires: vec![at_most(1, limit)],
        ..machine(vec![u32_type()], vec![returns(slot(0, u32_type()))])
    };
    let (elaboration, result) = run(vec![main(), scaled(), check(93)]);
    let requirements = verdicts(&elaboration, &result, 1, requirement);
    assert_eq!(requirements.len(), 2);
    for (obligation, verdict) in requirements {
        assert_kernel_checked(&elaboration, 1, obligation, proof_evidence(verdict));
    }
    // One below the value the argument holds is not met.
    let (elaboration, result) = run(vec![main(), scaled(), check(92)]);
    let requirements = verdicts(&elaboration, &result, 1, requirement);
    let refused: Vec<_> = requirements
        .iter()
        .filter(|(_, verdict)| verdict.is_err())
        .collect();
    assert_eq!(refused.len(), 1, "only `check`'s bound is unmet");
    assert_unproved(refused[0].1);
}

/// `p.<field> <= 10` at entry, over the first place formal.
fn field_at_most_ten(field: u64) -> Proposition {
    let ScalarType::Integer(integer) = u32_type() else {
        unreachable!()
    };
    Proposition::LessOrEqual(
        ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: id(1),
            path: vec![CanonicalStructuralPathSegment::Field(id(field))],
            scalar_type: integer,
        },
        bound(u32_type(), IntegerValue::Unsigned(10)),
    )
}

/// The incoming pair has one field bounded by 10. Optionally store to `p.a`,
/// then read the selected field and add MAX − 10.
fn stored_then_read(bounded: u64, stored: Option<u128>, read: usize) -> Lending {
    let mut statements = Vec::new();
    if let Some(stored) = stored {
        statements.push(store(0, vec![0], unsigned(stored)));
    }
    statements.push(Statement::discard(strict(
        Strict::Add,
        field(named(0, pair()), read),
        headroom(10),
    )));
    Lending {
        requires: vec![field_at_most_ten(bounded)],
        ..unit(vec![pair()], statements)
    }
}

#[test]
fn a_store_into_a_record_formal_replaces_what_its_field_held_at_entry() {
    // With no store the entry fact bounds the read.
    accepted(vec![stored_then_read(1, None, 0)]);
    // `p.a = 5;` then the read is of 5, which fits.
    accepted(vec![stored_then_read(1, Some(5), 0)]);
    // `p.a = MAX;` then `p.a + (MAX - 10)`: the entry fact `p.a <= 10` is
    // about what the field held before the store and proves nothing now.
    let overwritten = stored_then_read(1, Some(u128::from(u32::MAX)), 0);
    assert_eq!(
        unsafe_operations(judge(lower_lending(vec![overwritten])).unwrap()),
        1
    );
    // The sibling field was not written and keeps its entry fact.
    accepted(vec![stored_then_read(2, Some(u128::from(u32::MAX)), 1)]);
}

#[test]
fn a_store_into_a_record_formal_leaves_the_callers_argument_alone() {
    // `main() { let q = Pair { a: 1, b: 2 }; set(q); q.a + (MAX - 1); }`
    // with a callee that overwrites its own incoming Pair: the call passes a copy, so
    // the caller's field still holds 1.
    let main = Lending {
        locals: vec![pair()],
        ..unit(
            Vec::new(),
            vec![
                Statement::Bind {
                    slot: 0,
                    value: pair_of(1, 2),
                },
                invoke(2, vec![named(0, pair())]),
                Statement::discard(strict(Strict::Add, field(named(0, pair()), 0), headroom(1))),
            ],
        )
    };
    let set = unit(
        vec![pair()],
        vec![store(0, vec![0], unsigned(u128::from(u32::MAX)))],
    );
    accepted(vec![main, set]);
}

#[test]
fn a_formal_lent_exclusively_holds_what_the_callee_left() {
    // The incoming pair has one field bounded by 10. Call `clear` on `p.a`,
    // the formal's storage is the machine's own to lend, the lent field
    // holds whatever `clear` stored, and its sibling is untouched.
    let lending = |bounded: u64, read: usize| Lending {
        requires: vec![field_at_most_ten(bounded)],
        ..unit(
            vec![pair()],
            vec![
                invoke(
                    2,
                    vec![lend(
                        ReferenceAccess::Mutable,
                        field(named(0, pair()), 0),
                        false,
                    )],
                ),
                Statement::discard(strict(
                    Strict::Add,
                    field(named(0, pair()), read),
                    headroom(10),
                )),
            ],
        )
    };
    let clear = || Lending {
        borrowed: vec![(0, ReferenceAccess::Mutable)],
        ..unit(
            vec![u32_type().into()],
            vec![store(0, Vec::new(), unsigned(0))],
        )
    };
    accepted(vec![lending(2, 1), clear()]);
    assert_eq!(
        unsafe_operations(judge(lower_lending(vec![lending(1, 0), clear()])).unwrap()),
        1
    );
}

// A direct borrowed formal holds the caller's root rather than a local value
// binding. Replacing it must change that root; completion alone would miss a
// mistaken local rebind, so the caller traps unless it observes seven.
const BORROWED_REPLACEMENT: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../tests/fixtures/ownership/run/borrowed_root_replacement/main.omg"
));

fn borrowed_replacement_source() -> String {
    BORROWED_REPLACEMENT.replace("machine main()", "machine build_entry()")
}

fn execute_borrowed_replacement(source: &str) {
    let verdict = crate::tests::build_purpose::judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("mutable borrowed storage must receive the replacement: {verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )
        ),
        "the caller must observe its replacement's value seven: {status:?}"
    );
}

#[test]
fn a_whole_borrowed_record_replacement_changes_the_callers_root() {
    execute_borrowed_replacement(&borrowed_replacement_source());
}

#[test]
fn a_scalar_store_requires_dereferencing_the_reference_field() {
    let source = r#"
data Holder<'owner> { slot: @'owner mutable i64; }
machine build_entry() {
    mutable backing: i64 = 17;
    mutable holder: Holder = Holder { slot: @mutable backing };
    mutable replacement: i64 = 19;
    holder.slot = @mutable replacement;
    let value: i64 = 41;
    $holder.slot = value;
}"#;
    let judge = crate::tests::build_purpose::judge_build;
    assert!(matches!(judge(source), Ok(RouteVerdict::Accepted(_))));
    for scalar in ["41", "41i64", "41.0", "value"] {
        let assignment = format!("holder.slot = {scalar};");
        let invalid = source.replace("$holder.slot = value;", &assignment);
        let verdict = judge(&invalid);
        let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
            panic!("a scalar cannot replace a reference: {verdict:?}");
        };
        let violation = violations
            .iter()
            .find(|row| row.statement.contains("requires a reference"))
            .unwrap_or_else(|| panic!("missing reference type error for {scalar}: {violations:?}"));
        let start = invalid.find(&assignment).unwrap() + "holder.slot = ".len();
        assert_eq!(
            violation.site,
            Some(source_text::SourceSpan::new(
                source_text::SourceId(1),
                source_text::Span::new(start, start + scalar.len())
            ))
        );
    }
}

#[test]
fn a_bare_reference_parameter_cannot_replace_its_referent() {
    let source =
        borrowed_replacement_source().replace("$owner = replacement;", "owner = replacement;");
    let verdict = crate::tests::build_purpose::judge_build(&source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
        panic!("a reference parameter cannot be rebound: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one rejection at the bare assignment: {violations:?}");
    };
    assert_eq!(
        violation.statement,
        "this reference binding is immutable. A store through a writable reference uses `$` while reading the body of `replace`"
    );
    let start = source.find("owner = replacement;").unwrap();
    assert_eq!(
        violation.site,
        Some(source_text::SourceSpan::new(
            source_text::SourceId(1),
            source_text::Span::new(start, start + "owner".len())
        ))
    );
}

#[test]
fn a_whole_borrowed_record_replacement_requires_mutable_access() {
    let source = borrowed_replacement_source()
        .replace("owner: @mutable Item", "owner: @Item")
        .replace("replace(@mutable item)", "replace(@item)");
    let verdict = crate::tests::build_purpose::judge_build(&source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
        panic!("shared access cannot replace the caller's root: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one access violation: {violations:?}");
    };
    assert_eq!(
        violation.statement,
        "this place requires mutable source access, and the reference it is reached through grants \
         shared access only: a reference admits no child with access it does not itself hold \
         while reading the body of `replace`"
    );
    let start = source.find("$owner = replacement;").unwrap();
    assert_eq!(
        violation.site,
        Some(source_text::SourceSpan::new(
            source_text::SourceId(1),
            source_text::Span::new(start, start + "$".len())
        ))
    );
}

#[test]
fn a_whole_borrowed_replacement_cannot_discard_a_linear_resident() {
    let source = r#"
data Item [linear] { value: u32; }
machine build_entry(owner: @mutable Item, replacement: Item) {
    $owner = replacement;
}
"#;
    let verdict = crate::tests::build_purpose::judge_build(source).unwrap();
    let RouteVerdict::Rejected { violations, .. } = &verdict else {
        panic!("the replaced linear value still needs a disposition: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected the replacement's custody violation: {violations:?}");
    };
    assert_eq!(
        violation.statement,
        "whole-value replacement cannot implicitly discard a linear value"
    );
    let start = source.find("$owner = replacement;").unwrap();
    assert_eq!(
        violation.site,
        Some(source_text::SourceSpan::new(
            source_text::SourceId(1),
            source_text::Span::new(start, start + "$".len())
        ))
    );
}

#[test]
fn an_uninitialized_linear_local_is_filled_not_replaced() {
    // `mutable receipt: Item;` holds no linear value until the first
    // assignment establishes one, so that assignment discards nothing and the
    // value it stores is passed on by the return.
    let source = r#"
data Item [linear] { value: u32; }
machine build_entry() -> Item {
    mutable receipt: Item;
    receipt = Item { value: 7 };
    receipt
}
"#;
    let verdict = crate::tests::build_purpose::judge_build(source).unwrap();
    let RouteVerdict::Accepted(_) = verdict else {
        panic!("the first assignment fills the vacant home: {verdict:?}");
    };
    // Returning the home before any assignment passes on no value, and a
    // second assignment still has to dispose of the value the first stored.
    for refused in [
        source.replace("    receipt = Item { value: 7 };\n", ""),
        source.replace(
            "    receipt = Item { value: 7 };",
            "    receipt = Item { value: 7 };\n    receipt = Item { value: 8 };",
        ),
    ] {
        assert_ne!(refused, source);
        let verdict = crate::tests::build_purpose::judge_build(&refused);
        assert!(
            !matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "{refused}: {verdict:?}"
        );
    }
}

#[test]
fn a_whole_borrowed_record_replacement_conflicts_with_a_live_child_loan() {
    let source = borrowed_replacement_source()
        .replace(
            "machine consume(item: Item) { }",
            "machine consume(item: Item) { }\nmachine observe(value: @u32) { }",
        )
        .replace(
            "$owner = replacement;",
            "let held: @u32 = @owner.value; observe(held); $owner = replacement;",
        );
    // End the child before replacing the root, then keep the same child
    // alive across that exact store. Both use the same incoming root.
    // This isolates loan judgment/publication; reference formation during
    // execution is independent of the replacement's runtime oracle above.
    let verdict = crate::tests::build_purpose::judge_build(&source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("ending the child permits whole-root replacement: {verdict:?}");
    };
    accepted.publish_invocation().unwrap();
    let conflict = source.replace(
        "observe(held); $owner = replacement;",
        "$owner = replacement; observe(held);",
    );
    let verdict = crate::tests::build_purpose::judge_build(&conflict).unwrap();
    let RouteVerdict::Rejected { conflicts, .. } = verdict else {
        panic!("a live child loan must exclude the whole replacement: {verdict:?}");
    };
    assert!(
        !conflicts.is_empty(),
        "the rejection must retain the conflicting loan"
    );
}

/// A writable local that holds a shared view is a working binding
/// (state_contracts.md, "Contract inputs and working values"): the body may
/// point it at another view of the same lifetime, and the binding still
/// grants only shared access to whichever bytes it names.
#[test]
fn a_writable_local_rebinds_its_shared_view_without_write_access() {
    let source = r#"
machine build_entry<'storage>(original: @'storage [u8], replacement: @'storage [u8]) -> u8
requires original.length == 1 && replacement.length == 1 {
    mutable selected: @'storage [u8] = original;
    selected = replacement;
    selected[0]
}
"#;
    let verdict = crate::tests::build_purpose::judge_build(source).unwrap();
    let RouteVerdict::Accepted(_) = verdict else {
        panic!("a mutable binding may replace the shared view it holds: {verdict:?}");
    };
    let written = source.replace(
        "    selected[0]\n",
        "    selected[0] = 99;\n    selected[0]\n",
    );
    assert_ne!(written, source);
    let verdict = crate::tests::build_purpose::judge_build(&written).unwrap();
    let RouteVerdict::Rejected { violations, .. } = &verdict else {
        panic!("rebinding grants no write access through the view: {verdict:?}");
    };
    let [violation] = &violations[..] else {
        panic!("one access violation: {violations:?}");
    };
    assert!(
        violation.statement.starts_with(
            "this place requires mutable source access, and the reference it is reached \
             through grants shared access only"
        ),
        "{violation:?}"
    );
}

#[test]
fn a_slice_formal_does_not_gain_whole_view_replacement() {
    let source = r#"
machine build_entry<'storage>(view: @'storage mutable [u8]) {
    $view = view;
}
"#;
    let verdict = crate::tests::build_purpose::judge_build(source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
        panic!("a view descriptor is not the borrowed record replacement: {verdict:?}");
    };
    let [violation] = &violations[..] else {
        panic!("one violation: {violations:?}");
    };
    assert_eq!(
        violation.statement,
        "whole assignment through a reference while reading the body of `build_entry`"
    );
}

/// Lending one element at a runtime index through a held `@mutable` array
/// reference lets the callee write that element, never the reference itself.
/// The checker therefore keeps what `parent` points at across the call: the
/// reborrow is accepted, and the loan `parent` holds still excludes a direct
/// write to `cells` until its last use.
#[test]
fn an_indexed_reborrow_through_a_held_reference_keeps_that_reference() {
    let source = r#"
data Cell [copy] { padding: i64; value: i64; }
machine replace(cell: @mutable Cell, value: i64) { cell.value = value; }
machine build_entry(index: u64) -> i64 requires index < 2 {
    mutable cells: [Cell; 2] = [Cell { padding: 11, value: 85 }, Cell { padding: 23, value: 29 }];
    let parent: @mutable [Cell; 2] = @mutable cells;
    replace(@mutable parent[index], 7);
    replace(@mutable parent[index], 8);
    cells[index].value
}
"#;
    let verdict = crate::tests::build_purpose::judge_build(source).unwrap();
    let RouteVerdict::Accepted(_) = verdict else {
        panic!("an element reborrow leaves its parent reference intact: {verdict:?}");
    };
    let conflict = source.replace(
        "    replace(@mutable parent[index], 8);\n",
        "    cells[0].value = 1;\n    replace(@mutable parent[index], 8);\n",
    );
    assert_ne!(conflict, source);
    let verdict = crate::tests::build_purpose::judge_build(&conflict).unwrap();
    let RouteVerdict::Rejected { conflicts, .. } = verdict else {
        panic!("the parent's loan must still exclude a direct write: {verdict:?}");
    };
    assert!(
        !conflicts.is_empty(),
        "the rejection must retain the conflicting loan"
    );
}

/// An assignment captures its destination before it evaluates the value
/// (expressions.md, "Evaluation schedule"), and capturing reads nothing. A
/// record element of a mutable slice may therefore be replaced by another
/// element of the same slice, possibly itself, as a scalar element already
/// may. A value that changes the slice while the destination is captured is
/// still refused.
#[test]
fn an_element_assignment_may_read_its_own_slice_before_the_store() {
    let source = r#"
data Event [copy] { identifier: u32; stamp: u64; }
machine take(events: @mutable [Event], from: u64) -> Event
requires from < events.length
{
    events[from].stamp = 0;
    events[from]
}
machine shift(events: @mutable [Event], to: u64, from: u64)
requires to < events.length && from < events.length
{
    events[to] = events[from];
}
machine build_entry() -> u32 {
    mutable events: [Event; 2] = [Event { identifier: 1, stamp: 2 }, Event { identifier: 3, stamp: 4 }];
    shift(@mutable events[..], 0, 1);
    shift(@mutable events[..], 1, 1);
    events[0].identifier
}
"#;
    let verdict = crate::tests::build_purpose::judge_build(source).unwrap();
    let RouteVerdict::Accepted(_) = verdict else {
        panic!("reading the slice before the captured store is allowed: {verdict:?}");
    };
    let conflict = source.replace(
        "events[to] = events[from];",
        "events[to] = take(events, from);",
    );
    assert_ne!(conflict, source);
    let verdict = crate::tests::build_purpose::judge_build(&conflict).unwrap();
    let RouteVerdict::Rejected { conflicts, .. } = verdict else {
        panic!("changing the slice under a captured destination is refused: {verdict:?}");
    };
    assert!(
        !conflicts.is_empty(),
        "the rejection must retain the conflicting loan"
    );
}
