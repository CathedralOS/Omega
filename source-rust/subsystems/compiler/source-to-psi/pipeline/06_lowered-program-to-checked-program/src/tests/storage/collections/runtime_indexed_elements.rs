//! An element chosen at run time, inside a record the machine was lent. Read
//! from source, as a Build program: the toolchain's `Optimizations::enable`
//! counts a selection in `optimizations.selected[slot]`, where `slot` comes
//! from the optimization it was given.
//!
//! Ownership follows exact regions (ownership.md: "Affine | Default owned
//! data | Move at most once"). Which element such a projection names is not
//! known where ownership is decided, so the element has no region of its
//! own: observing it depends on the whole array it indexes. The array is
//! therefore required whole. That never admits an element that is gone, and
//! the index itself is still held to the array's extent by its own proof.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

const DATA: &str = r#"
use {omega}/language/core/numeric_policy/numeric_policy.omg;
data Kind { case First; case Second; }
data Table { reports: u8 in |numeric_policy|::Saturating; selected: [u8 in |numeric_policy|::Saturating; 4]; }
machine keep(table: Table) { }
"#;

/// `accepted`, `rejected` with what the program could not establish, or
/// the refusal's text.
fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(accepted)) => {
            terminal_codec::EvidenceSealValidator::new(
                &accepted.elaboration.module,
                &accepted.seals,
            )
            .validate_all()
            .expect("each checked array bound belongs to an operation in the published module");
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected { unestablished, .. }) => match &unestablished[..] {
            [first, ..] => format!("rejected: {}", first.detail),
            [] => "rejected".to_owned(),
        },
        other => panic!("{other:?}"),
    }
}

fn counting(last: u64, entry: &str) -> String {
    format!(
        r#"{DATA}
machine slot_of(kind: Kind) -> u64 ensures result <= {last}u64 {{
    match kind {{ Kind::First -> 1u64, Kind::Second -> {last}u64 }}
}}
machine count(table: @mutable Table, kind: Kind) {{
    let slot: u64 = slot_of(kind);
    table.selected[slot] = table.selected[slot] + 1;
}}
machine read(table: @Table, kind: Kind) -> u8 in |numeric_policy|::Saturating {{
    let slot: u64 = slot_of(kind);
    table.selected[slot]
}}
{entry}
"#
    )
}

/// The toolchain's shape: read the element the slot selects, add one, and
/// store it back, all through the record the machine was lent.
#[test]
fn an_element_chosen_at_run_time_is_read_and_written_through_a_lent_record() {
    assert_eq!(
        verdict(&counting(
            3,
            "machine build_entry(kind: Kind) { let mutable table: Table; count(@mutable table, kind); }"
        )),
        "accepted"
    );
    assert_eq!(
        verdict(&counting(
            3,
            "machine build_entry(kind: Kind) {
    let table: Table;
    let seen: u8 in |numeric_policy|::Saturating = read(@table, kind);
}"
        )),
        "accepted"
    );
}

/// The twin differs only in the last slot: 4 is one past the array, so the
/// element's own proof fails.
#[test]
fn a_slot_that_may_lie_outside_the_array_is_rejected() {
    let verdict = verdict(&counting(
        4,
        "machine build_entry(kind: Kind) { let mutable table: Table; count(@mutable table, kind); }",
    ));
    assert!(verdict.starts_with("rejected"), "{verdict}");
}

/// The array is required whole: once the record that holds it has been
/// moved away, no element of it can be read, whichever one the slot names.
#[test]
fn an_element_of_a_moved_record_is_not_available() {
    let verdict = verdict(&format!(
        r#"{DATA}
machine slot_of(kind: Kind) -> u64 ensures result < 4u64 {{
    match kind {{ Kind::First -> 1u64, Kind::Second -> 3u64 }}
}}
machine build_entry(kind: Kind) {{
    let table: Table;
    keep(table);
    let slot: u64 = slot_of(kind);
    let seen: u8 in |numeric_policy|::Saturating = table.selected[slot];
}}
"#
    ));
    assert_eq!(
        verdict,
        "rejected: owned storage is used after its value was transferred or consumed in machine `build_entry`"
    );
}

/// A dispatch on an element chosen at run time reads its discriminator once,
/// at the block's terminator, before a case edge is chosen. The bound is
/// proved there and its seal is owned by that block, so `verdict` finds one
/// owner for it in the published module. The twin differs only in the
/// contract: `index < 3` may name the element past the array.
#[test]
fn a_dispatch_on_an_element_chosen_at_run_time_owns_its_bound_at_the_terminator() {
    let program = |bound: u64| {
        format!(
            r#"
data Choice {{ case Stay; case Leave; }}
data Table {{ choices: [Choice; 2]; }}
machine pick(table: @Table, index: u64) -> u8 requires index < {bound}u64 {{
    match table.choices[index] {{ Choice::Stay -> 0u8, Choice::Leave -> 1u8 }}
}}
machine build_entry() {{
    let table: Table;
    let seen: u8 = pick(@table, 1u64);
}}
"#
        )
    };
    assert_eq!(verdict(&program(2)), "accepted");
    let rejected = verdict(&program(3));
    assert!(rejected.starts_with("rejected"), "{rejected}");
}

#[test]
fn enum_comparisons_measure_the_view_of_each_indexed_operand() {
    let program = r#"
data Kind [copy] { case Key; case Token; }
data Item [copy] { kind: Kind; }
machine build_entry(left: @[Item], right: @[Item], index: u64) -> bool
requires index < left.length, index < right.length
{ left[index].kind == right[index].kind }
"#;
    assert_eq!(verdict(program), "accepted");
    for missing in [", index < right.length", "index < left.length, "] {
        let result = verdict(&program.replace(missing, ""));
        assert!(result.starts_with("rejected"), "{result}");
    }
}

/// An array literal stores every element in one operation. Reading the
/// element a run-time index selects needs each of those stores, so a store
/// proved to miss one index must not hide the stores before it.
#[test]
fn a_run_time_index_reads_an_element_of_an_array_literal() {
    let program = |index: &str| {
        format!(
            r#"
machine build_entry() -> u64 {{
    let other: u64 = {index};
    let items: [u64; 4] = [4u64, 7u64, 8u64, 9u64];
    items[other]
}}
"#
        )
    };
    for index in ["0u64", "1u64", "2u64", "3u64"] {
        assert_eq!(verdict(&program(index)), "accepted", "index {index}");
    }
    let rejected = verdict(&program("4u64"));
    assert!(rejected.starts_with("rejected"), "{rejected}");
}

fn verdict_with_wire(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(accepted)) => {
            terminal_codec::EvidenceSealValidator::new(
                &accepted.elaboration.module,
                &accepted.seals,
            )
            .validate_all()
            .expect("each checked obligation seal belongs to the published module");
            let published = accepted.publish_invocation().unwrap();
            let closed = terminal_codec::ClosedTerminalModule::new(
                published.artifact.view().module().clone(),
            )
            .expect("published module must encode canonically");
            terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
                .expect("published artifact must pass canonical wire and semantic validation");
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected {
            unestablished,
            unproved,
            violations,
            ..
        }) => {
            if let Some(first) = unestablished.first() {
                format!("rejected: {}", first.detail)
            } else if let Some(first) = unproved.first() {
                format!("rejected: {}", first.statement)
            } else if let Some(first) = violations.first() {
                format!("rejected: {}", first.statement)
            } else {
                "rejected".to_owned()
            }
        }
        other => panic!("{other:?}"),
    }
}

/// Refilling a vacated `@mutable` affine parameter and passing both fixed and
/// runtime-indexed fixed-array elements to that helper preserves an `AllElements`
/// domain when the helper's `@mutable` formal declares the domain, and loses it
/// when the formal omits the domain.
#[test]
fn mutable_array_element_call_restores_formal_domain_contract_and_passes_psi_publication() {
    let program = |formal_domain: &str, store_expr: &str| {
        format!(
            r#"
data Slot {{ tag: u64; }}
domain Slot::Valid;
data Inventory {{ slots: [Slot in Valid; 2]; }}
machine install(slot: @mutable Slot{formal_domain}, replacement: Slot in Valid) -> Slot{formal_domain} {{
    let old: Slot{formal_domain} = slot;
    slot = {store_expr};
    old
}}
machine use_valid(slot: @Slot in Valid) -> u64 {{ slot.tag }}
machine build_entry(index: u64) -> u64 requires index < 2u64 {{
    let s0: Slot in Valid = Slot {{ tag: 1u64 }} as +Valid;
    let s1: Slot in Valid = Slot {{ tag: 2u64 }} as +Valid;
    let mutable inv: Inventory = Inventory {{ slots: [s0, s1] }};
    let r0: Slot in Valid = Slot {{ tag: 3u64 }} as +Valid;
    let r1: Slot in Valid = Slot {{ tag: 4u64 }} as +Valid;
    let _old0: Slot{formal_domain} = install(@mutable inv.slots[0], r0);
    let _old1: Slot{formal_domain} = install(@mutable inv.slots[index], r1);
    let _first: u64 = use_valid(@inv.slots[0]);
    use_valid(@inv.slots[1])
}}
"#
        )
    };
    assert_eq!(
        verdict_with_wire(&program(" in Valid", "replacement")),
        "accepted"
    );
    let without_contract = verdict_with_wire(&program("", "replacement as -Valid"));
    assert!(
        without_contract.starts_with("rejected") || without_contract.contains("domain"),
        "{without_contract}"
    );
}

/// Multi-field `requires` clauses on a structural payload inside a sum case are
/// instantiated on the `StructuralCase` dispatch edge when the sum arrives from
/// an established boundary, without duplicating single-leaf premises.
#[test]
fn multi_field_sum_requires_holds_on_dispatch_edge_for_boundary_input() {
    let program = |limit: u64| {
        format!(
            r#"
data Bound requires self.start <= 100u64 && self.len <= 50u64 {{ start: u64; len: u64; }}
data Choice {{ case Empty; case Held(bound: Bound); }}
machine check_sum(total: u64) -> u64 requires total <= {limit}u64 {{ total }}
machine build_entry(choice: Choice) -> u64 {{
    match choice {{
        Choice::Empty -> 0u64,
        Choice::Held {{ bound }} -> check_sum(bound.start + bound.len),
    }}
}}
"#
        )
    };
    assert_eq!(verdict_with_wire(&program(150)), "accepted");
    let rejected = verdict_with_wire(&program(149));
    assert!(rejected.starts_with("rejected"), "{rejected}");
}

/// Constructing a unit sibling case of a sum whose other case carries qualified
/// fields keeps inactive-case projected qualifications valid across wire codec
/// round-trip, while an invalid active payload is still rejected.
#[test]
fn inactive_case_projected_qualification_survives_establish_scalar_case_wire_validation() {
    let valid = r#"
domain u64::NonZero requires self > 0u64;
data Attempt { case Ready(value: u64 in NonZero); case Exhausted; }
machine build_entry(flag: bool) -> Attempt {
    match flag {
        true -> Attempt::Ready { value: 1u64 as +NonZero },
        false -> Attempt::Exhausted,
    }
}
"#;
    assert_eq!(verdict_with_wire(valid), "accepted");
    let invalid = valid.replace("1u64 as +NonZero", "0u64 as +NonZero");
    let rejected = verdict_with_wire(&invalid);
    assert!(rejected.starts_with("rejected"), "{rejected}");
}

/// Private helper structural return summaries with multiple field bounds
/// publish in canonical conjunction order and pass seal + wire validation.
#[test]
fn structural_return_summary_conjunctions_publish_in_canonical_order() {
    let program = |limit: u64| {
        format!(
            r#"
data Triple {{ a: u64; b: u64; c: u64; }}
machine make_triple(x: u64, y: u64, z: u64) -> Triple
requires x <= 10u64, y <= 20u64, z <= 30u64
{{ Triple {{ a: x, b: y, c: z }} }}
machine consume(total: u64) -> u64 requires total <= {limit}u64 {{ total }}
machine build_entry(x: u64, y: u64, z: u64) -> u64
requires x <= 10u64, y <= 20u64, z <= 30u64
{{
    let t: Triple = make_triple(x, y, z);
    consume(t.a + t.b + t.c)
}}
"#
        )
    };
    assert_eq!(verdict_with_wire(&program(60)), "accepted");
    let rejected = verdict_with_wire(&program(59));
    assert!(rejected.starts_with("rejected"), "{rejected}");
}

/// Moving a linear element through a `@mutable` alias formed with a proved
/// runtime index restores its exact slot when refilled through the same index
/// and rejects when refilled at a different slot.
#[test]
fn indexed_recoverable_replacement_window_restores_exact_slot_and_refuses_wrong_slot() {
    let program = |restore_slot: &str| {
        format!(
            r#"
use {{omega}}/language/core/drop.omg;
data Token [linear] dropped by drop_token {{ value: u64; }}
machine drop_token(token: Token) {{ let Token {{ value as _ }} = move token; }}
data Holder {{ tokens: [Token; 2]; sibling: u64; }}
machine first_slot() -> u64 ensures result == 0u64 {{ 0u64 }}
machine take_and_return(token: Token) -> Token {{ token }}
machine repair(holder: @mutable Holder) {{
    let alias: @mutable Token = @mutable holder.tokens[first_slot()];
    let first: Token = take_and_return($alias);
    $alias = first;
    let detached: Token = $alias;
    holder.tokens[{restore_slot}] = take_and_return(detached);
}}
machine build_entry() {{
    let mutable holder: Holder = Holder {{
        tokens: [Token {{ value: 42u64 }}, Token {{ value: 7u64 }}],
        sibling: 7u64,
    }};
    repair(@mutable holder);
    drop_token(holder.tokens[first_slot()]);
    drop_token(holder.tokens[1]);
}}
"#
        )
    };
    assert_eq!(verdict(&program("first_slot()")), "accepted");
    let rejected = verdict(&program("1"));
    assert!(
        rejected
            .contains("the place does not hold a value again where the machine returns the borrow"),
        "{rejected}"
    );
}
