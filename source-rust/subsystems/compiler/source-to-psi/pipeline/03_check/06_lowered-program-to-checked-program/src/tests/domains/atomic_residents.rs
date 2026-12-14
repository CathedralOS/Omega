//! `Atomic<T in D>` keeps its resident in `T`'s domains (concurrency.md,
//! "Atomic operations"): a store takes a `T`, a load returns one, and a
//! read-modify-write must keep every prior the cell can hold in `D`.

use crate::RouteVerdict;
use crate::tests::build_purpose::{execute_unit, judge_build};

/// `accepted` for a program the checker accepts and can publish; otherwise
/// the whole refusal or rejection, for its text.
fn verdict(source: &str) -> String {
    match judge_build(source) {
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        other => format!("{other:?}"),
    }
}

/// A cell bounded by 100 that stores `initial`, applies `update` with an
/// operand below 64, and subtracts the observed resident from 100.
fn bounded(initial: &str, update: &str) -> String {
    format!(
        "domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
        data Cell {{ value: Atomic<u32 in AtMost<100>>; }}
        machine mutate(cell: @Cell, mask: u32) -> u32 requires mask <= 63 {{
            let prior: u32 in AtMost<100> = cell.value.{update}(mask, NoOrdering);
            prior as -AtMost<100>
        }}
        machine build_entry() crashes? Trap {{
            let cell: Cell;
            cell.value.store({initial}, NoOrdering);
            let prior: u32 = mutate(@cell, 63);
            let observed: u32 = cell.value.load(NoOrdering) as -AtMost<100>;
            let remaining: u32 = 100 - observed;
            transition prior == 99 && remaining == 65 {{ true -> done(), _ -> bad() }}
            machine done() {{}}
            machine bad() crashes Trap {{ crash Trap; }}
        }}"
    )
}

#[test]
fn a_load_carries_the_resident_bound_and_a_shrinking_update_keeps_it() {
    execute_unit(&bounded("99 as +AtMost<100>", "fetch_and"));
}

#[test]
fn a_store_establishes_the_resident_domain_where_it_is_written() {
    let rejected = verdict(&bounded("127 as +AtMost<100>", "fetch_and"));
    assert!(
        rejected.contains("cannot prove the value of this cast is in the domain it adds"),
        "{rejected}"
    );
}

#[test]
fn an_update_must_keep_every_prior_the_cell_can_hold_in_its_domain() {
    for update in ["fetch_add", "fetch_or", "fetch_xor"] {
        let rejected = verdict(&bounded("99 as +AtMost<100>", update));
        assert!(
            rejected.contains("cannot prove this atomic update keeps the cell's resident"),
            "{update}: {rejected}"
        );
    }
}

#[test]
fn an_operand_has_the_exact_resident_type() {
    let rejected = verdict(&bounded("99", "fetch_and"));
    assert!(
        rejected.contains("atomic operand must have the cell's exact resident type"),
        "{rejected}"
    );
    let rejected = verdict(
        &bounded("99 as +AtMost<100>", "fetch_and")
            .replace(
                "let prior: u32 in AtMost<100> = cell",
                "let prior: u32 = cell",
            )
            .replace("prior as -AtMost<100>", "prior"),
    );
    assert!(
        rejected.contains("atomic observed result must have the cell's exact resident type"),
        "{rejected}"
    );
}

#[test]
fn a_data_predicate_cannot_bound_an_atomic_field() {
    let rejected = verdict(
        "data Cell requires value <= 100 { value: AtomicU32; }
        machine build_entry() {
            let cell: Cell;
            cell.value.store(9, NoOrdering);
        }",
    );
    assert!(
        rejected.contains("a predicate cannot read an atomic cell as a scalar"),
        "{rejected}"
    );
}

#[test]
fn atomic_needs_a_hardware_carrier() {
    for resident in ["u23", "i128", "address"] {
        let rejected = verdict(&format!(
            "data Cell {{ value: Atomic<{resident}>; }}
            machine build_entry() {{ let cell: Cell; }}"
        ));
        assert!(
            rejected.contains("needs a hardware atomic carrier"),
            "{resident}: {rejected}"
        );
    }
    let qualified_u128 = verdict(
        "domain u128::Any requires self == self;
        data Cell { value: Atomic<u128 in Any>; }
        machine build_entry() { let cell: Cell; }",
    );
    assert!(
        qualified_u128.contains("needs a hardware atomic carrier"),
        "u128 in Any: {qualified_u128}"
    );
    assert_eq!(
        verdict(
            "data Cell { value: Atomic<u128>; }
            machine build_entry() { let cell: Cell; }"
        ),
        "accepted"
    );
}

#[test]
fn a_resident_domain_admits_the_zero_every_cell_starts_at() {
    for place in [
        "data Cell { value: Atomic<u32 in Positive>; }
        machine build_entry() { let cell: Cell; }",
        "machine build_entry() { let cell: Atomic<u32 in Positive>; }",
    ] {
        let rejected = verdict(&format!(
            "domain u32::Positive requires self > 0;
            {place}"
        ));
        assert!(
            rejected.contains("an atomic cell starts at zero"),
            "{place}: {rejected}"
        );
    }
}
