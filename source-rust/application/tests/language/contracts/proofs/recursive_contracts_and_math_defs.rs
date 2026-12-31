// End-to-end conformance tests for recursive contract calls, transparent recursive
// mathematical `let` definitions, explicit call-contract opacity, and cyclic contract
// rejection (`wiki/spec/language/state_contracts.md#explicit-call-contracts`,
// `wiki/spec/language/dependent_values.md#collection-invariants`,
// `wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions`).

use super::program;

fn assert_check_verify_passes(source: &str) {
    let (output, report) = program::invoke(source, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(0), "expected pass:\n{report}");
}

fn assert_check_verify_refused(source: &str, expected_fragment: &str) {
    let (output, report) = program::invoke(source, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "expected refusal containing `{expected_fragment}`:\n{report}"
    );
    assert!(
        report.contains(expected_fragment),
        "missing `{expected_fragment}` in refusal:\n{report}"
    );
}

#[test]
fn admitted_recursive_call_in_contract_with_stable_shared_input_and_missing_premise_twin() {
    let positive = r#"
machine cells_below_from(
    cells: @[u32; 4],
    limit: u32,
    index: u64
) -> bool8
    requires limit > 0u32 && index <= 4u64
    terminates by 4u64 - index
    reaches none
{
    transition index == 4u64 {
        true -> true,
        false -> step(cells, limit, index)
    }

    machine step(
        cells: @[u32; 4],
        limit: u32,
        index: u64
    ) -> bool8
        requires limit > 0u32 && index < 4u64
        terminates by 4u64 - index
        reaches none
    {
        transition cells[index] < limit {
            true -> cells_below_from(cells, limit, index + 1u64),
            false -> false
        }
    }
}

public machine read_first_valid(
    cells: @[u32; 4],
    limit: u32
) -> u32
    requires limit > 0u32 && cells_below_from(cells, limit, 0u64) == true
    reaches none
{
    cells[0u64]
}

public machine main()
    reaches none
{
    let items: [u32; 4] = [0u32, 1u32, 2u32, 1u32];
    let _first: u32 = read_first_valid(@items, 3u32);
}
"#;
    assert_check_verify_passes(positive);
    program::assert_silent_return(positive);

    // Negative twin 1: omitting the `limit > 0u32` premise refuses the contract call.
    let missing_premise = r#"
machine cells_below_from(
    cells: @[u32; 4],
    limit: u32,
    index: u64
) -> bool8
    requires limit > 0u32 && index <= 4u64
    terminates by 4u64 - index
    reaches none
{
    transition index == 4u64 {
        true -> true,
        false -> step(cells, limit, index)
    }

    machine step(
        cells: @[u32; 4],
        limit: u32,
        index: u64
    ) -> bool8
        requires limit > 0u32 && index < 4u64
        terminates by 4u64 - index
        reaches none
    {
        transition cells[index] < limit {
            true -> cells_below_from(cells, limit, index + 1u64),
            false -> false
        }
    }
}

public machine read_first_missing_premise(
    cells: @[u32; 4],
    limit: u32
) -> u32
    requires cells_below_from(cells, limit, 0u64) == true
    reaches none
{
    cells[0u64]
}
"#;
    assert_check_verify_refused(missing_premise, "unproved precondition");

    // Negative twin 2: supplying an element that violates the recursive predicate fails admission.
    let bad_element = r#"
machine cells_below_from(
    cells: @[u32; 4],
    limit: u32,
    index: u64
) -> bool8
    requires limit > 0u32 && index <= 4u64
    terminates by 4u64 - index
    reaches none
{
    transition index == 4u64 {
        true -> true,
        false -> step(cells, limit, index)
    }

    machine step(
        cells: @[u32; 4],
        limit: u32,
        index: u64
    ) -> bool8
        requires limit > 0u32 && index < 4u64
        terminates by 4u64 - index
        reaches none
    {
        transition cells[index] < limit {
            true -> cells_below_from(cells, limit, index + 1u64),
            false -> false
        }
    }
}

public machine read_first_valid(
    cells: @[u32; 4],
    limit: u32
) -> u32
    requires limit > 0u32 && cells_below_from(cells, limit, 0u64) == true
    reaches none
{
    cells[0u64]
}

public machine main()
    reaches none
{
    let items: [u32; 4] = [0u32, 3u32, 2u32, 1u32];
    let _first: u32 = read_first_valid(@items, 3u32);
}
"#;
    assert_check_verify_refused(bad_element, "cannot prove requires contract");
}

#[test]
fn bounded_round_recursive_scalar_call_in_ensures_fails_closed_without_body_unfolding() {
    // Isolates the exact current unsupported step for calling a recursive non-boolean
    // machine directly inside an `ensures` equation without implicit body unfolding.
    let bounded_round_sketch = r#"
machine spec_rounds(
    state: u32,
    schedule: @[u32; 4],
    round: u64
) -> u32
    requires round <= 4u64
    terminates by 4u64 - round
    reaches none
{
    transition round == 4u64 {
        true -> state,
        false -> spec_rounds(state +% schedule[round], schedule, round + 1u64)
    }
}

public machine compress(
    state: u32,
    schedule: @[u32; 4]
) -> u32
    ensures result == spec_rounds(state, schedule, 0u64)
    reaches none
{
    spec_rounds(state, schedule, 0u64)
}
"#;
    assert_check_verify_refused(
        bounded_round_sketch,
        "unsupported expression in contract scalar term",
    );
}

#[test]
fn transparent_recursive_mathematical_let_base_step_induction_and_unjustified_twin() {
    let positive = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/equality.omg as eq;
use {omega}/language/core/math/nat.omg as nat;

public let step_nat(value: |nat|::Nat): |nat|::Nat = |nat|::Nat::Succ { prev: value };

public let add_nat(right: |nat|::Nat, left: |nat|::Nat): |nat|::Nat =
    match left {
        |nat|::Nat::Zero -> right,
        |nat|::Nat::Succ { prev } -> |nat|::Nat::Succ { prev: add_nat(right, prev) }
    };

public let iterate_step(state: |nat|::Nat, count: |nat|::Nat): |nat|::Nat =
    match count {
        |nat|::Nat::Zero -> state,
        |nat|::Nat::Succ { prev } -> step_nat(iterate_step(state, prev))
    };

public let iterate_base(
    state: |nat|::Nat
): |proof|::Identity::<|nat|::Nat>(iterate_step(state, |nat|::Nat::Zero), state) =
    |proof|::reflexivity(state);

public let iterate_step_eq(
    state: |nat|::Nat,
    prev: |nat|::Nat
): |proof|::Identity::<|nat|::Nat>(
    iterate_step(state, |nat|::Nat::Succ { prev: prev }),
    step_nat(iterate_step(state, prev))
) = |proof|::reflexivity(step_nat(iterate_step(state, prev)));

public let prove_iterate_matches_add(
    state: |nat|::Nat,
    count: |nat|::Nat
): |proof|::Identity::<|nat|::Nat>(iterate_step(state, count), add_nat(state, count)) =
    match count {
        |nat|::Nat::Zero -> |proof|::reflexivity(state),
        |nat|::Nat::Succ { prev } ->
            |eq|::congruence::<0, 0, |nat|::Nat, |nat|::Nat>(
                step_nat,
                iterate_step(state, prev),
                add_nat(state, prev),
                prove_iterate_matches_add(state, prev)
            )
    };
"#;
    assert_check_verify_passes(positive);

    // Negative twin: non-descending recursion on `count` instead of `prev` is rejected.
    let unjustified_recursion = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let bad_iterate(state: |nat|::Nat, count: |nat|::Nat): |nat|::Nat =
    match count {
        |nat|::Nat::Zero -> state,
        |nat|::Nat::Succ { prev as _ } -> bad_iterate(state, count)
    };

public let check_bad(
    state: |nat|::Nat
): |proof|::Identity::<|nat|::Nat>(bad_iterate(state, |nat|::Nat::Zero), state) =
    |proof|::reflexivity(state);
"#;
    assert_check_verify_refused(
        unjustified_recursion,
        "recursive mathematical call must use a recursive field and its original parameters",
    );
}

#[test]
fn weaker_written_contract_does_not_leak_body_facts_to_callers() {
    let respected_contract = r#"
machine hidden_constant() -> u32
    ensures result <= 100u32
    reaches none
{
    42u32
}

public machine caller() -> u32
    ensures result <= 100u32
    reaches none
{
    hidden_constant()
}
"#;
    assert_check_verify_passes(respected_contract);

    let leaked_body_fact = r#"
machine hidden_constant() -> u32
    ensures result <= 100u32
    reaches none
{
    42u32
}

public machine caller() -> u32
    ensures result == 42u32
    reaches none
{
    hidden_constant()
}
"#;
    assert_check_verify_refused(leaked_body_fact, "cannot prove ensures contract");
}

#[test]
fn cyclic_contracts_are_rejected_even_with_non_recursive_bodies() {
    let direct_ensures_cycle = r#"
public machine self_cycle(value: u32) -> u32
    ensures result == self_cycle(value)
    reaches none
{
    value
}
"#;
    assert_check_verify_refused(direct_ensures_cycle, "cyclic contract");

    let direct_requires_cycle = r#"
public machine self_requires_cycle(value: u32) -> u32
    requires self_requires_cycle(value) == value
    reaches none
{
    value
}
"#;
    assert_check_verify_refused(direct_requires_cycle, "cyclic contract");

    let mutual_ensures_cycle = r#"
public machine cycle_a(value: u32) -> u32
    ensures result == cycle_b(value)
    reaches none
{
    value
}

public machine cycle_b(value: u32) -> u32
    ensures result == cycle_a(value)
    reaches none
{
    value
}
"#;
    assert_check_verify_refused(mutual_ensures_cycle, "cyclic contract");

    let mutual_requires_cycle = r#"
public machine req_cycle_a(value: u32) -> u32
    requires req_cycle_b(value) == value
    reaches none
{
    value
}

public machine req_cycle_b(value: u32) -> u32
    requires req_cycle_a(value) == value
    reaches none
{
    value
}
"#;
    assert_check_verify_refused(mutual_requires_cycle, "cyclic contract");

    let indirect_helper_cycle = r#"
machine forward_to_b(value: u32) -> u32
    reaches none
{
    indirect_b(value)
}

public machine indirect_a(value: u32) -> u32
    ensures result == forward_to_b(value)
    reaches none
{
    value
}

public machine indirect_b(value: u32) -> u32
    ensures result == indirect_a(value)
    reaches none
{
    value
}
"#;
    assert_check_verify_refused(indirect_helper_cycle, "cyclic contract");
}
