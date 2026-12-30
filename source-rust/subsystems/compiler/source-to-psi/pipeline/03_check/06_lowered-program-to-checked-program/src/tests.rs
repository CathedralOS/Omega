// End-to-end Stage 06 specification tests exercising arithmetic, contracts, affine ownership, borrows, views, termination, service ceilings, invariants, kernel proof re-verification, and publication sealing with positive and negative twins.

use crate::test_pipeline::{judge_compilation_source, lower_entry_with_core};
use crate::{Discharged, RouteVerdict, discharge, judge, judge_publication};
use proof_admission::{
    AcceptedFactRoute, EvidenceRoute, MathematicalCoreDecision, Obligation, ObligationClass,
    verify_obligation,
};
use semantic_vocabulary::PropositionContext;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};

fn judge_entry(source: &str) -> RouteVerdict {
    let elaboration = lower_entry_with_core(source);
    judge(Ok(elaboration)).expect("checker must return a route verdict")
}

fn assert_accepted(source: &str) -> std::sync::Arc<crate::AcceptedClosure> {
    match judge_entry(source) {
        RouteVerdict::Accepted(accepted) => accepted,
        other @ RouteVerdict::Rejected { .. }
        | other @ RouteVerdict::Incomplete(_)
        | other @ RouteVerdict::Unsupported(_)
        | other @ RouteVerdict::Laws(_)
        | other @ RouteVerdict::UnprovedLaws(_) => {
            panic!("expected accepted verdict, got {other:?}\nsource:\n{source}")
        }
    }
}

fn assert_rejected_unproved(source: &str) {
    match judge_entry(source) {
        RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty() => {}
        other @ RouteVerdict::Accepted(_)
        | other @ RouteVerdict::Rejected { .. }
        | other @ RouteVerdict::Incomplete(_)
        | other @ RouteVerdict::Unsupported(_)
        | other @ RouteVerdict::Laws(_)
        | other @ RouteVerdict::UnprovedLaws(_) => {
            panic!("expected rejected with unproved obligation, got {other:?}\nsource:\n{source}")
        }
    }
}

fn assert_rejected(source: &str) {
    match judge_entry(source) {
        RouteVerdict::Rejected { .. } => {}
        other @ RouteVerdict::Accepted(_)
        | other @ RouteVerdict::Incomplete(_)
        | other @ RouteVerdict::Unsupported(_)
        | other @ RouteVerdict::Laws(_)
        | other @ RouteVerdict::UnprovedLaws(_) => {
            panic!("expected rejected verdict, got {other:?}\nsource:\n{source}")
        }
    }
}

#[test]
fn zero_xor_postcondition_uses_both_original_operands() {
    let source = r#"
machine entry(left: u64, right: u64) -> u64
    ensures (result == 0) == (left == right)
{
    left ^ right
}
"#;
    assert_accepted(source);
    assert_rejected_unproved(&source.replace("left ^ right", "left ^ left"));
    assert_rejected_unproved(&source.replace("result == 0", "result == 1"));
}

#[test]
fn bounded_exact_arithmetic_discharges_with_kernel_evidence_and_refuses_tampered_proof() {
    let positive = r#"
machine entry(a: u32, b: u32) -> u32
requires a <= 100u32 && b <= 200u32
ensures result <= 300u32
{
    a + b
}
"#;
    let mut elaboration = lower_entry_with_core(positive);
    let result = discharge(&mut elaboration, &mut Default::default()).unwrap();
    let machine_id = elaboration.module.machines[0].id;
    let tables = elaboration.tables.machines.get(machine_id).unwrap();
    let verdicts = &result.machines.get(machine_id).unwrap().verdicts;
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let bogus = Proposition::LessOrEqual(
        ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(999)).unwrap(),
        ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0)).unwrap(),
    );
    let mut safety_count = 0usize;
    for (obligation_id, row) in tables.obligations.iter() {
        if !matches!(row.kind, ObligationKind::OperationSafety { .. }) {
            continue;
        }
        let discharged = verdicts
            .get(obligation_id)
            .unwrap()
            .as_ref()
            .expect("bounded add safety must discharge");
        let Discharged::ProofEvidence(evidence) = discharged else {
            panic!("bounded add must produce kernel-verified proof evidence: {discharged:?}");
        };
        let resolve = |rows: &[terminal_check_tables::KnowledgeId]| {
            rows.iter()
                .map(|row| {
                    let row = tables.knowledge.get(*row).unwrap();
                    tables.propositions.get(row.proposition).unwrap()
                })
                .collect::<Vec<_>>()
        };
        let lowered = elaboration.module.machine(machine_id).unwrap();
        let context = PropositionContext::from_value_types_and_places(
            tables
                .values
                .iter()
                .filter_map(|(value, row)| row.rigid.is_none().then_some((value, row.scalar_type))),
            lowered
                .structural_places
                .iter()
                .map(|place| (place.id, place.kind)),
        )
        .unwrap();
        let obligation = Obligation {
            id: obligation_id,
            class: ObligationClass::Derivable,
            proposition: evidence.goal.clone(),
        };
        let assumptions = resolve(&evidence.assumptions);
        let axioms = crate::formed_observation_axioms(&evidence.goal, resolve(&evidence.axioms));
        let fact = verify_obligation(
            &context,
            &obligation,
            &assumptions,
            &axioms,
            EvidenceRoute::ProofEvidenceDerived(evidence.proof_evidence.as_ref()),
        )
        .expect("kernel must re-accept genuine proof evidence");
        let AcceptedFactRoute::ProofEvidenceDerived { acceptance, .. } = &fact.route else {
            panic!("expected ProofEvidenceDerived route");
        };
        assert!(matches!(
            acceptance.mathematical_core,
            MathematicalCoreDecision::Judged(_)
        ));

        let mut tampered_envelope = evidence.proof_evidence.clone();
        tampered_envelope.proof.conclusion = bogus.clone();
        verify_obligation(
            &context,
            &obligation,
            &assumptions,
            &axioms,
            EvidenceRoute::ProofEvidenceDerived(tampered_envelope.as_ref()),
        )
        .expect_err("kernel must refuse tampered proof evidence");
        safety_count += 1;
    }
    assert!(
        safety_count >= 1,
        "expected at least one OperationSafety obligation"
    );

    // Accepted publication passes canonical encoding and execution sealing.
    let accepted = assert_accepted(positive);
    let (artifact, _, _) = accepted.prepare_publication().unwrap().publish().unwrap();
    let bytes = terminal_codec::encode_module(artifact.view().module()).unwrap();
    let decoded = terminal_codec::decode_module(&bytes).unwrap();
    terminal_codec::sealing::prepare_received_execution(&decoded)
        .expect("sealed invocation must pass execution preparation");

    // Negative twin: unbounded add must be rejected as unproved.
    assert_rejected_unproved("machine entry(a: u32, b: u32) -> u32 { a + b }");
}

#[test]
fn signed_arithmetic_and_division_require_both_bounds_and_nonzero_divisor() {
    let signed_ok = r#"
machine entry(a: i32, b: i32) -> i32
requires a >= -100i32 && a <= 100i32 && b >= -100i32 && b <= 100i32
{
    a + b
}
"#;
    assert_accepted(signed_ok);

    let signed_missing_lower = r#"
machine entry(a: i32, b: i32) -> i32
requires a <= 100i32 && b <= 100i32
{
    a + b
}
"#;
    assert_rejected_unproved(signed_missing_lower);

    let div_ok = r#"
machine entry(a: u32, b: u32) -> u32
requires b > 0u32
{
    a / b
}
"#;
    assert_accepted(div_ok);

    assert_rejected_unproved("machine entry(a: u32, b: u32) -> u32 { a / b }");
    assert_rejected_unproved("machine entry(a: u32) -> u32 { a / 0u32 }");
}

#[test]
fn call_requirements_and_normal_guarantees_compose_across_callees() {
    let positive = r#"
machine add_small(x: u32) -> u32
requires x <= 50u32
ensures result <= 60u32
{
    x + 10u32
}
machine entry(v: u32) -> u32
requires v <= 50u32
ensures result <= 60u32
{
    add_small(v)
}
"#;
    assert_accepted(positive);

    let missing_caller_req = r#"
machine add_small(x: u32) -> u32
requires x <= 50u32
{
    x + 10u32
}
machine entry(v: u32) -> u32 {
    add_small(v)
}
"#;
    assert_rejected_unproved(missing_caller_req);

    let false_ensures = r#"
machine entry(v: u32) -> u32
requires v <= 50u32
ensures result <= 40u32
{
    v + 10u32
}
"#;
    assert_rejected_unproved(false_ensures);
}

#[test]
fn branch_guards_narrow_each_arm_and_joins_preserve_common_facts() {
    let positive = r#"
machine entry(x: u32) -> u32
ensures result <= 100u32
{
    transition x <= 100u32 {
        true -> x,
        false -> 100u32
    }
}
"#;
    assert_accepted(positive);

    let weak_join = r#"
machine entry(x: u32) -> u32
ensures result <= 100u32
{
    transition x <= 100u32 {
        true -> x,
        false -> 101u32
    }
}
"#;
    assert_rejected_unproved(weak_join);
}

#[test]
fn affine_ownership_forbids_use_after_move_and_allows_copy_reuse() {
    let copy_ok = r#"
data Pair [copy] { a: u32; b: u32; }
machine consume(p: Pair) -> u32 { p.a }
machine entry() -> u32 {
    let p: Pair = Pair { a: 1u32, b: 2u32 };
    let first: u32 = consume(p);
    let second: u32 = consume(p);
    first
}
"#;
    assert_accepted(copy_ok);

    let affine_use_after_move = r#"
data Token { id: u32; }
machine consume(t: Token) -> u32 { t.id }
machine entry() -> u32 {
    let t: Token = Token { id: 1u32 };
    let first: u32 = consume(t);
    consume(t)
}
"#;
    assert_rejected(affine_use_after_move);
}

#[test]
fn sibling_field_borrows_do_not_conflict_but_overlapping_mutable_borrows_do() {
    let disjoint_fields = r#"
data Pair [copy] { left: u32; right: u32; }
machine bump(a: @mutable u32, b: @mutable u32) {
    $a = 1u32;
    $b = 2u32;
}
machine entry() -> u32 {
    mutable p: Pair = Pair { left: 0u32, right: 0u32 };
    bump(@mutable p.left, @mutable p.right);
    p.left
}
"#;
    assert_accepted(disjoint_fields);

    let overlapping_fields = r#"
data Pair [copy] { left: u32; right: u32; }
machine bump(a: @mutable u32, b: @mutable u32) {
    $a = 1u32;
    $b = 2u32;
}
machine entry() -> u32 {
    mutable p: Pair = Pair { left: 0u32, right: 0u32 };
    bump(@mutable p.left, @mutable p.left);
    p.left
}
"#;
    assert_rejected(overlapping_fields);
}

#[test]
fn field_mutation_preserves_facts_about_unmodified_sibling_fields() {
    let positive = r#"
data Pair [copy] { left: u32; right: u32; }
machine need_five(v: u32) requires v == 5u32 {}
machine entry() {
    mutable p: Pair = Pair { left: 5u32, right: 1u32 };
    p.right = 9u32;
    need_five(p.left);
}
"#;
    assert_accepted(positive);

    let negative = r#"
data Pair [copy] { left: u32; right: u32; }
machine need_five(v: u32) requires v == 5u32 {}
machine entry() {
    mutable p: Pair = Pair { left: 5u32, right: 1u32 };
    p.left = 9u32;
    need_five(p.left);
}
"#;
    assert_rejected_unproved(negative);
}

#[test]
fn returned_views_require_input_lifetime_and_reject_local_backing() {
    let positive = r#"
machine tail<'a>(bytes: @'a [u8]) -> @'a [u8]
requires bytes.length >= 1u64
{
    @bytes[1u64..bytes.length]
}
machine entry(input: @[u8]) -> u64
requires input.length >= 1u64
{
    let rest: @[u8] = tail(input);
    rest.length
}
"#;
    assert_accepted(positive);

    let negative = r#"
machine bad_view<'a>(other: @'a [u8], x: u8) -> @'a [u8] {
    let local: [u8; 2] = [x, 2u8];
    @local[0u64..2u64]
}
machine entry(input: @[u8], x: u8) -> u64 {
    let escaped: @[u8] = bad_view(input, x);
    escaped.length
}
"#;
    let outcome = crate::test_pipeline::lower_source_with_core_entry(negative, Some("entry"))
        .map(|elab| judge(Ok(elab)));
    assert!(
        !matches!(outcome, Ok(Ok(RouteVerdict::Accepted(_)))),
        "returning a view of local storage must not be accepted: {outcome:?}"
    );
}

#[test]
fn array_indexing_requires_proved_bounds() {
    let positive = r#"
machine entry(arr: @[u32; 4], idx: u64) -> u32
requires idx < 4u64
{
    arr[idx]
}
"#;
    assert_accepted(positive);

    let negative = r#"
machine entry(arr: @[u32; 4], idx: u64) -> u32
requires idx <= 4u64
{
    arr[idx]
}
"#;
    assert_rejected_unproved(negative);
}

#[test]
fn ranked_recursion_accepts_decreasing_measure_and_rejects_non_decreasing_twin() {
    let positive = r#"
machine countdown(n: u64) -> u64
terminates by n
{
    transition n == 0u64 {
        true -> 0u64,
        false -> countdown(n - 1u64)
    }
}
machine entry(n: u64) -> u64 { countdown(n) }
"#;
    assert_accepted(positive);

    let non_decreasing = r#"
machine stall(n: u64) -> u64
terminates by n
{
    transition n == 0u64 {
        true -> 0u64,
        false -> stall(n)
    }
}
machine entry(n: u64) -> u64 { stall(n) }
"#;
    assert_rejected_unproved(non_decreasing);
}

#[test]
fn service_ceilings_reject_undeclared_boundary_reach() {
    let positive = r#"
boundary trait Clock {
    machine now() -> u64 reaches Clock;
}
machine entry() -> u64 reaches Clock {
    Clock::now()
}
"#;
    assert_accepted(positive);

    let negative = r#"
boundary trait Clock {
    machine now() -> u64 reaches Clock;
}
machine entry() -> u64 reaches none {
    Clock::now()
}
"#;
    match judge_entry(negative) {
        RouteVerdict::Rejected { exceeded, .. } if !exceeded.is_empty() => {}
        other @ RouteVerdict::Accepted(_)
        | other @ RouteVerdict::Rejected { .. }
        | other @ RouteVerdict::Incomplete(_)
        | other @ RouteVerdict::Unsupported(_)
        | other @ RouteVerdict::Laws(_)
        | other @ RouteVerdict::UnprovedLaws(_) => {
            panic!("expected exceeded service ceiling rejection, got {other:?}")
        }
    }
}

#[test]
fn standing_data_invariants_are_checked_at_construction_and_mutation() {
    let positive = r#"
data Positive [copy] requires value > 0u32 {
    value: u32;
}
machine entry() -> u32 {
    mutable p: Positive = Positive { value: 1u32 };
    p.value = 5u32;
    p.value
}
"#;
    let verdicts = judge_compilation_source(positive, Some("entry"));
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "valid Positive construction and store must accept: {verdicts:?}"
    );

    let bad_construct = positive.replace("value: 1u32", "value: 0u32");
    assert_rejected_unproved(&bad_construct);

    let bad_store = positive.replace("p.value = 5u32;", "p.value = 0u32;");
    assert_rejected_unproved(&bad_store);
}

#[test]
fn judge_publication_accepts_valid_side_table_compilation_and_rejects_unproved() {
    let valid =
        lower_entry_with_core("machine entry(x: u32) -> u32 requires x <= 10u32 { x + 1u32 }");
    let compilation =
        TerminalCompilation::Prepared(PreparedCompilation::new(RootPurpose::Execution, valid));
    assert!(
        judge_publication(compilation, Default::default()).is_ok(),
        "valid side-table compilation must publish"
    );

    let invalid = lower_entry_with_core("machine entry(x: u32) -> u32 { x + 1u32 }");
    let bad_compilation =
        TerminalCompilation::Prepared(PreparedCompilation::new(RootPurpose::Execution, invalid));
    assert!(
        judge_publication(bad_compilation, Default::default()).is_err(),
        "unproved arithmetic overflow must fail publication"
    );
}

#[test]
fn element_view_read_demands_entry_content_alongside_leaf_copy() {
    let source = r#"
public data Body [copy] {
    operation_count: u64;
    tail_count: u64;
}
public data Summary [copy] {
    first_operation: u64;
    body: Body;
}
machine entry(
    machines: @[Summary],
    limit: u64,
    index: u64
) -> u64 {
    let outcome: u64 = match index >= machines.length {
        true -> 0u64,
        false -> {
            let row_body: Summary = machines[index];
            let c: u64 = row_body.body.operation_count;
            let first: u64 = machines[index].first_operation;
            match first <= limit && c <= limit - first {
                true -> first + c,
                false -> 0u64
            }
        }
    };
    outcome
}
"#;
    let compilation = TerminalCompilation::Prepared(PreparedCompilation::new(
        RootPurpose::Execution,
        lower_entry_with_core(source),
    ));
    assert!(
        judge_publication(compilation, Default::default()).is_ok(),
        "guarded sum of element-view scalar read and copied-element field must discharge"
    );

    let bad_source = r#"
public data Body [copy] {
    operation_count: u64;
    tail_count: u64;
}
public data Summary [copy] {
    first_operation: u64;
    body: Body;
}
machine entry(
    machines: @[Summary],
    limit: u64,
    index: u64
) -> u64 {
    let outcome: u64 = match index >= machines.length {
        true -> 0u64,
        false -> {
            let row_body: Summary = machines[index];
            let c: u64 = row_body.body.operation_count;
            let first: u64 = machines[index].first_operation;
            match first <= limit {
                true -> first + c,
                false -> 0u64
            }
        }
    };
    outcome
}
"#;
    let bad_compilation = TerminalCompilation::Prepared(PreparedCompilation::new(
        RootPurpose::Execution,
        lower_entry_with_core(bad_source),
    ));
    assert!(
        judge_publication(bad_compilation, Default::default()).is_err(),
        "unguarded sum of element-view scalar read and copied-element field must fail closed"
    );
}

#[test]
fn arithmetic_on_an_indexed_read_preserves_the_exact_selector() {
    let source = r#"
machine read(entries: @[u64], index: u64, length: u64) -> u64
    requires index < entries.length
{
    let offset: u64 = entries[index + 0u64];
    let advanced: u64 = match offset <= length && 8u64 <= length - offset {
        true -> offset + 8u64,
        false -> 0u64
    };
    advanced
}
"#;
    let mut input = crate::test_pipeline::lower_entry_with_core(source);
    let checked = crate::discharge(&mut input, &mut crate::ProofSearchActivity::default()).unwrap();
    for machine in &input.module.machines {
        let result = checked.machines.get(machine.id).unwrap();
        for (obligation_id, verdict) in result.verdicts.iter() {
            assert!(verdict.is_ok(), "{obligation_id:?}: {verdict:?}");
        }
    }
}

#[test]
fn transported_structural_read_equality_preserves_disjunctive_bounds_and_rejects_cycles() {
    let check = |source: &str| -> Result<(), String> {
        let mut input = crate::test_pipeline::lower_entry_with_core(source);
        let checked = crate::discharge(&mut input, &mut crate::ProofSearchActivity::default())
            .map_err(|err| format!("{err:?}"))?;
        for machine in &input.module.machines {
            let result = checked.machines.get(machine.id).unwrap();
            for (obligation_id, verdict) in result.verdicts.iter() {
                if let Err(refusal) = verdict {
                    return Err(format!("{obligation_id:?}: {refusal:?}"));
                }
            }
        }
        Ok(())
    };

    let positive_source = r#"
data ValueShape [copy] { byte_size: u64; }
data Signature [copy] { shapes: [ValueShape; 256]; }
data Task [copy] { shape: u64; }
data ScanState [copy] { count: u64; member_size: u64; tasks: [Task; 64]; }

machine scan_hfa_bound(signature: @Signature, state: @mutable ScanState) -> u64 {
    let shape_index: u64 = state.tasks[0].shape;
    let out: u64 = match shape_index < 256 {
        false -> 0,
        true -> {
            let node: ValueShape = signature.shapes[shape_index];
            match {
                !(node.byte_size == 4 || node.byte_size == 8) || state.count >= 4 -> 0,
                state.count > 0 && node.byte_size == state.member_size -> state.count * state.member_size,
                _ -> 0
            }
        }
    };
    out
}
"#;
    assert_eq!(check(positive_source), Ok(()));

    // Negative twin 1: removing the `node.byte_size == state.member_size` equality must refuse.
    let missing_equality = positive_source.replace(
        "state.count > 0 && node.byte_size == state.member_size",
        "state.count > 0",
    );
    assert!(
        check(&missing_equality).is_err(),
        "unbounded member_size multiplication without equality must refuse"
    );

    // Negative twin 2: mutating `state.member_size` to an unbounded value after checking equality must refuse.
    let mutated_after_guard = positive_source
        .replace(
            "machine scan_hfa_bound(signature: @Signature, state: @mutable ScanState) -> u64 {",
            "machine scan_hfa_bound(signature: @Signature, state: @mutable ScanState, unbounded: u64) -> u64 {",
        )
        .replace(
            "state.count > 0 && node.byte_size == state.member_size -> state.count * state.member_size,",
            "state.count > 0 && node.byte_size == state.member_size -> { state.member_size = unbounded; state.count * state.member_size },",
        );
    assert!(
        check(&mutated_after_guard).is_err(),
        "mutating member_size after equality guard must refuse"
    );

    // Cycle-safety twin: `values[index] == index` must not cycle during alias registration.
    let self_indexed_source = r#"
data Table [copy] { values: [u64; 16]; }
machine self_indexed(table: @Table, index: u64) -> u64 {
    let out: u64 = match index < 16 {
        false -> 0,
        true -> match table.values[index] == index {
            true -> index + 1,
            false -> 0
        }
    };
    out
}
"#;
    assert_eq!(check(self_indexed_source), Ok(()));
}
