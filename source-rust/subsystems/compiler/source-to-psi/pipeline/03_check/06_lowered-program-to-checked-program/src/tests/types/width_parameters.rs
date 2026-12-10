//! Source formation keeps an integer width's actual const binder. A declared
//! carrier contributes a question, never the fact needed to answer it.

use crate::tests::boundary_calls::try_typed;
use crate::tests::*;

fn generic(text: &str) -> crate::lowering::Elaboration {
    let typed = try_typed(text).expect("the width is a static binder");
    let entry = crate::tests::boundary_calls::entry(&typed);
    crate::lowering::elaborate_generic(&typed, entry).expect("source elaborates")
}

fn widths(kind: &ObligationKind) -> bool {
    matches!(kind, ObligationKind::IntegerWidthPositive { .. })
}

fn positive(mut form: crate::lowering::Elaboration) {
    let discharged = discharge(&mut form, &mut crate::ProofSearchActivity::default())
        .expect("the actual width roster is valid");
    let questions = verdicts(&form, &discharged, 1, widths);
    assert_eq!(questions.len(), 1);
    let (question, verdict) = questions[0];
    assert_kernel_checked(&form, 1, question, proof_evidence(verdict));
    assert!(
        discharged
            .machines
            .get(id(1))
            .unwrap()
            .verdicts
            .iter()
            .all(|(_, verdict)| verdict.is_ok())
    );
}

fn missing_positive(text: &str) {
    match judge(Ok(generic(text))).expect("source has a valid reconstruction") {
        RouteVerdict::Rejected { unproved, .. } => {
            assert!(unproved.iter().any(|row| widths(&row.kind)), "{unproved:?}")
        }
        other => panic!("the width's positive entry question must fail: {other:?}"),
    }
}

#[test]
fn source_identity_uses_its_own_const_input_and_an_ordinary_kernel_proof() {
    let form = generic(
        "machine entry<const N: u64>(value: u<N>) -> u<N> requires N > 0u64 ensures result == value { value }",
    );
    let parameter = match form.module.machines[0].parameters[0].scalar_type {
        ScalarType::Integer(integer) => match integer.width() {
            Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) => parameter,
            other => panic!("the generic width stays rigid: {other:?}"),
        },
        other => panic!("the carrier is an integer: {other:?}"),
    };
    assert_eq!(parameter.owner, id(1));
    assert_eq!(parameter.value, ValueId::new(2).unwrap());
    assert_eq!(form.value_parameters.get(id(1)), Some(&1));
    positive(form);
}

#[test]
fn an_input_in_the_carrier_does_not_prove_its_width_positive() {
    for requirement in ["", "requires N == 0u64"] {
        missing_positive(&format!(
            "machine entry<const N: u64>(value: u<N>) -> u<N> {requirement} ensures result == value {{ value }}"
        ));
    }
}

#[test]
fn unread_borrowed_widths_have_the_same_formation_obligation() {
    positive(generic(
        "machine entry<const N: u64>(value: @u<N>) requires N > 0u64 {}",
    ));
    for requirement in ["", "requires N == 0u64"] {
        missing_positive(&format!(
            "machine entry<const N: u64>(value: @u<N>) {requirement} {{}}"
        ));
    }
}

#[test]
fn an_empty_array_still_requires_a_well_formed_element_carrier() {
    for (parameter, body) in [("value: [u<N>; 0]", ""), ("", "let value: [u<N>; 0];")] {
        positive(generic(&format!(
            "machine entry<const N: u64>({parameter}) requires N > 0u64 {{{body}}}"
        )));
        for requirement in ["", "requires N == 0u64"] {
            missing_positive(&format!(
                "machine entry<const N: u64>({parameter}) {requirement} {{{body}}}"
            ));
        }
    }
}

#[test]
fn borrowed_erased_and_affine_predecessors_do_not_renumber_the_width() {
    let form = generic(
        "data Token {} machine entry<const N: u64>(marker: @u32, prior [erased]: u32, token: Token, value: u<N>) -> u<N> requires N > 0u64 ensures result == value { value }",
    );
    assert_eq!(
        form.module.machines[0].erased_scalar_formals[0].id,
        ValueId::new(4).unwrap()
    );
    let subjects =
        terminal_check_tables::obligations::integer_width_parameters(&form.module).unwrap();
    assert_eq!(subjects, vec![(id(1), vec![ValueId::new(2).unwrap()])]);
    positive(form);
}

#[test]
fn a_runtime_binder_does_not_become_static_from_a_positive_requirement() {
    let refusal =
        try_typed("machine entry<N: u64>(value: u<N>) -> u<N> requires N > 0u64 { value }")
            .unwrap_err();
    assert!(refusal.message.contains("runtime value"), "{refusal:?}");
}

#[test]
fn a_positive_width_does_not_authorize_the_wrong_body_guarantee() {
    let mut form = generic(
        "machine entry<const N: u64>(value: u<N>) -> u<N> requires N > 0u64 ensures result != value { value }",
    );
    let discharged = discharge(&mut form, &mut crate::ProofSearchActivity::default()).unwrap();
    assert!(
        verdicts(&form, &discharged, 1, widths)
            .iter()
            .all(|(_, verdict)| verdict.is_ok())
    );
    assert!(
        verdicts(&form, &discharged, 1, guarantee)
            .iter()
            .any(|(_, verdict)| verdict.is_err())
    );
}

#[test]
fn an_ordinary_const_value_is_not_an_integer_width_use() {
    let mut form = generic("machine entry<const N: u64>(value: u32) -> u32 { value }");
    assert!(
        form.tables
            .machines
            .get(id(1))
            .unwrap()
            .obligations
            .iter()
            .all(|(_, row)| !widths(&row.kind))
    );
    let discharged = discharge(&mut form, &mut crate::ProofSearchActivity::default()).unwrap();
    assert!(
        discharged
            .machines
            .get(id(1))
            .unwrap()
            .verdicts
            .iter()
            .all(|(_, verdict)| verdict.is_ok())
    );
}

/// A width-generic body is judged at every width it admits: `value + 1`
/// fits `u<N>` under `value < limit`, whatever `N` is.
#[test]
fn a_bounded_successor_fits_every_width() {
    let verdict = judge(Ok(generic(
        "machine entry<const N: u64>(value: u<N>, limit: u<N>) -> u<N> requires N > 0u64 && value < limit { value + 1 }",
    )))
    .expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

fn unproved_range(text: &str) {
    match judge(Ok(generic(text))).expect("source has a valid reconstruction") {
        RouteVerdict::Rejected { unproved, .. } => assert!(
            unproved
                .iter()
                .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })),
            "{unproved:?}"
        ),
        other => panic!("a range no width admits must reject: {other:?}"),
    }
}

/// The twin drops `value < limit`: the largest `u<N>` has no successor
/// there, at any width.
#[test]
fn an_unbounded_successor_fits_no_width() {
    unproved_range(
        "machine entry<const N: u64>(value: u<N>, limit: u<N>) -> u<N> requires N > 0u64 { value + 1 }",
    );
}

/// `1` lands in `u<N>` from `N > 0`, which gives `2 <= 2^N`. In `i<N>` it
/// needs `2 <= 2^(N-1)`, which `N > 0` does not give: at `i1` there is no
/// one. "A generic body admitting `i1` cannot assume that positive one
/// inhabits its carrier."
#[test]
fn one_inhabits_every_unsigned_width_and_not_every_signed_one() {
    let verdict = judge(Ok(generic(
        "machine entry<const N: u64>() -> u<N> requires N > 0u64 { 1 }",
    )))
    .expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    unproved_range("machine entry<const N: u64>() -> i<N> requires N > 0u64 { 1 }");
    let verdict = judge(Ok(generic(
        "machine entry<const N: u64>() -> i<N> requires N > 1u64 { 1 }",
    )))
    .expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

/// Wholly anonymous calculations (`1 + 2`, `(7 / 2) * 2 as u<N>`, `1.0e0`,
/// `1 - 2`) land in parametric widths through the same checked cast as plain
/// integer literals: accepted when the width bound proves fit, rejected at
/// `OperationSafety` when it does not, and rejected when negative for `u<N>`.
#[test]
fn anonymous_calculations_land_in_parametric_widths_with_range_proofs() {
    for valid in [
        "machine entry<const N: u64>() -> u<N> requires N >= 2u64 { 1 + 2 }",
        "machine entry<const N: u64>() -> u<N> requires N >= 3u64 { ((7 / 2) * 2) as u<N> }",
        "machine entry<const N: u64>() -> i<N> requires N > 1u64 { 1.0e0 }",
        "machine entry<const N: u64>() -> i<N> requires N > 0u64 { 1 - 2 }",
    ] {
        let verdict = judge(Ok(generic(valid))).expect("source has a valid reconstruction");
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "expected acceptance for `{valid}`, got {verdict:?}"
        );
    }

    for unproved in [
        "machine entry<const N: u64>() -> u<N> requires N > 0u64 { 1 + 2 }",
        "machine entry<const N: u64>() -> u<N> requires N >= 2u64 { ((7 / 2) * 2) as u<N> }",
        "machine entry<const N: u64>() -> i<N> requires N > 0u64 { 1.0e0 }",
    ] {
        unproved_range(unproved);
    }

    let typed = try_typed("machine entry<const N: u64>() -> u<N> requires N >= 8u64 { 1 - 2 }")
        .expect("syntax and typing admit the candidate");
    let entry = crate::tests::boundary_calls::entry(&typed);
    let refusal = crate::lowering::elaborate_generic(&typed, entry)
        .expect_err("negative anonymous calculation must never fit unsigned u<N>");
    assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
    assert!(refusal.detail.contains("does not fit"), "{refusal:?}");
}

/// Parametric-width locals can be mutated across blocks and borrowed as
/// `@u<N>` / `@mutable u<N>`, keeping their width-positivity and write-range
/// obligations intact.
#[test]
fn parametric_width_locals_can_be_mutated_and_borrowed() {
    let valid_block_mutation =
        "machine entry<const N: u64>(value: u<N>) -> u<N> requires N > 0u64 ensures result == value {
            mutable copy: u<N> = value;
            transition true {
                true -> { copy = value; copy },
                false -> { copy }
            }
        }";
    let verdict =
        judge(Ok(generic(valid_block_mutation))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    missing_positive(
        "machine entry<const N: u64>(value: u<N>) -> u<N> {
            mutable copy: u<N> = value;
            transition true {
                true -> { copy = value; copy },
                false -> { copy }
            }
        }",
    );

    let valid_borrow =
        "machine entry<const N: u64>(value: u<N>) -> u<N> requires N > 0u64 ensures result == value {
             let local: u<N> = value;
             let r: @u<N> = @local;
             $r
         }";
    let verdict = judge(Ok(generic(valid_borrow))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let valid_mut_borrow = "machine entry<const N: u64>(value: u<N>) -> u<N> requires N > 0u64 {
             mutable local: u<N> = value;
             let r: @mutable u<N> = @mutable local;
             $r = 1;
             local
         }";
    let verdict = judge(Ok(generic(valid_mut_borrow))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    unproved_range(
        "machine entry<const N: u64>(value: i<N>) -> i<N> requires N > 0u64 {
             mutable local: i<N> = value;
             let r: @mutable i<N> = @mutable local;
             $r = 1;
             local
         }",
    );
}

/// Borrowing a runtime callable formal or local uses the callable's source
/// type reference for its home identity instead of refusing for lacking a
/// builtin scalar atom.
#[test]
fn callable_locals_can_be_borrowed_and_invoked_through_references() {
    let concrete = |text: &str| {
        let typed = try_typed(text).expect("source types cleanly");
        let entry = crate::tests::boundary_calls::entry(&typed);
        crate::lowering::elaborate_closure(&typed, entry)
    };
    let unproved_call = "
        data IncFn = machine(x: u32) -> u32 reaches none requires x < 100u32 ensures result == x + 1u32;
        machine inc(x: u32) -> u32 requires x < 100u32 ensures result == x + 1u32 { x + 1u32 }
        machine apply_ref(f: @IncFn, x: u32) -> u32 {
            let g: IncFn = $f;
            g(x)
        }
        machine entry() -> u32 {
            let f: IncFn = inc;
            apply_ref(@f, 41u32)
        }
    ";
    let verdict = judge(concrete(unproved_call)).expect("source has a valid reconstruction");
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "{verdict:?}"
    );

    let valid = "
        data IncFn = machine(x: u32) -> u32 reaches none requires x < 100u32 ensures result == x + 1u32;
        machine inc(x: u32) -> u32 requires x < 100u32 ensures result == x + 1u32 { x + 1u32 }
        machine apply_ref(f: @IncFn, x: u32) -> u32
            requires x < 100u32
            ensures result == x + 1u32
        {
            let g: IncFn = $f;
            g(x)
        }
        machine entry() -> u32 ensures result == 42u32 {
            let f: IncFn = inc;
            apply_ref(@f, 41u32)
        }
    ";
    let verdict = judge(concrete(valid)).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

/// Wholly anonymous calculations, decimal literals with integral values, wide
/// literals, and 128-bit mathematical anonymous expressions lower in contract
/// clauses targeting `u<N>` / `i<N>` and keep their kernel range obligations.
#[test]
fn parametric_width_anonymous_calculations_in_contracts() {
    let valid_implicit = "machine entry<const N: u64>(x: u<N>) -> u<N>
         requires N >= 4u64
         requires x < 1 + 2
         ensures result == 1 + 2
     { 1 + 2 }";
    let verdict = judge(Ok(generic(valid_implicit))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let valid_explicit_as = "machine entry<const N: u64>() -> u<N>
         requires N >= 4u64
         ensures result == (((7 / 2) * 2) as u<N>)
     { ((7 / 2) * 2) as u<N> }";
    let verdict = judge(Ok(generic(valid_explicit_as))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let valid_decimal = "machine entry<const N: u64>() -> u<N>
         requires N > 0u64
         ensures result == 1.0e0
     { 1.0e0 }";
    let verdict = judge(Ok(generic(valid_decimal))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let valid_signed_negative = "machine entry<const N: u64>() -> i<N>
         requires N >= 4u64
         ensures result == 1 - 2
     { 1 - 2 }";
    let verdict =
        judge(Ok(generic(valid_signed_negative))).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let concrete = |text: &str| {
        let typed = try_typed(text).expect("source types cleanly");
        let entry = crate::tests::boundary_calls::entry(&typed);
        crate::lowering::elaborate_closure(&typed, entry)
    };
    let valid_math_128 = "machine entry() -> u128
         ensures embed(result) == 18446744073709551615 + 1
     { 18446744073709551616u128 }";
    let verdict = judge(concrete(valid_math_128)).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let valid_math_128_negative = "machine entry() -> i128
         ensures embed(result) == 0 - 18446744073709551616
     { -18446744073709551616i128 }";
    let verdict =
        judge(concrete(valid_math_128_negative)).expect("source has a valid reconstruction");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let unformed_contract = |text: &str| match judge(Ok(generic(text)))
        .expect("source has a valid reconstruction")
    {
        RouteVerdict::Rejected { violations, .. } => assert!(
            !violations.is_empty(),
            "contract term whose value exceeds parametric width must reject during contract formation"
        ),
        other => panic!("an unproved parametric contract literal must reject: {other:?}"),
    };

    // Negative twin: `requires x < 1 + 2` cannot form when `N = 1` does not
    // admit `3` in `u<N>`.
    unformed_contract(
        "machine entry<const N: u64>(x: u<N>) -> u<N>
             requires N > 0u64
             requires x < 1 + 2
         { x }",
    );

    // Negative twin: `ensures result == (((7 / 2) * 2) as u<N>)` cannot form
    // when `N = 2` does not admit `7`.
    unformed_contract(
        "machine entry<const N: u64>() -> u<N>
             requires N >= 2u64
             ensures result == (((7 / 2) * 2) as u<N>)
         { 0 }",
    );

    // Negative twins: fractional decimal, unsigned negative anonymous
    // calculation, and non-exact anonymous remainder in a mathematical clause
    // are source violations rather than unserved lowering refusals.
    for (label, source) in [
        (
            "fractional decimal in integer contract",
            "machine entry<const N: u64>() -> u<N> requires N >= 4u64 ensures result == 1.5 { 1 }",
        ),
        (
            "negative anonymous calculation in unsigned parametric contract",
            "machine entry<const N: u64>() -> u<N> requires N >= 4u64 ensures result == 1 - 2 { 0 }",
        ),
        (
            "non-exact anonymous remainder in mathematical contract",
            "machine entry<const N: u64>() -> u<N> requires N >= 4u64 ensures embed(result) == 7 % 2 { 1 }",
        ),
    ] {
        let typed = try_typed(source).expect(label);
        let entry = crate::tests::boundary_calls::entry(&typed);
        let refusal = crate::lowering::elaborate_generic(&typed, entry).expect_err(label);
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation,
            "{label}: {refusal:?}"
        );
    }
}
