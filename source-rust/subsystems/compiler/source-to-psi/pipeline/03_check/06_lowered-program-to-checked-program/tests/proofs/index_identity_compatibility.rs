//! End-to-end tests for separating fixed canonical index identity from
//! budgeted algebraic compatibility proofs and carrying generic compatibility
//! evidence through specialization (`wiki/drafts/designs/index_identity.md`,
//! `wiki/spec/proofs/contracts.md#stable-canonical-index-identity`).

#[path = "../support/source_handoff.rs"]
mod source;

use source::{Program, Verdict};

fn checked_with_policy(
    main: &str,
    policy: lowered_program_to_checked_program::ProofWorkPolicy,
) -> Result<Verdict, source::EarlierRefusal> {
    Program::try_of(&[("product/main.omg", main)])
        .map(|program| program.judged_with_policy(policy, |_| {}))
}

fn checked(main: &str) -> Result<Verdict, source::EarlierRefusal> {
    checked_with_policy(
        main,
        lowered_program_to_checked_program::ProofWorkPolicy::default(),
    )
}

#[track_caller]
fn accepted(main: &str) {
    let verdict = checked(main);
    assert!(matches!(verdict, Ok(Verdict::Accepted)), "{verdict:?}");
}

#[track_caller]
fn rejected(main: &str) -> String {
    match checked(main) {
        Ok(Verdict::Accepted) => panic!("expected program to be refused:\n{main}"),
        Ok(other) => format!("{other:?}"),
        Err(refusal) => format!("{}: {} at `{}`", refusal.stage, refusal.message, refusal.at),
    }
}

/// Core integer AC/unit forms share fixed canonical identity without needing
/// any user-law proof, for both domain-qualified scalars and same-family
/// indexed records.
#[test]
fn fixed_core_identity_admits_ac_and_unit_forms_without_user_laws() {
    accepted(
        "domain<T, const I: u64> T::Indexed<I>;
data Boxed<const N: u64> { value: i64; }

machine commute_domain<const A: u64, const B: u64>(raw: i64) -> i64 {
    let source: i64 in Indexed<A + B> = raw as +Indexed<A + B>;
    let moved: i64 in Indexed<B + A> = source;
    moved as -Indexed<B + A>
}

machine assoc_and_unit_record<const A: u64, const B: u64, const C: u64>(
    b: Boxed<(A + B) + (C + 0u64)>
) -> Boxed<A + (B + C)> {
    b
}

machine main() -> i64 {
    let x: i64 = commute_domain::<2u64, 3u64>(11i64);
    let b: Boxed<5u64> = Boxed::<2u64 + 3u64> { value: x };
    let c: Boxed<5u64> = assoc_and_unit_record::<1u64, 2u64, 2u64>(b);
    c.value
}
",
    );
}

/// Generic distributivity transport over user-selected trait operations
/// discharges on the generic check form and carries into specialization
/// without relying on integer arithmetic (the concrete supplier returns
/// constant 3). Omitting the distributivity law refuses the generic form even
/// though the concrete supplier's outputs happen to be equal.
#[test]
fn generic_distributivity_transport_carries_through_specialization_and_refuses_without_law() {
    let program = |trait_law: &str, impl_law: &str| {
        format!(
            "domain<T, const I: u64> T::Indexed<I>;
data Boxed<const N: u64> {{ value: i64; }}

trait IndexSemiring {{
    machine add(a: u64, b: u64) -> u64 reaches none;
    machine multiply(a: u64, b: u64) -> u64 reaches none;
    {trait_law}
}}

Canonical satisfies IndexSemiring {{
    machine add(a: u64, b: u64) -> u64 reaches none ensures result == 3u64 {{
        3u64
    }}
    machine multiply(a: u64, b: u64) -> u64 reaches none ensures result == 3u64 {{
        3u64
    }}
    {impl_law}
}}

machine rearrange_domain<const A: u64, const B: u64, const C: u64, const Algebra: IndexSemiring>(
    raw: i64
) -> i64 {{
    let source: i64 in Indexed<Algebra::multiply(A, Algebra::add(B, C))> =
        raw as +Indexed<Algebra::multiply(A, Algebra::add(B, C))>;
    let moved: i64 in Indexed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))> = source;
    moved as -Indexed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))>
}}

machine rearrange_record<const A: u64, const B: u64, const C: u64, const Algebra: IndexSemiring>(
    raw: i64
) -> i64 {{
    let input: Boxed<Algebra::multiply(A, Algebra::add(B, C))> =
        Boxed::<Algebra::multiply(A, Algebra::add(B, C))> {{ value: raw }};
    let moved: Boxed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))> = input;
    moved.value
}}

machine main() -> i64 {{
    let d: i64 = rearrange_domain::<2u64, 3u64, 4u64, Canonical>(41i64);
    rearrange_record::<2u64, 3u64, 4u64, Canonical>(d)
}}
"
        )
    };

    // Positive: trait declares distributivity; both domain and record transport
    // succeed generically and carry into the concrete specialization.
    let licensed = program(
        "machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));",
        "machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c)) {
        let bc: u64 = add(b, c);
        let _lhs: u64 = multiply(a, bc);
        let ab: u64 = multiply(a, b);
        let ac: u64 = multiply(a, c);
        let _rhs: u64 = add(ab, ac);
    }",
    );

    let lowered = Program::of(&licensed);
    lowered.judged(|_| {}).accepted();

    // Keeping the obligation in the same machine and row cannot license a
    // different scalar argument or a different operation in the goal.
    // Specialized const evaluation folds `Canonical`'s concrete indices to `3u64`,
    // so the open algebraic obligation lives on `rearrange_record`'s generic form.
    for change_operation in [false, true] {
        use semantic_vocabulary::{ClauseOperand, Proposition};
        let verdict = lowered.judged_lowered(|program| {
            let mut changed = false;
            let mut mutate = |elaboration: &mut terminal_check_tables::program::Elaboration| {
                for (_, machine) in elaboration.tables.machines.iter_mut() {
                    for equality in &mut machine.record_index_equalities {
                        let Proposition::DeclarationIdentity(goal) = equality else {
                            continue;
                        };
                        let ClauseOperand::Application {
                            declaration: sum, ..
                        } = goal.values[goal.right as usize].operand
                        else {
                            panic!("expected the expanded sum")
                        };
                        let ClauseOperand::Application {
                            declaration,
                            arguments,
                        } = &mut goal.values[goal.left as usize].operand
                        else {
                            panic!("expected the product")
                        };
                        if change_operation {
                            *declaration = sum;
                        } else {
                            arguments.swap(0, 1);
                        }
                        changed = true;
                    }
                }
            };
            if let Ok(closure) = program.closure.as_mut() {
                mutate(closure);
            }
            for form in &mut program.forms {
                if let Ok(elaborations) = form.forms.as_mut() {
                    for elaboration in elaborations {
                        mutate(elaboration);
                    }
                }
            }
            assert!(changed);
        });
        let rejection = verdict.rejected();
        assert!(
            rejection
                .unproved
                .iter()
                .any(|reason| reason.contains("RecordIndexCompatibility")),
            "{rejection:?}"
        );
    }

    // Negative twin: omitting the distributivity law refuses the generic body
    // even though `Canonical` returns constant 3 for both operations.
    let without_law = rejected(&program("", ""));
    assert!(
        without_law.contains("RecordIndexCompatibility") || without_law.contains("Unproved"),
        "expected unproved RecordIndexCompatibility refusal, got: {without_law}"
    );
}

/// Adding a reverse distributivity law (mutual distributivity) must not break
/// a valid forward distributivity compatibility proof.
#[test]
fn mutual_distributivity_preserves_forward_transport() {
    accepted(
        "domain<T, const I: u64> T::Indexed<I>;

trait MutualSemiring {
    machine add(a: u64, b: u64) -> u64 reaches none;
    machine multiply(a: u64, b: u64) -> u64 reaches none;
    machine mul_over_add(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));
    machine add_over_mul(a: u64, b: u64, c: u64) reaches none
    ensures add(a, multiply(b, c)) == multiply(add(a, b), add(a, c));
}

Canonical satisfies MutualSemiring {
    machine add(a: u64, b: u64) -> u64 reaches none ensures result == 3u64 { 3u64 }
    machine multiply(a: u64, b: u64) -> u64 reaches none ensures result == 3u64 { 3u64 }
    machine mul_over_add(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c)) {
        let bc: u64 = add(b, c);
        let _lhs: u64 = multiply(a, bc);
        let ab: u64 = multiply(a, b);
        let ac: u64 = multiply(a, c);
        let _rhs: u64 = add(ab, ac);
    }
    machine add_over_mul(a: u64, b: u64, c: u64) reaches none
    ensures add(a, multiply(b, c)) == multiply(add(a, b), add(a, c)) {
        let bc: u64 = multiply(b, c);
        let _lhs: u64 = add(a, bc);
        let ab: u64 = add(a, b);
        let ac: u64 = add(a, c);
        let _rhs: u64 = multiply(ab, ac);
    }
}

machine rearrange<const A: u64, const B: u64, const C: u64, const Algebra: MutualSemiring>(
    raw: i64
) -> i64 {
    let source: i64 in Indexed<Algebra::multiply(A, Algebra::add(B, C))> =
        raw as +Indexed<Algebra::multiply(A, Algebra::add(B, C))>;
    let moved: i64 in Indexed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))> = source;
    moved as -Indexed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))>
}

machine main() -> i64 {
    rearrange::<2u64, 3u64, 4u64, Canonical>(41i64)
}
",
    );
}

/// A distributivity law on a different supplier (`Other`) cannot license
/// rewriting `Algebra`'s operations.
#[test]
fn foreign_supplier_law_does_not_license_another_suppliers_operations() {
    let refusal = rejected(
        "domain<T, const I: u64> T::Indexed<I>;

trait UnlicensedOps {
    machine add(a: u64, b: u64) -> u64 reaches none;
    machine multiply(a: u64, b: u64) -> u64 reaches none;
}

trait LicensedOps {
    machine add(a: u64, b: u64) -> u64 reaches none;
    machine multiply(a: u64, b: u64) -> u64 reaches none;
    machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));
}

machine rearrange<
    const A: u64,
    const B: u64,
    const C: u64,
    const Algebra: UnlicensedOps,
    const Other: LicensedOps
>(raw: i64) -> i64 {
    let source: i64 in Indexed<Algebra::multiply(A, Algebra::add(B, C))> =
        raw as +Indexed<Algebra::multiply(A, Algebra::add(B, C))>;
    let moved: i64 in Indexed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))> = source;
    moved as -Indexed<Algebra::add(Algebra::multiply(A, B), Algebra::multiply(A, C))>
}
",
    );
    assert!(
        refusal.contains("RecordIndexCompatibility") || refusal.contains("Unproved"),
        "expected refusal for foreign supplier law, got: {refusal}"
    );
}

/// Raising `index_expansion_terms` unlocks a 4-term binomial expansion
/// `(A + B) * (C + D)` that is refused when the budget is capped at 3 terms.
#[test]
fn budgeted_algebra_proof_respects_index_expansion_terms() {
    let source = "domain<T, const I: u64> T::Indexed<I>;

trait RingOps {
    machine add(a: u64, b: u64) -> u64 reaches none;
    machine multiply(a: u64, b: u64) -> u64 reaches none;
    machine add_assoc(a: u64, b: u64, c: u64) reaches none
    ensures add(add(a, b), c) == add(a, add(b, c));
    machine add_comm(a: u64, b: u64) reaches none
    ensures add(a, b) == add(b, a);
    machine mul_comm(a: u64, b: u64) reaches none
    ensures multiply(a, b) == multiply(b, a);
    machine mul_distributes(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));
}

machine expand<
    const A: u64,
    const B: u64,
    const C: u64,
    const D: u64,
    const R: RingOps
>(raw: i64) -> i64 {
    let source: i64 in Indexed<R::multiply(R::add(A, B), R::add(C, D))> =
        raw as +Indexed<R::multiply(R::add(A, B), R::add(C, D))>;
    let moved: i64 in Indexed<R::add(
        R::add(R::multiply(A, C), R::multiply(A, D)),
        R::add(R::multiply(B, C), R::multiply(B, D))
    )> = source;
    moved as -Indexed<R::add(
        R::add(R::multiply(A, C), R::multiply(A, D)),
        R::add(R::multiply(B, C), R::multiply(B, D))
    )>
}
";

    let tight = checked_with_policy(
        source,
        lowered_program_to_checked_program::ProofWorkPolicy::with_index_expansion_terms(3),
    );
    assert!(
        !matches!(tight, Ok(Verdict::Accepted)),
        "expected 4-term expansion to be refused at budget 3, got: {tight:?}"
    );

    let enough = checked_with_policy(
        source,
        lowered_program_to_checked_program::ProofWorkPolicy::with_index_expansion_terms(4),
    );
    assert!(
        matches!(enough, Ok(Verdict::Accepted)),
        "expected 4-term expansion to succeed at budget 4, got: {enough:?}"
    );

    let default = checked_with_policy(
        source,
        lowered_program_to_checked_program::ProofWorkPolicy::default(),
    );
    assert!(
        matches!(default, Ok(Verdict::Accepted)),
        "expected 4-term expansion to preserve success at default budget 64, got: {default:?}"
    );
}

/// Infix trait operators (`A * (B + C)` vs `A * B + A * C`) refresh their
/// retained domain identities after operator-call rewriting, prove through the
/// trait's distributivity law, carry into specialization, and reject the
/// unlicensed twin.
#[test]
fn infix_open_index_distributivity_proves_and_carries_and_rejects_unlicensed_twin() {
    let program = |trait_law: &str, impl_law: &str| {
        format!(
            r#"domain<T, const I: u64> T::Indexed<I>;

trait IndexSemiring {{
    machine + add(a: u64, b: u64) -> u64 reaches none;
    machine * multiply(a: u64, b: u64) -> u64 reaches none;
    {trait_law}
}}

machine plus_index(a: u64, b: u64) -> u64
ensures result == 3
{{
    transition {{ _ -> 3 }}
}}

machine times_index(a: u64, b: u64) -> u64
ensures result == 3
{{
    transition {{ _ -> 3 }}
}}

Canonical satisfies IndexSemiring {{
    machine add(a: u64, b: u64) -> u64 reaches none
    ensures result == 3
    {{
        plus_index(a, b)
    }}
    machine multiply(a: u64, b: u64) -> u64 reaches none
    ensures result == 3
    {{
        times_index(a, b)
    }}
    {impl_law}
}}

machine rearrange<const A: u64, const B: u64, const C: u64, const Algebra: IndexSemiring>(
    raw: i64
) -> i64 {{
    let source: i64 in Indexed<A * (B + C)> = raw as +Indexed<A * (B + C)>;
    let moved: i64 in Indexed<A * B + A * C> = source;
    moved as -Indexed<A * B + A * C>
}}

machine main() crashes? Trap {{
    let raw: i64 = 41;
    let moved: i64 = rearrange::<2, 3, 4, Canonical>(raw);
    transition moved == 41 {{
        true -> done(),
        _ -> bad()
    }}
    machine done() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
        )
    };

    accepted(&program(
        "machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));",
        "machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c)) {
        let s: u64 = add(b, c);
        let lhs: u64 = multiply(a, s);
        let ab: u64 = multiply(a, b);
        let ac: u64 = multiply(a, c);
        let rhs: u64 = add(ab, ac);
    }",
    ));

    let without_law = rejected(&program("", ""));
    assert!(
        without_law.contains("RecordIndexCompatibility") || without_law.contains("Unproved"),
        "expected unlicensed infix twin to be rejected, got: {without_law}"
    );
}

/// Literal-linked neutral elements (`zero() == 0`) combine with directional
/// unit laws (`add(x, zero()) == x`) to discharge `A + 0 == A`, while refusing
/// the unlicensed opposite direction `0 + A == A`.
#[test]
fn literal_linked_identities_and_directional_units_work_and_refuse_wrong_side() {
    let source = r#"domain<T, const I: u64> T::Indexed<I>;

trait RightUnitAlgebra {
    machine + add(a: u64, b: u64) -> u64 reaches none;
    machine zero() -> u64 reaches none;
    machine zero_is_literal() reaches none
    ensures zero() == 0;
    machine right_unit(x: u64) reaches none
    ensures add(x, zero()) == x;
}

RightZero satisfies RightUnitAlgebra {
    machine add(a: u64, b: u64) -> u64 reaches none
    ensures result == a
    {
        a
    }
    machine zero() -> u64 reaches none
    ensures result == 0
    {
        0
    }
    machine zero_is_literal() reaches none
    ensures zero() == 0
    {
        let z: u64 = zero();
    }
    machine right_unit(x: u64) reaches none
    ensures add(x, zero()) == x
    {
        let z: u64 = zero();
        let sum: u64 = add(x, z);
    }
}

machine drop_right_zero<const A: u64, const Alg: RightUnitAlgebra>(raw: i64) -> i64 {
    let source: i64 in Indexed<A + 0> = raw as +Indexed<A + 0>;
    let moved: i64 in Indexed<A> = source;
    moved as -Indexed<A>
}

machine main() -> i64 {
    drop_right_zero::<5, RightZero>(41)
}
"#;
    accepted(source);

    let wrong_side = source.replace("Indexed<A + 0>", "Indexed<0 + A>");
    let refusal = rejected(&wrong_side);
    assert!(
        refusal.contains("RecordIndexCompatibility") || refusal.contains("Unproved"),
        "expected unlicensed left unit to be rejected, got: {refusal}"
    );
}

/// Non-commutative associative chains regroup cleanly and carry across
/// computed const index substitutions (`1 + 5`), while unlicensed operand
/// commutation is refused.
#[test]
fn noncommutative_associative_chain_and_computed_index_substitution() {
    let source = r#"domain<T, const I: u64> T::Indexed<I>;

trait AssocOnly {
    machine * combine(a: u64, b: u64) -> u64 reaches none;
    machine assoc(a: u64, b: u64, c: u64) reaches none
    ensures combine(combine(a, b), c) == combine(a, combine(b, c));
}

ConstCombine satisfies AssocOnly {
    machine combine(a: u64, b: u64) -> u64 reaches none
    ensures result == 7
    {
        7
    }
    machine assoc(a: u64, b: u64, c: u64) reaches none
    ensures combine(combine(a, b), c) == combine(a, combine(b, c))
    {
        let ab: u64 = combine(a, b);
        let lhs: u64 = combine(ab, c);
        let bc: u64 = combine(b, c);
        let rhs: u64 = combine(a, bc);
    }
}

machine regroup<const A: u64, const B: u64, const C: u64, const D: u64, const Alg: AssocOnly>(
    raw: i64
) -> i64 {
    let source: i64 in Indexed<((A * B) * C) * D> = raw as +Indexed<((A * B) * C) * D>;
    let moved: i64 in Indexed<A * (B * (C * D))> = source;
    moved as -Indexed<A * (B * (C * D))>
}

machine main() -> i64 {
    regroup::<1 + 5, 2, 3, 4, ConstCombine>(41)
}
"#;
    accepted(source);

    let commuted = source.replace("Indexed<A * (B * (C * D))>", "Indexed<A * (C * (B * D))>");
    let refusal = rejected(&commuted);
    assert!(
        refusal.contains("RecordIndexCompatibility") || refusal.contains("Unproved"),
        "expected unlicensed commutation to be rejected, got: {refusal}"
    );
}

/// Default `index_expansion_terms = 64` accepts a 64-summand expansion (and
/// stays accepted monotonically at 128), while a 65-summand expansion stops
/// with `BudgetExhausted` naming `index_expansion_terms`, `65`, and `64` and
/// succeeds when the allowance is raised to 128.
#[test]
fn index_compatibility_respects_64_vs_65_budget_boundary_and_monotone_allowance() {
    fn sum_doubling(depth: usize) -> String {
        let mut expr = "(B + C)".to_owned();
        for _ in 0..depth {
            expr = format!("({expr} + {expr})");
        }
        expr
    }
    let thirty_two = sum_doubling(4);
    let sixty_four_lhs = format!("A * ({thirty_two} + {thirty_two})");
    let sixty_four_rhs = format!("A * {thirty_two} + A * {thirty_two}");
    let sixty_five_lhs = format!("A * (({thirty_two} + {thirty_two}) + B)");
    let sixty_five_rhs = format!("(A * {thirty_two} + A * {thirty_two}) + A * B");

    let program = |lhs: &str, rhs: &str| {
        format!(
            r#"domain<T, const I: u64> T::Indexed<I>;

trait IndexSemiring {{
    machine + add(a: u64, b: u64) -> u64 reaches none;
    machine * multiply(a: u64, b: u64) -> u64 reaches none;
    machine add_assoc(a: u64, b: u64, c: u64) reaches none
    ensures add(add(a, b), c) == add(a, add(b, c));
    machine left_dist(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));
}}

ConstRing satisfies IndexSemiring {{
    machine add(a: u64, b: u64) -> u64 reaches none
    ensures result == 1
    {{
        1
    }}
    machine multiply(a: u64, b: u64) -> u64 reaches none
    ensures result == 1
    {{
        1
    }}
    machine add_assoc(a: u64, b: u64, c: u64) reaches none
    ensures add(add(a, b), c) == add(a, add(b, c))
    {{
        let ab: u64 = add(a, b);
        let lhs: u64 = add(ab, c);
        let bc: u64 = add(b, c);
        let rhs: u64 = add(a, bc);
    }}
    machine left_dist(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c))
    {{
        let bc: u64 = add(b, c);
        let lhs: u64 = multiply(a, bc);
        let ab: u64 = multiply(a, b);
        let ac: u64 = multiply(a, c);
        let rhs: u64 = add(ab, ac);
    }}
}}

machine expand<const A: u64, const B: u64, const C: u64, const Alg: IndexSemiring>(raw: i64) -> i64 {{
    let source: i64 in Indexed<{lhs}> = raw as +Indexed<{lhs}>;
    let moved: i64 in Indexed<{rhs}> = source;
    moved as -Indexed<{rhs}>
}}

machine main() -> i64 {{
    expand::<2, 3, 4, ConstRing>(41)
}}
"#
        )
    };

    let sixty_four_src = program(&sixty_four_lhs, &sixty_four_rhs);
    accepted(&sixty_four_src);
    let at_64_raised = checked_with_policy(
        &sixty_four_src,
        lowered_program_to_checked_program::ProofWorkPolicy::with_index_expansion_terms(128),
    );
    assert!(
        matches!(at_64_raised, Ok(Verdict::Accepted)),
        "expected monotone allowance 128 to preserve 64-summand success: {at_64_raised:?}"
    );

    let sixty_five_src = program(&sixty_five_lhs, &sixty_five_rhs);
    let at_65_verdicts = Program::try_of(&[("product/main.omg", &sixty_five_src)])
        .expect("65-summand program lowers")
        .judged_all_with_policy(
            lowered_program_to_checked_program::ProofWorkPolicy::default(),
            |_| {},
        );
    assert!(
        at_65_verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(source_compiler::test_support::checking::RouteVerdict::Incomplete(unproved))
                if unproved.iter().any(|failure| {
                    matches!(
                        failure.kind,
                        terminal_check_tables::obligations::ObligationKind::RecordIndexCompatibility { .. }
                    ) && matches!(failure.cause, terminal_check_tables::UnprovedCause::IndexExpansionTermsExhausted { limit: 64, requested: 65 })
                        && failure.detail.contains("index_expansion_terms")
                        && failure.detail.contains("65")
                        && failure.detail.contains("64")
                })
        )),
        "expected 65 summands to report BudgetExhausted with index_expansion_terms/65/64, got: {at_65_verdicts:?}"
    );
    let at_65_raised = checked_with_policy(
        &sixty_five_src,
        lowered_program_to_checked_program::ProofWorkPolicy::with_index_expansion_terms(128),
    );
    assert!(
        matches!(at_65_raised, Ok(Verdict::Accepted)),
        "expected 128-term budget to accept 65-summand expansion: {at_65_raised:?}"
    );
}

/// Trait conformance implementations checked as modular witnesses carry generic
/// `RecordIndexCompatibility` proofs into their specialized calls.
#[test]
fn modular_provider_witness_carries_generic_index_compatibility() {
    let program = |trait_law: &str, impl_law: &str| {
        format!(
            r#"domain<T, const I: u64> T::Indexed<I>;

trait IndexSemiring {{
    machine + add(a: u64, b: u64) -> u64 reaches none;
    machine * multiply(a: u64, b: u64) -> u64 reaches none;
    {trait_law}
}}

Canonical satisfies IndexSemiring {{
    machine add(a: u64, b: u64) -> u64 reaches none ensures result == 3 {{ 3 }}
    machine multiply(a: u64, b: u64) -> u64 reaches none ensures result == 3 {{ 3 }}
    {impl_law}
}}

machine rearrange<const A: u64, const B: u64, const C: u64, const Algebra: IndexSemiring>(
    raw: i64
) -> i64 {{
    let source: i64 in Indexed<A * (B + C)> = raw as +Indexed<A * (B + C)>;
    let moved: i64 in Indexed<A * B + A * C> = source;
    moved as -Indexed<A * B + A * C>
}}

trait SelectedObserve {{
    machine observe() -> i64 reaches none;
}}

FirstObserve satisfies SelectedObserve {{
    machine observe() -> i64 reaches none {{
        rearrange::<2, 3, 4, Canonical>(41)
    }}
}}

SecondObserve satisfies SelectedObserve {{
    machine observe() -> i64 reaches none {{
        rearrange::<2, 3, 4, Canonical>(41)
    }}
}}

machine main() -> i64 {{
    41
}}
"#
        )
    };

    accepted(&program(
        "machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c));",
        "machine distribute(a: u64, b: u64, c: u64) reaches none
    ensures multiply(a, add(b, c)) == add(multiply(a, b), multiply(a, c)) {
        let s: u64 = add(b, c);
        let lhs: u64 = multiply(a, s);
        let ab: u64 = multiply(a, b);
        let ac: u64 = multiply(a, c);
        let rhs: u64 = add(ab, ac);
    }",
    ));

    let without_law = rejected(&program("", ""));
    assert!(
        without_law.contains("RecordIndexCompatibility") || without_law.contains("Unproved"),
        "expected unlicensed provider witness twin to be rejected, got: {without_law}"
    );
}
