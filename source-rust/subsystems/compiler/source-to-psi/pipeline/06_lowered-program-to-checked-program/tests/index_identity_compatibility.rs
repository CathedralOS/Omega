//! End-to-end tests for separating fixed canonical index identity from
//! budgeted algebraic compatibility proofs and carrying generic compatibility
//! evidence through specialization (`wiki/drafts/designs/index_identity.md`,
//! `wiki/spec/proofs/contracts.md#stable-canonical-index-identity`).

#[path = "support/source_handoff.rs"]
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
    accepted(&program(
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
    ));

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
