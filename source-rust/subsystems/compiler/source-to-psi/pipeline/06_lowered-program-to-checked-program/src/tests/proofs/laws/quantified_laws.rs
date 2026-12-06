use crate::tests::fuel_recursion::judged;
use crate::tests::*;

const COMPOSITION: &str = include_str!(
    "../../../../tests/fixtures/named_mathematical_definitions/pass/map_composition/main.omg"
);

fn verified_law(
    source: &str,
    name: &str,
    levels: u32,
) -> terminal_codec::DecodedMathematicalCertificate {
    let verdicts = judged(source, &[]);
    assert!(
        verdicts
            .iter()
            .all(|part| matches!(part, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{verdicts:?}"
    );
    let law = verdicts
        .iter()
        .find_map(|verdict| match verdict {
            RouteVerdict::Laws(signature) => signature.laws.iter().find(|law| law.machine == name),
            _ => None,
        })
        .expect("the producer checks the erased machine’s law");
    let mut proof = terminal_codec::decode_mathematical_certificate(&law.certificate)
        .expect("the serialized mathematical certificate");
    assert_eq!(proof.certificate.level_arity, levels);
    assert!(proof.certificate.context.is_empty());
    assert!(
        proof_admission::certificate_assumption_closure(&proof.arena, &proof.certificate)
            .is_empty()
    );
    proof_admission::verify_mathematical_certificate(
        &mut proof.arena,
        &proof.certificate,
        &mut Default::default(),
    )
    .expect("an independent checker verifies the quantified proof");
    proof
}

#[test]
fn erased_option_case_analysis_proves_map_composition_for_arbitrary_functions() {
    let mut proof = verified_law(COMPOSITION, "map_map", 3);
    let mut statement = proof.certificate.expected;
    for level in 0..3 {
        let proof_admission::Term::Pi { domain, codomain } = proof.arena.get(statement) else {
            panic!("the theorem quantifies each carrier type");
        };
        assert_eq!(
            proof.arena.get(domain),
            proof_admission::Term::Sort(proof_admission::Sort::Type(
                proof_admission::Level::Parameter(level)
            ))
        );
        statement = codomain;
    }
    // Opening the named proposition must leave both maps arbitrary.
    let proof_admission::Term::Pi { codomain, .. } = proof.arena.get(statement) else {
        panic!("the theorem quantifies the Option value");
    };
    let mut budget = Default::default();
    let signature = proof_admission::check_signature(
        &mut proof.arena,
        &proof.certificate.signature,
        &mut budget,
    )
    .unwrap();
    let mut functions =
        proof_admission::weak_head_normalize(&mut proof.arena, &signature, codomain, &mut budget)
            .unwrap();
    for name in ["f: A -> B", "g: B -> C"] {
        let proof_admission::Term::Pi { domain, codomain } = proof.arena.get(functions) else {
            panic!("the theorem must quantify {name}");
        };
        let proof_admission::Term::Pi {
            domain,
            codomain: result,
        } = proof.arena.get(domain)
        else {
            panic!("{name} must have a mathematical function type");
        };
        // In each successive context, the domain and result carrier both
        // sit three binders out, counting the function argument in the result.
        assert_eq!(proof.arena.get(domain), proof_admission::Term::Variable(3));
        assert_eq!(proof.arena.get(result), proof_admission::Term::Variable(3));
        functions = codomain;
    }
    assert!(matches!(
        proof.arena.get(functions),
        proof_admission::Term::Id { .. }
    ));
}

#[test]
fn a_lexical_proof_step_inherits_the_theorems_universes_and_carriers() {
    let source = COMPOSITION
        .replace("-> {}", "-> done()")
        .replace("\n    }\n}", "\n    }\n    machine done() {}\n}");
    let verdicts = judged(&source, &[]);
    assert!(
        verdicts
            .iter()
            .any(|part| matches!(part, RouteVerdict::Laws(signature)
        if signature.laws.iter().any(|law| law.machine == "map_map"))),
        "{verdicts:?}"
    );
    assert!(
        verdicts
            .iter()
            .all(|part| matches!(part, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{verdicts:?}"
    );
}

#[test]
fn two_maps_can_produce_a_present_value() {
    let source = COMPOSITION.replace(
        "map::<A, C>(compose::<A, B, C>(g, f), x));",
        "Option::None);",
    );
    let verdicts = judged(&source, &[]);
    assert!(
        verdicts
            .iter()
            .any(|part| matches!(part, RouteVerdict::UnprovedLaws(laws)
        if laws.iter().any(|law| law.machine == "map_map" && law.statement.contains("Some")))),
        "{verdicts:?}"
    );
}

#[test]
fn a_runtime_result_cannot_inspect_an_erased_option() {
    let source = format!(
        "{COMPOSITION}\npublic machine classify<A>(x [erased]: Option<A>) -> bool {{
        transition x {{ Option::None -> true, Option::Some {{ value }} -> false }}
    }}"
    );
    let verdicts = judged(&source, &[]);
    assert!(
        verdicts
            .iter()
            .any(|part| matches!(part, RouteVerdict::Rejected { violations, .. }
        if violations.iter().any(|violation| violation.statement.contains("runtime use of an erased binding") && violation.statement.contains("classify")))),
        "{verdicts:?}"
    );
}

#[test]
fn identity_over_an_inductive_value_checks_both_constructor_results() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/map_identity/main.omg"
    );
    verified_law(source, "map_id_apply", 1);

    let wrong = source.replace(
        "identity::<A>(), x), x);",
        "identity::<A>(), x), Option::None);",
    );
    let verdicts = judged(&wrong, &[]);
    assert!(
        verdicts.iter().any(|part| matches!(part,
        RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law|
            law.machine == "map_id_apply" && law.statement.contains("Some")))),
        "{verdicts:?}"
    );
}

#[test]
fn a_nested_finite_sum_keeps_its_constructor_payload_type() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/nested_option_join/main.omg"
    );
    verified_law(source, "join_join", 1);

    let false_law = source.replace(
        "join::<A>(map::<Option<Option<A>>, Option<A>>(join::<A>(), x)));",
        "Option::None);",
    );
    let verdicts = judged(&false_law, &[]);
    assert!(
        verdicts.iter().any(|part| matches!(part,
        RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law|
            law.machine == "join_join" && law.statement.contains("Some")))),
        "{verdicts:?}"
    );
}

#[test]
fn a_projected_field_keeps_its_bound_identity_carrier() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/product_field/main.omg"
    );
    verified_law(source, "fst_swap", 2);

    // In a homogeneous pair both projections have the same type and can differ.
    let homogeneous = source
        .replace(
            "Pair<A, B>): |proof|::Type<v>",
            "Pair<B, B>): |proof|::Type<v>",
        )
        .replace(
            "first::<B, A>(swap::<A, B>(p)), second::<A, B>(p)",
            "first::<B, B>(swap::<B, B>(p)), second::<B, B>(p)",
        )
        .replace("p [erased]: Pair<A, B>", "p [erased]: Pair<B, B>");
    verified_law(&homogeneous, "fst_swap", 2);
    let wrong = homogeneous.replace(", second::<B, B>(p));", ", first::<B, B>(p));");
    let verdicts = judged(&wrong, &[]);
    assert!(
        verdicts
            .iter()
            .any(|part| matches!(part, RouteVerdict::UnprovedLaws(laws)
        if laws.iter().any(|law| law.machine == "fst_swap" && law.statement.contains("Mk")))),
        "{verdicts:?}"
    );
}

#[test]
fn boolean_observations_preserve_the_two_carrier_universes() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/sum_boolean/main.omg"
    );
    verified_law(source, "is_left_inl", 2);
    verified_law(source, "is_left_swap", 2);
    for (name, original, replacement) in [
        (
            "is_left_inl",
            "(inl::<A, B>(a)), true",
            "(inl::<A, B>(a)), false",
        ),
        (
            "is_left_swap",
            ", is_right::<A, B>(s));",
            ", is_left::<A, B>(s));",
        ),
    ] {
        let false_goal = source.replace(original, replacement);
        let verdicts = judged(&false_goal, &[]);
        assert!(
            verdicts.iter().any(|part| matches!(part,
                RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law| law.machine == name))),
            "{verdicts:?}"
        );
    }
}

#[test]
fn a_recursive_mathematical_map_computes_on_cons() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/list_map/main.omg"
    );
    verified_law(source, "map_cons", 2);

    let false_law = source.replace("cons::<B>(f(a), map::<A, B>(f, xs))", "map::<A, B>(f, xs)");
    let verdicts = judged(&false_law, &[]);
    assert!(
        verdicts
            .iter()
            .any(|part| matches!(part, RouteVerdict::UnprovedLaws(laws)
        if laws.iter().any(|law| law.machine == "map_cons"))),
        "{verdicts:?}"
    );

    let definition = source.split_once("let cons").unwrap().0;
    for (call, reason) in [
        ("map::<A, B>(f, xs)", "recursive field"),
        ("map::<u, v, A, A>(f, tail)", "original parameters"),
        ("map::<v, u, A, B>(f, tail)", "changes its universes"),
    ] {
        let wrong = definition.replace("map::<A, B>(f, tail)", call);
        let verdicts = judged(&wrong, &[]);
        assert!(
            verdicts.iter().any(|part| match part {
                RouteVerdict::FallBack(refusal) => refusal.detail.contains(reason),
                RouteVerdict::Rejected { violations, .. } => violations
                    .iter()
                    .any(|violation| violation.statement.contains(reason)),
                _ => false,
            }),
            "{verdicts:?}"
        );
    }
}

#[test]
fn induction_uses_the_named_law_at_its_recursive_child() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/list_map/main.omg"
    );
    verified_law(source, "map_id", 1);
    verified_law(source, "map_map", 3);
    let uncited = source.replace("map_id::<u, A>(tail);", "");
    let verdicts = judged(&uncited, &[]);
    assert!(
        verdicts
            .iter()
            .any(|part| matches!(part, RouteVerdict::UnprovedLaws(laws)
        if laws.iter().any(|law| law.machine == "map_id" && law.statement.contains("Cons")))),
        "{verdicts:?}"
    );

    for (call, reason) in [
        (
            "map_map::<u, v, w, A, B, C>(xs)",
            "not a field of the dispatched case",
        ),
        (
            "map_map::<v, u, w, A, B, C>(tail)",
            "changes its universe or carrier arguments",
        ),
        (
            "map_map::<u, v, w, B, A, C>(tail)",
            "changes its universe or carrier arguments",
        ),
    ] {
        let wrong = source.replace("map_map::<u, v, w, A, B, C>(tail)", call);
        let verdicts = judged(&wrong, &[]);
        assert!(
            verdicts.iter().any(|part| match part {
                RouteVerdict::FallBack(refusal) => refusal.detail.contains(reason),
                RouteVerdict::Rejected { violations, .. } => violations
                    .iter()
                    .any(|violation| violation.statement.contains(reason)),
                _ => false,
            }),
            "{verdicts:?}"
        );
    }
}

#[test]
fn a_strict_result_fold_uses_the_proof_at_its_recursive_child() {
    let source = include_str!(
        "../../../../tests/fixtures/named_mathematical_definitions/pass/strict_fold/main.omg"
    );
    verified_law(source, "fold_cons", 2);

    // Proof irrelevance concerns the two proofs of P. It cannot identify
    // arbitrary observations of those proofs with a chosen data value.
    let false_law = source.replace(
        "observe(step(head, fold::<A, P>(base, step, tail)))",
        "head",
    );
    let verdicts = judged(&false_law, &[]);
    let law = crate::tests::seq_laws::unproved(&verdicts);
    assert_eq!(law.machine, "fold_cons");
    assert!(law.detail.contains("no available equality"));

    // Boxing cannot turn a value at an unrelated type into evidence of P.
    let invalid = source.replace("step(head, fold::<A, P>(base, step, tail))\n", "head\n");
    let verdicts = judged(&invalid, &[]);
    let law = crate::tests::seq_laws::unproved(&verdicts);
    assert_eq!(law.machine, "fold");
    assert_eq!(
        law.cause,
        terminal_check_tables::UnprovedCause::KernelRefused
    );
    assert!(law.detail.contains("TypeMismatch"));
}
