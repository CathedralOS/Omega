// Tests partial mathematical definitions, proof-body sequence retention, and
// pointwise strict-goal citations under `--check --verify`.

use super::program::invoke;

const SAMPLE: &str = include_str!("../../fixtures/partial_mathematics/pass/sample/main.omg");

#[test]
fn partial_mathematical_definition_preserves_the_bound_sequence() {
    let (output, report) = invoke(SAMPLE, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");

    let other = SAMPLE
        .replace("agrees(source:", "agrees(other: |cauchy|::Samples, source:")
        .replace("apply(sample(source)", "apply(sample(other)");
    let (output, report) = invoke(&other, &["--check", "--verify"]);
    assert!(
        !output.status.success() && report.contains("cannot prove ensures"),
        "{report}"
    );
}

#[test]
fn partial_mathematical_definition_checks_the_remaining_parameter() {
    let wrong = SAMPLE
        .replace("index: |nat|::Nat):", "index: |rat|::Rat):")
        .replace("= |cauchy|::sample(source, index);", "= index;");
    let (output, report) = invoke(&wrong, &["--check", "--verify"]);
    assert!(
        !output.status.success() && report.contains("does not match the required function type"),
        "{report}"
    );
}

#[test]
fn partial_mathematics_in_a_proof_body_retains_the_supplied_sequence() {
    let sample = include_str!("../../fixtures/partial_mathematics/pass/body/main.omg");
    let (output, report) = invoke(sample, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");
    let changed = sample
        .replace("agrees(source:", "agrees(other: |cauchy|::Samples, source:")
        .replace("read(source, index)", "read(other, index)");
    let (output, report) = invoke(&changed, &["--check", "--verify"]);
    assert!(
        !output.status.success() && report.contains("cannot prove ensures"),
        "{report}"
    );
}

#[test]
fn pointwise_citation_opens_a_stored_premise_only_for_its_strict_goal() {
    let sample = include_str!("../../fixtures/partial_mathematics/pass/strict/main.omg");
    let (output, report) = invoke(sample, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");
    let relevant = sample.replace(
        "|proof|::Squash::<|real|::Positive(input.samples)>",
        "|real|::Positive(input.samples)",
    );
    let unrelated = sample
        .replace("retains(input:", "retains(other: |cauchy|::Samples, input:")
        .replace("input.samples", "other");
    for rejected in [relevant, unrelated] {
        let (output, report) = invoke(&rejected, &["--check", "--verify"]);
        assert!(
            !output.status.success() && report.contains("cannot prove ensures"),
            "{report}"
        );
    }
}

#[test]
fn proof_definitions_check_unused_bodies_against_the_declared_result() {
    const IMPLICATION: &str =
        include_str!("../../fixtures/partial_mathematics/pass/implication/main.omg");
    for arguments in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(IMPLICATION, arguments);
        assert!(output.status.success(), "{report}");

        for (name, valid, invalid) in [
            ("retain", "): Premise = witness", "): Other = witness"),
            ("compose", "finish(step(initial))", "finish(initial)"),
            ("via_helper", "retain(P, Q, p)", "retain(Q, P, p)"),
            (
                "at_level",
                "): Goal = evidence_of_goal",
                "): Other = evidence_of_goal",
            ),
            ("at_point", "at_level::<v>", "at_level::<u>"),
            ("evaluate", "function(value)", "value"),
            ("via_inference", "evaluate::<A, B>", "evaluate::<B, A>"),
            (
                "retain_static",
                "): Claim = certificate",
                "): Claim = other_certificate",
            ),
            (
                "inferred_proposition",
                "::<Target, Fallback>",
                "::<Fallback, Target>",
            ),
            (
                "mixed_sorts",
                "::<goal_level, Goal, Goal>",
                "::<domain_level, Goal, Goal>",
            ),
            (
                "mixed_sorts",
                "::<goal_level, Goal, Goal>",
                "::<goal_level, Domain, Goal>",
            ),
        ] {
            let (output, report) = invoke(&IMPLICATION.replace(valid, invalid), arguments);
            assert_eq!(output.status.code(), Some(1), "{report}");
            assert!(
                report.contains(&format!(
                    "mathematical declaration `{name}` is not well formed"
                )) && report.contains("TypeMismatch"),
                "{report}"
            );
        }
    }
}

#[test]
fn named_argument_refusals_preserve_the_call_site_and_dependent_types() {
    let source =
        include_str!("../../fixtures/partial_mathematics/fail/dependent_argument/main.omg");
    let valid = source.replace("h: P(y)", "h: P(x)");
    let unary = source
        .replace("(a: X) -> P(a) -> P(a)", "P(x) -> P(x)")
        .replace("move(x, h)", "move(h)");
    let middle = source
        .replace("P(a) -> P(a)", "P(a) -> P(a) -> P(a)")
        .replace("move(x, h)", "move(x, h, h)");
    let nested = source.replace("move(x, h)", "move(x, move(x, h))");
    let shadow = source.replace("(a: X) -> P(a) -> P(a)", "(y: X) -> P(y) -> P(y)");
    // The second declaration uses the same term handles with x and y reversed.
    let separate = format!(
        "{valid}public let other<u: |proof|::Level, p: |proof|::Level, X: |proof|::Type<u>>(
    P: X -> |proof|::Strict<p>, y: X, x: X,
    send: (a: X) -> P(a) -> P(a), h: P(x)
): P(y) = send(y, h);"
    );
    // Q(a) and R(b) have identical indices in different scopes of one declaration.
    let shared = source.replace("move: (a: X) -> P(a) -> P(a), h: P(y)",
        "first: (a: X) -> (Q: X -> |proof|::Strict<p>) -> Q(a),\n    second: (b: P(y)) -> (R: X -> |proof|::Strict<p>) -> R(b), h: P(x)")
        .replace("move(x, h)", "h");
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&valid, flags);
        assert!(output.status.success(), "{report}");
        for (program, location, argument, expected, actual) in [
            (source, "5:19", "2 of move", "P(x)", "P(y)"),
            (&unary, "5:16", "1 of move", "P(x)", "P(y)"),
            (&middle, "5:19", "2 of move", "P(x)", "P(y)"),
            (&nested, "5:27", "2 of move", "P(x)", "P(y)"),
            (&shadow, "5:19", "2 of move", "P(x)", "P(y)"),
            (&separate, "9:19", "2 of send", "P(y)", "P(x)"),
            (&shared, "5:60", "1 of R", "X", "P(y)"),
        ] {
            let (output, report) = invoke(program, flags);
            assert_eq!(output.status.code(), Some(1), "{report}");
            assert!(report.contains(&format!("main.omg:{location}")), "{report}");
            assert!(report.contains("ArgumentTypeMismatch"), "{report}");
            assert!(
                report.contains(&format!("argument {argument} ")),
                "{report}"
            );
            assert!(
                report.contains(&format!("Expected {expected}, found {actual}")),
                "{report}"
            );
            assert!(!report.contains("arena_index"), "{report}");
        }
    }
}

#[test]
fn polymorphic_mathematical_match_checks_fields_recursion_and_higher_order_step() {
    let fold_template = |cons_body: &str| {
        format!(
            r#"
use {{omega}}/language/core/proof/foundation.omg as proof;

public data Items<I> {{
    case Nil;
    case Cons(head: I, tail: Items<I>);
}}

public let fold<u: |proof|::Level, I: |proof|::Type<u>>(
    seed: I, xs: Items<I>
): I =
    match xs {{
        Items::Nil -> seed,
        Items::Cons {{ head, tail }} -> {cons_body}
    }};
"#
        )
    };

    for arguments in [&["--check"][..], &["--check", "--verify"]] {
        // Structural recursion on the recursive field `tail` succeeds.
        let (output, report) = invoke(&fold_template("fold::<u, I>(seed, tail)"), arguments);
        assert!(output.status.success(), "{report}");

        // Nonrecursive constructor field `head` matches `seed: I` without `Type<u>` mismatch.
        let (output, report) = invoke(&fold_template("head"), arguments);
        assert!(output.status.success(), "{report}");

        // Invalid cycle on the original parameter `xs` is rejected at the recursion rule.
        let (output, report) = invoke(&fold_template("fold::<u, I>(seed, xs)"), arguments);
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert!(
            report.contains(
                "recursive mathematical call must use a recursive field and its original parameters"
            ),
            "{report}"
        );

        // List-valued branch `tail` is rejected at the match type obligation.
        let (output, report) = invoke(&fold_template("tail"), arguments);
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert!(
            report.contains("expects `I`") && report.contains("`Items<I>`"),
            "{report}"
        );
    }

    // Higher-order `step: I -> I -> I` with structural recursion checks and emits
    // a distinct saved kernel term when the well-typed body changes.
    let higher_order = |cons_body: &str| {
        format!(
            r#"
use {{omega}}/language/core/proof/foundation.omg as proof;

public data Items<I> {{
    case Nil;
    case Cons(head: I, tail: Items<I>);
}}

public let fold<u: |proof|::Level, I: |proof|::Type<u>>(
    seed: I, step: I -> I -> I, xs: Items<I>
): I =
    match xs {{
        Items::Nil -> seed,
        Items::Cons {{ head, tail }} -> {cons_body}
    }};

public data Envelope {{
    case Zero;
    case Succ(pred: Envelope);
}}

public machine envelope_refl(value: Envelope)
ensures |proof|::Identity::<Envelope>(value, value)
{{
}}

public machine main() {{
}}
"#
        )
    };

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "polymorphic-math-match-saved",
        false,
    )
    .unwrap();
    let emit_and_decode = |name: &str, body: &str| {
        let psi_path = scratch.path().join(format!("{name}.psi"));
        let psi_arg = psi_path.to_str().unwrap();
        let (output, report) = invoke(&higher_order(body), &["--emit-psi", psi_arg]);
        assert!(output.status.success(), "{report}");
        let bytes = std::fs::read(&psi_path).expect("emit-psi writes artifact");
        let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .expect("saved artifact decodes");
        let module = saved.semantic_module();
        let carrier = module
            .types
            .mathematical_carriers
            .iter()
            .find(|carrier| {
                module
                    .identities
                    .text(carrier.type_identity)
                    .is_some_and(|text| text.contains("Envelope"))
            })
            .expect("envelope mathematical carrier retained");
        let decoded = terminal_codec::decode_mathematical_proof_evidence(&carrier.carrier_key)
            .expect("saved mathematical evidence decodes");
        (carrier.carrier_key.clone(), decoded)
    };

    let (key_forward, decoded_forward) =
        emit_and_decode("forward", "step(head, fold::<u, I>(seed, step, tail))");
    let (key_swapped, decoded_swapped) =
        emit_and_decode("swapped", "step(fold::<u, I>(seed, step, tail), head)");
    let forward_def = decoded_forward
        .proof_evidence
        .signature
        .iter()
        .find(|decl| decl.level_arity == 1 && decl.body.is_some())
        .expect("saved signature contains polymorphic fold definition");
    let swapped_def = decoded_swapped
        .proof_evidence
        .signature
        .iter()
        .find(|decl| decl.level_arity == 1 && decl.body.is_some())
        .expect("saved signature contains swapped polymorphic fold definition");
    assert_eq!(forward_def.level_arity, 1);
    assert_eq!(swapped_def.level_arity, 1);
    assert_ne!(
        key_forward, key_swapped,
        "well-typed body replacement must change the saved mathematical definition bytes"
    );
}

#[test]
fn dependent_mathematical_match_specializes_constructors_and_recursive_hypotheses() {
    let at_first_source = |sort: &str, nil_arm: &str, cons_arm: &str| {
        format!(
            r#"
use {{omega}}/language/core/proof/foundation.omg as proof;

public data Items<X> {{
    case Nil;
    case Cons(head: X, tail: Items<X>);
}}

let first<u: |proof|::Level, X: |proof|::Type<u>>(z: X, xs: Items<X>): X =
    match xs {{
        Items::Nil -> z,
        Items::Cons {{ head, tail }} -> head
    }};

public let at_first<u: |proof|::Level, v: |proof|::Level, X: |proof|::Type<u>>(
    P: X -> |proof|::{sort}<v>, all: (x: X) -> P(x), z: X, xs: Items<X>
): P(first::<u, X>(z, xs)) =
    match xs {{
        Items::Nil -> {nil_arm},
        Items::Cons {{ head, tail }} -> {cons_arm}
    }};
"#
        )
    };

    for sort in ["Strict", "Type"] {
        // Specialized branches check cleanly for both strict and relevant results.
        let specialized = at_first_source(sort, "all(z)", "all(head)");
        for flags in [&["--check"][..], &["--check", "--verify"]] {
            let (output, report) = invoke(&specialized, flags);
            assert!(output.status.success(), "{sort}: {report}");
        }

        // Constant motive remains valid when all arms check against unspecialized P(first(z, xs)).
        let constant_motive = at_first_source(
            sort,
            "all(first::<u, X>(z, xs))",
            "all(first::<u, X>(z, xs))",
        );
        let (output, report) = invoke(&constant_motive, &["--check"]);
        assert!(output.status.success(), "{sort} constant motive: {report}");

        // Wrong nonempty arm `all(z)` must still be rejected by the kernel.
        let wrong_cons = at_first_source(sort, "all(z)", "all(z)");
        let (output, report) = invoke(&wrong_cons, &["--check"]);
        assert_eq!(output.status.code(), Some(1), "{sort} wrong cons: {report}");
        assert!(
            report.contains("mathematical declaration `at_first` is not well formed"),
            "{sort} wrong cons: {report}"
        );
    }

    // Unsupported dependency on a non-final matched parameter is diagnosed at the match.
    let non_final_dep = r#"
use {omega}/language/core/proof/foundation.omg as proof;

public data Items<X> {
    case Nil;
    case Cons(head: X, tail: Items<X>);
}

let first<u: |proof|::Level, X: |proof|::Type<u>>(z: X, xs: Items<X>): X =
    match xs {
        Items::Nil -> z,
        Items::Cons { head, tail } -> head
    };

public let at_first_non_final<u: |proof|::Level, v: |proof|::Level, X: |proof|::Type<u>>(
    P: X -> |proof|::Strict<v>, all: (x: X) -> P(x), xs: Items<X>, z: X
): P(first::<u, X>(z, xs)) =
    match xs {
        Items::Nil -> all(z),
        Items::Cons { head, tail } -> all(head)
    };
"#;
    let (output, report) = invoke(non_final_dep, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical match result depends on a non-final parameter"),
        "{report}"
    );

    // Dependent recursive fold-compatibility proof (`erase`) and its negative controls + saved Psi.
    let erase_source = |cons_arm: &str| {
        format!(
            r#"
use {{omega}}/language/core/proof/foundation.omg as proof;

public data Items<I> {{
    case Nil;
    case Cons(head: I, tail: Items<I>);
}}

public let fold<u: |proof|::Level, w: |proof|::Level,
    X: |proof|::Type<u>, I: |proof|::Type<w>>(
    seed: X, step: I -> X -> X, xs: Items<I>
): X =
    match xs {{
        Items::Nil -> seed,
        Items::Cons {{ head, tail }} -> step(head, fold::<u, w, X, I>(seed, step, tail))
    }};

public let erase<u: |proof|::Level, w: |proof|::Level, v: |proof|::Level,
    X: |proof|::Type<u>, W: |proof|::Type<u>, I: |proof|::Type<w>>(
    seed: W, one: X, extend: I -> W -> W, mul: I -> X -> X,
    value: W -> X, same: X -> X -> |proof|::Strict<v>,
    base: same(value(seed), one),
    next: (j: I) -> (t: W) -> (y: X) ->
        same(value(t), y) -> same(value(extend(j, t)), mul(j, y)),
    xs: Items<I>
): same(value(fold::<u, w, W, I>(seed, extend, xs)), fold::<u, w, X, I>(one, mul, xs)) =
    match xs {{
        Items::Nil -> base,
        Items::Cons {{ head, tail }} -> {cons_arm}
    }};

public data Envelope {{
    case Zero;
    case Succ(pred: Envelope);
}}

public machine envelope_refl(value: Envelope)
ensures |proof|::Identity::<Envelope>(value, value)
{{
}}

public machine main() {{
}}
"#
        )
    };

    let valid_erase = erase_source(
        "next(head, fold::<u, w, W, I>(seed, extend, tail), fold::<u, w, X, I>(one, mul, tail), \
         erase::<u, w, v, X, W, I>(seed, one, extend, mul, value, same, base, next, tail))",
    );
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&valid_erase, flags);
        assert!(output.status.success(), "{report}");
    }

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "dependent-math-match-saved",
        false,
    )
    .unwrap();
    let psi_path = scratch.path().join("erase.psi");
    let (output, report) = invoke(&valid_erase, &["--emit-psi", psi_path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(&psi_path).expect("emit-psi writes artifact");
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("saved artifact decodes");
    let module = saved.semantic_module();
    let carrier = module
        .types
        .mathematical_carriers
        .iter()
        .find(|carrier| {
            module
                .identities
                .text(carrier.type_identity)
                .is_some_and(|text| text.contains("Envelope"))
        })
        .expect("envelope carrier retained");
    let decoded = terminal_codec::decode_mathematical_proof_evidence(&carrier.carrier_key)
        .expect("saved mathematical evidence decodes");
    assert!(
        decoded
            .proof_evidence
            .signature
            .iter()
            .any(|decl| decl.level_arity == 3 && decl.body.is_some()),
        "saved signature must contain checked dependent `erase` proof definition"
    );

    // Wrong nonempty arm (`base`) must be rejected by the kernel.
    let wrong_erase_arm = erase_source("base");
    let (output, report) = invoke(&wrong_erase_arm, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical declaration `erase` is not well formed"),
        "{report}"
    );

    // Invalid cycle on `xs` must stay rejected at the recursion rule.
    let cyclic_erase = erase_source(
        "next(head, fold::<u, w, W, I>(seed, extend, tail), fold::<u, w, X, I>(one, mul, tail), \
         erase::<u, w, v, X, W, I>(seed, one, extend, mul, value, same, base, next, xs))",
    );
    let (output, report) = invoke(&cyclic_erase, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains(
            "recursive mathematical call must use a recursive field and its original parameters"
        ),
        "{report}"
    );
}
