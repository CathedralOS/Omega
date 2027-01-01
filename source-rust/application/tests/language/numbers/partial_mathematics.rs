// Tests partial mathematical definitions, proof-body sequence retention, and
// pointwise strict-goal citations under `--check --verify`.

use super::program::{invoke, project};
use platform_custody::temporary_directory::TemporaryDirectory;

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

    // Dependency on a non-final matched parameter now specializes cleanly and refuses wrong arms.
    let non_final_dep = |cons_arm: &str| {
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

public let at_first_non_final<u: |proof|::Level, v: |proof|::Level, X: |proof|::Type<u>>(
    P: X -> |proof|::Strict<v>, all: (x: X) -> P(x), xs: Items<X>, z: X
): P(first::<u, X>(z, xs)) =
    match xs {{
        Items::Nil -> all(z),
        Items::Cons {{ head, tail }} -> {cons_arm}
    }};
"#
        )
    };
    let pass_non_final = non_final_dep("all(head)");
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&pass_non_final, flags);
        assert!(output.status.success(), "{report}");
    }
    let fail_non_final = non_final_dep("all(z)");
    let (output, report) = invoke(&fail_non_final, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical declaration `at_first_non_final` is not well formed"),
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

#[test]
fn cross_module_mathematical_definitions_support_squash_box_empty_levels_and_refuse_mismatches() {
    const LOGIC: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Both<Left, Right> {
    case Pair(left: Left, right: Right);
}

public data Either<Left, Right> {
    case Left(value: Left);
    case Right(value: Right);
}

public let False(): |proof|::Strict<0> = |proof|::Empty;

public let Not<v: |proof|::Level>(Claim: |proof|::Strict<v>): |proof|::Strict<v> =
    (witness: Claim) -> False();

public let And<v: |proof|::Level>(
    Left: |proof|::Strict<v>,
    Right: |proof|::Strict<v>
): |proof|::Strict<v> =
    |proof|::Squash::<Both<|proof|::Box::<Left>, |proof|::Box::<Right>>>;

public let Or<v: |proof|::Level>(
    Left: |proof|::Strict<v>,
    Right: |proof|::Strict<v>
): |proof|::Strict<v> =
    |proof|::Squash::<Either<|proof|::Box::<Left>, |proof|::Box::<Right>>>;

public let ExcludedMiddle<v: |proof|::Level>(): |proof|::Strict<v + 1> =
    (Claim: |proof|::Strict<v>) -> Or::<v>(Claim, Not::<v>(Claim));
"#;

    const MAIN_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use logic.omg as logic;

public let contrapositive_imported<
    Premise: |proof|::Strict<0>,
    Conclusion: |proof|::Strict<0>
>(
    forward: Premise -> Conclusion,
    refute_conclusion: |logic|::Not<0>(Conclusion),
    premise: Premise
): |logic|::False() = refute_conclusion(forward(premise));

public let disjunctive_claim<
    Left: |proof|::Strict<0>,
    Right: |proof|::Strict<0>
>(): |proof|::Strict<0> =
    |logic|::Or::<0>(|logic|::Not::<0>(Left), |logic|::Not::<0>(Right));
"#;

    for flags in [
        &["--check", "main.omg"][..],
        &["--check", "--verify", "main.omg"],
    ] {
        let (_, output, report) = crate::program::project::stage_and_run(
            "cross-module-math-defs-pass",
            &[("logic.omg", LOGIC), ("main.omg", MAIN_PASS)],
            flags,
        );
        assert!(output.status.success(), "{report}");
    }

    let main_fail = MAIN_PASS.replacen(
        "refute_conclusion(forward(premise))",
        "refute_conclusion(premise)",
        1,
    );
    let (_, output, report) = crate::program::project::stage_and_run(
        "cross-module-math-defs-fail",
        &[("logic.omg", LOGIC), ("main.omg", &main_fail)],
        &["--check", "--verify", "main.omg"],
    );
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical declaration `contrapositive_imported` is not well formed")
            && report.contains("ArgumentTypeMismatch"),
        "{report}"
    );
}

#[test]
fn external_importer_of_core_real_exponential_and_cauchy_pack_compiles() {
    const SOURCE: &str = r#"use {omega}/language/core/math/cauchy.omg as cauchy;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/rat.omg as rat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/math/real_exponential.omg as real_exp;

public machine constant_samples(value: |rat|::Rat) -> |cauchy|::Samples {
    |cauchy|::pack::<|rat|::Rat, |cauchy|::repeat>(|cauchy|::constant(value))
}

public machine exp_zero() -> |real|::Real {
    |real_exp|::exponential(|nat|::Nat::Zero, |nat|::Nat::Succ { prev: |nat|::Nat::Zero })
}
"#;
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }
}

#[test]
fn plain_inductives_and_reverted_dependent_hypotheses_check_and_refuse_mismatches() {
    const SOURCE_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Items<Element> {
    case Nil;
    case Cons(head: Element, tail: Items<Element>);
}

public data Kind {
    case Good;
    case Bad;
}

public let fold<
    u: |proof|::Level,
    w: |proof|::Level,
    Acc: |proof|::Type<u>,
    Element: |proof|::Type<w>
>(
    seed: Acc,
    step: Element -> Acc -> Acc,
    xs: Items<Element>
): Acc =
    match xs {
        Items::Nil -> seed,
        Items::Cons { head, tail } -> step(head, fold::<u, w, Acc, Element>(seed, step, tail))
    };

public let classify<Carrier: |proof|::Type<0>>(
    Valid: Carrier -> |proof|::Strict<0>,
    Goal: Carrier -> |proof|::Strict<0>,
    base_val: Carrier,
    attach: Kind -> Carrier -> Carrier,
    base_goal: Goal(base_val),
    tail_valid: (head: Kind) -> (rest: Carrier) -> Valid(attach(head, rest)) -> Valid(rest),
    bad_impossible: (rest: Carrier) -> Valid(attach(Kind::Bad, rest)) -> Goal(attach(Kind::Bad, rest)),
    good_step: (rest: Carrier) -> Valid(attach(Kind::Good, rest)) -> Goal(rest) -> Goal(attach(Kind::Good, rest)),
    xs: Items<Kind>,
    valid: Valid(fold::<0, 0, Carrier, Kind>(base_val, attach, xs))
): Goal(fold::<0, 0, Carrier, Kind>(base_val, attach, xs)) =
    match xs {
        Items::Nil -> base_goal,
        Items::Cons { head, tail } ->
            match head {
                Kind::Good ->
                    good_step(
                        fold::<0, 0, Carrier, Kind>(base_val, attach, tail),
                        valid,
                        classify::<Carrier>(
                            Valid,
                            Goal,
                            base_val,
                            attach,
                            base_goal,
                            tail_valid,
                            bad_impossible,
                            good_step,
                            tail,
                            tail_valid(
                                Kind::Good,
                                fold::<0, 0, Carrier, Kind>(base_val, attach, tail),
                                valid
                            )
                        )
                    ),
                Kind::Bad ->
                    bad_impossible(
                        fold::<0, 0, Carrier, Kind>(base_val, attach, tail),
                        valid
                    )
            }
    };
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(SOURCE_PASS, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative twin: pass `Kind::Bad` instead of `Kind::Good` to `tail_valid` in the `Kind::Good` arm.
    let source_fail = SOURCE_PASS.replacen(
        "tail_valid(\n                                Kind::Good,",
        "tail_valid(\n                                Kind::Bad,",
        1,
    );
    let (output, report) = invoke(&source_fail, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical declaration `classify` is not well formed")
            && report.contains("ArgumentTypeMismatch"),
        "{report}"
    );
}

#[test]
fn core_math_nat_dependent_induction_checks_and_refuses_mismatches() {
    const SOURCE_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let nat_induction<Carrier: |proof|::Type<0>>(
    bound_at: |nat|::Nat -> Carrier,
    Property: |nat|::Nat -> Carrier -> |proof|::Strict<0>,
    base_case: Property(|nat|::Nat::Zero, bound_at(|nat|::Nat::Zero)),
    step_case:
        (prev: |nat|::Nat) ->
        Property(prev, bound_at(prev)) ->
        Property(|nat|::Nat::Succ { prev: prev }, bound_at(|nat|::Nat::Succ { prev: prev })),
    steps: |nat|::Nat
): Property(steps, bound_at(steps)) =
    match steps {
        |nat|::Nat::Zero -> base_case,
        |nat|::Nat::Succ { prev } ->
            step_case(
                prev,
                nat_induction::<Carrier>(bound_at, Property, base_case, step_case, prev)
            )
    };
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(SOURCE_PASS, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative twin: pass `|nat|::Nat::Zero` instead of `prev` to `step_case`.
    let source_fail = SOURCE_PASS.replacen(
        "step_case(\n                prev,",
        "step_case(\n                |nat|::Nat::Zero,",
        1,
    );
    let (output, report) = invoke(&source_fail, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical declaration `nat_induction` is not well formed")
            && report.contains("ArgumentTypeMismatch"),
        "{report}"
    );
}

#[test]
fn generic_data_constructor_arguments_infer_expected_domain_and_refuse_mismatches() {
    const SOURCE_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Items<Element> {
    case Nil;
    case Cons(head: Element, tail: Items<Element>);
}

public let items_predicate_induction<Element: |proof|::Type<0>>(
    Property: Items<Element> -> |proof|::Strict<0>,
    base_case: Property(Items::Nil),
    step_case:
        (head: Element) -> (tail: Items<Element>) ->
        Property(tail) ->
        Property(Items::Cons { head: head, tail: tail }),
    xs: Items<Element>
): Property(xs) =
    match xs {
        Items::Nil -> base_case,
        Items::Cons { head, tail } ->
            step_case(
                head,
                tail,
                items_predicate_induction::<Element>(Property, base_case, step_case, tail)
            )
    };
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(SOURCE_PASS, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative twin: pass `Items::Nil` instead of `tail` to `step_case`.
    let source_fail = SOURCE_PASS.replacen(
        "step_case(\n                head,\n                tail,",
        "step_case(\n                head,\n                Items::Nil,",
        1,
    );
    let (output, report) = invoke(&source_fail, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("mathematical declaration `items_predicate_induction` is not well formed")
            && report.contains("ArgumentTypeMismatch"),
        "{report}"
    );
}

#[test]
fn generic_data_variant_matching_type_parameter_name_resolves_and_refuses_mismatches() {
    const SOURCE_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Either<Left, Right> {
    case Left(value: Left);
    case Right(value: Right);
}

public let either_eliminator<
    IdxN: |proof|::Type<0>,
    IdxM: |proof|::Type<0>,
    Carrier: |proof|::Type<0>
>(
    InSet: Carrier -> |proof|::Strict<0>,
    left_row: IdxN -> Carrier,
    right_row: IdxM -> Carrier,
    ext_row: Either<IdxN, IdxM> -> Carrier,
    left_transport: (i: IdxN) -> InSet(left_row(i)) -> InSet(ext_row(Either::Left { value: i })),
    right_transport: (j: IdxM) -> InSet(right_row(j)) -> InSet(ext_row(Either::Right { value: j })),
    hy: (i: IdxN) -> InSet(left_row(i)),
    hz: (j: IdxM) -> InSet(right_row(j)),
    idx: Either<IdxN, IdxM>
): InSet(ext_row(idx)) =
    match idx {
        Either::Left { value } -> left_transport(value, hy(value)),
        Either::Right { value } -> right_transport(value, hz(value))
    };
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(SOURCE_PASS, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative twin: swap `Either::Right` into `left_transport` so the match arm disagrees with the motive.
    let source_fail = SOURCE_PASS.replacen(
        "InSet(ext_row(Either::Left { value: i }))",
        "InSet(ext_row(Either::Right { value: i }))",
        1,
    );
    let (output, report) = invoke(&source_fail, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("ArgumentTypeMismatch") || report.contains("not well formed"),
        "{report}"
    );
}

#[test]
fn on_demand_conformance_laws_keep_operand_licenses_before_distributivity() {
    // Regression: when a record-carrier law (`rat_mul_one_right`) lowers
    // `nat::mul_comm` -> `nat::add_comm` / `nat::add_assoc` on demand before
    // a later law triggers `CommutativeSemiring<Nat>` licensing, `add_comm` and
    // `add_assoc` must still be registered in `signature.licenses` so
    // `core/math/nat.omg`'s `mul_distributes` and `mul_distributes_right` check.
    const SOURCE_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public data SignedRat {
    pos: |nat|::Nat;
}

public machine rat_one() -> SignedRat {
    (SignedRat { pos: |nat|::Nat::Succ { prev: |nat|::Nat::Zero } })
}

public machine rat_mul(
    left: SignedRat,
    right: SignedRat
) -> SignedRat {
    (SignedRat { pos: |nat|::mul(left.pos, right.pos) })
}

public machine rat_mul_one_right(
    value: SignedRat
)
    ensures |proof|::Identity::<SignedRat>(rat_mul(value, rat_one()), value)
{
    nat_mul_one_right(value.pos);
}

public machine nat_mul_one_right(
    count: |nat|::Nat
)
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::mul(count, |nat|::Nat::Succ { prev: |nat|::Nat::Zero }),
        count
    )
{
    |nat|::mul_comm(count, |nat|::Nat::Succ { prev: |nat|::Nat::Zero });
    |nat|::add_zero_right(count);
}

public machine nat_add_succ_right(
    left: |nat|::Nat,
    right: |nat|::Nat
)
    terminates by left
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::add(left, |nat|::Nat::Succ { prev: right }),
        |nat|::Nat::Succ { prev: |nat|::add(left, right) }
    )
{
    transition left {
        |nat|::Nat::Zero -> base_case(),
        |nat|::Nat::Succ { prev } -> step_case(prev, right)
    }

    machine base_case() {
    }

    machine step_case(
        previous: |nat|::Nat,
        rhs: |nat|::Nat
    ) {
        nat_add_succ_right(previous, rhs);
    }
}
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(SOURCE_PASS, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative twin: drop the `nat_mul_one_right(value.pos)` citation so the
    // record-carrier law itself is refused rather than silently licensed.
    let source_fail = SOURCE_PASS.replacen("    nat_mul_one_right(value.pos);\n", "", 1);
    let (output, report) = invoke(&source_fail, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for `rat_mul_one_right`"),
        "{report}"
    );
}

#[test]
fn proof_foundation_empty_box_and_squash_operations_check_and_reject_invalid_uses() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Both<Left, Right> {
    case Pair(left: Left, right: Right);
}

public data Either<Left, Right> {
    case Left(value: Left);
    case Right(value: Right);
}

public let And<level: |proof|::Level>(
    Left: |proof|::Strict<level>,
    Right: |proof|::Strict<level>
): |proof|::Strict<level> =
    |proof|::Squash::<Both<|proof|::Box::<Left>, |proof|::Box::<Right>>>;

public let Or<level: |proof|::Level>(
    Left: |proof|::Strict<level>,
    Right: |proof|::Strict<level>
): |proof|::Strict<level> =
    |proof|::Squash::<Either<|proof|::Box::<Left>, |proof|::Box::<Right>>>;

public let absurd_strict<level: |proof|::Level, Goal: |proof|::Strict<level>>(
    contradiction: |proof|::Empty
): Goal =
    |proof|::absurd(contradiction);

public let absurd_type<level: |proof|::Level, Goal: |proof|::Type<level>>(
    contradiction: |proof|::Empty
): Goal =
    |proof|::absurd(contradiction);

public let absurd_explicit<level: |proof|::Level, Goal: |proof|::Type<level>>(
    contradiction: |proof|::Empty
): Goal =
    |proof|::absurd::<Goal>(contradiction);

public let consume_dependent<
    level: |proof|::Level,
    Carrier: |proof|::Type<level>
>(
    family: Carrier -> |proof|::Strict<level>,
    target: Carrier,
    evidence: family(target)
): family(target) = evidence;

public let propagate_absurd_through_dependent_call<
    level: |proof|::Level,
    Carrier: |proof|::Type<level>
>(
    family: Carrier -> |proof|::Strict<level>,
    target: Carrier,
    contradiction: |proof|::Empty
): family(target) =
    consume_dependent::<level, Carrier>(family, target, |proof|::absurd(contradiction));

public let box_roundtrip<level: |proof|::Level, Claim: |proof|::Strict<level>>(
    evidence: Claim
): Claim =
    |proof|::unbox(|proof|::box(evidence));

public let open_box_into_type<
    claim_level: |proof|::Level,
    result_level: |proof|::Level,
    Claim: |proof|::Strict<claim_level>
>(
    boxed: |proof|::Box<Claim>,
    motive: |proof|::Box<Claim> -> |proof|::Type<result_level>,
    prove: (evidence: Claim) -> motive(|proof|::box(evidence))
): motive(boxed) =
    |proof|::open_box(boxed, motive, prove);

public let open_box_into_strict<
    claim_level: |proof|::Level,
    result_level: |proof|::Level,
    Claim: |proof|::Strict<claim_level>
>(
    boxed: |proof|::Box<Claim>,
    motive: |proof|::Box<Claim> -> |proof|::Strict<result_level>,
    prove: (evidence: Claim) -> motive(|proof|::box(evidence))
): motive(boxed) =
    |proof|::open_box(boxed, motive, prove);

public let and_intro<
    level: |proof|::Level,
    Left: |proof|::Strict<level>,
    Right: |proof|::Strict<level>
>(
    left: Left,
    right: Right
): And<level>(Left, Right) =
    |proof|::squash(Both::Pair {
        left: |proof|::box(left),
        right: |proof|::box(right),
    });

let pair_left<
    level: |proof|::Level,
    Left: |proof|::Strict<level>,
    Right: |proof|::Strict<level>
>(
    pair: Both<|proof|::Box<Left>, |proof|::Box<Right>>
): Left =
    match pair {
        Both::Pair { left, right as _ } -> |proof|::unbox(left)
    };

public let and_left<
    level: |proof|::Level,
    Left: |proof|::Strict<level>,
    Right: |proof|::Strict<level>
>(
    both: And<level>(Left, Right)
): Left =
    |proof|::open_squash(both, pair_left::<level, Left, Right>);

public let or_left<
    level: |proof|::Level,
    Left: |proof|::Strict<level>,
    Right: |proof|::Strict<level>
>(
    left: Left
): Or<level>(Left, Right) =
    |proof|::squash(Either::Left { value: |proof|::box(left) });

let squash_converted<
    input_level: |proof|::Level,
    output_level: |proof|::Level,
    Input: |proof|::Type<input_level>,
    Output: |proof|::Type<output_level>
>(
    convert: Input -> Output,
    witness: Input
): |proof|::Squash<Output> =
    |proof|::squash(convert(witness));

public let map_existence<
    input_level: |proof|::Level,
    output_level: |proof|::Level,
    Input: |proof|::Type<input_level>,
    Output: |proof|::Type<output_level>
>(
    present: |proof|::Squash<Input>,
    convert: Input -> Output
): |proof|::Squash<Output> =
    |proof|::open_squash(
        present,
        squash_converted::<input_level, output_level, Input, Output>(convert)
    );
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative 1: Squash witness extraction into `Type` must reject.
    const BAD_SQUASH_EXTRACT: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let identity_value<Carrier: |proof|::Type<0>>(value: Carrier): Carrier = value;

public let extract<Carrier: |proof|::Type<0>>(
    present: |proof|::Squash<Carrier>
): Carrier =
    |proof|::open_squash(present, identity_value::<Carrier>);
"#;
    let (output, report) = invoke(BAD_SQUASH_EXTRACT, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 2: Ordinary fieldless record `data Tag {}` is NOT `|proof|::Empty`.
    const BAD_EMPTY_RECORD: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Tag {}

public let fake_false(): |proof|::Strict<0> = Tag;
"#;
    let (output, report) = invoke(BAD_EMPTY_RECORD, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 3: `|proof|::box` requires a `Strict` proposition, not a `Type` carrier.
    const BAD_BOX_OF_TYPE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad_box<Carrier: |proof|::Type<0>>(
    value: Carrier
): |proof|::Box<Carrier> =
    |proof|::box(value);
"#;
    let (output, report) = invoke(BAD_BOX_OF_TYPE, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 4: `|proof|::squash` requires a `Type` carrier, not a `Strict` proposition.
    const BAD_SQUASH_OF_STRICT: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad_squash<Claim: |proof|::Strict<0>>(
    evidence: Claim
): |proof|::Squash<Claim> =
    |proof|::squash(evidence);
"#;
    let (output, report) = invoke(BAD_SQUASH_OF_STRICT, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 5: Calling proof foundation operations from an executable machine must reject.
    const BAD_EXECUTABLE_CALL: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public machine bad(value: u64) -> u64 {
    let _ = |proof|::squash(value);
    value
}
"#;
    let (output, report) = invoke(BAD_EXECUTABLE_CALL, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
}

#[test]
fn mathematical_higher_order_alias_application_checks_and_rejects_non_functions() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let Universal<Carrier: |proof|::Type<0>>(
    Claim: Carrier -> |proof|::Strict<0>
): |proof|::Strict<0> =
    (value: Carrier) -> Claim(value);

public let identity_prop<Claim: |proof|::Strict<0>>(evidence: Claim): Claim = evidence;

public let apply_eliminated_universal<Carrier: |proof|::Type<0>>(
    Claim: Carrier -> |proof|::Strict<0>,
    evidence: Universal<Carrier>(Claim),
    value: Carrier
): Claim(value) =
    identity_prop::<Universal::<Carrier>(Claim)>(evidence)(value);
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative: Applying a non-function returned from a polymorphic mathematical
    // definition must still fail closed in the Stage 06 proof kernel.
    const NEGATIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let identity_value<Carrier: |proof|::Type<0>>(value: Carrier): Carrier = value;

public let bad_apply<Carrier: |proof|::Type<0>>(
    first: Carrier,
    second: Carrier
): Carrier =
    identity_value::<Carrier>(first)(second);
"#;

    let (output, report) = invoke(NEGATIVE_SOURCE, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("NotAFunction"),
        "expected Stage 06 proof kernel NotAFunction refusal, got:\n{report}"
    );
}

#[test]
fn proof_reflexivity_infers_and_checks_carrier_including_nested_absurd() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let refl_inferred<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    value: Carrier
): |proof|::Identity::<Carrier>(value, value) =
    |proof|::reflexivity(value);

public let refl_explicit<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    value: Carrier
): |proof|::Identity::<Carrier>(value, value) =
    |proof|::reflexivity::<Carrier>(value);

public let refl_absurd_explicit<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    contradiction: |proof|::Empty
): |proof|::Identity::<Carrier>(|proof|::absurd::<Carrier>(contradiction), |proof|::absurd::<Carrier>(contradiction)) =
    |proof|::reflexivity::<Carrier>(|proof|::absurd(contradiction));

public let refl_absurd_from_expected<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    contradiction: |proof|::Empty
): |proof|::Identity::<Carrier>(|proof|::absurd::<Carrier>(contradiction), |proof|::absurd::<Carrier>(contradiction)) =
    |proof|::reflexivity(|proof|::absurd(contradiction));
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative 1: Ambiguous carrier for nested `absurd` without explicit or expected Identity carrier.
    const BAD_AMBIGUOUS_CARRIER: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let consume<level: |proof|::Level, Carrier: |proof|::Type<level>>(value: Carrier): Carrier = value;

public let bad<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    contradiction: |proof|::Empty
): Carrier =
    consume::<level, Carrier>(|proof|::reflexivity(|proof|::absurd(contradiction)));
"#;
    let (output, report) = invoke(BAD_AMBIGUOUS_CARRIER, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 2: Mismatched endpoints in `Identity`.
    const BAD_ENDPOINTS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    first: Carrier,
    second: Carrier
): |proof|::Identity::<Carrier>(first, second) =
    |proof|::reflexivity(first);
"#;
    let (output, report) = invoke(BAD_ENDPOINTS, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 3: Conflicting explicit carrier type.
    const BAD_CARRIER: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad<
    level: |proof|::Level,
    First: |proof|::Type<level>,
    Second: |proof|::Type<level>
>(
    value: First
): |proof|::Identity::<First>(value, value) =
    |proof|::reflexivity::<Second>(value);
"#;
    let (output, report) = invoke(BAD_CARRIER, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 4: Executable runtime call to `reflexivity` must reject.
    const BAD_EXECUTABLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public machine bad(value: u64) -> u64 {
    let _ = |proof|::reflexivity(value);
    value
}
"#;
    let (output, report) = invoke(BAD_EXECUTABLE, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
}

#[test]
fn proof_eliminate_identity_checks_dependent_motives_computation_strict_boxing_and_no_uip() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let reverse_goal<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier,
    target: Carrier,
    evidence: |proof|::Identity::<Carrier>(start, target)
): |proof|::Type<level> =
    |proof|::Identity::<Carrier>(target, start);

public let symmetry<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier,
    end: Carrier,
    equality: |proof|::Identity::<Carrier>(start, end)
): |proof|::Identity::<Carrier>(end, start) =
    |proof|::eliminate_identity(
        equality,
        reverse_goal::<level, Carrier>(start),
        |proof|::reflexivity(start)
    );

// Computation rule at reflexivity: `symmetry(start, start, reflexivity(start))` reduces to `reflexivity(start)`.
public let symmetry_at_refl<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier
): |proof|::Identity::<|proof|::Identity::<Carrier>(start, start)>(
    symmetry::<level, Carrier>(start, start, |proof|::reflexivity(start)),
    |proof|::reflexivity(start)
) =
    |proof|::reflexivity(|proof|::reflexivity(start));

// Motive depending on BOTH the endpoint AND its identity proof.
let proof_dependent_motive<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier,
    target: Carrier,
    evidence: |proof|::Identity::<Carrier>(start, target)
): |proof|::Type<level> =
    |proof|::Identity::<|proof|::Identity::<Carrier>(start, target)>(evidence, evidence);

public let proof_self_eq<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier,
    end: Carrier,
    equality: |proof|::Identity::<Carrier>(start, end)
): |proof|::Identity::<|proof|::Identity::<Carrier>(start, end)>(equality, equality) =
    |proof|::eliminate_identity(
        equality,
        proof_dependent_motive::<level, Carrier>(start),
        |proof|::reflexivity(|proof|::reflexivity(start))
    );

// Independent levels: carrier at `carrier_level`, strict motive at `predicate_level`.
let strict_motive<
    carrier_level: |proof|::Level,
    predicate_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>
>(
    predicate: Carrier -> |proof|::Strict<predicate_level>,
    start: Carrier,
    target: Carrier,
    evidence: |proof|::Identity::<Carrier>(start, target)
): |proof|::Strict<predicate_level> =
    predicate(target);

public let transport_strict_local<
    carrier_level: |proof|::Level,
    predicate_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>
>(
    predicate: Carrier -> |proof|::Strict<predicate_level>,
    start: Carrier,
    end: Carrier,
    equality: |proof|::Identity::<Carrier>(start, end),
    witness: predicate(start)
): predicate(end) =
    |proof|::eliminate_identity(
        equality,
        strict_motive::<carrier_level, predicate_level, Carrier>(predicate, start),
        witness
    );

public let transport_strict_at_refl<
    carrier_level: |proof|::Level,
    predicate_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>
>(
    predicate: Carrier -> |proof|::Strict<predicate_level>,
    start: Carrier,
    witness: predicate(start)
): predicate(start) =
    transport_strict_local::<carrier_level, predicate_level, Carrier>(
        predicate,
        start,
        start,
        |proof|::reflexivity(start),
        witness
    );
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative 1: Wrong base type for `eliminate_identity`.
    const BAD_BASE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let reverse_goal<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier,
    target: Carrier,
    evidence: |proof|::Identity::<Carrier>(start, target)
): |proof|::Type<level> =
    |proof|::Identity::<Carrier>(target, start);

public let bad<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    start: Carrier,
    end: Carrier,
    equality: |proof|::Identity::<Carrier>(start, end)
): |proof|::Identity::<Carrier>(end, start) =
    |proof|::eliminate_identity(
        equality,
        reverse_goal::<level, Carrier>(start),
        start
    );
"#;
    let (output, report) = invoke(BAD_BASE, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 2: Wrong motive universe level.
    const BAD_MOTIVE_LEVEL: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let bad_motive<
    carrier_level: |proof|::Level,
    target_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>
>(
    family: Carrier -> |proof|::Type<target_level>,
    start: Carrier,
    target: Carrier,
    evidence: |proof|::Identity::<Carrier>(start, target)
): |proof|::Type<carrier_level> =
    family(target);
"#;
    let (output, report) = invoke(BAD_MOTIVE_LEVEL, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 3: Proof relevance without UIP (cannot equate arbitrary loops `p` and `q`).
    const BAD_UIP: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let fake_uip<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    point: Carrier,
    first_loop: |proof|::Identity::<Carrier>(point, point),
    second_loop: |proof|::Identity::<Carrier>(point, point)
): |proof|::Identity::<|proof|::Identity::<Carrier>(point, point)>(first_loop, second_loop) =
    |proof|::reflexivity(first_loop);
"#;
    let (output, report) = invoke(BAD_UIP, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 4: Executable call to `eliminate_identity` must reject.
    const BAD_EXECUTABLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public machine bad(value: u64) -> u64 {
    let _ = |proof|::eliminate_identity(value, value, value);
    value
}
"#;
    let (output, report) = invoke(BAD_EXECUTABLE, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
}

#[test]
fn proof_maximum_level_checks_symbolic_nesting_reordering_substitution_and_rejects_lowering_or_runtime()
 {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

// Reordering: `maximum_level(first, second)` equals `maximum_level(second, first)`.
public let max_commutative<first: |proof|::Level, second: |proof|::Level>(
    carrier: |proof|::Type<|proof|::maximum_level(first, second)>
): |proof|::Type<|proof|::maximum_level(second, first)> =
    carrier;

// Nesting & associativity: `max(first, max(second, third))` equals `max(max(first, second), third)`.
public let max_associative<
    first: |proof|::Level,
    second: |proof|::Level,
    third: |proof|::Level
>(
    carrier: |proof|::Type<|proof|::maximum_level(first, |proof|::maximum_level(second, third))>
): |proof|::Type<|proof|::maximum_level(|proof|::maximum_level(first, second), third)> =
    carrier;

// Strict sort with maximum_level and independent symbolic levels.
public let strict_max<first: |proof|::Level, second: |proof|::Level>(
    claim: |proof|::Strict<|proof|::maximum_level(first, second)>
): |proof|::Strict<|proof|::maximum_level(second, first)> =
    claim;

// Substitution into maximum_level at both concrete and symbolic successor levels.
public let use_max_concrete(
    carrier: |proof|::Type<1>
): |proof|::Type<1> =
    max_commutative::<0, 1>(carrier);

public let use_max_symbolic<base: |proof|::Level>(
    carrier: |proof|::Type<base + 1>
): |proof|::Type<base + 1> =
    max_commutative::<base, base + 1>(carrier);

// Monomorphic maximum_level in return type.
public let mono_max(): |proof|::Type<|proof|::maximum_level(0, 1)> =
    |proof|::Type::<0>;
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Negative 1: Universe lowering (`Type<maximum_level(u, v)>` into `Type<u>`) must reject.
    const BAD_LOWERING: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let lower<first: |proof|::Level, second: |proof|::Level>(
    carrier: |proof|::Type<|proof|::maximum_level(first, second)>
): |proof|::Type<first> =
    carrier;
"#;
    let (output, report) = invoke(BAD_LOWERING, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 2: Runtime operand passed to `maximum_level` must reject.
    const BAD_RUNTIME_OPERAND: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad<const N: u64>(
    carrier: |proof|::Type<|proof|::maximum_level(N, 0)>
): |proof|::Type<0> =
    carrier;
"#;
    let (output, report) = invoke(BAD_RUNTIME_OPERAND, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 3: Value-position `maximum_level` in a mathematical definition must reject.
    const BAD_VALUE_POSITION: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad<first: |proof|::Level, second: |proof|::Level>(): u64 =
    |proof|::maximum_level(first, second);
"#;
    let (output, report) = invoke(BAD_VALUE_POSITION, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 4: Executable runtime call to `maximum_level` must reject.
    const BAD_EXECUTABLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public machine bad() -> u64 {
    |proof|::maximum_level(0, 1)
}
"#;
    let (output, report) = invoke(BAD_EXECUTABLE, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
}

#[test]
fn core_equality_helpers_import_reject_lookalike_and_zero_runtime_materialization() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/equality.omg as eq;

public let sym_trans<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    first: Carrier,
    second: Carrier,
    third: Carrier,
    first_eq: |proof|::Identity::<Carrier>(first, second),
    second_eq: |proof|::Identity::<Carrier>(second, third)
): |proof|::Identity::<Carrier>(third, first) =
    |eq|::symmetry::<level, Carrier>(
        first,
        third,
        |eq|::transitivity::<level, Carrier>(first, second, third, first_eq, second_eq)
    );

public let apply_congr<
    domain_level: |proof|::Level,
    codomain_level: |proof|::Level,
    Domain: |proof|::Type<domain_level>,
    Codomain: |proof|::Type<codomain_level>
>(
    function: Domain -> Codomain,
    start: Domain,
    end: Domain,
    equality: |proof|::Identity::<Domain>(start, end)
): |proof|::Identity::<Codomain>(function(start), function(end)) =
    |eq|::congruence::<domain_level, codomain_level, Domain, Codomain>(function, start, end, equality);

public let use_transport<
    carrier_level: |proof|::Level,
    family_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>
>(
    family: Carrier -> |proof|::Type<family_level>,
    start: Carrier,
    end: Carrier,
    equality: |proof|::Identity::<Carrier>(start, end),
    witness: family(start)
): family(end) =
    |eq|::transport::<carrier_level, family_level, Carrier>(family, start, end, equality, witness);

public let use_transport_strict<
    carrier_level: |proof|::Level,
    predicate_level: |proof|::Level,
    Carrier: |proof|::Type<carrier_level>
>(
    predicate: Carrier -> |proof|::Strict<predicate_level>,
    start: Carrier,
    end: Carrier,
    equality: |proof|::Identity::<Carrier>(start, end),
    evidence: predicate(start)
): predicate(end) =
    |eq|::transport_strict::<carrier_level, predicate_level, Carrier>(predicate, start, end, equality, evidence);

public machine main() {
}
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Zero runtime materialization: an executable program importing `foundation.omg`
    // and `equality.omg` runs cleanly via `omega run` without emitting runtime code
    // for any mathematical proof definition.
    let (run_output, run_report) = invoke(POSITIVE_SOURCE, &["run"]);
    assert!(run_output.status.success(), "{run_report}");

    // Negative: Local lookalike module exporting `reflexivity` must NOT be treated
    // as the authenticated foundation operation.
    const FAKE_FOUNDATION: &str = r#"public machine reflexivity(value: u64) -> u64 {
    value
}
"#;
    const LOOKALIKE_MAIN: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use fake_foundation.omg as fake;

public let bad<level: |proof|::Level, Carrier: |proof|::Type<level>>(
    value: Carrier
): |proof|::Identity::<Carrier>(value, value) =
    |fake|::reflexivity(value);
"#;
    let (lookalike_output, lookalike_report) = super::program::invoke_files(
        &[
            ("fake_foundation.omg", FAKE_FOUNDATION),
            ("main.omg", LOOKALIKE_MAIN),
        ],
        &["--check", "--verify"],
    );
    assert_eq!(
        lookalike_output.status.code(),
        Some(1),
        "{lookalike_report}"
    );
}

#[test]
fn monomorphic_proof_definitions_calling_equality_helpers_are_checked_and_refuse_mismatch() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/equality.omg as eq;
use {omega}/language/core/math/nat.omg as nat;

let True(): |proof|::Strict<0> = (witness: |proof|::Empty) -> |proof|::Empty;
let true_intro(witness: |proof|::Empty): |proof|::Empty = witness;

let nat_is_zero<T: |proof|::Type<0>>(ignored: T, value: |nat|::Nat): |proof|::Strict<0> =
    match value {
        |nat|::Nat::Zero -> True(),
        |nat|::Nat::Succ { prev } -> |proof|::Empty,
    };

public let nat_zero_ne_succ(
    value: |nat|::Nat,
    equality: |proof|::Identity::<|nat|::Nat>(|nat|::Nat::Zero, |nat|::Nat::Succ { prev: value })
): |proof|::Empty =
    |eq|::transport_strict::<0, 0, |nat|::Nat>(
        nat_is_zero::<|nat|::Nat>(value),
        |nat|::Nat::Zero,
        |nat|::Nat::Succ { prev: value },
        equality,
        true_intro
    );
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    let bad = POSITIVE_SOURCE.replace(
        "        |nat|::Nat::Zero,\n        |nat|::Nat::Succ { prev: value },",
        "        |nat|::Nat::Succ { prev: value },\n        |nat|::Nat::Zero,",
    );
    let (output, report) = invoke(&bad, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("ArgumentTypeMismatch"),
        "expected Stage 06 ArgumentTypeMismatch on mutated monomorphic proof, got:\n{report}"
    );
}

#[test]
fn dependent_records_projections_computation_witnesses_and_packages_check_and_refuse_invalid() {
    const POSITIVE_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

// Spec example: Evidence<u, v, A, B> with dependent second field and distinct levels.
public data Evidence<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
> {
    value: A;
    proof: B(value);
}

// Universe level preservation: Evidence<u, v, A, B> lives in Type<maximum_level(u, v)>.
public let evidence_type<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(): |proof|::Type<|proof|::maximum_level(u, v)> =
    Evidence::<u, v, A, B>;

public let make_evidence<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    x: A,
    p: B(x)
): Evidence<u, v, A, B> =
    Evidence { value: x, proof: p };

public let evidence_first<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    item: Evidence<u, v, A, B>
): A =
    item.value;

public let evidence_second<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    item: Evidence<u, v, A, B>
): B(item.value) =
    item.proof;

// Definitional computation on projections of constructors (checked via reflexivity).
public let evidence_first_computes<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    x: A,
    p: B(x)
): |proof|::Identity::<A>(make_evidence::<u, v, A, B>(x, p).value, x) =
    |proof|::reflexivity::<A>(x);

public let evidence_second_computes<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    x: A,
    p: B(x)
): |proof|::Identity::<B(x)>(make_evidence::<u, v, A, B>(x, p).proof, p) =
    |proof|::reflexivity::<B(x)>(p);

// Distinct concrete levels (0 and 1 in both orders).
public let evidence_distinct_levels_01<
    A: |proof|::Type<0>,
    B: A -> |proof|::Type<1>
>(
    x: A,
    p: B(x)
): Evidence<0, 1, A, B> =
    Evidence { value: x, proof: p };

public let evidence_distinct_levels_10<
    A: |proof|::Type<1>,
    B: A -> |proof|::Type<0>
>(
    x: A,
    p: B(x)
): Evidence<1, 0, A, B> =
    Evidence { value: x, proof: p };

// Constrained witness record with strict `requires` predicate and no authored proof field.
public data Witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
> requires P(value) {
    value: A;
}

public let make_witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    x: A,
    holds: P(x)
): Witness<u, v, A, P> =
    Witness { value: x };

public let witness_value<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    w: Witness<u, v, A, P>
): A =
    w.value;

public let witness_value_computes<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    x: A,
    holds: P(x)
): |proof|::Identity::<A>(make_witness::<u, v, A, P>(x, holds).value, x) =
    |proof|::reflexivity::<A>(x);

public let rebuild_witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    w: Witness<u, v, A, P>
): Witness<u, v, A, P> =
    Witness { value: w.value };

public let squash_witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    x: A,
    holds: P(x)
): |proof|::Squash<Witness<u, v, A, P>> =
    |proof|::squash::<Witness<u, v, A, P>>(Witness { value: x });

// Type packaged with a value of that type (0-arg monomorphic and multi-field dependent chain).
public data Package {
    T: |proof|::Type<0>;
    value: T;
}

public let package_sort(): |proof|::Type<1> = Package;

public let pack<A: |proof|::Type<0>>(x: A): Package =
    Package { T: A, value: x };

public let unpack_type(pkg: Package): |proof|::Type<0> =
    pkg.T;

public let unpack_value(pkg: Package): pkg.T =
    pkg.value;

public let pack_type_computes<A: |proof|::Type<0>>(
    x: A
): |proof|::Identity::<|proof|::Type<0>>(pack::<A>(x).T, A) =
    |proof|::reflexivity::<|proof|::Type<0>>(A);

public let pack_value_computes<A: |proof|::Type<0>>(
    x: A
): |proof|::Identity::<A>(pack::<A>(x).value, x) =
    |proof|::reflexivity::<A>(x);

public data ReflexivePackage {
    T: |proof|::Type<0>;
    value: T;
    self_eq: |proof|::Identity::<T>(value, value);
}

public let pack_refl<A: |proof|::Type<0>>(x: A): ReflexivePackage =
    ReflexivePackage { T: A, value: x, self_eq: |proof|::reflexivity::<A>(x) };

public let unpack_self_eq(pkg: ReflexivePackage): |proof|::Identity::<pkg.T>(pkg.value, pkg.value) =
    pkg.self_eq;

public machine main() {
}
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(POSITIVE_SOURCE, flags);
        assert!(output.status.success(), "{report}");
    }

    // Proof-only records must not derive any executable layout or runtime code.
    let (run_output, run_report) = invoke(POSITIVE_SOURCE, &["run"]);
    assert!(run_output.status.success(), "{run_report}");

    // Negative 1: Swapped index in constructor (`proof` proved for `y` instead of `x`).
    const BAD_SWAPPED_CTOR_INDEX: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Evidence<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>>(
    x: A,
    y: A,
    py: B(y)
): Evidence<u, v, A, B> =
    Evidence { value: x, proof: py };
"#;
    let (output, report) = invoke(BAD_SWAPPED_CTOR_INDEX, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 2: Swapped index in projection (`item.proof` has type `B(item.value)`, not `B(other)`).
    const BAD_SWAPPED_PROJ_INDEX: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Evidence<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>>(
    item: Evidence<u, v, A, B>,
    other: A
): B(other) =
    item.proof;
"#;
    let (output, report) = invoke(BAD_SWAPPED_PROJ_INDEX, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 3: Nominal record identity (two identical records must remain distinct).
    const BAD_NOMINAL_IDENTITY: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data EvidenceA<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}

public data EvidenceB<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>>(
    item: EvidenceA<u, v, A, B>
): EvidenceB<u, v, A, B> =
    item;
"#;
    let (output, report) = invoke(BAD_NOMINAL_IDENTITY, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 4: Universe level too small (dropping `v` from `Evidence<u, v, A, B>`).
    const BAD_UNIVERSE_TOO_SMALL: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Evidence<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>>(): |proof|::Type<u> =
    Evidence::<u, v, A, B>;
"#;
    let (output, report) = invoke(BAD_UNIVERSE_TOO_SMALL, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 5: Illegal erasure (treating relevant `Evidence` as `Strict`).
    const BAD_STRICT_ERASURE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Evidence<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> {
    value: A;
    proof: B(value);
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>>(): |proof|::Strict<|proof|::maximum_level(u, v)> =
    Evidence::<u, v, A, B>;
"#;
    let (output, report) = invoke(BAD_STRICT_ERASURE, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 6: Illegal erasure (hiding a relevant `Type<v>` family inside `requires`).
    const BAD_RELEVANT_REQUIRES: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data BadWitness<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>> requires B(value) {
    value: A;
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, B: A -> |proof|::Type<v>>(
    x: A,
    p: B(x)
): BadWitness<u, v, A, B> =
    BadWitness { value: x };
"#;
    let (output, report) = invoke(BAD_RELEVANT_REQUIRES, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 7: Constructing constrained `Witness` without establishing `P(value)`.
    const BAD_MISSING_WITNESS_CONSTRAINT: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Witness<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, P: A -> |proof|::Strict<v>> requires P(value) {
    value: A;
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, P: A -> |proof|::Strict<v>>(
    x: A,
    y: A,
    holds_y: P(y)
): Witness<u, v, A, P> =
    Witness { value: x };
"#;
    let (output, report) = invoke(BAD_MISSING_WITNESS_CONSTRAINT, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");

    // Negative 8: Projection directly from a squashed witness must reject.
    const BAD_SQUASHED_PROJECTION: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Witness<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, P: A -> |proof|::Strict<v>> requires P(value) {
    value: A;
}

public let bad<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<u>, P: A -> |proof|::Strict<v>>(
    hidden: |proof|::Squash<Witness<u, v, A, P>>
): A =
    hidden.value;
"#;
    let (output, report) = invoke(BAD_SQUASHED_PROJECTION, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
}

#[test]
fn level_polymorphic_type_carrying_record_and_earlier_diagnostic_preservation() {
    // Level-polymorphic `data` carrying a `Type<u>` witness field must not count
    // the witness field as a public generic parameter in Stage 03.
    const POLY_PACKAGE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data PolyPackage<u: |proof|::Level> {
    Carrier: |proof|::Type<u>;
    value: Carrier;
}

public let poly_pack<u: |proof|::Level>(
    Carrier: |proof|::Type<u>,
    value: Carrier
): PolyPackage<u> =
    PolyPackage { Carrier: Carrier, value: value };

public let poly_carrier<u: |proof|::Level>(
    pkg: PolyPackage<u>
): |proof|::Type<u> =
    pkg.Carrier;

public let poly_value<u: |proof|::Level>(
    pkg: PolyPackage<u>
): pkg.Carrier =
    pkg.value;

public let poly_value_computes<u: |proof|::Level>(
    Carrier: |proof|::Type<u>,
    value: Carrier
): |proof|::Identity::<Carrier>(poly_value::<u>(poly_pack::<u>(Carrier, value)), value) =
    |proof|::reflexivity(value);
"#;
    let (output, report) = invoke(POLY_PACKAGE, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");

    // An earlier ill-typed `let` definition in the same module as a later dependent
    // record must still reach Stage 06 and report the exact `TypeMismatch` error
    // instead of failing Stage 05's helper signature check.
    const EARLIER_TYPE_MISMATCH: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public let bad_earlier<v: |proof|::Level, Claim: |proof|::Strict<v>>(
    witness: Claim
): |proof|::Empty =
    witness;

public data Subtype<
    u: |proof|::Level,
    v: |proof|::Level,
    Carrier: |proof|::Type<u>,
    Predicate: Carrier -> |proof|::Strict<v>
> requires Predicate(value) {
    value: Carrier;
}

public let subtype_intro<
    u: |proof|::Level,
    v: |proof|::Level,
    Carrier: |proof|::Type<u>,
    Predicate: Carrier -> |proof|::Strict<v>
>(
    value: Carrier,
    evidence: Predicate(value)
): Subtype<u, v, Carrier, Predicate> =
    Subtype { value: value };
"#;
    let (output, report) = invoke(EARLIER_TYPE_MISMATCH, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("TypeMismatch"),
        "expected Stage 06 TypeMismatch to be preserved, got:\n{report}"
    );
}

#[test]
fn checked_quotient_evidence_in_mathematical_definitions_and_core_proof_quotient() {
    // Full end-to-end mathematical quotient suite:
    // - `a as Q`, `Quotient::sound::<Q>`, `Quotient::set_proof::<Q>()` matching `|relation|::IsSet`
    // - `Quotient::effective::<Q>` with boxed squashed `MereEquivalence` relation
    // - `core/proof/quotient.omg::{coverage, pointwise_uniqueness}` proving `roundtrip_is_identity`
    // - genuinely dependent data-producing `Quotient::eliminate` (inferred & explicit) into a
    //   quotient family `SetQuotient<0, 0, Pair, rel_at(anchor)>` with non-trivial transport coherence
    // - `Quotient::beta::<Q>` point equation as checked evidence
    // - independent representative theorem `rep_tag_refl` with zero quotient assumptions
    const SHARED_PREAMBLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/equality.omg as eq;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/proof/quotient.omg as quotient;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    tag: |nat|::Nat;
    payload: |nat|::Nat;
}

public let same_tag(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.tag, right.tag)>>;

public SameTag satisfies |relation|::MereEquivalence<Pair, same_tag> {
    machine reflexive(value: Pair) {}
    machine symmetric(left: Pair, right: Pair) {}
    machine transitive(left: Pair, middle: Pair, right: Pair) {}
    machine proofs_agree(left: Pair, right: Pair) {}
}

public data Tagged = Pair % same_tag
    requires same_tag satisfies |relation|::MereEquivalence<Pair, same_tag> as SameTag;
"#;

    const FULL_SUITE: &str = r#"
public let use_sound(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<Tagged>(left as Tagged, right as Tagged) =
    Quotient::sound::<Tagged>(left, right, rel);

public let use_set_proof(): |relation|::IsSet<0>(Tagged) =
    Quotient::set_proof::<Tagged>();

public let use_effective(
    left: Pair,
    right: Pair,
    same: |proof|::Identity::<Tagged>(left as Tagged, right as Tagged)
): same_tag(left, right) =
    Quotient::effective::<Tagged>(left, right, same);

public let use_coverage(value: |quotient|::SetQuotient<0, 0, Pair, same_tag>):
    |proof|::Squash<|quotient|::RepresentativeWitness<0, 0, Pair, same_tag, value>> =
    |quotient|::coverage::<0, 0, Pair>(same_tag, value);

let id_motive(target: Tagged): |proof|::Type<0> = Tagged;
let id_sets(target: Tagged): |relation|::IsSet<0>(Tagged) =
    Quotient::set_proof::<Tagged>();
let id_on_rep(rep: Pair): Tagged = rep as Tagged;

let transport_const_motive(
    left: Tagged,
    carried: Tagged,
    right: Tagged,
    path: |proof|::Identity::<Tagged>(left, right)
): |proof|::Type<0> =
    |proof|::Identity::<Tagged>(
        |eq|::transport::<0, 0, Tagged>(id_motive, left, right, path, carried),
        carried
    );

let transport_const(
    left: Tagged,
    right: Tagged,
    path: |proof|::Identity::<Tagged>(left, right),
    carried: Tagged
): |proof|::Identity::<Tagged>(
    |eq|::transport::<0, 0, Tagged>(id_motive, left, right, path, carried),
    carried
) =
    |proof|::eliminate_identity(
        path,
        transport_const_motive(left, carried),
        |proof|::reflexivity::<Tagged>(carried)
    );

let id_coherence(
    left: Pair,
    right: Pair,
    rel: same_tag(left, right)
): |proof|::Identity::<Tagged>(
    |eq|::transport::<0, 0, Tagged>(
        id_motive,
        left as Tagged,
        right as Tagged,
        Quotient::sound::<Tagged>(left, right, rel),
        left as Tagged
    ),
    right as Tagged
) =
    |eq|::transitivity::<0, Tagged>(
        |eq|::transport::<0, 0, Tagged>(
            id_motive,
            left as Tagged,
            right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel),
            left as Tagged
        ),
        left as Tagged,
        right as Tagged,
        transport_const(
            left as Tagged,
            right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel),
            left as Tagged
        ),
        Quotient::sound::<Tagged>(left, right, rel)
    );

public let roundtrip_class(value: Tagged): Tagged =
    Quotient::eliminate(value, id_motive, id_sets, id_on_rep, id_coherence);

public let roundtrip_beta(rep: Pair):
    |proof|::Identity::<Tagged>(roundtrip_class(rep as Tagged), rep as Tagged) =
    Quotient::beta::<Tagged>(rep, id_motive, id_sets, id_on_rep, id_coherence);

let tagged_identity(target: Tagged): Tagged = target;

public let roundtrip_is_identity(
    target: Tagged
): |proof|::Identity::<Tagged>(roundtrip_class(target), target) =
    |quotient|::pointwise_uniqueness::<0, 0, 0, Pair>(
        same_tag,
        id_motive,
        id_sets,
        roundtrip_class,
        tagged_identity,
        roundtrip_beta,
        target
    );

public let rel_at(anchor: Tagged, left: Pair, right: Pair): |proof|::Type<0> =
    (loop_path: |proof|::Identity::<Tagged>(anchor, anchor)) -> same_tag(left, right);

let indexed_motive(anchor: Tagged): |proof|::Type<0> =
    |quotient|::SetQuotient::<0, 0, Pair, rel_at(anchor)>;

let sq_set_proof<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>
>(
    R: A -> A -> |proof|::Type<v>
): |relation|::IsSet<|proof|::maximum_level(u, v)>(|quotient|::SetQuotient::<u, v, A, R>) =
    Quotient::set_proof::<|quotient|::SetQuotient<u, v, A, R>>();

let indexed_sets(anchor: Tagged): |relation|::IsSet<0>(indexed_motive(anchor)) =
    sq_set_proof::<0, 0, Pair>(rel_at(anchor));

let sq_project<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>
>(
    R: A -> A -> |proof|::Type<v>,
    rep: A
): |quotient|::SetQuotient<u, v, A, R> =
    rep as |quotient|::SetQuotient<u, v, A, R>;

let sq_sound<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>
>(
    R: A -> A -> |proof|::Type<v>,
    left: A,
    right: A,
    rel: R(left, right)
): |proof|::Identity::<|quotient|::SetQuotient<u, v, A, R>>(
    left as |quotient|::SetQuotient<u, v, A, R>,
    right as |quotient|::SetQuotient<u, v, A, R>
) =
    Quotient::sound::<|quotient|::SetQuotient<u, v, A, R>>(left, right, rel);

let indexed_on_rep(rep: Pair): indexed_motive(rep as Tagged) =
    sq_project::<0, 0, Pair>(rel_at(rep as Tagged), rep);

let transport_proj_motive(
    rep: Pair,
    start: Tagged,
    end: Tagged,
    path: |proof|::Identity::<Tagged>(start, end)
): |proof|::Type<0> =
    |proof|::Identity::<indexed_motive(end)>(
        |eq|::transport::<0, 0, Tagged>(
            indexed_motive,
            start,
            end,
            path,
            sq_project::<0, 0, Pair>(rel_at(start), rep)
        ),
        sq_project::<0, 0, Pair>(rel_at(end), rep)
    );

let transport_proj(
    rep: Pair,
    start: Tagged,
    end: Tagged,
    path: |proof|::Identity::<Tagged>(start, end)
): |proof|::Identity::<indexed_motive(end)>(
    |eq|::transport::<0, 0, Tagged>(
        indexed_motive,
        start,
        end,
        path,
        sq_project::<0, 0, Pair>(rel_at(start), rep)
    ),
    sq_project::<0, 0, Pair>(rel_at(end), rep)
) =
    |proof|::eliminate_identity(
        path,
        transport_proj_motive(rep, start),
        |proof|::reflexivity::<indexed_motive(start)>(sq_project::<0, 0, Pair>(rel_at(start), rep))
    );

let ignore_loop(
    anchor: Tagged,
    left: Pair,
    right: Pair,
    rel: same_tag(left, right),
    loop_path: |proof|::Identity::<Tagged>(anchor, anchor)
): same_tag(left, right) = rel;

let indexed_coherence(
    left: Pair,
    right: Pair,
    rel: same_tag(left, right)
): |proof|::Identity::<indexed_motive(right as Tagged)>(
    |eq|::transport::<0, 0, Tagged>(
        indexed_motive,
        left as Tagged,
        right as Tagged,
        Quotient::sound::<Tagged>(left, right, rel),
        indexed_on_rep(left)
    ),
    indexed_on_rep(right)
) =
    |eq|::transitivity::<0, indexed_motive(right as Tagged)>(
        |eq|::transport::<0, 0, Tagged>(
            indexed_motive,
            left as Tagged,
            right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel),
            indexed_on_rep(left)
        ),
        sq_project::<0, 0, Pair>(rel_at(right as Tagged), left),
        indexed_on_rep(right),
        transport_proj(
            left,
            left as Tagged,
            right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel)
        ),
        sq_sound::<0, 0, Pair>(
            rel_at(right as Tagged),
            left,
            right,
            ignore_loop(right as Tagged, left, right, rel)
        )
    );

public let indexed_section_inferred(value: Tagged): indexed_motive(value) =
    Quotient::eliminate(value, indexed_motive, indexed_sets, indexed_on_rep, indexed_coherence);

public let indexed_section_explicit(value: Tagged): indexed_motive(value) =
    Quotient::eliminate::<Tagged>(
        value,
        indexed_motive,
        indexed_sets,
        indexed_on_rep,
        indexed_coherence
    );

public let indexed_section_beta(rep: Pair):
    |proof|::Identity::<indexed_motive(rep as Tagged)>(
        indexed_section_inferred(rep as Tagged),
        indexed_on_rep(rep)
    ) =
    Quotient::beta::<Tagged>(
        rep,
        indexed_motive,
        indexed_sets,
        indexed_on_rep,
        indexed_coherence
    );

public let rep_tag_refl(rep: Pair): |proof|::Identity::<|nat|::Nat>(rep.tag, rep.tag) =
    |proof|::reflexivity::<|nat|::Nat>(rep.tag);
"#;

    let full_program = format!("{SHARED_PREAMBLE}{FULL_SUITE}");
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&full_program, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Verify saved Psi emission, independent kernel verification, zero runtime emission
    // for proof-only quotient ops, and exact transitive assumption closure / receiver policies.
    const ENVELOPE_TAIL: &str = r#"
public data Envelope {
    case Zero;
    case Succ(pred: Envelope);
}

public machine envelope_refl(value: Envelope)
ensures |proof|::Identity::<Envelope>(value, value)
{
}

public machine main() {
}
"#;

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "quotient-evidence-saved-psi",
        false,
    )
    .unwrap();

    let emit_and_check_last_decl_assumptions = |name: &str,
                                                body: &str|
     -> (
        Option<mathematical_kernel::QuotientScheme>,
        Vec<u32>,
        usize,
    ) {
        let source = format!("{SHARED_PREAMBLE}{body}{ENVELOPE_TAIL}");
        let psi_path = scratch.path().join(format!("{name}.psi"));
        let psi_arg = psi_path.to_str().unwrap();
        let (output, report) = invoke(&source, &["--emit-psi", psi_arg]);
        assert!(output.status.success(), "{name}: {report}");
        let bytes = std::fs::read(&psi_path).expect("emit-psi writes artifact");
        let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .expect("saved artifact decodes");
        let module = saved.semantic_module();
        let runtime_machine_names: Vec<String> = module
            .machines
            .iter()
            .filter_map(|machine| {
                machine
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                    .map(str::to_owned)
            })
            .collect();
        for forbidden in [
            "rep_tag_refl",
            "use_sound",
            "use_effective",
            "roundtrip_class",
            "roundtrip_beta",
            "Quotient::",
        ] {
            assert!(
                !runtime_machine_names
                    .iter()
                    .any(|name| name.contains(forbidden)),
                "{name}: proof-only `{forbidden}` must not emit a runtime machine: {runtime_machine_names:?}"
            );
        }
        let runtime_machine_count = module.machines.len();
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
        let mut decoded = terminal_codec::decode_mathematical_proof_evidence(&carrier.carrier_key)
            .expect("saved mathematical evidence decodes");
        let mut budget =
            mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
        let signature = mathematical_kernel::check_signature(
            &mut decoded.arena,
            &decoded.proof_evidence.signature,
            &mut budget,
        )
        .expect("saved mathematical signature re-checks cleanly in kernel");
        let scheme = mathematical_kernel::QuotientScheme::locate(
            &mut decoded.arena,
            signature.declarations(),
        );
        let last_def_index = signature
            .declarations()
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, decl)| decl.body.is_some().then_some(index as u32))
            .expect("saved signature contains the target proof definition");
        let assumptions =
            mathematical_kernel::assumption_closure(&decoded.arena, &signature, &[last_def_index]);
        (scheme, assumptions, runtime_machine_count)
    };

    // 1. An independent representative-level proof in a quotient-declaring module has
    //    EMPTY assumption closure (accepted by a zero-quotient-assumption receiver policy).
    let (_rep_scheme, rep_assumptions, rep_machines) = emit_and_check_last_decl_assumptions(
        "rep_only",
        r#"
public let rep_tag_refl(rep: Pair): |proof|::Identity::<|nat|::Nat>(rep.tag, rep.tag) =
    |proof|::reflexivity::<|nat|::Nat>(rep.tag);
"#,
    );
    assert!(
        rep_assumptions.is_empty(),
        "independent proof must not inherit quotient assumptions: {rep_assumptions:?}"
    );

    // 2. `Quotient::sound` depends on quotient formation + projection + soundness, NOT effectiveness.
    let (sound_scheme, sound_assumptions, sound_machines) = emit_and_check_last_decl_assumptions(
        "sound_only",
        r#"
public let use_sound(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<Tagged>(left as Tagged, right as Tagged) =
    Quotient::sound::<Tagged>(left, right, rel);
"#,
    );
    let sound_scheme = sound_scheme.expect("sound artifact declares the quotient scheme");
    assert!(sound_assumptions.contains(&sound_scheme.quotient));
    assert!(sound_assumptions.contains(&sound_scheme.project));
    assert!(sound_assumptions.contains(&sound_scheme.sound));
    assert!(
        !sound_assumptions.contains(&sound_scheme.effective),
        "sound must not pull in effectiveness: {sound_assumptions:?}"
    );
    assert!(!sound_assumptions.contains(&sound_scheme.elim));
    assert!(!sound_assumptions.contains(&sound_scheme.beta));
    assert_eq!(
        sound_machines, rep_machines,
        "proof-only sound emits no runtime code"
    );

    // 3. `Quotient::effective` pulls in `scheme.effective` (so a receiver policy forbidding
    //    effectiveness refuses it while accepting `use_sound`).
    let (eff_scheme, eff_assumptions, eff_machines) = emit_and_check_last_decl_assumptions(
        "effective_only",
        r#"
public let use_effective(
    left: Pair,
    right: Pair,
    same: |proof|::Identity::<Tagged>(left as Tagged, right as Tagged)
): same_tag(left, right) =
    Quotient::effective::<Tagged>(left, right, same);
"#,
    );
    let eff_scheme = eff_scheme.expect("effective artifact declares the quotient scheme");
    assert!(
        eff_assumptions.contains(&eff_scheme.effective),
        "effective must record quotient effectivity in its assumption closure: {eff_assumptions:?}"
    );
    assert_eq!(
        eff_machines, rep_machines,
        "proof-only effective emits no runtime code"
    );

    // 4. `Quotient::eliminate` records `scheme.elim` (not `effective` or `beta`),
    //    and `Quotient::beta` additionally records `scheme.beta` (still not `effective`).
    let (elim_scheme, elim_assumptions, elim_machines) = emit_and_check_last_decl_assumptions(
        "elim_and_beta",
        r#"
let id_motive(target: Tagged): |proof|::Type<0> = Tagged;
let id_sets(target: Tagged): |relation|::IsSet<0>(Tagged) =
    Quotient::set_proof::<Tagged>();
let id_on_rep(rep: Pair): Tagged = rep as Tagged;
let transport_const_motive(
    left: Tagged,
    carried: Tagged,
    right: Tagged,
    path: |proof|::Identity::<Tagged>(left, right)
): |proof|::Type<0> =
    |proof|::Identity::<Tagged>(
        |eq|::transport::<0, 0, Tagged>(id_motive, left, right, path, carried),
        carried
    );
let transport_const(
    left: Tagged,
    right: Tagged,
    path: |proof|::Identity::<Tagged>(left, right),
    carried: Tagged
): |proof|::Identity::<Tagged>(
    |eq|::transport::<0, 0, Tagged>(id_motive, left, right, path, carried),
    carried
) =
    |proof|::eliminate_identity(
        path,
        transport_const_motive(left, carried),
        |proof|::reflexivity::<Tagged>(carried)
    );
let id_coherence(
    left: Pair,
    right: Pair,
    rel: same_tag(left, right)
): |proof|::Identity::<Tagged>(
    |eq|::transport::<0, 0, Tagged>(
        id_motive,
        left as Tagged,
        right as Tagged,
        Quotient::sound::<Tagged>(left, right, rel),
        left as Tagged
    ),
    right as Tagged
) =
    |eq|::transitivity::<0, Tagged>(
        |eq|::transport::<0, 0, Tagged>(
            id_motive,
            left as Tagged,
            right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel),
            left as Tagged
        ),
        left as Tagged,
        right as Tagged,
        transport_const(
            left as Tagged,
            right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel),
            left as Tagged
        ),
        Quotient::sound::<Tagged>(left, right, rel)
    );
public let roundtrip_class(value: Tagged): Tagged =
    Quotient::eliminate(value, id_motive, id_sets, id_on_rep, id_coherence);
public let roundtrip_beta(rep: Pair):
    |proof|::Identity::<Tagged>(roundtrip_class(rep as Tagged), rep as Tagged) =
    Quotient::beta::<Tagged>(rep, id_motive, id_sets, id_on_rep, id_coherence);
"#,
    );
    let elim_scheme = elim_scheme.expect("elim/beta artifact declares the quotient scheme");
    assert!(elim_assumptions.contains(&elim_scheme.elim));
    assert!(elim_assumptions.contains(&elim_scheme.beta));
    assert!(!elim_assumptions.contains(&elim_scheme.effective));
    assert_eq!(
        elim_machines, rep_machines,
        "proof-only elim/beta emit no runtime code"
    );
}

#[test]
fn checked_quotient_evidence_negative_controls() {
    const BASE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/equality.omg as eq;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/proof/quotient.omg as quotient;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    tag: |nat|::Nat;
    payload: |nat|::Nat;
}

public let same_tag(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.tag, right.tag)>>;

public SameTag satisfies |relation|::MereEquivalence<Pair, same_tag> {
    machine reflexive(value: Pair) {}
    machine symmetric(left: Pair, right: Pair) {}
    machine transitive(left: Pair, middle: Pair, right: Pair) {}
    machine proofs_agree(left: Pair, right: Pair) {}
}

public data Tagged = Pair % same_tag
    requires same_tag satisfies |relation|::MereEquivalence<Pair, same_tag> as SameTag;
"#;

    // Neg 1: `reflexivity` alone cannot prove the `Quotient::beta` point equation
    // (no new definitional conversion rule was added to the kernel).
    let neg_beta_by_refl = format!(
        r#"{BASE}
let id_motive(target: Tagged): |proof|::Type<0> = Tagged;
let id_sets(target: Tagged): |relation|::IsSet<0>(Tagged) = Quotient::set_proof::<Tagged>();
let id_on_rep(rep: Pair): Tagged = rep as Tagged;
let transport_const_motive(
    left: Tagged, carried: Tagged, right: Tagged, path: |proof|::Identity::<Tagged>(left, right)
): |proof|::Type<0> =
    |proof|::Identity::<Tagged>(|eq|::transport::<0, 0, Tagged>(id_motive, left, right, path, carried), carried);
let transport_const(
    left: Tagged, right: Tagged, path: |proof|::Identity::<Tagged>(left, right), carried: Tagged
): |proof|::Identity::<Tagged>(|eq|::transport::<0, 0, Tagged>(id_motive, left, right, path, carried), carried) =
    |proof|::eliminate_identity(path, transport_const_motive(left, carried), |proof|::reflexivity::<Tagged>(carried));
let id_coherence(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<Tagged>(
        |eq|::transport::<0, 0, Tagged>(id_motive, left as Tagged, right as Tagged, Quotient::sound::<Tagged>(left, right, rel), left as Tagged),
        right as Tagged
    ) =
    |eq|::transitivity::<0, Tagged>(
        |eq|::transport::<0, 0, Tagged>(id_motive, left as Tagged, right as Tagged, Quotient::sound::<Tagged>(left, right, rel), left as Tagged),
        left as Tagged,
        right as Tagged,
        transport_const(left as Tagged, right as Tagged, Quotient::sound::<Tagged>(left, right, rel), left as Tagged),
        Quotient::sound::<Tagged>(left, right, rel)
    );
public let roundtrip_class(value: Tagged): Tagged =
    Quotient::eliminate(value, id_motive, id_sets, id_on_rep, id_coherence);
public let bad_beta_refl(rep: Pair):
    |proof|::Identity::<Tagged>(roundtrip_class(rep as Tagged), rep as Tagged) =
    |proof|::reflexivity::<Tagged>(rep as Tagged);
"#
    );
    let (output, report) = invoke(&neg_beta_by_refl, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_beta_by_refl: {report}");

    // Neg 2: `Quotient::effective` without any `MereEquivalence` conformance on the quotient.
    let neg_no_equiv = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    tag: |nat|::Nat;
    payload: |nat|::Nat;
}

public let same_tag(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.tag, right.tag)>>;

public data RawTagged = Pair % same_tag;

public let bad_effective(
    left: Pair,
    right: Pair,
    same: |proof|::Identity::<RawTagged>(left as RawTagged, right as RawTagged)
): same_tag(left, right) =
    Quotient::effective::<RawTagged>(left, right, same);
"#;
    let (output, report) = invoke(neg_no_equiv, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_no_equiv: {report}");

    // Neg 3: `Quotient::effective` with only plain `Equivalence` (not `MereEquivalence`).
    let neg_plain_equiv = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    tag: |nat|::Nat;
    payload: |nat|::Nat;
}

public let same_tag(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.tag, right.tag)>>;

public PlainSameTag satisfies |relation|::Equivalence<Pair, same_tag> {
    machine reflexive(value: Pair) {}
    machine symmetric(left: Pair, right: Pair) {}
    machine transitive(left: Pair, middle: Pair, right: Pair) {}
}

public data PlainTagged = Pair % same_tag
    requires same_tag satisfies |relation|::Equivalence<Pair, same_tag> as PlainSameTag;

public let bad_effective(
    left: Pair,
    right: Pair,
    same: |proof|::Identity::<PlainTagged>(left as PlainTagged, right as PlainTagged)
): same_tag(left, right) =
    Quotient::effective::<PlainTagged>(left, right, same);
"#;
    let (output, report) = invoke(neg_plain_equiv, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_plain_equiv: {report}");

    // Neg 4: Asymmetric non-equivalence relation even with a fake empty `MereEquivalence` block.
    let neg_asymmetric = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    tag: |nat|::Nat;
    payload: |nat|::Nat;
}

public let asym_rel(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.tag, right.payload)>>;

public FakeMere satisfies |relation|::MereEquivalence<Pair, asym_rel> {
    machine reflexive(value: Pair) {}
    machine symmetric(left: Pair, right: Pair) {}
    machine transitive(left: Pair, middle: Pair, right: Pair) {}
    machine proofs_agree(left: Pair, right: Pair) {}
}

public data BadQ = Pair % asym_rel
    requires asym_rel satisfies |relation|::MereEquivalence<Pair, asym_rel> as FakeMere;

public let bad_effective(
    left: Pair,
    right: Pair,
    same: |proof|::Identity::<BadQ>(left as BadQ, right as BadQ)
): asym_rel(left, right) =
    Quotient::effective::<BadQ>(left, right, same);
"#;
    let (output, report) = invoke(neg_asymmetric, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_asymmetric: {report}");

    // Neg 5: Wrong set proof supplied to `Quotient::eliminate`.
    let neg_wrong_set_proof = format!(
        r#"{BASE}
let id_motive(target: Tagged): |proof|::Type<0> = Tagged;
let bad_sets(target: Tagged): Tagged = target;
let id_on_rep(rep: Pair): Tagged = rep as Tagged;
let id_coherence(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<Tagged>(left as Tagged, right as Tagged) =
    Quotient::sound::<Tagged>(left, right, rel);
public let bad_elim(value: Tagged): Tagged =
    Quotient::eliminate(value, id_motive, bad_sets, id_on_rep, id_coherence);
"#
    );
    let (output, report) = invoke(&neg_wrong_set_proof, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_wrong_set_proof: {report}"
    );

    // Neg 6: Representative-sensitive function (`rep.payload`) fails coherence.
    let neg_rep_sensitive = format!(
        r#"{BASE}
let nat_motive(target: Tagged): |proof|::Type<0> = |nat|::Nat;
let bad_on_rep(rep: Pair): |nat|::Nat = rep.payload;
let bad_coherence(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<|nat|::Nat>(
        |eq|::transport::<0, 0, Tagged>(
            nat_motive, left as Tagged, right as Tagged,
            Quotient::sound::<Tagged>(left, right, rel),
            left.payload
        ),
        right.payload
    ) =
    |proof|::reflexivity::<|nat|::Nat>(left.payload);
public let bad_payload(value: Tagged, nat_is_set: (target: Tagged) -> |relation|::IsSet<0>(|nat|::Nat)): |nat|::Nat =
    Quotient::eliminate(value, nat_motive, nat_is_set, bad_on_rep, bad_coherence);
"#
    );
    let (output, report) = invoke(&neg_rep_sensitive, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_rep_sensitive: {report}");

    // Neg 7: Explicit quotient mismatch `Quotient::eliminate::<OtherTagged>(value, ...)`.
    let neg_explicit_mismatch = format!(
        r#"{BASE}
public data OtherTagged = Pair % same_tag
    requires same_tag satisfies |relation|::MereEquivalence<Pair, same_tag> as SameTag;
let id_motive(target: Tagged): |proof|::Type<0> = Tagged;
let id_sets(target: Tagged): |relation|::IsSet<0>(Tagged) = Quotient::set_proof::<Tagged>();
let id_on_rep(rep: Pair): Tagged = rep as Tagged;
let id_coherence(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<Tagged>(left as Tagged, right as Tagged) =
    Quotient::sound::<Tagged>(left, right, rel);
public let bad_explicit(value: Tagged): Tagged =
    Quotient::eliminate::<OtherTagged>(value, id_motive, id_sets, id_on_rep, id_coherence);
"#
    );
    let (output, report) = invoke(&neg_explicit_mismatch, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_explicit_mismatch: {report}"
    );

    // Neg 8: Illicit squash extraction from `|quotient|::coverage`.
    let neg_squash_extract = format!(
        r#"{BASE}
public let bad_extract(value: |quotient|::SetQuotient<0, 0, Pair, same_tag>):
    |quotient|::RepresentativeWitness<0, 0, Pair, same_tag, value> =
    |quotient|::coverage::<0, 0, Pair>(same_tag, value);
"#
    );
    let (output, report) = invoke(&neg_squash_extract, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_squash_extract: {report}"
    );

    // Neg 9: Calling proof-only quotient evidence operations in an executable `machine`.
    for (label, call) in [
        (
            "sound",
            "let _ = Quotient::sound::<Tagged>(left, right, rel);",
        ),
        (
            "effective",
            "let _ = Quotient::effective::<Tagged>(left, right, same);",
        ),
        ("set_proof", "let _ = Quotient::set_proof::<Tagged>();"),
    ] {
        let neg_runtime = format!(
            r#"{BASE}
public machine bad_runtime(
    left: Pair,
    right: Pair,
    rel: same_tag(left, right),
    same: |proof|::Identity::<Tagged>(left as Tagged, right as Tagged)
) {{
    {call}
}}
"#
        );
        let (output, report) = invoke(&neg_runtime, &["--check", "--verify"]);
        assert_eq!(
            output.status.code(),
            Some(1),
            "neg_runtime({label}): {report}"
        );
    }
}

#[test]
fn quotient_induct_real_commutativity_arity_premises_and_refusals() {
    // 1. Positive: `core/math/real.omg` exposes `add_comm` and `mul_comm`,
    //    and external callers can also prove `Real` commutativity via
    //    `Quotient::induct::<|real|::sum_classes>` and `product_classes`
    //    with zero runtime machines emitted and exact saved-Psi verification.
    const REAL_COMM_PASS: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine check_add_comm(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(left, right), |real|::add(right, left))
{
    Quotient::induct::<|real|::sum_classes>(left, right);
}

public machine check_mul_comm(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::multiply(left, right), |real|::multiply(right, left))
{
    Quotient::induct::<|real|::product_classes>(left, right);
}
"#;
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(REAL_COMM_PASS, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Verify saved-Psi evidence, independent kernel signature check, exact
    // transitive assumption closure (lifted `add`/`multiply` depend on
    // `QUOTIENT_ELIM` and `QUOTIENT_BETA`, never `QUOTIENT_EFFECTIVE`), and
    // zero runtime machine emission for proof laws.
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "quotient-induct-real-psi",
        false,
    )
    .unwrap();
    let artifact_path = scratch.path().join("real_comm.psi");
    let artifact_str = artifact_path.to_str().unwrap();
    let real_with_envelope = format!(
        r#"{REAL_COMM_PASS}
public data Envelope {{
    case Unit;
}}

public machine main() {{
}}
"#
    );
    let (emit_out, emit_report) = invoke(&real_with_envelope, &["--emit-psi", artifact_str]);
    assert!(emit_out.status.success(), "emit-psi: {emit_report}");
    let bytes = std::fs::read(&artifact_path).expect("saved Psi artifact");
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("saved artifact decodes");
    let module = saved.semantic_module();
    let runtime_machine_names: Vec<String> = module
        .machines
        .iter()
        .filter_map(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                .map(str::to_owned)
        })
        .collect();
    for forbidden in [
        "check_add_comm",
        "check_mul_comm",
        "add_comm",
        "mul_comm",
        "sum_classes",
        "product_classes",
    ] {
        assert!(
            !runtime_machine_names
                .iter()
                .any(|name| name.contains(forbidden)),
            "proof-only `{forbidden}` leaked into runtime Psi: {runtime_machine_names:?}"
        );
    }
    let real_carrier = module
        .types
        .mathematical_carriers
        .iter()
        .find(|carrier| {
            module
                .identities
                .text(carrier.type_identity)
                .is_some_and(|text| text == "Real")
        })
        .expect("Real mathematical carrier retained in saved Psi");
    let mut decoded = terminal_codec::decode_mathematical_proof_evidence(&real_carrier.carrier_key)
        .expect("decode saved Real mathematical evidence");
    let mut budget =
        mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
    let checked_sig = mathematical_kernel::check_signature(
        &mut decoded.arena,
        &decoded.proof_evidence.signature,
        &mut budget,
    )
    .expect("saved-Psi Real signature must re-verify");
    let scheme =
        mathematical_kernel::QuotientScheme::locate(&mut decoded.arena, checked_sig.declarations())
            .expect("saved-Psi Real signature must contain quotient scheme");
    let last_decl = (checked_sig.declarations().len() - 1) as u32;
    let real_closure =
        mathematical_kernel::assumption_closure(&decoded.arena, &checked_sig, &[last_decl]);
    assert!(
        real_closure.contains(&scheme.quotient),
        "Real carrier closure must include scheme.quotient: {real_closure:?}"
    );
    assert!(
        !real_closure.contains(&scheme.effective),
        "Real carrier closure must not depend on scheme.effective: {real_closure:?}"
    );

    // 2. Negative twins on `Real`: swapped theorem and dropped citation.
    let neg_swapped_real = REAL_COMM_PASS.replacen(
        "Quotient::induct::<|real|::sum_classes>(left, right);",
        "Quotient::induct::<|real|::product_classes>(left, right);",
        1,
    );
    let (output, report) = invoke(&neg_swapped_real, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_swapped_real: {report}");
    assert!(
        report.contains("cannot prove ensures contract for `check_add_comm`"),
        "neg_swapped_real: {report}"
    );

    let neg_dropped_real = REAL_COMM_PASS.replacen(
        "Quotient::induct::<|real|::sum_classes>(left, right);",
        "",
        1,
    );
    let (output, report) = invoke(&neg_dropped_real, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_dropped_real: {report}");

    // 3. Positive: 3-input quotient law (3-level `QUOTIENT_LIFT` + `QUOTIENT_LIFT_BETA`),
    //    mixed quotient + non-quotient formal with `requires` premise, repeated formal,
    //    and `Strict` (`Squash`) goal via `QUOTIENT_IND_PROP`.
    const MULTI_BASE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/math/nat.omg as nat;

public data Carrier {
    value: |nat|::Nat;
}

public let same_carrier(left: Carrier, right: Carrier): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.value, right.value)>>;

public SameCarrier satisfies |relation|::MereEquivalence<Carrier, same_carrier> {
    machine reflexive(a: Carrier) {}
    machine symmetric(a: Carrier, b: Carrier) {}
    machine transitive(a: Carrier, b: Carrier, c: Carrier) {}
    machine proofs_agree(a: Carrier, b: Carrier) {}
}

public data Q = Carrier % same_carrier
    requires same_carrier satisfies |relation|::MereEquivalence<Carrier, same_carrier> as SameCarrier;

public machine op3_rep(a: Carrier, b: Carrier, c: Carrier) -> Carrier {
    b
}

public machine op3_respects(
    a1: Carrier, a2: Carrier, b1: Carrier, b2: Carrier, c1: Carrier, c2: Carrier
)
    requires
        |proof|::Identity::<|nat|::Nat>(a1.value, a2.value),
        |proof|::Identity::<|nat|::Nat>(b1.value, b2.value),
        |proof|::Identity::<|nat|::Nat>(c1.value, c2.value)
    ensures |proof|::Identity::<|nat|::Nat>(op3_rep(a1, b1, c1).value, op3_rep(a2, b2, c2).value)
{}

public machine op3(a: Q, b: Q, c: Q) -> Q {
    Quotient::define::<op3_rep, op3_respects>(a, b, c)
}

public machine op3_other_rep(a: Carrier, b: Carrier, c: Carrier) -> Carrier {
    a
}

public machine op3_rep_law(a: Carrier, b: Carrier, c: Carrier)
    ensures |proof|::Identity::<Q>(op3_rep(a, b, c) as Q, op3_rep(c, b, a) as Q)
{}

public machine op3_wrong_rep_law(a: Carrier, b: Carrier, c: Carrier)
    ensures |proof|::Identity::<Q>(op3_other_rep(a, b, c) as Q, a as Q)
{}

public machine shift_rep(a: Carrier, n: |nat|::Nat) -> Carrier {
    a
}

public machine shift_respects(a1: Carrier, a2: Carrier, n: |nat|::Nat)
    requires |proof|::Identity::<|nat|::Nat>(a1.value, a2.value)
    ensures |proof|::Identity::<|nat|::Nat>(shift_rep(a1, n).value, shift_rep(a2, n).value)
{}

public machine shift_q(a: Q, n: |nat|::Nat) -> Q {
    Quotient::define::<shift_rep, shift_respects>(a, n)
}

public machine shift_rep_law(a: Carrier, n: |nat|::Nat)
    requires |proof|::Identity::<|nat|::Nat>(n, |nat|::Nat::Zero)
    ensures |proof|::Identity::<Q>(shift_rep(a, n) as Q, a as Q)
{}

public machine diag_rep(a: Carrier, b: Carrier) -> Carrier {
    a
}

public machine diag_respects(a1: Carrier, a2: Carrier, b1: Carrier, b2: Carrier)
    requires
        |proof|::Identity::<|nat|::Nat>(a1.value, a2.value),
        |proof|::Identity::<|nat|::Nat>(b1.value, b2.value)
    ensures |proof|::Identity::<|nat|::Nat>(diag_rep(a1, b1).value, diag_rep(a2, b2).value)
{}

public machine diag_q(a: Q, b: Q) -> Q {
    Quotient::define::<diag_rep, diag_respects>(a, b)
}

public machine diag_rep_law(a: Carrier, b: Carrier)
    ensures |proof|::Identity::<Q>(diag_rep(a, b) as Q, a as Q)
{}

public let Good(x: Q): |proof|::Type<0> = |proof|::Identity::<Q>(x, x);

public machine good_rep_law(a: Carrier)
    ensures |proof|::Squash::<Good(a as Q)>
{}
"#;

    let multi_pass = format!(
        r#"{MULTI_BASE}
public machine op3_symmetry(a: Q, b: Q, c: Q)
    ensures |proof|::Identity::<Q>(op3(a, b, c), op3(c, b, a))
{{
    Quotient::induct::<op3_rep_law>(a, b, c);
}}

public machine mixed_zero(a: Q, n: |nat|::Nat)
    requires |proof|::Identity::<|nat|::Nat>(n, |nat|::Nat::Zero)
    ensures |proof|::Identity::<Q>(shift_q(a, n), a)
{{
    Quotient::induct::<shift_rep_law>(a, n);
}}

public machine diag_idempotent(x: Q)
    ensures |proof|::Identity::<Q>(diag_q(x, x), x)
{{
    Quotient::induct::<diag_rep_law>(x, x);
}}

public machine strict_good(x: Q)
    ensures |proof|::Squash::<Good(x)>
{{
    Quotient::induct::<good_rep_law>(x);
}}
"#
    );
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&multi_pass, flags);
        assert!(output.status.success(), "multi_pass {flags:?}: {report}");
    }

    // 4. Negative: 3-input law claiming an unproved permutation with a mismatched theorem.
    let neg_op3_wrong = format!(
        r#"{MULTI_BASE}
public machine bad_op3(a: Q, b: Q, c: Q)
    ensures |proof|::Identity::<Q>(op3(a, b, c), op3(b, a, c))
{{
    Quotient::induct::<op3_wrong_rep_law>(a, b, c);
}}
"#
    );
    let (output, report) = invoke(&neg_op3_wrong, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_op3_wrong: {report}");

    // 5. Negative: unmet premise on cited theorem.
    let neg_unmet_premise = format!(
        r#"{MULTI_BASE}
public machine bad_mixed(a: Q, n: |nat|::Nat)
    ensures |proof|::Identity::<Q>(shift_q(a, n), a)
{{
    Quotient::induct::<shift_rep_law>(a, n);
}}
"#
    );
    let (output, report) = invoke(&neg_unmet_premise, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_unmet_premise: {report}");
    assert!(
        report.contains("premise is not established"),
        "neg_unmet_premise: {report}"
    );

    // 6. Negative: unjustified mere target (Identity on an opaque non-set type; no UIP).
    let neg_unjustified_mere = format!(
        r#"{MULTI_BASE}
public data OpaqueTarget {{
    raw: |nat|::Nat -> |nat|::Nat;
}}

public machine tag_q(x: Q, seed: OpaqueTarget) -> OpaqueTarget {{
    seed
}}

public machine bad_opaque_rep(a: Carrier, seed: OpaqueTarget)
    ensures |proof|::Identity::<OpaqueTarget>(tag_q(a as Q, seed), tag_q(a as Q, seed))
{{}}

public machine bad_opaque_law(x: Q, seed: OpaqueTarget)
    ensures |proof|::Identity::<OpaqueTarget>(tag_q(x, seed), tag_q(x, seed))
{{
    Quotient::induct::<bad_opaque_rep>(x, seed);
}}
"#
    );
    let (output, report) = invoke(&neg_unjustified_mere, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_unjustified_mere: {report}"
    );
    assert!(
        report.contains("mere-proposition"),
        "neg_unjustified_mere: {report}"
    );

    // 7. Negative: zero quotient positions.
    let neg_zero_positions = format!(
        r#"{MULTI_BASE}
public machine nat_rep(n: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(n, n)
{{}}

public machine bad_zero_pos(n: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(n, n)
{{
    Quotient::induct::<nat_rep>(n);
}}
"#
    );
    let (output, report) = invoke(&neg_zero_positions, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_zero_positions: {report}"
    );

    // 8. Negative: ambiguous non-formal quotient argument substitution.
    let neg_ambiguous_arg = format!(
        r#"{MULTI_BASE}
public machine bad_ambiguous(a: Q, b: Q)
    ensures |proof|::Identity::<Q>(diag_q(diag_q(a, b), b), diag_q(a, b))
{{
    Quotient::induct::<diag_rep_law>(diag_q(a, b), b);
}}
"#
    );
    let (output, report) = invoke(&neg_ambiguous_arg, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_ambiguous_arg: {report}");

    // 9. Negative: representative extraction (non-unit return).
    let neg_extract = format!(
        r#"{MULTI_BASE}
public machine bad_extract(x: Q) -> Carrier {{
    Quotient::induct::<diag_rep_law>(x, x)
}}
"#
    );
    let (output, report) = invoke(&neg_extract, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_extract: {report}");

    // 10. Negative: circular citation (self-citation).
    let neg_circular = format!(
        r#"{MULTI_BASE}
public machine bad_circular(x: Q)
    ensures |proof|::Identity::<Q>(x, x)
{{
    Quotient::induct::<bad_circular>(x);
}}
"#
    );
    let (output, report) = invoke(&neg_circular, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_circular: {report}");

    // 11. Negative: bodyless boundary theorem cited by `Quotient::induct`.
    let neg_boundary = format!(
        r#"{MULTI_BASE}
public boundary machine assumed_rep(a: Carrier, b: Carrier)
    ensures |proof|::Identity::<Q>(diag_rep(a, b) as Q, a as Q);

public machine bad_boundary(x: Q)
    ensures |proof|::Identity::<Q>(diag_q(x, x), x)
{{
    Quotient::induct::<assumed_rep>(x, x);
}}
"#
    );
    let (output, report) = invoke(&neg_boundary, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_boundary: {report}");

    // 12. Negative: `Quotient::induct` inside mathematical `let`.
    let neg_in_math_let = format!(
        r#"{MULTI_BASE}
public let bad_math_let(x: Q): |proof|::Identity::<Q>(x, x) =
    Quotient::induct::<diag_rep_law>(x, x);
"#
    );
    let (output, report) = invoke(&neg_in_math_let, &["--check", "--verify"]);
    assert_eq!(output.status.code(), Some(1), "neg_in_math_let: {report}");

    // 13. Positive + negative twin: plain records with quotient fields (`Complex { re: Real; im: Real; }`)
    //     support record construction and field projection in direct quotient proof machines,
    //     and still fail closed on false projections.
    let record_proj_positive = r#"
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/math/real_exponential.omg as real_exp;
use {omega}/language/core/proof/foundation.omg as proof;

public data Complex {
    re: |real|::Real;
    im: |real|::Real;
}

public machine zero() -> |real|::Real {
    |real_exp|::exponential(|nat|::Nat::Zero, |nat|::Nat::Succ { prev: |nat|::Nat::Zero })
}

public machine of_real(value: |real|::Real) -> Complex {
    Complex { re: value, im: zero() }
}

public machine of_real_re(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(of_real(value).re, value)
{
}

public machine of_real_im(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(of_real(value).im, zero())
{
}

public machine main() {
}
"#;
    let (output, report) = invoke(record_proj_positive, &["--check", "--verify"]);
    assert!(output.status.success(), "record_proj_positive: {report}");

    let record_proj_negative = record_proj_positive.replace(
        "ensures |proof|::Identity::<|real|::Real>(of_real(value).re, value)",
        "ensures |proof|::Identity::<|real|::Real>(of_real(value).re, zero())",
    );
    let (output, report) = invoke(&record_proj_negative, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "record_proj_negative: {report}"
    );

    // 14. Regression: a source file whose path sorts before `core/math/nat.omg`
    //     (e.g. `a_quotient_nat_order.omg`) with a quotient law referencing
    //     `|nat|::add` must not preempt `core/math/nat.omg`'s recursive defining
    //     equations with an opaque assumption.
    let early_name_source = r#"
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;

public data NatWrap {
    value: |nat|::Nat;
}

public let same_val(left: NatWrap, right: NatWrap): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(
        |nat|::add(left.value, |nat|::Nat::Zero),
        |nat|::add(right.value, |nat|::Nat::Zero)
    );

public SameValEquiv satisfies |relation|::MereEquivalence<NatWrap, same_val> {
    machine proofs_agree(a: NatWrap, b: NatWrap)
        ensures |relation|::IsMere(same_val(a, b))
    {
    }
    machine reflexive(value: NatWrap)
        ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(value.value, |nat|::Nat::Zero), |nat|::add(value.value, |nat|::Nat::Zero))
    {
    }
    machine symmetric(left: NatWrap, right: NatWrap)
        requires |proof|::Identity::<|nat|::Nat>(|nat|::add(left.value, |nat|::Nat::Zero), |nat|::add(right.value, |nat|::Nat::Zero))
        ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(right.value, |nat|::Nat::Zero), |nat|::add(left.value, |nat|::Nat::Zero))
    {
    }
    machine transitive(left: NatWrap, middle: NatWrap, right: NatWrap)
        requires
            |proof|::Identity::<|nat|::Nat>(|nat|::add(left.value, |nat|::Nat::Zero), |nat|::add(middle.value, |nat|::Nat::Zero)),
            |proof|::Identity::<|nat|::Nat>(|nat|::add(middle.value, |nat|::Nat::Zero), |nat|::add(right.value, |nat|::Nat::Zero))
        ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(left.value, |nat|::Nat::Zero), |nat|::add(right.value, |nat|::Nat::Zero))
    {
    }
}

public data QWrap = NatWrap % same_val
    requires same_val satisfies |relation|::MereEquivalence<NatWrap, same_val> as SameValEquiv;

machine id_wrap(a: NatWrap) -> NatWrap {
    a
}

machine id_respects(a: NatWrap, b: NatWrap)
    requires |proof|::Identity::<|nat|::Nat>(|nat|::add(a.value, |nat|::Nat::Zero), |nat|::add(b.value, |nat|::Nat::Zero))
    ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(id_wrap(a).value, |nat|::Nat::Zero), |nat|::add(id_wrap(b).value, |nat|::Nat::Zero))
{
}

public machine id_q(x: QWrap) -> QWrap {
    Quotient::define::<id_wrap, id_respects>(x)
}

machine id_q_rep(a: NatWrap)
    ensures |proof|::Identity::<QWrap>(id_wrap(a) as QWrap, a as QWrap)
{
}

public machine id_q_law(x: QWrap)
    ensures |proof|::Identity::<QWrap>(id_q(x), x)
{
    Quotient::induct::<id_q_rep>(x);
}

public machine uses_nat_law(n: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(n, |nat|::Nat::Zero), n)
{
    |nat|::add_zero_right(n);
}
"#;
    let early_file = scratch.path().join("a_quotient_nat_order.omg");
    std::fs::write(&early_file, early_name_source).unwrap();
    let early_out = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verify", early_file.to_str().unwrap()])
        .output()
        .unwrap();
    let early_report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&early_out.stdout),
        String::from_utf8_lossy(&early_out.stderr)
    );
    assert!(
        early_out.status.success(),
        "a_quotient_nat_order positive: {early_report}"
    );

    // 15. Regression: topological import ordering in `structural_laws::append` —
    //     an importer (`a_importer.omg`) whose path sorts before its imported
    //     library (`z_helper_lib.omg`) must still see the imported structural
    //     theorems when proving downstream laws.
    let z_helper_lib = r#"
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;

public machine add_zero_twice(n: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(|nat|::add(n, |nat|::Nat::Zero), |nat|::Nat::Zero), n)
{
    |nat|::add_zero_right(n);
}
"#;
    let a_importer = r#"
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;
use z_helper_lib.omg as helper;

public machine use_imported_law(n: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(|nat|::add(n, |nat|::Nat::Zero), |nat|::Nat::Zero), n)
{
    |helper|::add_zero_twice(n);
}
"#;
    let z_lib_file = scratch.path().join("z_helper_lib.omg");
    let a_imp_file = scratch.path().join("a_importer.omg");
    std::fs::write(&z_lib_file, z_helper_lib).unwrap();
    std::fs::write(&a_imp_file, a_importer).unwrap();
    let imp_out = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verify", a_imp_file.to_str().unwrap()])
        .output()
        .unwrap();
    let imp_report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&imp_out.stdout),
        String::from_utf8_lossy(&imp_out.stderr)
    );
    assert!(
        imp_out.status.success(),
        "a_importer -> z_helper_lib positive: {imp_report}"
    );

    // 16. Regression: Grothendieck integer set-quotient (`SignedInt % SameDiff`)
    //     with a bodyful `MereEquivalence::transitive` proof and non-quotient
    //     record `StructLiteral` representative ops (`int_neg`, `int_add`, `int_zero`),
    //     checked from a filename sorting before `core/math/nat.omg`, plus a
    //     negative twin dropping `Quotient::induct`.
    let grothendieck_source = r#"
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;

public data SignedInt {
    pos: |nat|::Nat;
    neg: |nat|::Nat;
}

public machine int_zero() -> SignedInt {
    SignedInt { pos: |nat|::Nat::Zero, neg: |nat|::Nat::Zero }
}

public machine int_neg(a: SignedInt) -> SignedInt {
    SignedInt { pos: a.neg, neg: a.pos }
}

public machine int_add(a: SignedInt, b: SignedInt) -> SignedInt {
    SignedInt { pos: |nat|::add(a.pos, b.pos), neg: |nat|::add(a.neg, b.neg) }
}

machine nat_succ_inj(a: |nat|::Nat, b: |nat|::Nat)
    requires |proof|::Identity::<|nat|::Nat>(|nat|::Nat::Succ { prev: a }, |nat|::Nat::Succ { prev: b })
    ensures |proof|::Identity::<|nat|::Nat>(a, b)
{
}

public machine nat_add_cancel_left(a: |nat|::Nat, b: |nat|::Nat, c: |nat|::Nat)
    terminates by a
    requires |proof|::Identity::<|nat|::Nat>(|nat|::add(a, b), |nat|::add(a, c))
    ensures |proof|::Identity::<|nat|::Nat>(b, c)
{
    transition a {
        |nat|::Nat::Zero -> base_case(),
        |nat|::Nat::Succ { prev } -> step_case(prev, b, c)
    }

    machine base_case() {
    }

    machine step_case(previous: |nat|::Nat, left: |nat|::Nat, right: |nat|::Nat) {
        nat_succ_inj(|nat|::add(previous, left), |nat|::add(previous, right));
        nat_add_cancel_left(previous, left, right);
    }
}

public machine nat_add_cancel_right(a: |nat|::Nat, b: |nat|::Nat, c: |nat|::Nat)
    requires |proof|::Identity::<|nat|::Nat>(|nat|::add(a, c), |nat|::add(b, c))
    ensures |proof|::Identity::<|nat|::Nat>(a, b)
{
    |nat|::add_comm(a, c);
    |nat|::add_comm(b, c);
    nat_add_cancel_left(c, a, b);
}

machine nat_four_swap(a: |nat|::Nat, b: |nat|::Nat, c: |nat|::Nat, d: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::add(|nat|::add(a, b), |nat|::add(c, d)),
        |nat|::add(|nat|::add(a, c), |nat|::add(b, d))
    )
{
    |nat|::add_assoc(a, b, |nat|::add(c, d));
    |nat|::add_assoc(b, c, d);
    |nat|::add_comm(b, c);
    |nat|::add_assoc(c, b, d);
    |nat|::add_assoc(a, c, |nat|::add(b, d));
}

public let SameDiff(left: SignedInt, right: SignedInt): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(
        |nat|::add(left.pos, right.neg),
        |nat|::add(right.pos, left.neg)
    );

public SameDiffEquiv satisfies |relation|::MereEquivalence<SignedInt, SameDiff> {
    machine proofs_agree(a: SignedInt, b: SignedInt)
        ensures |relation|::IsMere(SameDiff(a, b))
    {
    }
    machine reflexive(value: SignedInt)
        ensures |proof|::Identity::<|nat|::Nat>(
            |nat|::add(value.pos, value.neg),
            |nat|::add(value.pos, value.neg)
        )
    {
    }
    machine symmetric(left: SignedInt, right: SignedInt)
        requires |proof|::Identity::<|nat|::Nat>(
            |nat|::add(left.pos, right.neg),
            |nat|::add(right.pos, left.neg)
        )
        ensures |proof|::Identity::<|nat|::Nat>(
            |nat|::add(right.pos, left.neg),
            |nat|::add(left.pos, right.neg)
        )
    {
    }
    machine transitive(left: SignedInt, middle: SignedInt, right: SignedInt)
        requires
            |proof|::Identity::<|nat|::Nat>(
                |nat|::add(left.pos, middle.neg),
                |nat|::add(middle.pos, left.neg)
            ),
            |proof|::Identity::<|nat|::Nat>(
                |nat|::add(middle.pos, right.neg),
                |nat|::add(right.pos, middle.neg)
            )
        ensures |proof|::Identity::<|nat|::Nat>(
            |nat|::add(left.pos, right.neg),
            |nat|::add(right.pos, left.neg)
        )
    {
        nat_four_swap(left.pos, middle.neg, middle.pos, right.neg);
        nat_four_swap(middle.pos, left.neg, right.pos, middle.neg);
        |nat|::add_comm(middle.neg, middle.pos);
        |nat|::add_comm(left.neg, right.pos);
        |nat|::add_comm(middle.pos, right.pos);
        nat_add_cancel_right(
            |nat|::add(left.pos, right.neg),
            |nat|::add(right.pos, left.neg),
            |nat|::add(middle.pos, middle.neg)
        );
    }
}

public data QuotientInt = SignedInt % SameDiff
    requires SameDiff satisfies |relation|::MereEquivalence<SignedInt, SameDiff> as SameDiffEquiv;

machine qint_neg_respects(a: SignedInt, b: SignedInt)
    requires |proof|::Identity::<|nat|::Nat>(|nat|::add(a.pos, b.neg), |nat|::add(b.pos, a.neg))
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::add(int_neg(a).pos, int_neg(b).neg),
        |nat|::add(int_neg(b).pos, int_neg(a).neg)
    )
{
    |nat|::add_comm(a.neg, b.pos);
    |nat|::add_comm(b.neg, a.pos);
}

public machine qint_neg(x: QuotientInt) -> QuotientInt {
    Quotient::define::<int_neg, qint_neg_respects>(x)
}

machine qint_add_respects(a: SignedInt, a2: SignedInt, b: SignedInt, b2: SignedInt)
    requires
        |proof|::Identity::<|nat|::Nat>(|nat|::add(a.pos, a2.neg), |nat|::add(a2.pos, a.neg)),
        |proof|::Identity::<|nat|::Nat>(|nat|::add(b.pos, b2.neg), |nat|::add(b2.pos, b.neg))
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::add(int_add(a, b).pos, int_add(a2, b2).neg),
        |nat|::add(int_add(a2, b2).pos, int_add(a, b).neg)
    )
{
    nat_four_swap(a.pos, b.pos, a2.neg, b2.neg);
    nat_four_swap(a2.pos, b2.pos, a.neg, b.neg);
}

public machine qint_add(x: QuotientInt, y: QuotientInt) -> QuotientInt {
    Quotient::define::<int_add, qint_add_respects>(x, y)
}

machine qint_neg_involutive_rep(a: SignedInt)
    ensures |proof|::Identity::<QuotientInt>(int_neg(int_neg(a)) as QuotientInt, a as QuotientInt)
{
}

public machine qint_neg_involutive(x: QuotientInt)
    ensures |proof|::Identity::<QuotientInt>(qint_neg(qint_neg(x)), x)
{
    Quotient::induct::<qint_neg_involutive_rep>(x);
}

machine qint_add_assoc_rep(a: SignedInt, b: SignedInt, c: SignedInt)
    ensures |proof|::Identity::<QuotientInt>(
        int_add(int_add(a, b), c) as QuotientInt,
        int_add(a, int_add(b, c)) as QuotientInt
    )
{
    |nat|::add_assoc(a.pos, b.pos, c.pos);
    |nat|::add_assoc(a.neg, b.neg, c.neg);
}

public machine qint_add_assoc(x: QuotientInt, y: QuotientInt, z: QuotientInt)
    ensures |proof|::Identity::<QuotientInt>(
        qint_add(qint_add(x, y), z),
        qint_add(x, qint_add(y, z))
    )
{
    Quotient::induct::<qint_add_assoc_rep>(x, y, z);
}
"#;
    let groth_file = scratch.path().join("a_grothendieck_qint.omg");
    std::fs::write(&groth_file, grothendieck_source).unwrap();
    let groth_out = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verify", groth_file.to_str().unwrap()])
        .output()
        .unwrap();
    let groth_report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&groth_out.stdout),
        String::from_utf8_lossy(&groth_out.stderr)
    );
    assert!(
        groth_out.status.success(),
        "a_grothendieck_qint positive: {groth_report}"
    );

    let groth_neg_source =
        grothendieck_source.replace("Quotient::induct::<qint_neg_involutive_rep>(x);", "");
    let groth_neg_file = scratch.path().join("a_grothendieck_qint_neg.omg");
    std::fs::write(&groth_neg_file, groth_neg_source).unwrap();
    let groth_neg_out = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verify", groth_neg_file.to_str().unwrap()])
        .output()
        .unwrap();
    let groth_neg_report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&groth_neg_out.stdout),
        String::from_utf8_lossy(&groth_neg_out.stderr)
    );
    assert_eq!(
        groth_neg_out.status.code(),
        Some(1),
        "a_grothendieck_qint negative: {groth_neg_report}"
    );
}

#[test]
fn mathematical_application_field_and_call_types_align_in_recursive_matches() {
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "math-app-field-align",
        false,
    )
    .unwrap();
    let run = |name: &str, source: &str| {
        let path = scratch.path().join(format!("{name}.omg"));
        std::fs::write(&path, source).unwrap();
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["--check", "--verify", path.to_str().unwrap()])
            .output()
            .unwrap();
        let report = format!(
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output, report)
    };

    let positive = r#"
use {omega}/language/core/proof/foundation.omg as proof;

public data Items<Element> {
    case Nil;
    case Cons(head: Element, tail: Items<Element>);
}

public let fold_step<T: |proof|::Type<0>>(
    base: T,
    step: T -> T -> T,
    xs: Items<T>
): T =
    match xs {
        Items::Nil -> base,
        Items::Cons { head, tail } -> step(head, fold_step::<T>(base, step, tail)),
    };

let direct_cons_step<T: |proof|::Type<0>>(
    Rel: T -> T -> |proof|::Strict<0>,
    base: T,
    step: T -> T -> T,
    congr: (a: T) -> (b1: T) -> (b2: T) -> Rel(b1, b2) -> Rel(step(a, b1), step(a, b2)),
    head: T,
    tail: Items<T>,
    ih: Rel(fold_step::<T>(base, step, tail), fold_step::<T>(base, step, tail))
): Rel(
    step(head, fold_step::<T>(base, step, tail)),
    step(head, fold_step::<T>(base, step, tail))
) = congr(head, fold_step::<T>(base, step, tail), fold_step::<T>(base, step, tail), ih);

public let direct_rel_induction<T: |proof|::Type<0>>(
    Rel: T -> T -> |proof|::Strict<0>,
    base: T,
    step: T -> T -> T,
    refl: (a: T) -> Rel(a, a),
    congr: (a: T) -> (b1: T) -> (b2: T) -> Rel(b1, b2) -> Rel(step(a, b1), step(a, b2)),
    xs: Items<T>
): Rel(fold_step::<T>(base, step, xs), fold_step::<T>(base, step, xs)) =
    match xs {
        Items::Nil -> refl(base),
        Items::Cons { head, tail } -> direct_cons_step::<T>(
            Rel,
            base,
            step,
            congr,
            head,
            tail,
            direct_rel_induction::<T>(Rel, base, step, refl, congr, tail)
        ),
    };

let higher_order_lift<S: |proof|::Type<0>, Step: |proof|::Type<0>>(
    P: S -> |proof|::Strict<0>,
    Q: S -> |proof|::Strict<0>,
    next: Step -> S -> S,
    keep_p: (c: Step) -> (s: S) -> P(s) -> P(next(c, s)),
    rejoin: (c: Step) -> (s: S) -> P(s) -> Q(next(c, s)) -> Q(s),
    head: Step,
    tail_proof: (s: S) -> P(s) -> Q(s),
    st: S,
    p: P(st)
): Q(st) = rejoin(head, st, p, tail_proof(next(head, st), keep_p(head, st, p)));

public let higher_order_induction<S: |proof|::Type<0>, Step: |proof|::Type<0>>(
    P: S -> |proof|::Strict<0>,
    Q: S -> |proof|::Strict<0>,
    next: Step -> S -> S,
    base_fn: (s: S) -> P(s) -> Q(s),
    keep_p: (c: Step) -> (s: S) -> P(s) -> P(next(c, s)),
    rejoin: (c: Step) -> (s: S) -> P(s) -> Q(next(c, s)) -> Q(s),
    steps: Items<Step>
): (s: S) -> P(s) -> Q(s) =
    match steps {
        Items::Nil -> base_fn,
        Items::Cons { head, tail } -> higher_order_lift::<S, Step>(
            P,
            Q,
            next,
            keep_p,
            rejoin,
            head,
            higher_order_induction::<S, Step>(P, Q, next, base_fn, keep_p, rejoin, tail)
        ),
    };
"#;
    let (out, report) = run("positive", positive);
    assert!(out.status.success(), "positive: {report}");

    let negative = positive.replace("Items::Nil -> base_fn,", "Items::Nil -> keep_p,");
    let (neg_out, neg_report) = run("negative", &negative);
    assert_eq!(neg_out.status.code(), Some(1), "negative: {neg_report}");
}

#[test]
fn boundary_let_assumptions_choice_closure_receiver_policy_and_refusals() {
    const PREAMBLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
> requires P(value) {
    value: A;
}

public boundary let choose<
    u: |proof|::Level,
    Carrier: |proof|::Type<u>
>(
    inhabited: |proof|::Squash<Carrier>
): Carrier;

public boundary let spare_axiom<
    u: |proof|::Level,
    Carrier: |proof|::Type<u>
>(
    inhabited: |proof|::Squash<Carrier>
): Carrier;

let first_of_two<u: |proof|::Level, A: |proof|::Type<u>>(first: A, second: A): A = first;
"#;

    const ENVELOPE_TAIL: &str = r#"
public data Envelope {
    case Zero;
    case Succ(pred: Envelope);
}

public machine envelope_refl(value: Envelope)
ensures |proof|::Identity::<Envelope>(value, value)
{
}

public machine main() {
}
"#;

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "boundary-let-choice-closure",
        false,
    )
    .unwrap();

    let emit_and_inspect = |name: &str, body: &str| {
        let source = format!("{PREAMBLE}{body}{ENVELOPE_TAIL}");
        let psi_path = scratch.path().join(format!("{name}.psi"));
        let psi_arg = psi_path.to_str().unwrap();
        let (check_out, check_report) = invoke(&source, &["--check", "--verify"]);
        assert!(
            check_out.status.success(),
            "{name} --check --verify: {check_report}"
        );
        let (output, report) = invoke(&source, &["--emit-psi", psi_arg]);
        assert!(output.status.success(), "{name} --emit-psi: {report}");
        let bytes = std::fs::read(&psi_path).expect("emit-psi writes artifact");
        let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .expect("saved artifact decodes");
        let module = saved.semantic_module();
        let runtime_machine_names: Vec<String> = module
            .machines
            .iter()
            .filter_map(|machine| {
                machine
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                    .map(str::to_owned)
            })
            .collect();
        for forbidden in [
            "choose",
            "spare_axiom",
            "extract_witness",
            "choose_alias",
            "choose_fn",
            "statement_only",
            "normalized_away",
            "pure_reflexivity",
        ] {
            assert!(
                !runtime_machine_names
                    .iter()
                    .any(|machine_name| machine_name.contains(forbidden)),
                "{name}: proof-only `{forbidden}` must not emit a runtime machine: {runtime_machine_names:?}"
            );
        }
        let runtime_machine_count = module.machines.len();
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
        let mut decoded = terminal_codec::decode_mathematical_proof_evidence(&carrier.carrier_key)
            .expect("saved mathematical evidence decodes");
        let mut budget =
            mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
        let signature = mathematical_kernel::check_signature(
            &mut decoded.arena,
            &decoded.proof_evidence.signature,
            &mut budget,
        )
        .expect("saved mathematical signature re-checks cleanly in kernel");
        let assumption_indices: Vec<u32> = signature
            .declarations()
            .iter()
            .enumerate()
            .filter_map(|(index, decl)| decl.is_assumption().then_some(index as u32))
            .collect();
        let last_def_index = signature
            .declarations()
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, decl)| decl.body.is_some().then_some(index as u32))
            .expect("saved signature contains target proof definition");
        let closure =
            mathematical_kernel::assumption_closure(&decoded.arena, &signature, &[last_def_index]);
        (assumption_indices, closure, runtime_machine_count)
    };

    // 1. Unrelated root in a choice-declaring module must have EMPTY assumption closure.
    let (pure_axioms, pure_closure, baseline_machines) = emit_and_inspect(
        "pure_unrelated",
        r#"
public let pure_reflexivity<u: |proof|::Level, Carrier: |proof|::Type<u>>(
    value: Carrier
): |proof|::Identity::<Carrier>(value, value) = |proof|::reflexivity::<Carrier>(value);
"#,
    );
    assert!(
        pure_axioms.len() >= 2,
        "both boundary let assumptions must enter the checked signature: {pure_axioms:?}"
    );
    let choose_decl = pure_axioms[0];
    let spare_decl = pure_axioms[1];
    assert!(
        pure_closure.is_empty(),
        "unrelated pure root must not inherit unused assumptions: {pure_closure:?}"
    );

    // 2. Direct choice over squashed Witness existence.
    let (direct_axioms, direct_closure, direct_machines) = emit_and_inspect(
        "direct_choice",
        r#"
public let extract_witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    present: |proof|::Squash<Witness<u, v, A, P>>
): Witness<u, v, A, P> =
    choose::<|proof|::maximum_level(u, v), Witness<u, v, A, P>>(present);
"#,
    );
    assert_eq!(direct_axioms[0], choose_decl);
    assert_eq!(direct_closure, vec![choose_decl]);
    assert_eq!(direct_machines, baseline_machines);

    // 3. Transitive dependency through a transparent alias.
    let (_, alias_closure, alias_machines) = emit_and_inspect(
        "alias_choice",
        r#"
let inner_choose<u: |proof|::Level, Carrier: |proof|::Type<u>>(
    inhabited: |proof|::Squash<Carrier>
): Carrier = choose::<u, Carrier>(inhabited);

public let choose_alias<u: |proof|::Level, Carrier: |proof|::Type<u>>(
    inhabited: |proof|::Squash<Carrier>
): Carrier = inner_choose::<u, Carrier>(inhabited);
"#,
    );
    assert_eq!(alias_closure, vec![choose_decl]);
    assert_eq!(alias_machines, baseline_machines);

    // 4. Transitive dependency through partial application (`choose::<u, Carrier>`).
    let (_, partial_closure, partial_machines) = emit_and_inspect(
        "partial_choice",
        r#"
public let choose_fn<u: |proof|::Level, Carrier: |proof|::Type<u>>():
    |proof|::Squash<Carrier> -> Carrier = choose::<u, Carrier>;
"#,
    );
    assert_eq!(partial_closure, vec![choose_decl]);
    assert_eq!(partial_machines, baseline_machines);

    // 5. Statement-only reference (body is `eq`, never mentions `choose`).
    let (_, stmt_closure, stmt_machines) = emit_and_inspect(
        "statement_only_choice",
        r#"
public let statement_only<u: |proof|::Level, Carrier: |proof|::Type<u>>(
    inhabited: |proof|::Squash<Carrier>,
    eq: |proof|::Identity::<Carrier>(choose::<u, Carrier>(inhabited), choose::<u, Carrier>(inhabited))
): |proof|::Identity::<Carrier>(choose::<u, Carrier>(inhabited), choose::<u, Carrier>(inhabited)) = eq;
"#,
    );
    assert_eq!(stmt_closure, vec![choose_decl]);
    assert_eq!(stmt_machines, baseline_machines);

    // 6. Normalized-away term (`first_of_two(fallback, choose(p))` reduces to `fallback`).
    let (_, norm_closure, norm_machines) = emit_and_inspect(
        "normalized_away_choice",
        r#"
public let normalized_away<u: |proof|::Level, Carrier: |proof|::Type<u>>(
    fallback: Carrier,
    inhabited: |proof|::Squash<Carrier>
): Carrier = first_of_two::<u, Carrier>(fallback, choose::<u, Carrier>(inhabited));
"#,
    );
    assert_eq!(norm_closure, vec![choose_decl]);
    assert_eq!(norm_machines, baseline_machines);

    // 7. Receiver policy enforcement: empty grants and wrong-axiom grants reject
    //    every choice-dependent root while admitting `pure_reflexivity`; granting
    //    exact `choose_decl` admits all five.
    let policy_admits = |grants: &[u32], closure: &[u32]| -> bool {
        closure.iter().all(|assumption| grants.contains(assumption))
    };
    let empty_grants: [u32; 0] = [];
    let wrong_grants: [u32; 1] = [spare_decl];
    let choice_grants: [u32; 1] = [choose_decl];
    assert!(policy_admits(&empty_grants, &pure_closure));
    assert!(policy_admits(&wrong_grants, &pure_closure));
    assert!(policy_admits(&choice_grants, &pure_closure));
    for dependent_closure in [
        &direct_closure,
        &alias_closure,
        &partial_closure,
        &stmt_closure,
        &norm_closure,
    ] {
        assert!(!policy_admits(&empty_grants, dependent_closure));
        assert!(!policy_admits(&wrong_grants, dependent_closure));
        assert!(policy_admits(&choice_grants, dependent_closure));
    }

    // 8. Negative control: unsanctioned extraction via `open_squash` into Type is rejected.
    let unsanctioned = format!(
        r#"{PREAMBLE}
let id_witness<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(w: Witness<u, v, A, P>): Witness<u, v, A, P> = w;

public let bad_extract<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    P: A -> |proof|::Strict<v>
>(
    present: |proof|::Squash<Witness<u, v, A, P>>
): Witness<u, v, A, P> =
    |proof|::open_squash::<Witness<u, v, A, P>, Witness<u, v, A, P>>(
        present,
        id_witness::<u, v, A, P>
    );
"#
    );
    let (bad_extract_out, bad_extract_report) = invoke(&unsanctioned, &["--check", "--verify"]);
    assert_eq!(
        bad_extract_out.status.code(),
        Some(1),
        "unsanctioned open_squash extraction must be rejected: {bad_extract_report}"
    );

    // 9. Negative control: an unused ill-formed `boundary let` signature is rejected by the kernel.
    let ill_formed_axiom = r#"use {omega}/language/core/proof/foundation.omg as proof;

public boundary let bad_axiom<
    u: |proof|::Level,
    A: |proof|::Type<u>
>(
    value: A
): value;
"#;
    let (bad_axiom_out, bad_axiom_report) = invoke(ill_formed_axiom, &["--check", "--verify"]);
    assert_eq!(
        bad_axiom_out.status.code(),
        Some(1),
        "ill-formed boundary let signature must be rejected: {bad_axiom_report}"
    );
}

#[test]
fn mathematical_definitions_identity_dependency_order_and_single_elaboration() {
    // 1. Unused ill-typed non-generic definition (no foundation ops, no generic params)
    //    and its generic equivalent are both elaborated and rejected.
    let unused_non_generic_bad_rec = r#"
use {omega}/language/core/math/nat.omg as nat;

public let bad_unused_nat(x: |nat|::Nat): |nat|::Nat =
    match x {
        |nat|::Nat::Zero -> x,
        |nat|::Nat::Succ { prev as _ } -> bad_unused_nat(x)
    };
"#;
    let (out, report) = invoke(unused_non_generic_bad_rec, &["--check", "--verify"]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused ill-typed non-generic recursive def must reject:\n{report}"
    );

    let unused_non_generic_type_mismatch = r#"
use {omega}/language/core/proof/foundation.omg as proof;

public data Color {
    case Red;
    case Blue;
}

public let bad_color_eq(c: Color): |proof|::Identity::<Color>(c, Color::Red) =
    |proof|::reflexivity(Color::Red);
"#;
    let (out, report) = invoke(unused_non_generic_type_mismatch, &["--check", "--verify"]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused ill-typed non-generic identity def must reject:\n{report}"
    );
    assert!(
        report.contains("mathematical declaration `bad_color_eq` is not well formed"),
        "expected kernel type error on unused non-generic def:\n{report}"
    );

    let unused_generic_type_mismatch = r#"
use {omega}/language/core/proof/foundation.omg as proof;

public let bad_generic<u: |proof|::Level, A: |proof|::Type<u>, B: |proof|::Type<u>>(
    first: A,
    second: B
): A = second;
"#;
    let (out, report) = invoke(unused_generic_type_mismatch, &["--check", "--verify"]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "unused ill-typed generic def must reject:\n{report}"
    );
    assert!(
        report.contains("mathematical declaration `bad_generic` is not well formed"),
        "expected kernel type error on unused generic def:\n{report}"
    );

    // 2. Cross-module wrapper, transparent alias, forward-ordered dependency in same file,
    //    partial application, dependent arrow, ordinary parameter domains (Nat, Pair, bool),
    //    and proof-machine reuse of elaborated recursive mathematical definitions without
    //    duplicate downstream body interpretation.
    let scratch =
        platform_custody::temporary_directory::TemporaryDirectory::create("math-defs-30675", false)
            .unwrap();
    let wrapper_mod = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let wrapped_box(claim: |proof|::Strict<0>): |proof|::Type<0> = |proof|::Box::<claim>;

public let add_nat(right: |nat|::Nat, left: |nat|::Nat): |nat|::Nat =
    match left {
        |nat|::Nat::Zero -> right,
        |nat|::Nat::Succ { prev } -> |nat|::Nat::Succ { prev: add_nat(right, prev) }
    };
"#;
    let main_mod = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;
use wrapper.omg;

public data NatPair {
    left: |nat|::Nat;
    right: |nat|::Nat;
}

public data Flag {
    case Off;
    case On;
}

// Forward-ordered dependency: `outer_step` declared before `inner_step` in the same file.
public let outer_step(value: |nat|::Nat): |nat|::Nat = inner_step(value);
public let inner_step(value: |nat|::Nat): |nat|::Nat = |nat|::Nat::Succ { prev: value };

// Ordinary parameter domains (plain record `NatPair` and plain sum `Flag`) with no foundation ops.
public let swap_pair(pair: NatPair): NatPair = NatPair { left: pair.right, right: pair.left };
public let keep_flag(flag: Flag): Flag = flag;

// Transparent alias over cross-module recursive definition.
public let add_alias(right: |nat|::Nat, left: |nat|::Nat): |nat|::Nat = |wrapper|::add_nat(right, left);

// Partial application of an ordinary mathematical definition.
public let apply_unary(func: |nat|::Nat -> |nat|::Nat, arg: |nat|::Nat): |nat|::Nat = func(arg);
public let partial_zero_eq(
    state: |nat|::Nat
): |proof|::Identity::<|nat|::Nat>(apply_unary(add_alias(state), |nat|::Nat::Zero), state) =
    |proof|::reflexivity(state);

// Dependent arrow over an ordinary parameter domain.
public let all_zero_right(): |proof|::Type<0> =
    (n: |nat|::Nat) -> |proof|::Identity::<|nat|::Nat>(add_alias(n, |nat|::Nat::Zero), n);

// Cross-module wrapper hiding `|proof|::Box` agrees with direct use.
public let box_via_wrapper(claim: |proof|::Strict<0>, witness: claim): |wrapper|::wrapped_box(claim) =
    |proof|::box(witness);

public let box_direct(claim: |proof|::Strict<0>, witness: claim): |proof|::Box<claim> =
    |proof|::box(witness);

// Proof machine consuming the already-elaborated recursive `let` alias in `ensures`
// without re-interpreting its body in `reader.rs`.
public machine proof_add_alias_zero(value: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(add_alias(value, |nat|::Nat::Zero), value)
{
}

public machine proof_outer_step_agrees(value: |nat|::Nat)
    ensures |proof|::Identity::<|nat|::Nat>(outer_step(value), |nat|::Nat::Succ { prev: value })
{
}
"#;
    std::fs::write(scratch.path().join("wrapper.omg"), wrapper_mod).unwrap();
    let main_path = scratch.path().join("main.omg");
    std::fs::write(&main_path, main_mod).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verify", main_path.to_str().unwrap()])
        .output()
        .unwrap();
    let report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        out.status.success(),
        "30675 multi-module positive suite failed:\n{report}"
    );

    // Negative twin: false equation through the elaborated recursive alias rejects.
    let bad_proof_path = scratch.path().join("bad_proof.omg");
    let bad_proof = main_mod.replace(
        "ensures |proof|::Identity::<|nat|::Nat>(add_alias(value, |nat|::Nat::Zero), value)",
        "ensures |proof|::Identity::<|nat|::Nat>(add_alias(value, |nat|::Nat::Zero), |nat|::Nat::Zero)",
    );
    std::fs::write(&bad_proof_path, bad_proof).unwrap();
    let bad_out = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verify", bad_proof_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        bad_out.status.code(),
        Some(1),
        "false equation on elaborated recursive alias must reject"
    );

    // Negative twin: executable machine calling a mathematical `let` stays rejected.
    let bad_exec = r#"
use {omega}/language/core/math/nat.omg as nat;

public let step_nat(value: |nat|::Nat): |nat|::Nat = |nat|::Nat::Succ { prev: value };

public machine main() -> |nat|::Nat
    reaches none
{
    step_nat(|nat|::Nat::Zero)
}
"#;
    let (exec_out, exec_report) = invoke(bad_exec, &["--check", "--verify"]);
    assert_eq!(
        exec_out.status.code(),
        Some(1),
        "executable use of mathematical definition must remain rejected:\n{exec_report}"
    );
}

#[test]
fn mixed_theories_compose_across_declaration_and_import_permutations() {
    let dir = TemporaryDirectory::create("mixed-theories-compose", false).unwrap();

    let family_source = |bound: u64| {
        format!(
            r#"public data BoundedList<Length: u64, Total: u64>
    requires ((self in BoundedList::Nil) && (Length == 0 && Total == 0)) || ((self in BoundedList::Cons) && (self.head <= 10 && embed(self.previous) + 1 == embed(Length)
              && embed(self.previous_total) + embed(self.head) == embed(Total)))
{{
    case Nil;
    case Cons(previous: u64, previous_total: u64, head: u64,
              tail [erased]: BoundedList<previous, previous_total>);
}}

machine bounded_list_law<Length: u64, Total: u64>(evidence [erased]: BoundedList<Length, Total>)
terminates by Length
ensures embed(Total) <= {bound} * embed(Length)
{{
    transition evidence {{
        BoundedList::Nil {{ .. }} -> done(),
        BoundedList::Cons {{ previous, previous_total, head, tail, .. }} -> step(previous, previous_total, head, tail)
    }}
    machine done() requires Length == 0 && Total == 0 {{}}
    machine step(previous: u64, previous_total: u64, head: u64, tail [erased]: BoundedList<previous, previous_total>)
    requires head <= 10 && embed(previous) + 1 == embed(Length)
             && embed(previous_total) + embed(head) == embed(Total)
    {{
        bounded_list_law::<previous, previous_total>(tail);
    }}
}}

machine bounded<Length: u64, Total: u64>(
    evidence [erased]: BoundedList<Length, Total>
) -> u64
    requires Length <= 8
{{
    bounded_list_law::<Length, Total>(evidence);
    80u64 - Total
}}

public machine room() -> u64 {{
    let nil [erased]: BoundedList<0, 0> = BoundedList::Nil;
    let one [erased]: BoundedList<1, 7> = BoundedList::Cons {{
        previous: 0,
        previous_total: 0,
        head: 7,
        tail: nil,
    }};
    bounded::<1, 7>(one)
}}
"#
        )
    };

    const PAIR_AND_QUOTIENT_A: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    tag: |nat|::Nat;
    aux: |nat|::Nat;
}

public let same_tag(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.tag, right.tag)>>;

public SameTag satisfies |relation|::MereEquivalence<Pair, same_tag> {
    machine reflexive(value: Pair) {}
    machine symmetric(left: Pair, right: Pair) {}
    machine transitive(left: Pair, middle: Pair, right: Pair) {}
    machine proofs_agree(left: Pair, right: Pair) {}
}

public data Tagged = Pair % same_tag
    requires same_tag satisfies |relation|::MereEquivalence<Pair, same_tag> as SameTag;

public let tagged_sound(left: Pair, right: Pair, rel: same_tag(left, right)):
    |proof|::Identity::<Tagged>(left as Tagged, right as Tagged) =
    Quotient::sound::<Tagged>(left, right, rel);

public let tagged_effective(
    left: Pair,
    right: Pair,
    same: |proof|::Identity::<Tagged>(left as Tagged, right as Tagged)
): same_tag(left, right) =
    Quotient::effective::<Tagged>(left, right, same);
"#;

    const QUOTIENT_B: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/math/nat.omg as nat;
use quotient_a.omg as qa;

public let same_aux(left: |qa|::Pair, right: |qa|::Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.aux, right.aux)>>;

public SameAux satisfies |relation|::MereEquivalence<|qa|::Pair, same_aux> {
    machine reflexive(value: |qa|::Pair) {}
    machine symmetric(left: |qa|::Pair, right: |qa|::Pair) {}
    machine transitive(left: |qa|::Pair, middle: |qa|::Pair, right: |qa|::Pair) {}
    machine proofs_agree(left: |qa|::Pair, right: |qa|::Pair) {}
}

public data MirrorTagged = |qa|::Pair % same_aux
    requires same_aux satisfies |relation|::MereEquivalence<|qa|::Pair, same_aux> as SameAux;

public let mirror_sound(left: |qa|::Pair, right: |qa|::Pair, rel: same_aux(left, right)):
    |proof|::Identity::<MirrorTagged>(left as MirrorTagged, right as MirrorTagged) =
    Quotient::sound::<MirrorTagged>(left, right, rel);

public let mirror_effective(
    left: |qa|::Pair,
    right: |qa|::Pair,
    same: |proof|::Identity::<MirrorTagged>(left as MirrorTagged, right as MirrorTagged)
): same_aux(left, right) =
    Quotient::effective::<MirrorTagged>(left, right, same);
"#;

    const ENVELOPE_AND_MAIN: &str = r#"
public data Envelope {
    case Zero;
    case Succ(pred: Envelope);
}

public machine envelope_refl(value: Envelope)
    ensures |proof|::Identity::<Envelope>(value, value)
{}

public machine main() {
    let _room: u64 = |fam|::room();
}
"#;

    let run_permutation = |label: &str, imports: &str, body: &str, bound: u64| {
        let sub = dir.path().join(label);
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(sub.join("family_mod.omg"), family_source(bound)).unwrap();
        std::fs::write(sub.join("quotient_a.omg"), PAIR_AND_QUOTIENT_A).unwrap();
        std::fs::write(sub.join("quotient_b.omg"), QUOTIENT_B).unwrap();
        let main_src = format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;\n\
             use {{omega}}/language/core/math/nat.omg as nat;\n\
             {imports}\n\
             {body}\n\
             {ENVELOPE_AND_MAIN}"
        );
        std::fs::write(sub.join("main.omg"), main_src).unwrap();
        let artifact = sub.join("out.psi");
        let artifact_str = artifact.to_str().unwrap();
        let (output, report) =
            project::run_combined(&sub, &["--emit-psi", artifact_str, "main.omg"]);
        (output, report, artifact)
    };

    let common_body = r#"
public let rep_independent(rep: |qa|::Pair): |proof|::Identity::<|nat|::Nat>(rep.tag, rep.tag) =
    |proof|::reflexivity::<|nat|::Nat>(rep.tag);

public let use_both_sound(
    left: |qa|::Pair,
    right: |qa|::Pair,
    rel_a: |qa|::same_tag(left, right),
    rel_b: |qb|::same_aux(left, right)
): |proof|::Identity::<|qb|::MirrorTagged>(left as |qb|::MirrorTagged, right as |qb|::MirrorTagged) =
    |qb|::mirror_sound(left, right, rel_b);

public let use_effective_a(
    left: |qa|::Pair,
    right: |qa|::Pair,
    same: |proof|::Identity::<|qa|::Tagged>(left as |qa|::Tagged, right as |qa|::Tagged)
): |qa|::same_tag(left, right) =
    |qa|::tagged_effective(left, right, same);
"#;

    let reversed_body = r#"
public let use_effective_a(
    left: |qa|::Pair,
    right: |qa|::Pair,
    same: |proof|::Identity::<|qa|::Tagged>(left as |qa|::Tagged, right as |qa|::Tagged)
): |qa|::same_tag(left, right) =
    |qa|::tagged_effective(left, right, same);

public let use_both_sound(
    left: |qa|::Pair,
    right: |qa|::Pair,
    rel_a: |qa|::same_tag(left, right),
    rel_b: |qb|::same_aux(left, right)
): |proof|::Identity::<|qb|::MirrorTagged>(left as |qb|::MirrorTagged, right as |qb|::MirrorTagged) =
    |qb|::mirror_sound(left, right, rel_b);

public let rep_independent(rep: |qa|::Pair): |proof|::Identity::<|nat|::Nat>(rep.tag, rep.tag) =
    |proof|::reflexivity::<|nat|::Nat>(rep.tag);
"#;

    let permutations = [
        (
            "perm_family_first",
            "use family_mod.omg as fam;\nuse quotient_a.omg as qa;\nuse quotient_b.omg as qb;",
            common_body,
        ),
        (
            "perm_quotients_first",
            "use quotient_b.omg as qb;\nuse quotient_a.omg as qa;\nuse family_mod.omg as fam;",
            common_body,
        ),
        (
            "perm_interleaved_reversed",
            "use quotient_a.omg as qa;\nuse family_mod.omg as fam;\nuse quotient_b.omg as qb;",
            reversed_body,
        ),
    ];

    // Normalized assumption roles relative to `scheme.is_set` so we compare
    // exact semantic assumption sets across every permutation.
    let mut baseline_roles: Option<(Vec<u32>, Vec<u32>, Vec<u32>)> = None;

    for (label, imports, body) in permutations {
        let (output, report, artifact) = run_permutation(label, imports, body, 10);
        assert_eq!(output.status.code(), Some(0), "{label}: {report}");

        let bytes = std::fs::read(&artifact).expect("saved psi artifact");
        let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .expect("saved psi decodes");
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
        let mut decoded = terminal_codec::decode_mathematical_proof_evidence(&carrier.carrier_key)
            .expect("saved mathematical evidence decodes");
        let mut budget = mathematical_kernel::Budget::new(
            mathematical_kernel::DEFAULT_CONVERSION_STEPS
                .saturating_mul(decoded.proof_evidence.signature.len() as u32 + 1),
        );
        let signature = mathematical_kernel::check_signature(
            &mut decoded.arena,
            &decoded.proof_evidence.signature,
            &mut budget,
        )
        .expect("mixed-theory signature re-checks cleanly in kernel");

        let scheme = mathematical_kernel::QuotientScheme::locate(
            &mut decoded.arena,
            signature.declarations(),
        )
        .expect("relocated quotient scheme located in mixed-theory signature");
        assert!(
            scheme.is_set > 0,
            "{label}: integer theory / indexed family preceded quotient scheme, so quotient scheme must be relocated past slot 0 (got base {})",
            scheme.is_set
        );

        // Classify every non-scheme definition by its normalized assumption roles.
        let mut found_independent = false;
        let mut found_sound_roles: Option<Vec<u32>> = None;
        let mut found_effective_roles: Option<Vec<u32>> = None;
        for (index, decl) in signature.declarations().iter().enumerate() {
            let slot = index as u32;
            if scheme.contains(slot) || decl.body.is_none() {
                continue;
            }
            let closure =
                mathematical_kernel::assumption_closure(&decoded.arena, &signature, &[slot]);
            let quotient_roles: Vec<u32> = closure
                .iter()
                .filter(|&&assumption| scheme.contains(assumption))
                .map(|&assumption| assumption - scheme.is_set)
                .collect();
            if closure.is_empty() {
                found_independent = true;
            } else if quotient_roles == vec![1, 2, 4] {
                found_sound_roles = Some(quotient_roles);
            } else if quotient_roles == vec![1, 2, 5] {
                found_effective_roles = Some(quotient_roles);
            }
        }
        assert!(
            found_independent,
            "{label}: independent representative theorem must have an empty assumption closure (usable when quotient assumptions are disallowed)"
        );
        let sound_roles = found_sound_roles
            .unwrap_or_else(|| panic!("{label}: expected sound theorem with roles [1, 2, 4]"));
        let effective_roles = found_effective_roles
            .unwrap_or_else(|| panic!("{label}: expected effective theorem with roles [1, 2, 5]"));

        // Receiver policy check: disallowing quotient assumptions accepts the
        // independent representative theorem (empty closure) while rejecting
        // both sound and effective quotient laws; disallowing `effective`
        // accepts `sound` while rejecting `effective`.
        let no_quotient_policy: [u32; 0] = [];
        let no_effective_policy = [scheme.quotient, scheme.project, scheme.sound];
        let sound_slots: Vec<u32> = sound_roles.iter().map(|r| scheme.is_set + r).collect();
        let eff_slots: Vec<u32> = effective_roles.iter().map(|r| scheme.is_set + r).collect();
        assert!(!sound_slots.iter().all(|s| no_quotient_policy.contains(s)));
        assert!(!eff_slots.iter().all(|s| no_quotient_policy.contains(s)));
        assert!(sound_slots.iter().all(|s| no_effective_policy.contains(s)));
        assert!(!eff_slots.iter().all(|s| no_effective_policy.contains(s)));

        let roles_tuple = (Vec::new(), sound_roles, effective_roles);
        match &baseline_roles {
            None => baseline_roles = Some(roles_tuple),
            Some(expected) => assert_eq!(
                &roles_tuple, expected,
                "{label}: permuted declaration/import order must produce identical assumption sets"
            ),
        }
    }

    // Negative control 1: indexed integer law is NOT skipped in the mixed-theory compilation
    // (tightening bound from 10 to 9 must fail).
    let (output, report, _) = run_permutation(
        "neg_false_integer_law",
        "use family_mod.omg as fam;\nuse quotient_a.omg as qa;\nuse quotient_b.omg as qb;",
        common_body,
        9,
    );
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_false_integer_law must fail closed: {report}"
    );

    // Negative control 2: mismatched universe level application on a quotient in the mixed module fails.
    let (output, report, _) = run_permutation(
        "neg_mismatched_levels",
        "use {omega}/language/core/proof/quotient.omg as quotient;\nuse family_mod.omg as fam;\nuse quotient_a.omg as qa;\nuse quotient_b.omg as qb;",
        r#"
public let bad_level_app(x: |quotient|::SetQuotient<0, |qa|::Pair, |qa|::same_tag>):
    |quotient|::SetQuotient<0, |qa|::Pair, |qa|::same_tag> = x;
"#,
        10,
    );
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_mismatched_levels must fail closed: {report}"
    );
}

#[test]
fn quotient_relation_preservation_aliases_boxed_squash_and_level_substitution() {
    const BASE_CARRIER: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;

public data Rep {
    case Zero;
    case Next(pred: Rep);
}

public machine sign(value: Rep) -> Rep {
    transition value {
        Rep::Zero -> Rep::Zero,
        Rep::Next { pred as _ } -> Rep::Next { pred: Rep::Zero }
    }
}

public let same_sign(a: Rep, b: Rep): |proof|::Type<0> =
    |proof|::Identity::<Rep>(sign(a), sign(b));

public SameSign satisfies |relation|::MereEquivalence<Rep, same_sign> {
    machine reflexive(value: Rep)
        ensures same_sign(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires same_sign(a, b)
        ensures same_sign(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires same_sign(a, b), same_sign(b, c)
        ensures same_sign(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(same_sign(a, b))
    {}
}

public data SignQ = Rep % same_sign
    requires same_sign satisfies |relation|::MereEquivalence<Rep, same_sign> as SameSign;

// Transparent alias relation.
public let same_sign_alias(a: Rep, b: Rep): |proof|::Type<0> = same_sign(a, b);

public SameSignAlias satisfies |relation|::MereEquivalence<Rep, same_sign_alias> {
    machine reflexive(value: Rep)
        ensures same_sign_alias(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires same_sign_alias(a, b)
        ensures same_sign_alias(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires same_sign_alias(a, b), same_sign_alias(b, c)
        ensures same_sign_alias(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(same_sign_alias(a, b))
    {}
}

public data SignAliasQ = Rep % same_sign_alias
    requires same_sign_alias satisfies |relation|::MereEquivalence<Rep, same_sign_alias> as SameSignAlias;

// Boxed squashed relation (same shape as `Real.converges`).
public let boxed_same_sign(a: Rep, b: Rep): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<same_sign(a, b)>>;

public BoxedSameSign satisfies |relation|::MereEquivalence<Rep, boxed_same_sign> {
    machine reflexive(value: Rep)
        ensures boxed_same_sign(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires boxed_same_sign(a, b)
        ensures boxed_same_sign(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires boxed_same_sign(a, b), boxed_same_sign(b, c)
        ensures boxed_same_sign(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(boxed_same_sign(a, b))
    {}
}

public data BoxedSignQ = Rep % boxed_same_sign
    requires boxed_same_sign satisfies |relation|::MereEquivalence<Rep, boxed_same_sign> as BoxedSameSign;

// Higher-universe level-polymorphic boxed squashed relation instantiated at level 0 -> Type<1>.
public let sign_math(value: Rep): Rep =
    match value {
        Rep::Zero -> Rep::Zero,
        Rep::Next { pred as _ } -> Rep::Next { pred: Rep::Zero }
    };

public let higher_sign<u: |proof|::Level>(a: Rep, b: Rep): |proof|::Type<u + 1> =
    (witness: |proof|::Type<u>) -> |proof|::Identity::<Rep>(sign_math(a), sign_math(b));

public let boxed_higher_sign<u: |proof|::Level>(a: Rep, b: Rep): |proof|::Type<u + 1> =
    |proof|::Box::<|proof|::Squash::<higher_sign::<u>(a, b)>>;

public BoxedHigherSign satisfies |relation|::MereEquivalence<Rep, boxed_higher_sign<0>> {
    machine reflexive(value: Rep)
        ensures boxed_higher_sign::<0>(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires boxed_higher_sign::<0>(a, b)
        ensures boxed_higher_sign::<0>(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires boxed_higher_sign::<0>(a, b), boxed_higher_sign::<0>(b, c)
        ensures boxed_higher_sign::<0>(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(boxed_higher_sign::<0>(a, b))
    {}
}

public data LevelSignQ = Rep % boxed_higher_sign<0>
    requires boxed_higher_sign<0> satisfies |relation|::MereEquivalence<Rep, boxed_higher_sign<0>> as BoxedHigherSign;
"#;

    let positive = format!(
        r#"{BASE_CARRIER}
// Two unequal representatives (`Next(Zero)` vs `Next(Next(Zero))`) share one class
// across direct, transparent-alias, boxed-squashed, and higher-universe quotients.
public machine one_and_two_same_sign()
    ensures |proof|::Identity::<SignQ>(Rep::Next {{ pred: Rep::Zero }} as SignQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as SignQ)
{{}}

public machine one_and_two_same_alias()
    ensures |proof|::Identity::<SignAliasQ>(Rep::Next {{ pred: Rep::Zero }} as SignAliasQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as SignAliasQ)
{{}}

public machine one_and_two_same_boxed()
    ensures |proof|::Identity::<BoxedSignQ>(Rep::Next {{ pred: Rep::Zero }} as BoxedSignQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as BoxedSignQ)
{{}}

public machine one_and_two_same_level()
    ensures |proof|::Identity::<LevelSignQ>(Rep::Next {{ pred: Rep::Zero }} as LevelSignQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as LevelSignQ)
{{}}
"#
    );

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&positive, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Negative 1: Distinct classes (`Zero` vs `Next(Zero)`) are refused.
    let neg_distinct_class = format!(
        r#"{BASE_CARRIER}
public machine zero_and_one_not_same_sign()
    ensures |proof|::Identity::<SignQ>(Rep::Zero as SignQ, Rep::Next {{ pred: Rep::Zero }} as SignQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_distinct_class, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_distinct_class must fail closed: {report}"
    );

    // Negative 2: Unsupported relation body fails closed instead of falling back to `Identity(a, b)`.
    let neg_unsupported_body = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;

public data Rep {
    case Zero;
    case Next(pred: Rep);
}

public let empty_rel(a: Rep, b: Rep): |proof|::Type<0> = |proof|::Empty;

public BadRel satisfies |relation|::MereEquivalence<Rep, empty_rel> {
    machine reflexive(value: Rep)
        ensures empty_rel(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires empty_rel(a, b)
        ensures empty_rel(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires empty_rel(a, b), empty_rel(b, c)
        ensures empty_rel(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(empty_rel(a, b))
    {}
}

public data BadQ = Rep % empty_rel
    requires empty_rel satisfies |relation|::MereEquivalence<Rep, empty_rel> as BadRel;

public machine refl_bad(a: Rep)
    ensures |proof|::Identity::<BadQ>(a as BadQ, a as BadQ)
{}
"#;
    let (output, report) = invoke(neg_unsupported_body, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_unsupported_body must fail closed without falling back to Identity: {report}"
    );

    // Negative 3: Non-level argument in relation level substitution is refused.
    let neg_non_level_arg = format!(
        r#"{BASE_CARRIER}
public data BadNonLevelQ = Rep % boxed_higher_sign<Rep>
    requires boxed_higher_sign<0> satisfies |relation|::MereEquivalence<Rep, boxed_higher_sign<0>> as BoxedHigherSign;

public machine use_bad_non_level(a: Rep)
    ensures |proof|::Identity::<BadNonLevelQ>(a as BadNonLevelQ, a as BadNonLevelQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_non_level_arg, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_non_level_arg must fail closed: {report}"
    );

    // Negative 4: Wrong level arity on quotient relation is refused.
    let neg_wrong_level_arity = format!(
        r#"{BASE_CARRIER}
public data BadArityQ = Rep % boxed_higher_sign<0, 1>
    requires boxed_higher_sign<0> satisfies |relation|::MereEquivalence<Rep, boxed_higher_sign<0>> as BoxedHigherSign;

public machine use_bad_arity(a: Rep)
    ensures |proof|::Identity::<BadArityQ>(a as BadArityQ, a as BadArityQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_wrong_level_arity, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_wrong_level_arity must fail closed: {report}"
    );

    // Negative 5: Mismatched level substitution between quotient (`<1>`) and conformance (`<0>`) is refused.
    let neg_mismatched_level = format!(
        r#"{BASE_CARRIER}
public data MismatchedLevelQ = Rep % boxed_higher_sign<1>
    requires boxed_higher_sign<0> satisfies |relation|::MereEquivalence<Rep, boxed_higher_sign<0>> as BoxedHigherSign;

public machine use_mismatched_level(a: Rep)
    ensures |proof|::Identity::<MismatchedLevelQ>(a as MismatchedLevelQ, a as MismatchedLevelQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_mismatched_level, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_mismatched_level must fail closed: {report}"
    );
}

#[test]
fn two_quotients_same_carrier_different_relations_and_crossed_evidence_refusal() {
    const TWO_QUOTIENTS_BASE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;

public data Rep {
    case Zero;
    case Next(pred: Rep);
}

public machine sign(value: Rep) -> Rep {
    transition value {
        Rep::Zero -> Rep::Zero,
        Rep::Next { pred as _ } -> Rep::Next { pred: Rep::Zero }
    }
}

public machine parity_step(value: Rep) -> Rep {
    transition value {
        Rep::Zero -> Rep::Next { pred: Rep::Zero },
        Rep::Next { pred as _ } -> Rep::Zero
    }
}

public machine parity(value: Rep) -> Rep {
    transition value {
        Rep::Zero -> Rep::Zero,
        Rep::Next { pred } -> parity_step(pred)
    }
}

public let same_sign(a: Rep, b: Rep): |proof|::Type<0> =
    |proof|::Identity::<Rep>(sign(a), sign(b));

public let same_parity(a: Rep, b: Rep): |proof|::Type<0> =
    |proof|::Identity::<Rep>(parity(a), parity(b));

public SameSign satisfies |relation|::MereEquivalence<Rep, same_sign> {
    machine reflexive(value: Rep)
        ensures same_sign(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires same_sign(a, b)
        ensures same_sign(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires same_sign(a, b), same_sign(b, c)
        ensures same_sign(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(same_sign(a, b))
    {}
}

public SameParity satisfies |relation|::MereEquivalence<Rep, same_parity> {
    machine reflexive(value: Rep)
        ensures same_parity(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires same_parity(a, b)
        ensures same_parity(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires same_parity(a, b), same_parity(b, c)
        ensures same_parity(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(same_parity(a, b))
    {}
}

public data SignQ = Rep % same_sign
    requires same_sign satisfies |relation|::MereEquivalence<Rep, same_sign> as SameSign;

public data ParityQ = Rep % same_parity
    requires same_parity satisfies |relation|::MereEquivalence<Rep, same_parity> as SameParity;
"#;

    // Positive: Both quotients over the same carrier `Rep` with same-named law members
    // (`reflexive`, `symmetric`, `transitive`, `proofs_agree`) keep their own relations.
    let positive = format!(
        r#"{TWO_QUOTIENTS_BASE}
public machine sign_identifies_one_and_two()
    ensures |proof|::Identity::<SignQ>(Rep::Next {{ pred: Rep::Zero }} as SignQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as SignQ)
{{}}

public machine parity_identifies_zero_and_two()
    ensures |proof|::Identity::<ParityQ>(Rep::Zero as ParityQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as ParityQ)
{{}}
"#
    );
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&positive, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Negative 1: SignQ must NOT identify `Zero` and `Next(Next(Zero))` (which only ParityQ identifies).
    let neg_sign_wrong_class = format!(
        r#"{TWO_QUOTIENTS_BASE}
public machine sign_does_not_identify_zero_and_two()
    ensures |proof|::Identity::<SignQ>(Rep::Zero as SignQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as SignQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_sign_wrong_class, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_sign_wrong_class must fail: {report}"
    );

    // Negative 2: ParityQ must NOT identify `Next(Zero)` and `Next(Next(Zero))` (which only SignQ identifies).
    let neg_parity_wrong_class = format!(
        r#"{TWO_QUOTIENTS_BASE}
public machine parity_does_not_identify_one_and_two()
    ensures |proof|::Identity::<ParityQ>(Rep::Next {{ pred: Rep::Zero }} as ParityQ, Rep::Next {{ pred: Rep::Next {{ pred: Rep::Zero }} }} as ParityQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_parity_wrong_class, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_parity_wrong_class must fail: {report}"
    );

    // Negative 3: Crossed evidence (selecting `SameSign` for `same_parity` quotient) is refused.
    let neg_crossed_evidence = positive.replace(
        "requires same_parity satisfies |relation|::MereEquivalence<Rep, same_parity> as SameParity;",
        "requires same_parity satisfies |relation|::MereEquivalence<Rep, same_parity> as SameSign;",
    );
    let (output, report) = invoke(&neg_crossed_evidence, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_crossed_evidence must fail: {report}"
    );

    // Negative 4: Broken `SameParity::symmetric` (same name as `SameSign::symmetric`) is refused,
    // proving the second quotient never selects `SameSign`'s law by member spelling.
    let neg_broken_second_law = positive.replace(
        "    machine symmetric(a: Rep, b: Rep)\n        requires same_parity(a, b)\n        ensures same_parity(b, a)",
        "    machine symmetric(a: Rep, b: Rep)\n        requires same_parity(a, b)\n        ensures same_parity(a, a)",
    );
    let (output, report) = invoke(&neg_broken_second_law, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_broken_second_law must fail without reusing SameSign::symmetric: {report}"
    );
}

#[test]
fn quotient_lifts_unary_binary_adapted_point_equations_and_refusals() {
    const LIFTS_BASE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;

public data Rep {
    case Zero;
    case Next(pred: Rep);
}

public machine sign(value: Rep) -> Rep {
    transition value {
        Rep::Zero -> Rep::Zero,
        Rep::Next { pred as _ } -> Rep::Next { pred: Rep::Zero }
    }
}

public machine flip_bit(value: Rep) -> Rep {
    transition value {
        Rep::Zero -> Rep::Next { pred: Rep::Zero },
        Rep::Next { pred as _ } -> Rep::Zero
    }
}

public machine flip_rep(value: Rep) -> Rep {
    let s: Rep = sign(value);
    flip_bit(s)
}

public machine join_bits(left: Rep, right: Rep) -> Rep {
    transition left {
        Rep::Zero -> right,
        Rep::Next { pred as _ } -> Rep::Next { pred: Rep::Zero }
    }
}

public machine join_rep(left: Rep, right: Rep) -> Rep {
    let sl: Rep = sign(left);
    let sr: Rep = sign(right);
    join_bits(sl, sr)
}

public machine bump(value: Rep) -> Rep {
    Rep::Next { pred: value }
}

public let same_sign(a: Rep, b: Rep): |proof|::Type<0> =
    |proof|::Identity::<Rep>(sign(a), sign(b));

public SameSign satisfies |relation|::MereEquivalence<Rep, same_sign> {
    machine reflexive(value: Rep)
        ensures same_sign(value, value)
    {}

    machine symmetric(a: Rep, b: Rep)
        requires same_sign(a, b)
        ensures same_sign(b, a)
    {}

    machine transitive(a: Rep, b: Rep, c: Rep)
        requires same_sign(a, b), same_sign(b, c)
        ensures same_sign(a, c)
    {}

    machine proofs_agree(a: Rep, b: Rep)
        ensures |relation|::IsMere(same_sign(a, b))
    {}
}

public data SignQ = Rep % same_sign
    requires same_sign satisfies |relation|::MereEquivalence<Rep, same_sign> as SameSign;

// Unary class-returning lift.
public machine flip_respects(a: Rep, b: Rep)
    requires same_sign(a, b)
    ensures same_sign(flip_rep(a), flip_rep(b))
{}

public machine flip_class(q: SignQ) -> SignQ {
    Quotient::lift::<flip_rep, flip_respects>(q)
}

// Unary set-returning lift (`Quotient::define`).
public machine sign_respects(a: Rep, b: Rep)
    requires same_sign(a, b)
    ensures |proof|::Identity::<Rep>(sign(a), sign(b))
{}

public machine observe_sign(q: SignQ) -> Rep {
    Quotient::define::<sign, sign_respects>(q)
}

// Binary class-returning lift.
public machine join_respects(l1: Rep, l2: Rep, r1: Rep, r2: Rep)
    requires same_sign(l1, l2), same_sign(r1, r2)
    ensures same_sign(join_rep(l1, r1), join_rep(l2, r2))
{}

public machine join_class(left: SignQ, right: SignQ) -> SignQ {
    Quotient::lift::<join_rep, join_respects>(left, right)
}

// Adapted lift 1: quotient formal + adapted plain carrier expression `bump(extra)`.
public machine join_adapted_respects(l1: Rep, l2: Rep, extra: Rep)
    requires same_sign(l1, l2)
    ensures same_sign(join_rep(l1, extra), join_rep(l2, extra))
{}

public machine join_with_bumped(left: SignQ, extra: Rep) -> SignQ {
    Quotient::lift::<join_rep, join_adapted_respects>(left, bump(extra))
}

// Adapted lift 2: quotient formal + constant constructor argument `Rep::Zero`.
public machine join_with_zero(left: SignQ) -> SignQ {
    Quotient::lift::<join_rep, join_adapted_respects>(left, Rep::Zero)
}
"#;

    let positive = format!(
        r#"{LIFTS_BASE}
public machine flip_point_equation(a: Rep)
    ensures |proof|::Identity::<SignQ>(flip_class(a as SignQ), flip_rep(a) as SignQ)
{{}}

public machine observe_point_equation(a: Rep)
    ensures |proof|::Identity::<Rep>(observe_sign(a as SignQ), sign(a))
{{}}

public machine join_point_equation(a: Rep, b: Rep)
    ensures |proof|::Identity::<SignQ>(join_class(a as SignQ, b as SignQ), join_rep(a, b) as SignQ)
{{}}

public machine adapted_point_equation(a: Rep, extra: Rep)
    ensures |proof|::Identity::<SignQ>(join_with_bumped(a as SignQ, extra), join_rep(a, bump(extra)) as SignQ)
{{}}

public machine adapted_const_point_equation(a: Rep)
    ensures |proof|::Identity::<SignQ>(join_with_zero(a as SignQ), join_rep(a, Rep::Zero) as SignQ)
{{}}
"#
    );

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&positive, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Negative 1: Finer relation (`Identity::<Rep>` instead of `same_sign`) in respects is refused.
    let neg_finer_relation = positive.replace(
        "public machine flip_respects(a: Rep, b: Rep)\n    requires same_sign(a, b)",
        "public machine flip_respects(a: Rep, b: Rep)\n    requires |proof|::Identity::<Rep>(a, b)",
    );
    let (output, report) = invoke(&neg_finer_relation, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_finer_relation must fail closed: {report}"
    );

    // Negative 2: Extra premise not required by `flip_rep` is refused.
    let neg_extra_premise = positive.replace(
        "public machine flip_respects(a: Rep, b: Rep)\n    requires same_sign(a, b)",
        "public machine flip_respects(a: Rep, b: Rep)\n    requires same_sign(a, b), |proof|::Identity::<Rep>(a, Rep::Zero)",
    );
    let (output, report) = invoke(&neg_extra_premise, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_extra_premise must fail closed: {report}"
    );

    // Negative 3: Wrong argument mapping in binary respects (`join_rep(l1, l1)` vs `join_rep(l2, l2)`) is refused.
    let neg_wrong_arg_mapping = positive.replace(
        "ensures same_sign(join_rep(l1, r1), join_rep(l2, r2))",
        "ensures same_sign(join_rep(l1, l1), join_rep(l2, l2))",
    );
    let (output, report) = invoke(&neg_wrong_arg_mapping, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_wrong_arg_mapping must fail closed: {report}"
    );

    // Negative 4: Point equation naming the wrong operation (`sign(a)` instead of `flip_rep(a)`) is refused.
    let neg_wrong_point_op = format!(
        r#"{LIFTS_BASE}
public machine wrong_point_equation(a: Rep)
    ensures |proof|::Identity::<SignQ>(flip_class(a as SignQ), sign(a) as SignQ)
{{}}
"#
    );
    let (output, report) = invoke(&neg_wrong_point_op, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "neg_wrong_point_op must fail closed: {report}"
    );
}

#[test]
fn quotient_induct_soundness_representative_verification_and_filename_order() {
    // 1. Positive + negative twins for bodyful representative theorems,
    //    0-arg transparent record constructors, and nested lifted associativity
    //    (exercising `Definition::KernelEncoding` in Stage 06 Pass 1).
    const PAIR_QUOTIENT_BASE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/proof/relation.omg as relation;
use {omega}/language/core/math/nat.omg as nat;

public data Pair {
    first: |nat|::Nat;
    second: |nat|::Nat;
}

public let same_first(left: Pair, right: Pair): |proof|::Type<0> =
    |proof|::Box::<|proof|::Squash::<|proof|::Identity::<|nat|::Nat>(left.first, right.first)>>;

public SameFirst satisfies |relation|::MereEquivalence<Pair, same_first> {
    machine reflexive(value: Pair) {}
    machine symmetric(left: Pair, right: Pair) {}
    machine transitive(left: Pair, middle: Pair, right: Pair) {}
    machine proofs_agree(left: Pair, right: Pair) {}
}

public data QPair = Pair % same_first
    requires same_first satisfies |relation|::MereEquivalence<Pair, same_first> as SameFirst;

public machine pair_zero() -> Pair {
    (Pair { first: |nat|::Nat::Zero, second: |nat|::Nat::Zero })
}

public machine qpair_zero() -> QPair {
    pair_zero() as QPair
}

public machine pair_add(left: Pair, right: Pair) -> Pair {
    (Pair { first: |nat|::add(left.first, right.first), second: |nat|::Nat::Zero })
}

machine pair_add_respects(
    left_a: Pair,
    left_b: Pair,
    right_a: Pair,
    right_b: Pair
)
    requires
        |proof|::Identity::<|nat|::Nat>(left_a.first, left_b.first),
        |proof|::Identity::<|nat|::Nat>(right_a.first, right_b.first)
    ensures |proof|::Identity::<|nat|::Nat>(pair_add(left_a, right_a).first, pair_add(left_b, right_b).first)
{}

public machine qpair_add(left: QPair, right: QPair) -> QPair {
    Quotient::define::<pair_add, pair_add_respects>(left, right)
}
"#;

    let valid_laws = format!(
        r#"{PAIR_QUOTIENT_BASE}
machine qpair_add_zero_right_rep(value: Pair)
    ensures |proof|::Identity::<QPair>(pair_add(value, pair_zero()) as QPair, value as QPair)
{{
    |nat|::add_zero_right(value.first);
}}

public machine qpair_add_zero_right(value: QPair)
    ensures |proof|::Identity::<QPair>(qpair_add(value, qpair_zero()), value)
{{
    Quotient::induct::<qpair_add_zero_right_rep>(value);
}}

machine qpair_add_assoc_rep(left: Pair, middle: Pair, right: Pair)
    ensures |proof|::Identity::<QPair>(
        pair_add(pair_add(left, middle), right) as QPair,
        pair_add(left, pair_add(middle, right)) as QPair
    )
{{
    |nat|::add_assoc(left.first, middle.first, right.first);
}}

public machine qpair_add_assoc(left: QPair, middle: QPair, right: QPair)
    ensures |proof|::Identity::<QPair>(
        qpair_add(qpair_add(left, middle), right),
        qpair_add(left, qpair_add(middle, right))
    )
{{
    Quotient::induct::<qpair_add_assoc_rep>(left, middle, right);
}}
"#
    );
    let (output, report) = invoke(&valid_laws, &["--check", "--verify"]);
    assert!(output.status.success(), "valid_laws: {report}");

    // Negative twin A: bogus non-empty representative body must NOT be assumed.
    let bogus_nonempty_rep = format!(
        r#"{PAIR_QUOTIENT_BASE}
machine bogus_rep(left: Pair, right: Pair)
    ensures |proof|::Identity::<QPair>(left as QPair, right as QPair)
{{
    let _unused: Pair = left;
}}

public machine bogus_all_equal(left: QPair, right: QPair)
    ensures |proof|::Identity::<QPair>(left, right)
{{
    Quotient::induct::<bogus_rep>(left, right);
}}
"#
    );
    let (output, report) = invoke(&bogus_nonempty_rep, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "bogus_nonempty_rep must fail closed: {report}"
    );

    // Negative twin B: dropping the required citation from a bodyful
    // representative theorem must fail closed.
    let dropped_citation = valid_laws.replacen("    |nat|::add_zero_right(value.first);\n", "", 1);
    let (output, report) = invoke(&dropped_citation, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "dropped_citation must fail closed: {report}"
    );

    // Negative twin C: bogus non-empty representative body on `core/math/real.omg`
    // and standalone unproved `Identity<Real>` law must both fail closed.
    const BOGUS_REAL_REP: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

machine bogus_real_rep(left: |real|::Regular, right: |real|::Regular)
    ensures |proof|::Identity::<|real|::Real>(left as |real|::Real, right as |real|::Real)
{
    let _unused: |real|::Regular = left;
}

public machine bogus_real_all_equal(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(left, right)
{
    Quotient::induct::<bogus_real_rep>(left, right);
}
"#;
    let (output, report) = invoke(BOGUS_REAL_REP, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "bogus_real_all_equal must fail closed: {report}"
    );

    const BOGUS_STANDALONE_REAL: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bogus_standalone(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(left, right)
{}
"#;
    let (output, report) = invoke(BOGUS_STANDALONE_REAL, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "bogus_standalone must fail closed: {report}"
    );

    // 2. Filename-order soundness regression: when a root file sorts
    //    alphabetically AFTER an imported user file (`z_main.omg` importing
    //    `a_helper.omg`), quotient laws in `z_main.omg` must still be checked
    //    (never silently erased by `is_quotient_proof_machine && !selected_law`).
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "quotient-filename-order",
        false,
    )
    .unwrap();
    let helper_src = PAIR_QUOTIENT_BASE;
    std::fs::write(scratch.path().join("a_helper.omg"), helper_src).unwrap();

    const VALID_Z_MAIN: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;
use a_helper.omg as helper;

machine z_add_zero_right_rep(value: |helper|::Pair)
    ensures |proof|::Identity::<|helper|::QPair>(
        |helper|::pair_add(value, |helper|::pair_zero()) as |helper|::QPair,
        value as |helper|::QPair
    )
{
    |nat|::add_zero_right(value.first);
}

public machine z_add_zero_right(value: |helper|::QPair)
    ensures |proof|::Identity::<|helper|::QPair>(|helper|::qpair_add(value, |helper|::qpair_zero()), value)
{
    Quotient::induct::<z_add_zero_right_rep>(value);
}
"#;
    const BOGUS_Z_MAIN: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use a_helper.omg as helper;

public machine bogus_collapse(left: |helper|::QPair, right: |helper|::QPair)
    ensures |proof|::Identity::<|helper|::QPair>(left, right)
{}
"#;
    for filename in ["a_main.omg", "z_main.omg"] {
        let valid_path = scratch.path().join(format!("valid_{filename}"));
        std::fs::write(&valid_path, VALID_Z_MAIN).unwrap();
        let (output, report) = project::run_combined(
            scratch.path(),
            &[
                "--check",
                "--verify",
                valid_path.file_name().unwrap().to_str().unwrap(),
            ],
        );
        assert!(
            output.status.success(),
            "valid {filename} must pass: {report}"
        );

        let bogus_path = scratch.path().join(filename);
        std::fs::write(&bogus_path, BOGUS_Z_MAIN).unwrap();
        let (output, report) =
            project::run_combined(scratch.path(), &["--check", "--verify", filename]);
        assert_eq!(
            output.status.code(),
            Some(1),
            "bogus {filename} sorting after a_helper.omg must fail closed: {report}"
        );
    }

    // 3. Record over `|real|::Real` fields (`of_real_im`, `conjugate_im` across
    //    multiple direct laws in one file must reuse lifted `|real|::negate`
    //    and prove definitional field identities without unfolding `exponential`).
    const VALID_REAL_RECORD_LAWS: &str = r#"use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/math/real_exponential.omg as real_exp;
use {omega}/language/core/proof/foundation.omg as proof;

public data ComplexPair {
    re: |real|::Real;
    im: |real|::Real;
}

public machine real_one() -> |real|::Real {
    |real_exp|::exponential(|nat|::Nat::Zero, |nat|::Nat::Succ { prev: |nat|::Nat::Zero })
}

public machine real_zero() -> |real|::Real {
    |real|::subtract(real_one(), real_one())
}

public machine of_real(value: |real|::Real) -> ComplexPair {
    ComplexPair { re: value, im: real_zero() }
}

public machine conjugate(value: ComplexPair) -> ComplexPair {
    ComplexPair { re: value.re, im: |real|::negate(value.im) }
}

public machine of_real_re(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(of_real(value).re, value)
{}

public machine of_real_im(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(of_real(value).im, real_zero())
{}

public machine conjugate_re(value: ComplexPair)
    ensures |proof|::Identity::<|real|::Real>(conjugate(value).re, value.re)
{}

public machine conjugate_im(value: ComplexPair)
    ensures |proof|::Identity::<|real|::Real>(conjugate(value).im, |real|::negate(value.im))
{}
"#;
    let (output, report) = invoke(VALID_REAL_RECORD_LAWS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "valid Real-field record laws must verify: {report}"
    );

    const BAD_REAL_RECORD_LAW: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data ComplexPair {
    re: |real|::Real;
    im: |real|::Real;
}

public machine conjugate(value: ComplexPair) -> ComplexPair {
    ComplexPair { re: value.re, im: |real|::negate(value.im) }
}

public machine bad_conjugate_im(value: ComplexPair)
    ensures |proof|::Identity::<|real|::Real>(conjugate(value).im, value.re)
{}
"#;
    let (output, report) = invoke(BAD_REAL_RECORD_LAW, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "bad_conjugate_im swapping im and re must fail closed: {report}"
    );

    // 4. Direct lifted quotient law with a `requires` premise (`qpair_add(a as QPair, b as QPair) == qpair_zero()`
    //    when `a.first == 0` and `b.first == 0`), plus negative twin without the premise.
    let valid_direct_lifted = format!(
        "{PAIR_QUOTIENT_BASE}\n\
machine zero_sum_first(left: Pair, right: Pair)\n\
    requires |proof|::Identity::<|nat|::Nat>(left.first, |nat|::Nat::Zero),\n\
             |proof|::Identity::<|nat|::Nat>(right.first, |nat|::Nat::Zero)\n\
    ensures |proof|::Identity::<|nat|::Nat>(pair_add(left, right).first, pair_zero().first)\n\
{{\n\
}}\n\
public machine qpair_add_zeros(left: Pair, right: Pair)\n\
    requires |proof|::Identity::<|nat|::Nat>(left.first, |nat|::Nat::Zero),\n\
             |proof|::Identity::<|nat|::Nat>(right.first, |nat|::Nat::Zero)\n\
    ensures |proof|::Identity::<QPair>(qpair_add(left as QPair, right as QPair), qpair_zero())\n\
{{\n\
    zero_sum_first(left, right);\n\
}}\n"
    );
    let (output, report) = invoke(&valid_direct_lifted, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "valid direct lifted quotient law must verify: {report}"
    );

    let bad_direct_lifted = format!(
        "{PAIR_QUOTIENT_BASE}\n\
public machine bad_qpair_add_zeros(left: Pair, right: Pair)\n\
    requires |proof|::Identity::<|nat|::Nat>(left.first, |nat|::Nat::Zero)\n\
    ensures |proof|::Identity::<QPair>(qpair_add(left as QPair, right as QPair), qpair_zero())\n\
{{\n\
}}\n"
    );
    let (output, report) = invoke(&bad_direct_lifted, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "bad_qpair_add_zeros missing right premise must fail closed: {report}"
    );

    // 5. N-ary `let` predicate (`DividesWith` with 3 parameters) in structural law contracts.
    const VALID_TERNARY_PREDICATE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let DividesWith(divisor: |nat|::Nat, quotient: |nat|::Nat, value: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(|nat|::mul(divisor, quotient), value);

public machine divides_self(value: |nat|::Nat)
    ensures DividesWith(value, |nat|::Nat::Succ { prev: |nat|::Nat::Zero }, value)
{
    |nat|::mul_comm(value, |nat|::Nat::Succ { prev: |nat|::Nat::Zero });
    |nat|::add_zero_right(value);
}
"#;
    let (output, report) = invoke(VALID_TERNARY_PREDICATE, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "valid 3-ary let predicate law must verify: {report}"
    );

    const BAD_TERNARY_PREDICATE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let DividesWith(divisor: |nat|::Nat, quotient: |nat|::Nat, value: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(|nat|::mul(divisor, quotient), value);

public machine bad_divides_zero(value: |nat|::Nat)
    ensures DividesWith(|nat|::Nat::Zero, |nat|::Nat::Succ { prev: |nat|::Nat::Zero }, value)
{}
"#;
    let (output, report) = invoke(BAD_TERNARY_PREDICATE, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false 3-ary let predicate law must fail closed: {report}"
    );
}

#[test]
fn generalized_math_match_covers_non_parameter_payloads_and_dependent_fields() {
    // 1. Ordinary and parameterized constructors with non-parameter payloads,
    //    shared declaration identity with proof machines, and strict/relevant motives.
    let parameterized_non_param = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public data TaggedTree {
    case Leaf(tag: |nat|::Nat);
    case Node(left: TaggedTree, right: TaggedTree);
}

public let tree_depth(tree: TaggedTree): |nat|::Nat =
    match tree {
        TaggedTree::Leaf { tag } -> tag,
        TaggedTree::Node { left, right } -> |nat|::Nat::Succ { prev: tree_depth(left) }
    };

public let tree_depth_leaf(tag: |nat|::Nat):
    |proof|::Identity::<|nat|::Nat>(tree_depth(TaggedTree::Leaf { tag: tag }), tag) =
    |proof|::reflexivity::<|nat|::Nat>(tag);

public machine tree_refl(tree: TaggedTree)
    ensures |proof|::Identity::<TaggedTree>(tree, tree)
{}

public data TaggedList<X> {
    case Nil;
    case Cons(tag: |nat|::Nat, head: X, tail: TaggedList<X>);
}

public let first_tag<u: |proof|::Level, X: |proof|::Type<u>>(xs: TaggedList<X>): |nat|::Nat =
    match xs {
        TaggedList::Nil -> |nat|::Nat::Zero,
        TaggedList::Cons { tag, head, tail } -> tag
    };

public let count_tags<u: |proof|::Level, X: |proof|::Type<u>>(xs: TaggedList<X>): |nat|::Nat =
    match xs {
        TaggedList::Nil -> |nat|::Nat::Zero,
        TaggedList::Cons { tag, head, tail } ->
            |nat|::Nat::Succ { prev: count_tags::<u, X>(tail) }
    };

public let tagged_list_strict<u: |proof|::Level, v: |proof|::Level, X: |proof|::Type<u>>(
    P: |nat|::Nat -> |proof|::Strict<v>,
    on_zero: P(|nat|::Nat::Zero),
    on_tag: (t: |nat|::Nat) -> P(t),
    xs: TaggedList<X>
): P(first_tag::<u, X>(xs)) =
    match xs {
        TaggedList::Nil -> on_zero,
        TaggedList::Cons { tag, head, tail } -> on_tag(tag)
    };

// Ordinary runtime sum remains unaffected by mathematical induction and adds no public eliminator.
public data Flag [copy] {
    case Off;
    case On;
}

public machine main() {
    let flag: Flag = Flag::On;
    transition flag {
        Flag::Off -> {},
        Flag::On -> {}
    }
}
"#;

    for flags in [&["--check"][..], &["--check", "--verify"], &["run"][..]] {
        let (output, report) = invoke(parameterized_non_param, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Verify saved Psi shares one inductive declaration identity between proof machines
    // and mathematical definitions, and emits no runtime machine for mathematical `let`s.
    let shared_identity_source = format!(
        "{parameterized_non_param}\npublic machine tree_refl(tree: TaggedTree)\n    ensures |proof|::Identity::<TaggedTree>(tree, tree)\n{{}}\n"
    );
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "generalized-math-match-shared-id",
        false,
    )
    .unwrap();
    let psi_path = scratch.path().join("shared.psi");
    let (output, report) = invoke(
        &shared_identity_source,
        &["--emit-psi", psi_path.to_str().unwrap()],
    );
    assert!(output.status.success(), "emit-psi: {report}");
    let bytes = std::fs::read(&psi_path).expect("emit-psi writes artifact");
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("saved artifact decodes");
    let module = saved.semantic_module();
    let tagged_tree_carriers: Vec<_> = module
        .types
        .mathematical_carriers
        .iter()
        .filter(|carrier| {
            module
                .identities
                .text(carrier.type_identity)
                .is_some_and(|text| text.contains("TaggedTree"))
        })
        .collect();
    assert_eq!(
        tagged_tree_carriers.len(),
        1,
        "proof machine and mathematical `let` must share one TaggedTree mathematical carrier"
    );
    let mut decoded =
        terminal_codec::decode_mathematical_proof_evidence(&tagged_tree_carriers[0].carrier_key)
            .expect("saved mathematical evidence decodes");
    let mut budget =
        mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
    let signature = mathematical_kernel::check_signature(
        &mut decoded.arena,
        &decoded.proof_evidence.signature,
        &mut budget,
    )
    .expect("saved mathematical signature re-checks cleanly in kernel");
    let tagged_tree_inductives = signature
        .declarations()
        .iter()
        .filter(|decl| {
            matches!(
                decl.kind,
                mathematical_kernel::DeclarationKind::Inductive {
                    num_mutual: 1,
                    mutual_index: 0,
                    num_params: 0,
                    num_constructors: 2,
                }
            )
        })
        .count();
    // Only `Nat` (2 constructors) and `TaggedTree` (2 constructors) exist as 0-param 2-ctor inductives.
    assert_eq!(
        tagged_tree_inductives, 2,
        "expected exactly Nat and one shared TaggedTree inductive declaration (no duplicate)"
    );
    let runtime_machine_names: Vec<String> = module
        .machines
        .iter()
        .filter_map(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                .map(str::to_owned)
        })
        .collect();
    for forbidden in [
        "tree_depth",
        "first_tag",
        "count_tags",
        "tagged_list_strict",
    ] {
        assert!(
            !runtime_machine_names
                .iter()
                .any(|name| name.contains(forbidden)),
            "mathematical `let` `{forbidden}` must not emit a runtime machine: {runtime_machine_names:?}"
        );
    }

    // Verify negative control: unjustified recursion on `xs` instead of `tail`.
    let bad_recursion =
        parameterized_non_param.replace("count_tags::<u, X>(tail)", "count_tags::<u, X>(xs)");
    let (output, report) = invoke(&bad_recursion, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "unjustified recursion on parameterized sum must fail closed: {report}"
    );

    // Verify negative control: no public eliminator on ordinary inductive data.
    let bad_public_elim = format!(
        "{parameterized_non_param}\npublic let forged(t: TaggedTree): |nat|::Nat = TaggedTree::eliminate(t);\n"
    );
    let (output, report) = invoke(&bad_public_elim, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "ordinary inductive data must not expose a public eliminator: {report}"
    );

    // 2. Dependent field inside a constructor: `case Pair(value: A, proof: B(value))`
    let dependent_field_source = |sort: &str, pair_arm: &str| {
        format!(
            r#"
use {{omega}}/language/core/proof/foundation.omg as proof;

public data TaggedEvidence<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
> {{
    case Empty;
    case Pair(value: A, proof: B(value));
}}

public let make_pair<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(x: A, px: B(x)): TaggedEvidence<u, v, A, B> =
    TaggedEvidence::Pair {{ value: x, proof: px }};

public let use_evidence<
    u: |proof|::Level,
    v: |proof|::Level,
    w: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    R: TaggedEvidence<u, v, A, B> -> |proof|::{sort}<w>,
    on_empty: R(TaggedEvidence::Empty),
    on_pair: (a: A) -> (p: B(a)) -> R(TaggedEvidence::Pair {{ value: a, proof: p }}),
    item: TaggedEvidence<u, v, A, B>
): R(item) =
    match item {{
        TaggedEvidence::Empty -> on_empty,
        TaggedEvidence::Pair {{ value, proof }} -> {pair_arm}
    }};

public let use_evidence_beta<
    u: |proof|::Level,
    v: |proof|::Level,
    w: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(
    R: TaggedEvidence<u, v, A, B> -> |proof|::Type<w>,
    on_empty: R(TaggedEvidence::Empty),
    on_pair: (a: A) -> (p: B(a)) -> R(TaggedEvidence::Pair {{ value: a, proof: p }}),
    x: A,
    px: B(x)
): |proof|::Identity::<R(TaggedEvidence::Pair {{ value: x, proof: px }})>(
    use_evidence::<u, v, w, A, B>(R, on_empty, on_pair, make_pair::<u, v, A, B>(x, px)),
    on_pair(x, px)
) =
    |proof|::reflexivity::<R(TaggedEvidence::Pair {{ value: x, proof: px }})>(on_pair(x, px));
"#
        )
    };

    for sort in ["Type", "Strict"] {
        let valid = dependent_field_source(sort, "on_pair(value, proof)");
        // Remove Type-only beta lemma when sort is Strict so the Strict motive test checks cleanly.
        let valid = if sort == "Strict" {
            valid
                .split("public let use_evidence_beta")
                .next()
                .unwrap()
                .to_owned()
        } else {
            valid
        };
        for flags in [&["--check"][..], &["--check", "--verify"]] {
            let (output, report) = invoke(&valid, flags);
            assert!(output.status.success(), "{sort} {flags:?}: {report}");
        }
    }

    // Negative: swapped dependent field index at construction (`px: B(y)` paired with `value: x`).
    let bad_dep_ctor = r#"
use {omega}/language/core/proof/foundation.omg as proof;

public data TaggedEvidence<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
> {
    case Empty;
    case Pair(value: A, proof: B(value));
}

public let bad_pair<
    u: |proof|::Level,
    v: |proof|::Level,
    A: |proof|::Type<u>,
    B: A -> |proof|::Type<v>
>(x: A, y: A, py: B(y)): TaggedEvidence<u, v, A, B> =
    TaggedEvidence::Pair { value: x, proof: py };
"#;
    let (output, report) = invoke(bad_dep_ctor, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "swapped dependent constructor field must fail closed: {report}"
    );
}

#[test]
fn generalized_math_match_specializes_indexed_families_and_rejects_bad_indices() {
    let indexed_source = |sort: &str, nil_arm: &str, cons_arm: &str| {
        format!(
            r#"
use {{omega}}/language/core/proof/foundation.omg as proof;
use {{omega}}/language/core/math/nat.omg as nat;

public data Vec<T, n: |nat|::Nat>
    requires ((self in Vec::Nil) && |proof|::Identity::<|nat|::Nat>(n, |nat|::Nat::Zero))
          || ((self in Vec::Cons) && |proof|::Identity::<|nat|::Nat>(n, |nat|::Nat::Succ {{ prev: self.prev }}))
{{
    case Nil;
    case Cons(prev: |nat|::Nat, head: T, tail: Vec<T, prev>);
}}

public let empty_vec<u: |proof|::Level, T: |proof|::Type<u>>(): Vec<T, |nat|::Nat::Zero> =
    Vec::Nil;

public let push_vec<u: |proof|::Level, T: |proof|::Type<u>>(
    k: |nat|::Nat,
    head: T,
    tail: Vec<T, k>
): Vec<T, |nat|::Nat::Succ {{ prev: k }}> =
    Vec::Cons {{ prev: k, head: head, tail: tail }};

public let vec_ind<u: |proof|::Level, v: |proof|::Level, T: |proof|::Type<u>>(
    P: |nat|::Nat -> |proof|::{sort}<v>,
    on_nil: P(|nat|::Nat::Zero),
    on_cons: (k: |nat|::Nat) -> T -> P(k) -> P(|nat|::Nat::Succ {{ prev: k }}),
    n: |nat|::Nat,
    xs: Vec<T, n>
): P(n) =
    match xs {{
        Vec::Nil -> {nil_arm},
        Vec::Cons {{ prev, head, tail }} -> {cons_arm}
    }};
"#
        )
    };

    for sort in ["Type", "Strict"] {
        let valid = indexed_source(
            sort,
            "on_nil",
            "on_cons(prev, head, vec_ind::<u, v, T>(P, on_nil, on_cons, prev, tail))",
        );
        for flags in [&["--check"][..], &["--check", "--verify"]] {
            let (output, report) = invoke(&valid, flags);
            assert!(output.status.success(), "{sort} {flags:?}: {report}");
        }
    }

    // Computation check via `reflexivity` on both `Vec::Nil` and `Vec::Cons`,
    // plus a genuinely dependent motive `Q(n, xs)` specializing both index and constructor value.
    let with_beta = format!(
        r#"{}
public let vec_dep_ind<u: |proof|::Level, v: |proof|::Level, T: |proof|::Type<u>>(
    Q: (k: |nat|::Nat) -> Vec<T, k> -> |proof|::Type<v>,
    on_nil: Q(|nat|::Nat::Zero, Vec::Nil),
    on_cons: (k: |nat|::Nat) -> (h: T) -> (t: Vec<T, k>) -> Q(k, t) -> Q(|nat|::Nat::Succ {{ prev: k }}, Vec::Cons {{ prev: k, head: h, tail: t }}),
    n: |nat|::Nat,
    xs: Vec<T, n>
): Q(n, xs) =
    match xs {{
        Vec::Nil -> on_nil,
        Vec::Cons {{ prev, head, tail }} ->
            on_cons(prev, head, tail, vec_dep_ind::<u, v, T>(Q, on_nil, on_cons, prev, tail))
    }};

public let vec_ind_nil_beta<u: |proof|::Level, v: |proof|::Level, T: |proof|::Type<u>>(
    P: |nat|::Nat -> |proof|::Type<v>,
    on_nil: P(|nat|::Nat::Zero),
    on_cons: (k: |nat|::Nat) -> T -> P(k) -> P(|nat|::Nat::Succ {{ prev: k }})
): |proof|::Identity::<P(|nat|::Nat::Zero)>(
    vec_ind::<u, v, T>(P, on_nil, on_cons, |nat|::Nat::Zero, empty_vec::<u, T>()),
    on_nil
) =
    |proof|::reflexivity::<P(|nat|::Nat::Zero)>(on_nil);

public let vec_ind_cons_beta<u: |proof|::Level, v: |proof|::Level, T: |proof|::Type<u>>(
    P: |nat|::Nat -> |proof|::Type<v>,
    on_nil: P(|nat|::Nat::Zero),
    on_cons: (k: |nat|::Nat) -> T -> P(k) -> P(|nat|::Nat::Succ {{ prev: k }}),
    k: |nat|::Nat,
    head: T,
    tail: Vec<T, k>
): |proof|::Identity::<P(|nat|::Nat::Succ {{ prev: k }})>(
    vec_ind::<u, v, T>(
        P,
        on_nil,
        on_cons,
        |nat|::Nat::Succ {{ prev: k }},
        push_vec::<u, T>(k, head, tail)
    ),
    on_cons(k, head, vec_ind::<u, v, T>(P, on_nil, on_cons, k, tail))
) =
    |proof|::reflexivity::<P(|nat|::Nat::Succ {{ prev: k }})>(
        on_cons(k, head, vec_ind::<u, v, T>(P, on_nil, on_cons, k, tail))
    );
"#,
        indexed_source(
            "Type",
            "on_nil",
            "on_cons(prev, head, vec_ind::<u, v, T>(P, on_nil, on_cons, prev, tail))",
        )
    );
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&with_beta, flags);
        assert!(output.status.success(), "beta {flags:?}: {report}");
    }

    // Negative 1: incorrect constructor output index (`Vec::Nil` claimed at `Succ(k)`).
    let bad_nil_index = format!(
        r#"{}
public let bad_nil<u: |proof|::Level, T: |proof|::Type<u>>(k: |nat|::Nat): Vec<T, |nat|::Nat::Succ {{ prev: k }}> =
    Vec::Nil;
"#,
        indexed_source(
            "Type",
            "on_nil",
            "on_cons(prev, head, vec_ind::<u, v, T>(P, on_nil, on_cons, prev, tail))",
        )
    );
    let (output, report) = invoke(&bad_nil_index, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "Vec::Nil at Succ(k) must fail closed: {report}"
    );

    // Negative 2: incorrect child index at construction (`tail: Vec<T, m>` passed for `prev: k`).
    let bad_child_index = format!(
        r#"{}
public let bad_cons<u: |proof|::Level, T: |proof|::Type<u>>(
    k: |nat|::Nat,
    m: |nat|::Nat,
    head: T,
    tail: Vec<T, m>
): Vec<T, |nat|::Nat::Succ {{ prev: k }}> =
    Vec::Cons {{ prev: k, head: head, tail: tail }};
"#,
        indexed_source(
            "Type",
            "on_nil",
            "on_cons(prev, head, vec_ind::<u, v, T>(P, on_nil, on_cons, prev, tail))",
        )
    );
    let (output, report) = invoke(&bad_child_index, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "Vec::Cons with mismatched child index must fail closed: {report}"
    );

    // Negative 3: recursive call passes wrong index `n` instead of child index `prev`.
    let bad_rec_index = indexed_source(
        "Type",
        "on_nil",
        "on_cons(prev, head, vec_ind::<u, v, T>(P, on_nil, on_cons, n, tail))",
    );
    let (output, report) = invoke(&bad_rec_index, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "recursive call with wrong index must fail closed: {report}"
    );

    // Negative 4: cons arm returns `P(prev)` instead of `P(Succ(prev))`.
    let bad_arm_index = indexed_source(
        "Type",
        "on_nil",
        "vec_ind::<u, v, T>(P, on_nil, on_cons, prev, tail)",
    );
    let (output, report) = invoke(&bad_arm_index, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "cons arm at wrong index must fail closed: {report}"
    );
}

#[test]
fn generalized_math_match_covers_mutual_recursion_and_rejects_negative_and_missing_hypotheses() {
    let mutual_positive = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public data EvenTree {
    case Zero;
    case FromOdd(odd: OddTree);
}

public data OddTree {
    case FromEven(even: EvenTree);
}

// Single-member case analysis over one member of a mutual pair.
public let is_zero_tree(e: EvenTree): bool =
    match e {
        EvenTree::Zero -> true,
        EvenTree::FromOdd { odd } -> false
    };

// Mutually recursive pair returning relevant `Nat`.
public let count_even(e: EvenTree): |nat|::Nat =
    match e {
        EvenTree::Zero -> |nat|::Nat::Zero,
        EvenTree::FromOdd { odd } -> |nat|::Nat::Succ { prev: count_odd(odd) }
    };

public let count_odd(o: OddTree): |nat|::Nat =
    match o {
        OddTree::FromEven { even } -> |nat|::Nat::Succ { prev: count_even(even) }
    };

// Mutual iota computation checks by pure reflexivity.
public let count_even_step(o: OddTree):
    |proof|::Identity::<|nat|::Nat>(
        count_even(EvenTree::FromOdd { odd: o }),
        |nat|::Nat::Succ { prev: count_odd(o) }
    ) =
    |proof|::reflexivity::<|nat|::Nat>(|nat|::Nat::Succ { prev: count_odd(o) });

public let count_odd_step(e: EvenTree):
    |proof|::Identity::<|nat|::Nat>(
        count_odd(OddTree::FromEven { even: e }),
        |nat|::Nat::Succ { prev: count_even(e) }
    ) =
    |proof|::reflexivity::<|nat|::Nat>(|nat|::Nat::Succ { prev: count_even(e) });

// Mutually recursive dependent proof into `Strict<0>`.
public let even_ok(
    P_e: EvenTree -> |proof|::Strict<0>,
    P_o: OddTree -> |proof|::Strict<0>,
    h_zero: P_e(EvenTree::Zero),
    h_from_odd: (o: OddTree) -> P_o(o) -> P_e(EvenTree::FromOdd { odd: o }),
    h_from_even: (e: EvenTree) -> P_e(e) -> P_o(OddTree::FromEven { even: e }),
    e: EvenTree
): P_e(e) =
    match e {
        EvenTree::Zero -> h_zero,
        EvenTree::FromOdd { odd } ->
            h_from_odd(odd, odd_ok(P_e, P_o, h_zero, h_from_odd, h_from_even, odd))
    };

public let odd_ok(
    P_e: EvenTree -> |proof|::Strict<0>,
    P_o: OddTree -> |proof|::Strict<0>,
    h_zero: P_e(EvenTree::Zero),
    h_from_odd: (o: OddTree) -> P_o(o) -> P_e(EvenTree::FromOdd { odd: o }),
    h_from_even: (e: EvenTree) -> P_e(e) -> P_o(OddTree::FromEven { even: e }),
    o: OddTree
): P_o(o) =
    match o {
        OddTree::FromEven { even } ->
            h_from_even(even, even_ok(P_e, P_o, h_zero, h_from_odd, h_from_even, even))
    };

// Proof machine shares the exact same declaration identity for `EvenTree`.
public machine even_tree_refl(e: EvenTree)
    ensures |proof|::Identity::<EvenTree>(e, e)
{}
"#;

    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(mutual_positive, flags);
        assert!(output.status.success(), "{flags:?}: {report}");
    }

    // Negative 1: missing mutual hypothesis (proving `even_ok` without a partner `odd_ok`).
    let missing_mutual_hyp = r#"
use {omega}/language/core/proof/foundation.omg as proof;

public data EvenTree {
    case Zero;
    case FromOdd(odd: OddTree);
}

public data OddTree {
    case FromEven(even: EvenTree);
}

public let even_only(
    P_e: EvenTree -> |proof|::Strict<0>,
    P_o: OddTree -> |proof|::Strict<0>,
    h_zero: P_e(EvenTree::Zero),
    h_from_odd: (o: OddTree) -> P_o(o) -> P_e(EvenTree::FromOdd { odd: o }),
    e: EvenTree
): P_e(e) =
    match e {
        EvenTree::Zero -> h_zero,
        EvenTree::FromOdd { odd } -> h_from_odd(odd, even_only(P_e, P_o, h_zero, h_from_odd, e))
    };
"#;
    let (output, report) = invoke(missing_mutual_hyp, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "missing mutual hypothesis must fail closed: {report}"
    );

    // Negative 2: unjustified mutual recursion (non-structural mutual cycle on `Nat`).
    let unjustified_mutual = r#"
use {omega}/language/core/math/nat.omg as nat;

public let ping(n: |nat|::Nat): |nat|::Nat = pong(n);
public let pong(n: |nat|::Nat): |nat|::Nat = ping(n);
"#;
    let (output, report) = invoke(unjustified_mutual, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "unjustified mutual recursion must fail closed: {report}"
    );

    // Negative 3: direct negative recursive field (`Bad -> Nat`).
    let direct_negative = r#"
use {omega}/language/core/math/nat.omg as nat;

public data Bad {
    case Mk(f: Bad -> |nat|::Nat);
}

public let probe(b: Bad): |nat|::Nat =
    match b {
        Bad::Mk { f } -> |nat|::Nat::Zero
    };
"#;
    let (output, report) = invoke(direct_negative, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "direct negative recursive field must fail closed: {report}"
    );

    // Negative 4: mutual negative recursive field (`BadA` stores `BadB -> Nat`, `BadB` stores `BadA`).
    let mutual_negative = r#"
use {omega}/language/core/math/nat.omg as nat;

public data BadA {
    case MkA(f: BadB -> |nat|::Nat);
}

public data BadB {
    case MkB(a: BadA);
}

public let probe_a(a: BadA): |nat|::Nat =
    match a {
        BadA::MkA { f } -> |nat|::Nat::Zero
    };
"#;
    let (output, report) = invoke(mutual_negative, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "mutual negative recursive field must fail closed: {report}"
    );
}

#[test]
fn real_constants_and_ring_laws_and_refusals() {
    const REAL_RING_LAWS_PASS: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine check_negate_involutive(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::negate(value)), value)
{
    |real|::negate_involutive(value);
}

public machine check_negate_zero()
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::zero()), |real|::zero())
{
    |real|::negate_zero();
}

public machine check_negate_add(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::add(left, right)), |real|::add(|real|::negate(left), |real|::negate(right)))
{
    |real|::negate_add(left, right);
}

public machine check_negate_mul_left(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::multiply(left, right)), |real|::multiply(|real|::negate(left), right))
{
    |real|::negate_mul_left(left, right);
}

public machine check_negate_mul_right(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::multiply(left, right)), |real|::multiply(left, |real|::negate(right)))
{
    |real|::negate_mul_right(left, right);
}

public machine check_negate_mul_negate(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::multiply(|real|::negate(left), |real|::negate(right)), |real|::multiply(left, right))
{
    |real|::negate_mul_negate(left, right);
}

public machine check_add_neg_right(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(value, |real|::negate(value)), |real|::zero())
{
    |real|::add_neg_right(value);
}

public machine check_add_neg_left(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(|real|::negate(value), value), |real|::zero())
{
    |real|::add_neg_left(value);
}

public machine check_sub_self(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::subtract(value, value), |real|::zero())
{
    |real|::sub_self(value);
}

public machine check_mul_zero_right(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::multiply(value, |real|::zero()), |real|::zero())
{
    |real|::mul_zero_right(value);
}

public machine check_mul_zero_left(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::multiply(|real|::zero(), value), |real|::zero())
{
    |real|::mul_zero_left(value);
}

public machine check_add_zero_right(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(value, |real|::zero()), value)
{
    |real|::add_zero_right(value);
}

public machine check_add_zero_left(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(|real|::zero(), value), value)
{
    |real|::add_zero_left(value);
}

public machine check_sub_zero_right(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::subtract(value, |real|::zero()), value)
{
    |real|::sub_zero_right(value);
}

public machine check_zero_sub(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::subtract(|real|::zero(), value), |real|::negate(value))
{
    |real|::zero_sub(value);
}

public machine check_mul_one_right(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::multiply(value, |real|::one()), value)
{
    |real|::mul_one_right(value);
}

public machine check_mul_one_left(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::multiply(|real|::one(), value), value)
{
    |real|::mul_one_left(value);
}

public machine check_add_assoc(left: |real|::Real, middle: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(|real|::add(left, middle), right), |real|::add(left, |real|::add(middle, right)))
{
    |real|::add_assoc(left, middle, right);
}
"#;
    let (output, report) = invoke(REAL_RING_LAWS_PASS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "Real constants and 18 ring laws must verify: {report}"
    );

    const BAD_ADD_ONE_EQ_SELF: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bad_add_one_right(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::add(value, |real|::one()), value)
{
    |real|::add_zero_right(value);
}
"#;
    let (output, report) = invoke(BAD_ADD_ONE_EQ_SELF, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false Real identity add(x, one()) == x must fail closed: {report}"
    );

    const BAD_NEGATE_ONE: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bad_negate_one()
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::one()), |real|::one())
{
    |real|::negate_zero();
}
"#;
    let (output, report) = invoke(BAD_NEGATE_ONE, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false Real identity negate(one()) == one() must fail closed: {report}"
    );
}

#[test]
fn real_distributivity_and_mul_assoc_and_refusals() {
    const PASS: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine check_mul_add_left(left: |real|::Real, middle: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(left, |real|::add(middle, right)),
        |real|::add(|real|::multiply(left, middle), |real|::multiply(left, right))
    )
{
    |real|::mul_add_left(left, middle, right);
}

public machine check_mul_add_right(left: |real|::Real, middle: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(|real|::add(left, middle), right),
        |real|::add(|real|::multiply(left, right), |real|::multiply(middle, right))
    )
{
    |real|::mul_add_right(left, middle, right);
}

public machine check_mul_assoc(left: |real|::Real, middle: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(|real|::multiply(left, middle), right),
        |real|::multiply(left, |real|::multiply(middle, right))
    )
{
    |real|::mul_assoc(left, middle, right);
}
"#;
    let (output, report) = invoke(PASS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "Real distributivity and multiplicative associativity must verify: {report}"
    );

    const BAD_DISTRIBUTIVITY: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bad_mul_add_left(left: |real|::Real, middle: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(left, |real|::add(middle, right)),
        |real|::add(|real|::multiply(left, middle), right)
    )
{
    |real|::mul_add_left(left, middle, right);
}
"#;
    let (output, report) = invoke(BAD_DISTRIBUTIVITY, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false Real distributivity identity a*(b+c) == a*b + c must fail closed: {report}"
    );
}

#[test]
fn quotient_wrapper_congruence_and_complex_real_laws_and_refusals() {
    const PASS: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data Complex {
    re: |real|::Real;
    im: |real|::Real;
}

public machine one() -> Complex {
    Complex { re: |real|::one(), im: |real|::zero() }
}

public machine imaginary_unit() -> Complex {
    Complex { re: |real|::zero(), im: |real|::one() }
}

public machine conjugate(value: Complex) -> Complex {
    Complex { re: value.re, im: |real|::negate(value.im) }
}

public machine multiply(left: Complex, right: Complex) -> Complex {
    Complex {
        re: |real|::subtract(|real|::multiply(left.re, right.re), |real|::multiply(left.im, right.im)),
        im: |real|::add(|real|::multiply(left.re, right.im), |real|::multiply(left.im, right.re))
    }
}

public machine norm_sq(value: Complex) -> |real|::Real {
    |real|::add(|real|::multiply(value.re, value.re), |real|::multiply(value.im, value.im))
}

public machine add_right_congruence(x: |real|::Real, y: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::add(x, |real|::negate(|real|::negate(y))),
        |real|::add(x, y)
    )
{
    |real|::negate_involutive(y);
}

public machine mul_one_right_re(value: Complex)
    ensures |proof|::Identity::<|real|::Real>(multiply(value, one()).re, value.re)
{
    |real|::mul_one_right(value.re);
    |real|::mul_zero_right(value.im);
    |real|::sub_zero_right(value.re);
}

public machine mul_i_i_re()
    ensures |proof|::Identity::<|real|::Real>(
        multiply(imaginary_unit(), imaginary_unit()).re,
        |real|::negate(|real|::one())
    )
{
    |real|::mul_zero_right(|real|::zero());
    |real|::mul_one_right(|real|::one());
    |real|::zero_sub(|real|::one());
}

public machine norm_sq_conjugate(value: Complex)
    ensures |proof|::Identity::<|real|::Real>(norm_sq(conjugate(value)), norm_sq(value))
{
    |real|::negate_mul_negate(value.im, value.im);
}
"#;
    let (output, report) = invoke(PASS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "2-arg quotient wrapper right-arg congruence and Complex over Real laws must verify: {report}"
    );

    const MISSING_CITATION: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data Complex {
    re: |real|::Real;
    im: |real|::Real;
}

public machine conjugate(value: Complex) -> Complex {
    Complex { re: value.re, im: |real|::negate(value.im) }
}

public machine norm_sq(value: Complex) -> |real|::Real {
    |real|::add(|real|::multiply(value.re, value.re), |real|::multiply(value.im, value.im))
}

public machine norm_sq_conjugate_missing(value: Complex)
    ensures |proof|::Identity::<|real|::Real>(norm_sq(conjugate(value)), norm_sq(value))
{
}
"#;
    let (output, report) = invoke(MISSING_CITATION, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "norm_sq_conjugate without negate_mul_negate must fail closed: {report}"
    );

    const FALSE_I_SQUARED: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data Complex {
    re: |real|::Real;
    im: |real|::Real;
}

public machine imaginary_unit() -> Complex {
    Complex { re: |real|::zero(), im: |real|::one() }
}

public machine multiply(left: Complex, right: Complex) -> Complex {
    Complex {
        re: |real|::subtract(|real|::multiply(left.re, right.re), |real|::multiply(left.im, right.im)),
        im: |real|::add(|real|::multiply(left.re, right.im), |real|::multiply(left.im, right.re))
    }
}

public machine mul_i_i_false_eq_one()
    ensures |proof|::Identity::<|real|::Real>(
        multiply(imaginary_unit(), imaginary_unit()).re,
        |real|::one()
    )
{
    |real|::mul_zero_right(|real|::zero());
    |real|::mul_one_right(|real|::one());
    |real|::zero_sub(|real|::one());
}
"#;
    let (output, report) = invoke(FALSE_I_SQUARED, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false i^2 == 1 claim must fail closed: {report}"
    );
}

#[test]
fn real_abs_half_and_ordered_ring_laws_and_refusals() {
    const PASS: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine check_negate_zero()
    ensures |proof|::Identity::<|real|::Real>(|real|::negate(|real|::zero()), |real|::zero())
{
    |real|::negate_zero();
}

public machine check_half_add_half()
    ensures |proof|::Identity::<|real|::Real>(|real|::add(|real|::half(), |real|::half()), |real|::one())
{
    |real|::half_add_half();
}

public machine check_abs_zero()
    ensures |proof|::Identity::<|real|::Real>(|real|::abs(|real|::zero()), |real|::zero())
{
    |real|::abs_zero();
}

public machine check_abs_one()
    ensures |proof|::Identity::<|real|::Real>(|real|::abs(|real|::one()), |real|::one())
{
    |real|::abs_one();
}

public machine check_abs_neg(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::abs(|real|::negate(value)), |real|::abs(value))
{
    |real|::abs_neg(value);
}

public machine check_abs_idem(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::abs(|real|::abs(value)), |real|::abs(value))
{
    |real|::abs_idem(value);
}

public machine check_abs_mul(left: |real|::Real, right: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::abs(|real|::multiply(left, right)),
        |real|::multiply(|real|::abs(left), |real|::abs(right))
    )
{
    |real|::abs_mul(left, right);
}

public machine check_nonneg_sq(value: |real|::Real)
    ensures |real|::Nonneg(|real|::multiply(value, value))
{
    |real|::nonneg_sq(value);
}

public machine check_nonneg_add(left: |real|::Real, right: |real|::Real)
    requires |real|::Nonneg(left), |real|::Nonneg(right)
    ensures |real|::Nonneg(|real|::add(left, right))
{
    |real|::nonneg_add(left, right);
}

public machine check_nonneg_mul(left: |real|::Real, right: |real|::Real)
    requires |real|::Nonneg(left), |real|::Nonneg(right)
    ensures |real|::Nonneg(|real|::multiply(left, right))
{
    |real|::nonneg_mul(left, right);
}

public machine check_le_refl(value: |real|::Real)
    ensures |real|::Le(value, value)
{
    |real|::le_refl(value);
}

public machine check_le_trans(first: |real|::Real, middle: |real|::Real, last: |real|::Real)
    requires |real|::Le(first, middle), |real|::Le(middle, last)
    ensures |real|::Le(first, last)
{
    |real|::le_trans(first, middle, last);
}

public machine check_le_antisymm(left: |real|::Real, right: |real|::Real)
    requires |real|::Le(left, right), |real|::Le(right, left)
    ensures |proof|::Identity::<|real|::Real>(left, right)
{
    |real|::le_antisymm(left, right);
}

public machine check_add_le_add_left(left: |real|::Real, right: |real|::Real, offset: |real|::Real)
    requires |real|::Le(left, right)
    ensures |real|::Le(|real|::add(offset, left), |real|::add(offset, right))
{
    |real|::add_le_add_left(left, right, offset);
}

public machine check_add_le_add_right(left: |real|::Real, right: |real|::Real, offset: |real|::Real)
    requires |real|::Le(left, right)
    ensures |real|::Le(|real|::add(left, offset), |real|::add(right, offset))
{
    |real|::add_le_add_right(left, right, offset);
}

public machine check_mul_le_mul_of_nonneg_left(
    factor: |real|::Real,
    left: |real|::Real,
    right: |real|::Real
)
    requires |real|::Nonneg(factor), |real|::Le(left, right)
    ensures |real|::Le(|real|::multiply(factor, left), |real|::multiply(factor, right))
{
    |real|::mul_le_mul_of_nonneg_left(factor, left, right);
}

public machine check_mul_le_mul_of_nonneg_right(
    left: |real|::Real,
    right: |real|::Real,
    factor: |real|::Real
)
    requires |real|::Le(left, right), |real|::Nonneg(factor)
    ensures |real|::Le(|real|::multiply(left, factor), |real|::multiply(right, factor))
{
    |real|::mul_le_mul_of_nonneg_right(left, right, factor);
}

public machine check_le_abs_self(value: |real|::Real)
    ensures |real|::Le(value, |real|::abs(value))
{
    |real|::le_abs_self(value);
}

public machine check_neg_le_abs_self(value: |real|::Real)
    ensures |real|::Le(|real|::negate(value), |real|::abs(value))
{
    |real|::neg_le_abs_self(value);
}

public machine check_abs_add_le(left: |real|::Real, right: |real|::Real)
    ensures |real|::Le(
        |real|::abs(|real|::add(left, right)),
        |real|::add(|real|::abs(left), |real|::abs(right))
    )
{
    |real|::abs_add_le(left, right);
}
"#;
    let (output, report) = invoke(PASS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "Real abs, half, and OrderedRing laws must verify: {report}"
    );

    const BAD_ABS_EQ_SELF: &str = r#"use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bad_abs_eq_self(value: |real|::Real)
    ensures |proof|::Identity::<|real|::Real>(|real|::abs(value), value)
{
    |real|::abs_idem(value);
}
"#;
    let (output, report) = invoke(BAD_ABS_EQ_SELF, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false |x| == x claim without Nonneg(x) must fail closed: {report}"
    );

    const BAD_LE_SYMM: &str = r#"use {omega}/language/core/math/real.omg as real;

public machine bad_le_symm(left: |real|::Real, right: |real|::Real)
    requires |real|::Le(left, right)
    ensures |real|::Le(right, left)
{
    |real|::le_refl(left);
}
"#;
    let (output, report) = invoke(BAD_LE_SYMM, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false Le symmetry claim must fail closed: {report}"
    );

    const BAD_MUL_LE_WITHOUT_NONNEG: &str = r#"use {omega}/language/core/math/real.omg as real;

public machine bad_mul_le_without_nonneg(
    factor: |real|::Real,
    left: |real|::Real,
    right: |real|::Real
)
    requires |real|::Le(left, right)
    ensures |real|::Le(|real|::multiply(factor, left), |real|::multiply(factor, right))
{
    |real|::mul_le_mul_of_nonneg_left(factor, left, right);
}
"#;
    let (output, report) = invoke(BAD_MUL_LE_WITHOUT_NONNEG, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "mul_le_mul_of_nonneg_left without Nonneg(factor) must fail closed: {report}"
    );
}

#[test]
fn direct_quotient_predicate_and_record_laws_fail_closed() {
    const PASS: &str = r#"use {omega}/language/core/math/real.omg as real;

public data Complex {
    re: |real|::Real;
    im: |real|::Real;
}

public machine norm_sq(value: Complex) -> |real|::Real {
    |real|::add(|real|::multiply(value.re, value.re), |real|::multiply(value.im, value.im))
}

public machine zero_le_one()
    ensures |real|::Le(|real|::zero(), |real|::one())
{
    |real|::nonneg_one();
    |real|::sub_zero_right(|real|::one());
}

public machine norm_sq_nonneg(value: Complex)
    ensures |real|::Nonneg(norm_sq(value))
{
    |real|::nonneg_sq(value.re);
    |real|::nonneg_sq(value.im);
    |real|::nonneg_add(|real|::multiply(value.re, value.re), |real|::multiply(value.im, value.im));
}
"#;
    let (output, report) = invoke(PASS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "nullary Le and Complex-formal Nonneg laws must verify: {report}"
    );

    const BOGUS_COMPLEX_LE: &str = r#"use {omega}/language/core/math/real.omg as real;

public data Complex {
    re: |real|::Real;
    im: |real|::Real;
}

public machine bogus_complex_le(value: Complex)
    ensures |real|::Le(|real|::one(), |real|::zero())
{
}
"#;
    let (output, report) = invoke(BOGUS_COMPLEX_LE, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false Complex-formal Le law must not silently skip verification: {report}"
    );

    const BOGUS_NULLARY_LE: &str = r#"use {omega}/language/core/math/real.omg as real;

public machine bogus_nullary_le()
    ensures |real|::Le(|real|::one(), |real|::zero())
{
}
"#;
    let (output, report) = invoke(BOGUS_NULLARY_LE, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "false nullary Le law must not silently skip verification: {report}"
    );
}

#[test]
fn real_inv_and_ordered_field_laws_and_refusals() {
    const PASS: &str = r#"use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine check_inv_nat_zero()
    ensures |proof|::Identity::<|real|::Real>(|real|::inv_nat(|nat|::Nat::Zero), |real|::one())
{
    |real|::inv_nat_zero();
}

public machine check_inv_nat_one()
    ensures |proof|::Identity::<|real|::Real>(
        |real|::inv_nat(|nat|::Nat::Succ { prev: |nat|::Nat::Zero }),
        |real|::half()
    )
{
    |real|::inv_nat_one();
}

public machine check_inv_nat_nonneg(bound: |nat|::Nat)
    ensures |real|::Nonneg(|real|::inv_nat(bound))
{
    |real|::inv_nat_nonneg(bound);
}

public machine check_inv_nat_mul(first: |nat|::Nat, second: |nat|::Nat)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(|real|::inv_nat(first), |real|::inv_nat(second)),
        |real|::inv_nat(|real|::prod_bound(first, second))
    )
{
    |real|::inv_nat_mul(first, second);
}

public machine check_inv_clamped_nonneg(value: |real|::Real, bound: |nat|::Nat)
    ensures |real|::Nonneg(|real|::inv_clamped(value, bound))
{
    |real|::inv_clamped_nonneg(value, bound);
}

public machine check_add_abs_sub_eq(low: |real|::Real, high: |real|::Real)
    requires |real|::Le(low, high)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::add(low, |real|::abs(|real|::subtract(high, low))),
        high
    )
{
    |real|::add_abs_sub_eq(low, high);
}

public machine check_mul_inv_clamped_right(value: |real|::Real, bound: |nat|::Nat)
    requires |real|::Le(|real|::inv_nat(bound), value)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(value, |real|::inv_clamped(value, bound)),
        |real|::one()
    )
{
    |real|::mul_inv_clamped_right(value, bound);
}

public machine check_mul_inv_clamped_left(value: |real|::Real, bound: |nat|::Nat)
    requires |real|::Le(|real|::inv_nat(bound), value)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(|real|::inv_clamped(value, bound), value),
        |real|::one()
    )
{
    |real|::mul_inv_clamped_left(value, bound);
}

public machine check_mul_inv_nonzero_right(value: |real|::Real, bound: |nat|::Nat)
    requires |real|::Le(|real|::inv_nat(bound), |real|::abs(value))
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(value, |real|::inv_nonzero(value, bound)),
        |real|::one()
    )
{
    |real|::mul_inv_nonzero_right(value, bound);
}

public machine check_mul_inv_nonzero_left(value: |real|::Real, bound: |nat|::Nat)
    requires |real|::Le(|real|::inv_nat(bound), |real|::abs(value))
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(|real|::inv_nonzero(value, bound), value),
        |real|::one()
    )
{
    |real|::mul_inv_nonzero_left(value, bound);
}

public machine check_inv_unique(
    value: |real|::Real,
    first_inv: |real|::Real,
    second_inv: |real|::Real
)
    requires
        |proof|::Identity::<|real|::Real>(|real|::multiply(value, first_inv), |real|::one()),
        |proof|::Identity::<|real|::Real>(|real|::multiply(value, second_inv), |real|::one())
    ensures |proof|::Identity::<|real|::Real>(first_inv, second_inv)
{
    |real|::inv_unique(value, first_inv, second_inv);
}
"#;
    let (output, report) = invoke(PASS, &["--check", "--verify"]);
    assert!(
        output.status.success(),
        "Real clamped and nonzero inverse field laws must verify: {report}"
    );

    const BAD_INV_CLAMPED_WITHOUT_BOUND: &str = r#"use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bad_inv_clamped_without_bound(value: |real|::Real, bound: |nat|::Nat)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(value, |real|::inv_clamped(value, bound)),
        |real|::one()
    )
{
    |real|::mul_inv_clamped_right(value, bound);
}
"#;
    let (output, report) = invoke(BAD_INV_CLAMPED_WITHOUT_BOUND, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "mul_inv_clamped_right without Le(inv_nat(bound), value) must fail closed: {report}"
    );

    const BAD_INV_NONZERO_WITHOUT_BOUND: &str = r#"use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public machine bad_inv_nonzero_without_bound(value: |real|::Real, bound: |nat|::Nat)
    ensures |proof|::Identity::<|real|::Real>(
        |real|::multiply(value, |real|::inv_nonzero(value, bound)),
        |real|::one()
    )
{
    |real|::mul_inv_nonzero_right(value, bound);
}
"#;
    let (output, report) = invoke(BAD_INV_NONZERO_WITHOUT_BOUND, &["--check", "--verify"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "mul_inv_nonzero_right without Le(inv_nat(bound), abs(value)) must fail closed: {report}"
    );
}
