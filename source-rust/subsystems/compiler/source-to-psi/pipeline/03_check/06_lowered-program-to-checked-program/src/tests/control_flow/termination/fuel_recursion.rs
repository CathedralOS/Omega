//! Machines that recurse on something other than a field of a case, and the
//! rationals that stand on three of them.
//!
//! The kernel recurses only on the structure of a value. A machine whose
//! recursive call is at a computed value is defined by recursion on fuel
//! taken from the formal it is ranked on, and a law about its own result is
//! proved for every amount of fuel. Each such call owes its descent: the
//! argument strictly below the caller's in core `Nat`'s natural order, a
//! statement proved where the call is made. Data other than core `Nat` has no
//! such order, so a machine over it is refused. A dispatch on a computed
//! value is a definition by cases of its own. A call of a machine that has a
//! premise owes that premise where it is made.

use crate::laws::{SignatureJudgment, UnprovedLaw};
use crate::tests::*;

const DRAIN: &str =
    include_str!("../../../../tests/fixtures/fuel_recursion/fail/drain_local_data/main.omg");
const ALGEBRA: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/proof/algebra.omg"
));

fn proofs(source: &str) -> String {
    let start = source.find("data Peano").expect("the fixture's data");
    let end = source.find("data Main").expect("the fixture's entry state");
    format!(
        "use {{omega}}/language/core/proof/foundation.omg as proof;\n{}",
        &source[start..end]
    )
}

pub(in crate::tests) fn judged(source: &str, core: &[(&str, &str, &str)]) -> Vec<RouteVerdict> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        core,
    );
    judged_frontier(typed)
}

fn judged_frontier(typed: crate::source_state::TypedTrees) -> Vec<RouteVerdict> {
    let prepared = crate::prepare_fixture(typed);
    let scope = source_provenance::DependencyScope::Product;
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            scope,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    crate::judge_compilation(compilation.program)
        .into_iter()
        .map(|verdict| verdict.expect("a judged part"))
        .collect()
}

fn signature(verdicts: &[RouteVerdict]) -> &SignatureJudgment {
    let mut laws = None;
    for verdict in verdicts {
        match verdict {
            RouteVerdict::Accepted(_) => {}
            RouteVerdict::Laws(judgment) => {
                assert!(laws.replace(&**judgment).is_none(), "one signature");
            }
            other => panic!("every part must be accepted: {other:?}"),
        }
    }
    laws.expect("the signature's judgment")
}

fn unproved(verdicts: &[RouteVerdict]) -> &UnprovedLaw {
    let mut laws = verdicts.iter().filter_map(|verdict| match verdict {
        RouteVerdict::UnprovedLaws(laws) => Some(laws),
        RouteVerdict::Laws(judgment) => panic!("the law must not be accepted: {judgment:?}"),
        _ => None,
    });
    let (Some([law]), None) = (laws.next().map(Vec::as_slice), laws.next()) else {
        panic!("expected exactly one unproved law: {verdicts:?}")
    };
    law
}

#[test]
fn a_machine_that_recurses_on_a_computed_value_of_local_data_is_refused() {
    // `drain` calls itself at `before(a)` over the program's own `Peano`.
    // Only core `Nat` has the natural order a computed argument's descent
    // is checked under, so the machine is refused where it is read, not
    // defined on fuel with its descent unchecked.
    let verdicts = judged(&proofs(DRAIN), &[]);
    let refused: Vec<_> = verdicts
        .iter()
        .flat_map(|verdict| match verdict {
            RouteVerdict::Rejected { violations, .. } => violations
                .iter()
                .map(|violation| violation.statement.as_str())
                .collect::<Vec<_>>(),
            RouteVerdict::Laws(judgment) => panic!("`drain` must not be judged: {judgment:?}"),
            _ => Vec::new(),
        })
        .collect();
    assert!(
        refused.iter().any(|detail| detail
            .contains("recursive call at a computed value whose data has no natural order")),
        "{verdicts:?}"
    );
}

/// Judge the application-owned proof files separately, including their private
/// laws. Nat's ranking declarations remain toolchain-only.
fn judged_library(files: &[(&str, &str)]) -> Vec<RouteVerdict> {
    let nat = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/math/nat.omg"
    ));
    let first = nat.find("public data Nat {").expect("the data declaration");
    let nat = format!(
        "use {{omega}}/language/core/proof/algebra.omg;\nuse {{omega}}/language/core/proof/foundation.omg as proof;\n{}",
        &nat[first..]
    );
    judged_library_files(&nat, files)
}

pub(in crate::tests) fn judged_library_files(
    nat: &str,
    files: &[(&str, &str)],
) -> Vec<RouteVerdict> {
    let files: Vec<_> = files
        .iter()
        .map(|&(name, text)| {
            let rewritten = text
                .replacen(
                    "use algebra.omg;",
                    "use {omega}/language/core/proof/algebra.omg;",
                    1,
                )
                .replacen(
                    "use proof/algebra.omg;",
                    "use {omega}/language/core/proof/algebra.omg;",
                    1,
                )
                .replacen(
                    "use proof/foundation.omg as proof;",
                    "use {omega}/language/core/proof/foundation.omg as proof;",
                    1,
                );
            (name, rewritten)
        })
        .collect();
    let mut product = vec![("math/nat.omg", nat)];
    product.extend(files.iter().map(|(name, text)| (*name, text.as_str())));
    let typed = crate::tests::build_purpose::frontier_with_product_files(
        &product,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[("proof/algebra.omg", "CommutativeSemiring", ALGEBRA)],
    );
    judged_frontier(typed)
}

#[test]
fn core_division_and_gcd_are_structural() {
    // `div` and `mod` of `core/nat.omg` project one structural helper,
    // `divide_step`, so neither recurses on fuel nor owes a descent. `mod`
    // states its strict bound and `div_mod_reconstruction` the equation
    // `div(a, b) * b + mod(a, b) = a`, each from the helper's invariant.
    // `gcd` is `gcd_within` at its divisor as the bound on Euclid's steps,
    // which recurses on that bound alone. `gcd_within_agrees` proves every
    // sufficient bound gives the same answer, and `gcd_step` states
    // Euclid's step `gcd(a, b) = gcd(b, mod(a, b))` from it. No machine of
    // the file is defined on fuel.
    let verdicts = judged_library(&[]);
    let judgment = signature(&verdicts);
    let judged = |machine: &str| {
        judgment
            .laws
            .iter()
            .filter(|law| law.machine == machine)
            .inspect(|law| {
                assert!(
                    matches!(law.decision, MathematicalCoreDecision::Judged(_)),
                    "{machine}"
                )
            })
            .count()
    };
    assert_eq!(judged("mod"), 1, "its own bound");
    assert_eq!(judged("div"), 0, "no descent: the helper is structural");
    assert_eq!(judged("div_mod_reconstruction"), 1, "reconstruction");
    assert_eq!(judged("divide_reconstructs"), 1, "the helper's invariant");
    assert_eq!(judged("divide_bounds"), 1, "the helper's remainder bound");
    assert_eq!(judged("gcd"), 0, "no descent: the bound is structural");
    assert_eq!(judged("gcd_within"), 0, "no premise owed at its call");
    assert_eq!(judged("le_trans"), 1, "transitivity of the order");
    assert_eq!(
        judged("gcd_within_agrees"),
        1,
        "every sufficient bound agrees"
    );
    assert_eq!(judged("gcd_step"), 1, "Euclid's step");
    for law in &judgment.laws {
        assert!(
            matches!(law.decision, MathematicalCoreDecision::Judged(_)),
            "{law:?}"
        );
    }
}

#[test]
fn every_law_of_rat_is_judged() {
    // `core/rat.omg` builds the rationals from `int.omg`'s pairs over
    // `nat.omg`'s naturals, with `nat_metric.omg`'s order and distance. As
    // with those files, the library is judged only through a program, so
    // the four files' declarations are compiled as the program's.
    let verdicts = judged_library(&[
        (
            "math/nat_metric.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/math/nat_metric.omg"
            )),
        ),
        (
            "math/int.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/math/int.omg"
            )),
        ),
        (
            "math/rat.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/math/rat.omg"
            )),
        ),
    ]);
    let judgment = signature(&verdicts);
    let mut largest = (0, "");
    for law in &judgment.laws {
        assert!(
            matches!(law.decision, MathematicalCoreDecision::Judged(_)),
            "{law:?}"
        );
        if law.conversion_steps > largest.0 {
            largest = (law.conversion_steps, law.machine.as_str());
        }
    }
    for machine in [
        "rat_gap_reflexive",
        "rat_gap_symmetric",
        "rat_close_reflexive",
        "rat_close_symmetric",
        "rat_gap_scaled_with_common",
        "rat_gap_triangle_coordinate_alignment",
        // Thirteen rewrites over large terms: past what the search of every
        // order can do, and proved by rewriting both sides to one form.
        "rat_gap_triangle_scaled",
        "rat_close_triangle_factorization",
        "rat_close_triangle_split",
        // Sums and products, and tolerances that add and rescale.
        "rat_add_comm",
        "rat_mul_comm",
        "rat_within_add",
        "rat_within_triangle",
        "rat_within_unscale",
        // The Real construction's facts at one index.
        "regular_transitive_at",
        "regular_add_at",
        "related_add_at",
        // Products of close values, bounded samples, and the product's
        // regularity and congruence at one index.
        "rat_within_mul",
        "rat_within_compare",
        "rat_bounded_near",
        "regular_bounded_at",
        "regular_mul_at",
        "related_mul_at",
    ] {
        assert!(
            judgment.laws.iter().any(|law| law.machine == machine),
            "{machine}"
        );
    }
    eprintln!(
        "{} laws; the largest, `{}`, takes {} conversion steps",
        judgment.laws.len(),
        largest.1,
        largest.0
    );
}

const CAUCHY: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/math/cauchy.omg"
));

fn judged_cauchy(cauchy: &str) -> Vec<RouteVerdict> {
    judged_library(&[
        (
            "math/nat_metric.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/math/nat_metric.omg"
            )),
        ),
        (
            "math/int.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/math/int.omg"
            )),
        ),
        (
            "math/rat.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/math/rat.omg"
            )),
        ),
        ("math/cauchy.omg", cauchy),
    ])
}

// The two sequence types have different states and different static samplers.
const GENERATORS: &str = "machine raw(n: |nat|::Nat, d: |nat|::Nat) -> |rat|::Rat {
    |rat|::Rat { num: |int|::IntPair { neg: |nat|::Nat::Zero, pos: n }, den: d }
}
machine ones(n: |nat|::Nat) -> |rat|::Rat reaches none {
    raw(|nat|::one(), |nat|::one())
}
machine generated() -> Sequence<RationalFunction, apply> { from_function(ones) }
machine same_samples(n: |nat|::Nat)
ensures |proof|::Identity::<|rat|::Rat>(
    repeat(constant(raw(|nat|::one(), |nat|::one())).state, n), apply(generated().state, n))
{}
machine same_bound(bound: |nat|::Nat, precision: |nat|::Nat, i: |nat|::Nat, j: |nat|::Nat)
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(repeat(constant(raw(|nat|::one(), |nat|::one())).state, i),
                  apply(generated().state, j), bound, precision), |nat|::Nat::Zero)
{
    sample_within_reflexive(raw(|nat|::one(), |nat|::one()), bound, precision);
}
machine constant_one_regular(i: |nat|::Nat, j: |nat|::Nat)
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(repeat(constant(raw(|nat|::one(), |nat|::one())).state, i),
                  repeat(constant(raw(|nat|::one(), |nat|::one())).state, j),
                  |nat|::add(i,j), |nat|::mul(i,j)), |nat|::Nat::Zero)
{ same_bound(|nat|::add(i,j), |nat|::mul(i,j), i,j); }
machine generated_ones_regular(i: |nat|::Nat, j: |nat|::Nat)
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(apply(generated().state, i), apply(generated().state, j),
                  |nat|::add(i,j), |nat|::mul(i,j)), |nat|::Nat::Zero)
{ same_bound(|nat|::add(i,j), |nat|::mul(i,j), i,j); }
machine both_converge(n: |nat|::Nat)
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(repeat(constant(raw(|nat|::one(), |nat|::one())).state, n),
                  apply(generated().state, n), |nat|::four(), n), |nat|::Nat::Zero)
{ same_bound(|nat|::four(), n,n,n); }";

/// Each closed sequence type carries evidence about exactly its own sampler.
fn regular_record(name: &str, state: &str, sampler: &str) -> String {
    format!(
        "machine sample_{name}(s: Sequence<{state}, {sampler}>, n: |nat|::Nat) -> |rat|::Rat {{
    {sampler}(s.state, n)
}}
let positive_{name}(s: Sequence<{state}, {sampler}>): |proof|::Type<0> =
    (n: |nat|::Nat) -> |proof|::Identity::<|nat|::Nat>(
        |nat|::saturating_sub(|nat|::one(), sample_denominator(sample_{name}(s,n))), |nat|::Nat::Zero);
let regular_{name}(s: Sequence<{state}, {sampler}>): |proof|::Type<0> =
    (i: |nat|::Nat) -> (j: |nat|::Nat) -> |proof|::Identity::<|nat|::Nat>(
        sample_within(sample_{name}(s, |nat|::Nat::Succ {{ prev:i }}),
                      sample_{name}(s, |nat|::Nat::Succ {{ prev:j }}),
                      |nat|::add(|nat|::Nat::Succ {{ prev:i }}, |nat|::Nat::Succ {{ prev:j }}),
                      |nat|::mul(|nat|::Nat::Succ {{ prev:i }}, |nat|::Nat::Succ {{ prev:j }})),
        |nat|::Nat::Zero);
data {name}
requires |proof|::Squash::<positive_{name}(samples)>, |proof|::Squash::<regular_{name}(samples)>
{{ samples: Sequence<{state}, {sampler}>; }}
machine pack_{name}(s: Sequence<{state}, {sampler}>) -> {name}
requires |proof|::Squash::<positive_{name}(s)>, |proof|::Squash::<regular_{name}(s)>
{{ {name} {{ samples: s }} }}
machine denominator_of_{name}(p: {name}) ensures |proof|::Squash::<positive_{name}(p.samples)> {{}}
machine regularity_of_{name}(p: {name}) ensures |proof|::Squash::<regular_{name}(p.samples)>
{{}}"
    )
}

const REAL_SEQUENCES: &str =
    include_str!("../../../../tests/fixtures/sequence/pass/constructive_real/main.omg");

fn real_frontier(program: &str) -> crate::source_state::TypedTrees {
    macro_rules! core_source {
        ($file:literal, $name:literal) => {
            (
                $file,
                $name,
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    crate::tests::build_purpose::frontier_with_core(
        program,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[
            core_source!("proof/algebra.omg", "CommutativeSemiring"),
            core_source!("proof/relation.omg", "MereEquivalence"),
            core_source!("math/nat.omg", "Nat"),
            core_source!("math/nat_metric.omg", "nat_max"),
            core_source!("math/int.omg", "IntPair"),
            core_source!("math/rat.omg", "Rat"),
            core_source!("math/cauchy.omg", "Samples"),
            core_source!("math/real.omg", "Real"),
        ],
    )
}

fn judged_real(program: &str) -> Vec<RouteVerdict> {
    judged_frontier(real_frontier(program))
}

#[test]
fn the_public_real_quotient_identifies_converging_sequences() {
    let verdicts = judged_real(REAL_SEQUENCES);
    let signature = signature(&verdicts);
    let law = |name| {
        signature
            .laws
            .iter()
            .find(|row| row.machine == name)
            .unwrap_or_else(|| panic!("missing law {name}"))
    };
    crate::tests::quotient::verify_quotient_projection(law("convergent_sequences"));
    let effectiveness = law("equal_classes_converge");
    let proof =
        terminal_codec::decode_mathematical_proof_evidence(&effectiveness.proof_evidence).unwrap();
    use proof_admission::{QUOTIENT, QUOTIENT_EFFECTIVE, QUOTIENT_PROJECT};
    let mut grants =
        std::collections::BTreeSet::from([QUOTIENT, QUOTIENT_EFFECTIVE, QUOTIENT_PROJECT]);
    let mut carrier = proof.proof_evidence.clone();
    let assumed_laws: Vec<_> =
        proof_admission::proof_evidence_assumption_closure(&proof.arena, &proof.proof_evidence)
            .into_iter()
            .filter(|index| !grants.contains(index))
            .map(|index| {
                carrier.expected = carrier.signature[index as usize].ty;
                let key = terminal_codec::theorem_implication_key(&proof.arena, &carrier).unwrap();
                (index, key)
            })
            .collect();
    let mut transitive = None;
    for obligation in ["proofs_agree", "reflexive", "symmetric", "transitive"] {
        let name = format!("Convergence::{obligation}");
        let expected: Vec<_> = signature
            .laws
            .iter()
            .filter(|row| row.machine == name)
            .map(|row| {
                let checked =
                    terminal_codec::decode_mathematical_proof_evidence(&row.proof_evidence)
                        .unwrap();
                terminal_codec::theorem_implication_key(&checked.arena, &checked.proof_evidence)
                    .unwrap()
            })
            .collect();
        let selected: Vec<_> = assumed_laws
            .iter()
            .filter_map(|(index, key)| expected.contains(key).then_some(*index))
            .collect();
        let [index] = selected.as_slice() else {
            panic!("expected one source {obligation} grant, found {selected:?}");
        };
        grants.insert(*index);
        if obligation == "transitive" {
            transitive = Some(*index);
        }
    }
    crate::tests::quotient::verify_with_grants(effectiveness, grants, transitive.unwrap());
    for name in [
        "Convergence::reflexive",
        "Convergence::symmetric",
        "Convergence::transitive",
        "Convergence::proofs_agree",
        "samples_of_pair",
        "class_of_pair_samples",
    ] {
        let mut received =
            terminal_codec::decode_mathematical_proof_evidence(&law(name).proof_evidence).unwrap();
        proof_admission::verify_mathematical_proof_evidence(
            &mut received.arena,
            &received.proof_evidence,
            &mut Default::default(),
        )
        .unwrap();
    }
}

#[test]
fn the_published_real_and_its_total_carrier_keep_their_universe() {
    let prepared = crate::prepare_fixture(real_frontier(REAL_SEQUENCES));
    let subjects = [Some(crate::tests::build_purpose::package())];
    let compilation = crate::tests::build_purpose::roster(
        &[],
        &subjects,
        source_provenance::DependencyScope::Product,
    );
    let lower = crate::lowering::lower(crate::lowering::CompilationLowering {
        owner: prepared,
        compilation,
        publication: terminal_codec::TerminalPublication::Portable,
    })
    .unwrap();
    let (published, _) =
        crate::judge_publication(lower, Default::default(), Default::default()).unwrap();
    let (_, program, _) = published.into_source_and_program();
    let bytes = terminal_codec::encode_module(&program.elaboration().module).unwrap();
    let received = terminal_codec::decode_module(&bytes).unwrap();
    use proof_admission::{Level, Sort, Term};
    for name in ["Samples", "Regular", "Real"] {
        let matches: Vec<_> = received
            .types
            .mathematical_carriers
            .iter()
            .filter(|row| {
                received
                    .identities
                    .text(row.type_identity)
                    .is_some_and(|ty| ty.contains(name))
            })
            .collect();
        let [row] = matches.as_slice() else {
            let names: Vec<_> = received
                .types
                .mathematical_carriers
                .iter()
                .filter_map(|row| received.identities.text(row.type_identity))
                .collect();
            panic!("expected one saved {name} carrier in {names:?}");
        };
        let carrier = terminal_codec::decode_mathematical_proof_evidence(&row.carrier_key).unwrap();
        let Term::Constant { declaration, .. } = carrier.arena.get(carrier.proof_evidence.term)
        else {
            panic!("{name} must name its carrier")
        };
        assert_eq!(
            carrier
                .arena
                .get(carrier.proof_evidence.signature[declaration as usize].ty),
            Term::Sort(Sort::Type(Level::Constant(1))),
            "{name}"
        );
    }
}

#[test]
fn the_public_real_quotient_requires_convergence_of_the_projected_sequences() {
    let convergence = ",\n         |real|::converges(regular(rational(l)),regular(function(r)))";
    for premise in [
        "",
        ", |real|::converges(regular(rational(l)),regular(rational(l)))",
    ] {
        let source = REAL_SEQUENCES
            .replace("\r\n", "\n")
            .replace(convergence, premise);
        let verdicts = judged_real(&source);
        // Without the premise no rule relates the two classes; the rewrite
        // search may end either finding nothing or spending its budget.
        assert!(verdicts.iter().any(|verdict| matches!(
            verdict, RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law|
                law.machine == "convergent_sequences"
                    && matches!(law.cause, UnprovedCause::NoDerivation | UnprovedCause::BudgetExhausted))
        )), "{verdicts:?}");
    }
}

#[test]
fn the_real_sequence_cannot_store_a_large_state_directly() {
    let source = format!(
        "use {{omega}}/language/core/math/int.omg;\n{REAL_SEQUENCES}\n{}",
        r"machine at_large(x: Pair, n: |nat|::Nat) -> |rat|::Rat {
    |rat|::Rat { num: |int|::IntPair { neg: |nat|::Nat::Zero, pos: n }, den: |nat|::Nat::Succ { prev: |nat|::Nat::Zero } }
}
machine pack_large(s: |cauchy|::Sequence<Pair, at_large>) -> |cauchy|::Samples {
    |cauchy|::pack::<Pair, at_large>(s)
}
machine observe_large(s: |cauchy|::Sequence<Pair, at_large>, n: |nat|::Nat)
ensures |proof|::Identity::<|rat|::Rat>(|cauchy|::sample(pack_large(s), n), at_large(s.state,n)) {}"
    );
    let verdicts = judged_real(&source);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict, RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law|
                law.cause == UnprovedCause::KernelRefused && law.machine.starts_with("pack")
                    && law.machine.contains("Pair"))
        )),
        "{verdicts:?}"
    );
}

#[test]
fn forming_a_regular_representative_requires_both_of_its_stored_conditions() {
    for required in ["Positive", "Regularity"] {
        let original = "requires |proof|::Squash::<|real|::Positive(s)>, |proof|::Squash::<|real|::Regularity(s)>";
        let remaining = format!("requires |proof|::Squash::<|real|::{required}(s)>");
        let source = REAL_SEQUENCES.replace(original, &remaining);
        let verdicts = judged_real(&source);
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict, RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law|
                    law.statement.contains("domain of `Regular`"))
            )),
            "{required} alone: {verdicts:?}"
        );
    }
    let source = format!(
        r"{REAL_SEQUENCES}
machine other_regularity(s: |cauchy|::Samples, t: |cauchy|::Samples) -> |real|::Regular
requires |proof|::Squash::<|real|::Positive(s)>, |proof|::Squash::<|real|::Regularity(t)>
{{ |real|::Regular {{ samples: s }} }}
machine project_other(s: |cauchy|::Samples, t: |cauchy|::Samples)
requires |proof|::Squash::<|real|::Positive(s)>, |proof|::Squash::<|real|::Regularity(t)>
ensures |proof|::Identity::<|real|::Real>(other_regularity(s,t) as |real|::Real,
                                           other_regularity(s,t) as |real|::Real) {{}}"
    );
    let verdicts = judged_real(&source);
    assert!(
        verdicts.iter().any(|verdict| matches!(verdict,
            RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law|
                law.machine == "other_regularity" && law.statement.contains("domain of `Regular`"))
        )),
        "{verdicts:?}"
    );
}

#[test]
fn every_law_of_cauchy_is_judged() {
    // `core/cauchy.omg` states what it is for a sequence of rationals to be
    // Cauchy, for any sequence and any modulus: its machines are generic
    // over machines. It is judged with the four files it stands on.
    let rational = regular_record("RegularConstant", "|rat|::Rat", "repeat");
    let function = regular_record("RegularFunction", "RationalFunction", "apply");
    let verdicts = judged_cauchy(&format!(
        "use math/int.omg;\n{CAUCHY}\n{GENERATORS}\nmachine sample_denominator(q: |rat|::Rat) -> |nat|::Nat {{ q.den }}\n{rational}\n{function}"
    ));
    let judgment = signature(&verdicts);
    for law in &judgment.laws {
        assert!(
            matches!(law.decision, MathematicalCoreDecision::Judged(_)),
            "{law:?}"
        );
    }
    let law = |machine: &str| {
        judgment
            .laws
            .iter()
            .find(|law| law.machine == machine)
            .unwrap_or_else(|| panic!("the law `{machine}`"))
    };
    for machine in [
        "same_samples",
        "same_bound",
        "function_sample",
        "constant_function_related_at",
        "constant_sample",
        "constant_regular_at",
        "cauchy_at_reflexive",
        "converges_together_at_symmetric",
        "converges_together_at_triangle_split",
        "doubled_nat_max_threshold",
    ] {
        eprintln!(
            "{machine}: {} conversion steps",
            law(machine).conversion_steps
        );
    }
    let MathematicalCoreDecision::Judged(sample) = law("constant_sample").decision;
    assert_eq!((sample.context_depth, sample.assumption_closure), (0, 0));

    // Check the serialized bound again. Its dependencies must already be
    // justified by the existing rational metric's reflexivity theorem.
    let checked = |name| {
        let mut proof =
            terminal_codec::decode_mathematical_proof_evidence(&law(name).proof_evidence)
                .expect("the mathematical proof evidence");
        proof_admission::verify_mathematical_proof_evidence(
            &mut proof.arena,
            &proof.proof_evidence,
            &mut Default::default(),
        )
        .expect("the receiving kernel checks the closed law");
        assert!(proof.proof_evidence.context.is_empty());
        proof
    };
    for name in [
        "function_sample",
        "same_samples",
        "same_bound",
        "constant_one_regular",
        "generated_ones_regular",
        "both_converge",
        "denominator_of_RegularConstant",
        "regularity_of_RegularConstant",
        "denominator_of_RegularFunction",
        "regularity_of_RegularFunction",
    ] {
        checked(name);
    }
    let assumptions = |proof: &terminal_codec::DecodedMathematicalProofEvidence| {
        proof_admission::proof_evidence_assumption_closure(&proof.arena, &proof.proof_evidence)
            .into_iter()
            .map(|declaration| {
                let mut proof_evidence = proof.proof_evidence.clone();
                proof_evidence.expected = proof_evidence.signature[declaration as usize].ty;
                terminal_codec::theorem_implication_key(&proof.arena, &proof_evidence).unwrap()
            })
            .collect::<Vec<_>>()
    };
    let reflexive = checked("rat_within_reflexive");
    let known = assumptions(&reflexive);
    let cited =
        terminal_codec::theorem_implication_key(&reflexive.arena, &reflexive.proof_evidence)
            .unwrap();
    let bound = checked("constant_regular_at");
    let used = assumptions(&bound);
    assert!(
        used.iter().all(|key| key == &cited || known.contains(key)),
        "constant regularity introduced an assumption beyond rational reflexivity"
    );
    eprintln!("{} laws", judgment.laws.len());
}

#[test]
fn the_sample_bound_requires_convergence_and_positive_denominators() {
    let source = format!(
        "use math/int.omg;\n{CAUCHY}\n{GENERATORS}\n{}",
        "machine separated()
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(repeat(constant(raw(|nat|::Nat::Zero, |nat|::one())).state, |nat|::five()),
                  apply(generated().state, |nat|::five()),
                  |nat|::four(), |nat|::five()), |nat|::Nat::Zero)
{}

machine bad_denominator()
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(repeat(constant(raw(|nat|::Nat::Zero, |nat|::Nat::Zero)).state, |nat|::five()),
                  apply(generated().state, |nat|::five()),
                  |nat|::four(), |nat|::five()), |nat|::Nat::Zero)
{}

machine bad_right_denominator()
ensures |proof|::Identity::<|nat|::Nat>(
    sample_within(apply(generated().state, |nat|::five()),
                  repeat(constant(raw(|nat|::Nat::Zero, |nat|::Nat::Zero)).state, |nat|::five()),
                  |nat|::four(), |nat|::five()), |nat|::Nat::Zero)
{}"
    );
    let verdicts = judged_cauchy(&source);
    let mut unproved = Vec::new();
    for verdict in &verdicts {
        match verdict {
            RouteVerdict::Accepted(_) => {}
            RouteVerdict::UnprovedLaws(laws) => {
                unproved.extend(laws.iter().map(|law| law.machine.as_str()));
            }
            verdict => panic!("expected unproved laws: {verdict:?}"),
        }
    }
    unproved.sort_unstable();
    assert_eq!(
        unproved,
        ["bad_denominator", "bad_right_denominator", "separated"]
    );
}

/// Natural order over local data, decided as `core/nat.omg` decides it: by
/// cases on the computed `saturating_sub(left, right)`, answering `bool`.
const ORDER: &str = "use {omega}/language/core/proof/foundation.omg as proof;

data Peano {
    case Zero;
    case Succ(prev: Peano);
}

machine pred(a: Peano) -> Peano
{
    transition a {
        Peano::Zero -> Peano::Zero,
        Peano::Succ { prev } -> (prev)
    }
}

machine saturating_sub(a: Peano, b: Peano) -> Peano
terminates by b
{
    transition b {
        Peano::Zero -> (a),
        Peano::Succ { prev } -> (pred(saturating_sub(a, prev)))
    }
}

machine less_or_equal(left: Peano, right: Peano) -> RESULT
{
    transition (saturating_sub(left, right)) {
        Peano::Zero -> YES,
        Peano::Succ { prev } -> NO
    }
}
";

fn order(result: &str, yes: &str, no: &str, law: &str) -> String {
    format!(
        "{}\nmachine {law}\n{{\n}}\n",
        ORDER
            .replace("RESULT", result)
            .replace("YES", yes)
            .replace("NO", no)
    )
}

#[test]
fn a_law_that_a_boolean_definition_is_true_is_judged() {
    // A `bool` result is the kernel's `Two`, and a clause that uses the
    // machine as a proposition states that its result is `true`. Zero is at
    // most one: the kernel computes the definition to `true`.
    let verdicts = judged(
        &order(
            "bool",
            "true",
            "false",
            "zero_is_at_most_one(a: Peano)\n\
             ensures less_or_equal(Peano::Zero, Peano::Succ { prev: Peano::Zero })",
        ),
        &[],
    );
    let judgment = signature(&verdicts);
    let law = judgment
        .laws
        .iter()
        .find(|law| law.machine == "zero_is_at_most_one")
        .expect("the law");
    assert!(
        matches!(law.decision, MathematicalCoreDecision::Judged(_)),
        "{law:?}"
    );
}

#[test]
fn a_law_that_a_false_boolean_definition_is_true_is_refused() {
    // The same law with the operands swapped: one is not at most zero, so
    // the definition computes to `false` and the law has no proof.
    let verdicts = judged(
        &order(
            "bool",
            "true",
            "false",
            "zero_is_at_most_one(a: Peano)\n\
             ensures less_or_equal(Peano::Succ { prev: Peano::Zero }, Peano::Zero)",
        ),
        &[],
    );
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "zero_is_at_most_one");
    assert_eq!(law.cause, UnprovedCause::NoDerivation);
}

#[test]
fn a_mathematical_machine_with_another_scalar_result_is_refused() {
    // Only `bool` joins mathematical data as a result: a `u8` has no kernel
    // type here, so the machine is refused where it is read.
    let verdicts = judged(
        &order(
            "u8",
            "1",
            "0",
            "zero_is_at_most_one(a: Peano)
\
             ensures |proof|::Identity::<u8>(less_or_equal(Peano::Zero, Peano::Zero), 1)",
        ),
        &[],
    );
    let refused: Vec<_> = verdicts
        .iter()
        .flat_map(|verdict| match verdict {
            RouteVerdict::Rejected { violations, .. } => violations
                .iter()
                .map(|violation| violation.statement.as_str())
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert!(
        refused.iter().any(|detail| detail
            .contains("mathematical declaration over a type other than data that contains itself")),
        "{verdicts:?}"
    );
}

/// Run with a single persistent worker and a retaining glibc heap:
/// `MALLOC_ARENA_MAX=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=-1 mbx test --release -p lowered-program-to-checked-program --features proof-page-faults --lib -- repeated_proof_page_faults --nocapture --test-threads=1`.
/// These settings apply only to this measurement. Budget 6 GiB on Linux.
/// Exercise the original positive and negative judgments, including their
/// assertions. Read process-wide counters so worker faults are counted too.
#[cfg(all(target_os = "linux", target_env = "gnu", feature = "proof-page-faults"))]
#[test]
fn repeated_proof_page_faults() {
    fn faults() -> (u64, u64) {
        let status = std::fs::read_to_string("/proc/self/stat").unwrap();
        let mut fields = status.rsplit_once(')').unwrap().1.split_whitespace();
        let minor = fields.nth(7).unwrap().parse().unwrap();
        let major = fields.nth(1).unwrap().parse().unwrap();
        (minor, major)
    }
    type ProofCase = (&'static str, fn());
    let cases: [ProofCase; 5] = [
        (
            "convergence",
            the_public_real_quotient_identifies_converging_sequences,
        ),
        (
            "publication",
            the_published_real_and_its_total_carrier_keep_their_universe,
        ),
        (
            "missing_convergence",
            the_public_real_quotient_requires_convergence_of_the_projected_sequences,
        ),
        (
            "regularity",
            forming_a_regular_representative_requires_both_of_its_stored_conditions,
        ),
        ("cauchy", every_law_of_cauchy_is_judged),
    ];
    // Keep the same compiler worker, including its thread-local scratch, across
    // invocations just as an embedding host with one execution budget does.
    let budget = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    budget.run(|| {
        let mut timings = [std::time::Duration::ZERO; 5];
        let mut deltas = [(0, 0); 5];
        let startup = faults();
        eprintln!("startup {startup:?}");
        // Two full warmups cover initial growth and reuse at different heap offsets.
        // Count the entire next three passes, including the intervals between cases.
        const WARMUPS: usize = 2;
        const MEASURED: usize = 3;
        let mut baseline = startup;
        for pass in 0..WARMUPS + MEASURED {
            let start = faults();
            if pass == WARMUPS {
                baseline = start;
            }
            for (index, (_, run)) in cases.iter().enumerate() {
                let before = faults();
                let began = std::time::Instant::now();
                run();
                timings[index] = began.elapsed();
                let after = faults();
                deltas[index] = (after.0 - before.0, after.1 - before.1);
            }
            let end = faults();
            eprintln!(
                "pass={pass} total minor={} major={}",
                end.0 - start.0,
                end.1 - start.1
            );
            for (index, (name, _)) in cases.iter().enumerate() {
                eprintln!(
                    "pass={pass} {name} minor={} major={} elapsed={:?}",
                    deltas[index].0, deltas[index].1, timings[index]
                );
            }
            if pass + 1 == WARMUPS + MEASURED {
                let total = (end.0 - baseline.0, end.1 - baseline.1);
                eprintln!("steady-state minor={} major={}", total.0, total.1);
                assert_eq!(total, (0, 0), "page faults after warmup");
            }
        }
    });
}
