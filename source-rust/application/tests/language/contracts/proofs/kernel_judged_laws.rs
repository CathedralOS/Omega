// We run the mathematical kernel's stage-06 law fixtures through the full `omega` CLI so accepted laws survive publication and refused ones report source diagnostics.

#[path = "../../../support/project.rs"]
mod project;

use std::path::PathBuf;
use std::process::Output;

const UNPROVED: &str = "no available equality proves the stated Identity";

fn fixture_path(fixture: &str) -> PathBuf {
    project::fixture_directory("kernel_judged_laws").join(fixture)
}

fn check_fixture(fixture: &str) -> (Output, String) {
    let directory = fixture_path(fixture);
    project::run_combined(&directory, &["--check", "main.omg"])
}

fn assert_fixture_passes(fixture: &str) {
    let (output, report) = check_fixture(fixture);
    assert_eq!(output.status.code(), Some(0), "{fixture}: {report}");
}

fn assert_fixture_refused(fixture: &str, expected_fragments: &[&str]) -> String {
    let (output, report) = check_fixture(fixture);
    assert_eq!(output.status.code(), Some(1), "{fixture}: {report}");
    for expected_fragment in expected_fragments {
        assert!(
            report.contains(expected_fragment),
            "{fixture}: missing `{expected_fragment}`:\n{report}"
        );
    }
    report
}

// Regression guard: this generic semiring machine once passed stage 06 and then failed
// publication because the trait's type argument was recorded under the instantiated
// requirement rather than under the machine declaring the record binder.
#[test]
fn a_generic_machine_that_cites_its_semiring_law_compiles() {
    assert_fixture_passes("semiring_identity/pass/cited");
}

#[test]
fn the_same_machine_without_the_citation_is_refused_at_its_ensures() {
    assert_fixture_refused(
        "semiring_identity/fail/uncited",
        &[
            "|proof|::Identity::<T>(Ring::add(b, a), Ring::add(a, b))",
            UNPROVED,
            "main.omg:5:9",
        ],
    );
}

#[test]
fn peano_addition_associativity_compiles_and_its_saved_program_names_the_kernel_type() {
    // One test for this fixture: two `omega` runs in one project directory
    // at the same time contend for its package lock, and one is refused.
    assert_fixture_passes("ring_law/pass/ring_law_conformance");

    // Peano has no storage, so the saved program carries it only as a
    // mathematical carrier: its source type identity and its kernel type.
    let directory = fixture_path("ring_law/pass/ring_law_conformance");
    let scratch_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "kernel-judged-law-psi",
        false,
    )
    .unwrap();
    let artifact_path = scratch_directory.path().join("ring_law_conformance.psi");
    let artifact_string = artifact_path.to_str().unwrap();
    project::assert_omega_succeeds(&directory, &["--emit-psi", artifact_string, "main.omg"]);
    project::assert_omega_succeeds(
        &directory,
        &["psi", "inspect", "--artifact", artifact_string],
    );

    let bytes = std::fs::read(&artifact_path).expect("the compiler saved the program");
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("the saved program reopens");
    let module = saved.semantic_module();
    let [carrier] = module.types.mathematical_carriers.as_slice() else {
        panic!("one carrier: {:?}", module.types.mathematical_carriers)
    };
    let identity = module.identities.text(carrier.type_identity).unwrap();
    assert!(identity.contains("Peano"), "{identity}");
    let key = terminal_codec::decode_mathematical_proof_evidence(&carrier.carrier_key).unwrap();
    assert!(
        key.arena
            .structurally_equal(key.proof_evidence.term, key.proof_evidence.expected)
    );
}

#[test]
fn peano_right_distributivity_regroups_under_its_associativity_law_and_compiles() {
    assert_fixture_passes("ring_law/pass/peano_right_distributivity");
}

#[test]
fn right_distributivity_without_its_recursive_call_is_refused_at_the_successor_arm() {
    assert_fixture_refused(
        "ring_law/fail/peano_right_distributivity_uncited",
        &[
            "cannot prove ensures contract for `times_distributes_right` in the case \
             `Peano::Succ`: core\\\\Identity::<Peano>(times(plus(Peano::Succ(pred), b), c), \
             plus(times(Peano::Succ(pred), c), times(b, c)))",
            UNPROVED,
            "main.omg:54:30",
        ],
    );
}

#[test]
fn peano_left_distributivity_reorders_under_its_commutativity_law_and_compiles() {
    assert_fixture_passes("ring_law/pass/peano_left_distributivity");
}

#[test]
fn left_distributivity_is_refused_when_commutativity_is_outside_the_conformance() {
    assert_fixture_refused(
        "ring_law/fail/peano_left_distributivity_unlicensed",
        &[
            "cannot prove ensures contract for `times_distributes` in the case \
             `Peano::Succ`: core\\\\Identity::<Peano>(times(Peano::Succ(pred), plus(b, c)), \
             plus(times(Peano::Succ(pred), b), times(Peano::Succ(pred), c)))",
            UNPROVED,
        ],
    );
}

#[test]
fn a_program_over_the_library_nat_compiles_on_its_semiring_conformance() {
    assert_fixture_passes("nat_semiring/pass/library_conformance");
}

#[test]
fn a_local_operation_gets_no_license_from_the_library_conformance() {
    assert_fixture_refused(
        "nat_semiring/fail/local_operation_unlicensed",
        &[
            "cannot prove ensures contract for `relies_on_nothing`",
            UNPROVED,
        ],
    );
}

#[test]
fn library_subtraction_whose_order_premise_is_in_hand_compiles() {
    // `difference` requires `b <= a`, which is exactly what core's `-`
    // requires at `a - b`.
    assert_fixture_passes("nat_order/pass/exact_subtraction");
}

#[test]
fn library_subtraction_under_the_swapped_order_is_refused_at_its_declaration() {
    // The same machine requiring `a <= b` instead: the premise of `-` is
    // not one it holds, and nothing proves it from `a <= b`. The refusal
    // names the premise of the call and is placed at `difference`'s
    // declaration (`main.omg:7:9`), the only position it carries.
    assert_fixture_refused(
        "nat_order/fail/swapped_order",
        &[
            "cannot prove ensures contract for `difference`: the premise of `subtract` at its call",
            UNPROVED,
            "main.omg:7:9",
        ],
    );
}

#[test]
fn library_subtraction_without_an_order_premise_is_refused_for_that_premise() {
    // The same machine with no `requires`. Its `a - b` is the first use of
    // `subtract`, whose signature is the first to read `less_or_equal`. The
    // call must still be judged against `subtract`, so the refusal is the
    // missing premise, not a result type taken from `less_or_equal`.
    let report = assert_fixture_refused(
        "nat_order/fail/missing_premise",
        &[
            "cannot prove ensures contract for `difference`: the premise of `subtract` at its call",
            UNPROVED,
            "main.omg:9:9",
        ],
    );
    assert!(!report.contains("typing arm value type"), "{report}");
}

#[test]
fn laws_with_a_premise_compile() {
    assert_fixture_passes("law_premise/pass/peano_cancellation");
}

#[test]
fn a_citation_without_its_premise_is_refused() {
    assert_fixture_refused(
        "law_premise/fail/citation_without_its_premise",
        &[
            "cannot prove ensures contract for `cancels_without_its_premise`",
            "a cited law's premise is not established at its citation",
        ],
    );
}

#[test]
fn a_product_of_two_sums_over_the_library_nat_expands_and_compiles() {
    assert_fixture_passes("polynomial/pass/ring_full_polynomial_compile");
}

#[test]
fn the_recovered_unlicensed_rearrangement_is_refused_for_its_three_laws() {
    // Each claim of the program is one law left unproved: a law merely in
    // scope, another trait application's law and another satisfier group's
    // law license nothing.
    assert_fixture_refused(
        "polynomial/fail/ring_rearrange_unlicensed_rejected",
        &[
            "cannot prove ensures contract for `needs_rearrange`",
            "cannot prove ensures contract for `mixed_application_associativity`",
            "cannot prove ensures contract for `mixed_family_associativity`",
            UNPROVED,
        ],
    );
}

#[test]
fn laws_about_a_record_of_mathematical_values_compile() {
    assert_fixture_passes("record_law/pass/pair_of_peano");
}

#[test]
fn a_record_law_with_one_field_uncited_is_refused() {
    assert_fixture_refused(
        "record_law/fail/pair_field_uncited",
        &[
            "cannot prove ensures contract for `add_pair_zero`",
            UNPROVED,
        ],
    );
}

#[test]
fn a_hypothesis_about_part_of_a_sum_proves_a_named_proposition() {
    assert_fixture_passes("sum_hypothesis/pass/proposition_under_addition");
}

#[test]
fn a_named_proposition_without_its_hypothesis_is_refused() {
    assert_fixture_refused(
        "sum_hypothesis/fail/proposition_without_its_hypothesis",
        &[
            "cannot prove ensures contract for `add_pair_keeps_difference`: \
             same_difference(add_pair(a, b), add_pair(a2, b))",
            UNPROVED,
        ],
    );
}

#[test]
fn a_law_proved_by_cases_inside_cases_compiles() {
    assert_fixture_passes("nested_cases/pass/order_is_transitive");
}

#[test]
fn a_law_with_its_innermost_case_uncited_is_refused() {
    assert_fixture_refused(
        "nested_cases/fail/innermost_case_uncited",
        &[
            "cannot prove ensures contract for `order_is_transitive` in the case `Peano::Succ`",
            UNPROVED,
        ],
    );
}

#[test]
fn repeated_subtraction_modulo_whose_descent_is_cited_compiles() {
    // Core's modulo before it became one structural division helper. Its
    // recursive call is at the computed `saturating_sub(a, b)`, and citing
    // `sub_lt(a, b)` shows that argument is below `a`.
    assert_fixture_passes("computed_descent/pass/repeated_subtraction_mod");
}

#[test]
fn the_same_modulo_recursing_at_its_own_dividend_is_refused_at_that_call() {
    // The twin keeps the citation of `sub_lt(a, b)` and calls `mod(a, b)`.
    // Its bound would still hold for every amount of fuel, so only the
    // descent check refuses it, at the call (`main.omg:27:28`).
    assert_fixture_refused(
        "computed_descent/fail/mod_at_unchanged_dividend",
        &[
            "cannot prove ensures contract for `mod`: the descent of `mod` at its recursive call",
            UNPROVED,
            "main.omg:27:28",
        ],
    );
}

#[test]
fn a_law_that_needs_the_modulo_s_recursive_equation_compiles() {
    // `mod(a, b) = mod(saturating_sub(a, b), b)` for `1 <= b <= a` holds only
    // where the fuel reaches the recursive call. Citing `mod(a, b)` cites the
    // recursive equation the compiler proves for it.
    assert_fixture_passes("computed_descent/pass/mod_steps_down_by_its_divisor");
}

#[test]
fn the_same_law_without_its_dividend_bound_is_refused_at_its_ensures() {
    // Below the divisor the law is false, and the equation leaves the
    // dispatch undecided.
    assert_fixture_refused(
        "computed_descent/fail/mod_step_without_its_dividend_bound",
        &["cannot prove ensures contract for `mod_step`", UNPROVED],
    );
}

#[test]
fn a_law_that_cites_itself_at_a_computed_dividend_compiles() {
    // `modulos_agree` cites itself at `saturating_sub(a, b)`, below `a`: it
    // is proved by induction on fuel that reaches `a`, each side unfolded by
    // its machine's recursive equation.
    assert_fixture_passes("computed_descent/pass/two_modulos_agree");
}

#[test]
fn the_same_law_citing_itself_at_its_own_dividend_is_refused_at_that_citation() {
    // At `a` itself the call does not descend. The induction on fuel needs
    // that descent where the law cites itself, so the refusal names the
    // citation (`main.omg:73:13`), not the law's clause.
    let report = assert_fixture_refused(
        "computed_descent/fail/modulos_agree_at_an_unchanged_dividend",
        &[
            "cannot prove ensures contract for `modulos_agree`: the descent of `modulos_agree` at its recursive call",
            "main.omg:73:13",
        ],
    );
    assert!(!report.contains("in the case `Nat::Zero`"), "{report}");
}

#[test]
fn a_local_order_without_its_fuel_bound_is_refused_for_that_lemma() {
    // `Peano` spells core's truncated subtraction, so `drain`'s descent is
    // checked and holds. The law that its fuel suffices needs the order's
    // `succ_of_sub_between`, which the program's copy leaves out.
    assert_fixture_refused(
        "computed_descent/fail/local_order_without_its_bound",
        &["has no lemma `succ_of_sub_between(a, k, w)`", "`drain`"],
    );
}

#[test]
fn core_division_computes_each_kind_of_quotient_and_remainder() {
    // Zero dividend, divisor one, a dividend smaller than the divisor, exact
    // and inexact division, each checked by computation through `div` and
    // `mod` of `core/nat.omg`.
    assert_fixture_passes("core_division/pass/quotients_and_remainders");
}

#[test]
fn core_division_by_zero_is_refused_for_its_premise() {
    assert_fixture_refused(
        "core_division/fail/divisor_zero",
        &[
            "cannot prove ensures contract for `quotient_by`",
            "saturating_sub(Nat::Succ(Nat::Zero), Nat::Zero), Nat::Zero)",
            UNPROVED,
        ],
    );
}

#[test]
fn core_division_reconstruction_law_checks() {
    // External importer citing `|nat|::div_mod_reconstruction` triggers
    // checking of `divide_reconstructs` (whose nested `divide_next` split
    // requires inline plain-data induction reduction during normalization).
    assert_fixture_passes("core_division/pass/reconstruction");
}

#[test]
fn core_division_reconstruction_without_citation_is_refused() {
    assert_fixture_refused(
        "core_division/fail/reconstruction_without_law",
        &[
            "cannot prove ensures contract for `reconstruct_division`",
            UNPROVED,
        ],
    );
}

#[test]
fn core_gcd_computes_and_takes_euclids_step() {
    // A zero divisor, a zero dividend, coprime numbers and common factors,
    // each checked by computation through `gcd` of `core/nat.omg`, and
    // Euclid's step at any positive divisor by citing `gcd_step`.
    assert_fixture_passes("core_gcd/pass/euclid");
}

#[test]
fn euclids_step_without_its_law_is_refused() {
    assert_fixture_refused(
        "core_gcd/fail/euclid_without_its_step",
        &["cannot prove ensures contract for `euclid_at`", UNPROVED],
    );
}

#[test]
fn core_rat_constructors_reduce_using_gcd_positive() {
    assert_fixture_passes("core_rat/pass/constructors");
}

#[test]
fn gcd_positive_without_its_law_is_refused() {
    assert_fixture_refused(
        "core_rat/fail/gcd_positive_without_its_law",
        &[
            "cannot prove ensures contract for `gcd_positive_at`",
            UNPROVED,
        ],
    );
}

#[test]
fn a_machine_that_recurses_on_a_computed_value_of_local_data_is_refused() {
    // `Peano` is the program's own data, so no natural order checks the
    // descent of `drain(before(a))`.
    assert_fixture_refused(
        "fuel_recursion/fail/drain_local_data",
        &["recursive call at a computed value whose data has no natural order"],
    );
}

#[test]
fn a_law_about_every_machine_of_a_signature_compiles() {
    assert_fixture_passes("generic_machine/pass/twice_a_fixed_point");
}

#[test]
fn a_generic_law_without_its_premise_is_refused() {
    assert_fixture_refused(
        "generic_machine/fail/twice_without_the_fixed_point",
        &[
            "cannot prove ensures contract for `twice_keeps_a_fixed_point`",
            UNPROVED,
        ],
    );
}

#[test]
fn a_satisfier_that_proves_nothing_is_refused_for_the_law_it_inherits() {
    assert_fixture_refused(
        "ring_law/fail/ring_law_unproven_rejected",
        &[
            "cannot prove the law `lawless` inherits from the requirement it satisfies: \
             core\\\\Identity::<Peano>(plus(plus(a, b), c), plus(a, plus(b, c)))",
            UNPROVED,
            "main.omg:20:9",
        ],
    );
}

#[test]
fn related_representatives_of_a_quotient_have_one_class() {
    assert_fixture_passes("quotient/pass/equivalence_class");
}

#[test]
fn a_quotient_whose_symmetry_row_asks_for_more_is_refused() {
    assert_fixture_refused(
        "quotient/fail/symmetry_of_equal_values_only",
        &[
            "cannot prove ensures contract for `SameSign::symmetric`",
            "the proved equality is not the `symmetric` law that the quotient `Sign` needs of `same_sign`",
        ],
    );
}

#[test]
fn an_operation_on_a_quotient_compiles_with_the_theorems_it_selects() {
    assert_fixture_passes("quotient/pass/lifted_operation");
}

#[test]
fn a_quotient_operation_that_selects_another_theorem_is_refused() {
    assert_fixture_refused(
        "quotient/fail/lift_selects_another_theorem",
        &["the proved equality is not the congruence `normal_class` needs"],
    );
}

#[test]
fn a_theorem_over_data_indexed_by_values_compiles() {
    assert_fixture_passes("indexed_family/pass/vector_sum_bound");
}

#[test]
fn a_theorem_over_indexed_data_with_a_false_bound_is_refused() {
    assert_fixture_refused(
        "indexed_family/fail/vector_sum_bound_too_tight",
        &[
            "cannot prove ensures contract for `vector_bound` in the case `Vector::Cons`",
            "embed(Total) <= 9 * embed(Length)",
        ],
    );
}

#[test]
fn a_running_machine_with_indexed_evidence_compiles() {
    assert_fixture_passes("indexed_family/pass/evidence_in_a_running_machine");
}

#[test]
fn evidence_the_data_does_not_allow_is_refused_where_it_is_built() {
    assert_fixture_refused(
        "indexed_family/fail/evidence_of_an_element_too_large",
        &["cannot prove what `Vector::Cons` requires of the value built here in `room`"],
    );
}

const ABOVE_ONE_IS_POSITIVE: &str = "data AboveOneIsPositive = machine(x: f64)
    requires x > 1.0f64
    ensures x > 0.0f64;

machine above_one_is_positive(x: f64)
requires x > 1.0f64
ensures x > 0.0f64 {}

machine use_step<Step: AboveOneIsPositive>(x: f64)
requires x > 1.0f64
ensures x > 0.0f64 { Step(x); }

machine main() { use_step::<above_one_is_positive>(2.0f64); }
";

fn float_theorem(directory_prefix: &str, source: &str) -> (bool, String) {
    project::check(
        directory_prefix,
        &[("main.omg", source)],
        &["--check", "main.omg"],
    )
}

#[test]
fn a_float_theorem_supplies_its_alias() {
    let (accepted, report) = float_theorem("float_theorem", ABOVE_ONE_IS_POSITIVE);
    assert!(accepted, "{report}");
}

#[test]
fn a_float_theorem_with_a_narrower_premise_cannot_supply_its_alias() {
    let source = ABOVE_ONE_IS_POSITIVE.replacen(
        "machine above_one_is_positive(x: f64)\nrequires x > 1.0f64",
        "machine above_one_is_positive(x: f64)\nrequires x > 2.0f64",
        1,
    );
    assert!(source.contains("requires x > 2.0f64"), "{source}");
    let (accepted, report) = float_theorem("float_theorem_narrower", &source);
    assert!(
        !accepted
            && report.contains(
                "explicit proof argument does not establish the complete aliased contract"
            ),
        "{report}"
    );
}

#[test]
fn a_theorem_over_another_float_format_cannot_supply_the_alias() {
    let source = ABOVE_ONE_IS_POSITIVE.replacen(
        "machine above_one_is_positive(x: f64)\nrequires x > 1.0f64\nensures x > 0.0f64",
        "machine above_one_is_positive(x: f32)\nrequires x > 1.0f32\nensures x > 0.0f32",
        1,
    );
    assert!(source.contains("above_one_is_positive(x: f32)"), "{source}");
    let (accepted, report) = float_theorem("float_theorem_format", &source);
    assert!(
        !accepted
            && (report.contains(
                "cited theorem's subjects are not the aliased contract's subjects and carriers"
            ) || report.contains(
                "this function value does not match the required function type for the destination"
            )),
        "{report}"
    );
}

#[test]
fn computed_unsigned_ranking_uses_its_carrier_and_checks_each_obligation() {
    const BUILD: &str = "use main.omg as app;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Application { name: \"rank\" };\n    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n}";
    const BOUND: &str = "requires at <= 4u64";
    const DESCENDING: &str = " -> |nat|::Nat::Descending";
    for (entry_bound, view, next, rejection) in [
        (BOUND, "", "at + 1u64", None),
        (BOUND, DESCENDING, "at + 1u64", None),
        (
            BOUND,
            "",
            "at",
            Some("a complete cycle preserves the measure on every edge"),
        ),
        (
            "",
            "",
            "at + 1u64",
            Some("exact arithmetic in machine `advance` state `entry` may overflow `u64`"),
        ),
    ] {
        let source = format!(
            "use {{omega}}/language/core/math/nat.omg;\n\
             machine advance(at: u64) -> u64 {entry_bound}\n\
             terminates by 4u64 - at{view} {{\n\
                 transition at < 4u64 {{ true -> advance({next}), _ -> at }}\n\
             }}\n\
             public machine main() crashes? Trap {{\n\
                 let answer: u64 = advance(0u64);\n\
                 transition answer == 4u64 {{ true -> ok(), _ -> failed() }}\n\
                 machine ok() {{}}\n\
                 machine failed() crashes Trap {{ crash Trap; }}\n\
             }}"
        );
        let (_, output, report) = project::stage_and_run(
            "computed-rank",
            &[("build.omg", BUILD), ("main.omg", &source)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        match rejection {
            Some(reason) => {
                assert_eq!(output.status.code(), Some(1), "{report}");
                assert!(report.contains(reason), "{report}");
            }
            None => assert!(output.status.success(), "{report}"),
        }
    }
}

const ABSTRACT_GROUP_HIERARCHY: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public trait Monoid<T> {
    machine one() -> T;
    machine mul(left: T, right: T) -> T;
    machine mul_assoc(first: T, second: T, third: T)
        ensures |proof|::Identity::<T>(mul(mul(first, second), third), mul(first, mul(second, third)));
    machine mul_one_left(value: T)
        ensures |proof|::Identity::<T>(mul(one(), value), value);
    machine mul_one_right(value: T)
        ensures |proof|::Identity::<T>(mul(value, one()), value);
}

public trait Group<T>: Monoid<T> {
    machine inv(value: T) -> T;
    machine mul_inv_left(value: T)
        ensures |proof|::Identity::<T>(mul(inv(value), value), one());
    machine mul_inv_right(value: T)
        ensures |proof|::Identity::<T>(mul(value, inv(value)), one());
}

public machine monoid_identity_unique<T, const Structure: Monoid<T>>(
    candidate: T
)
    requires |proof|::Identity::<T>(Structure::mul(candidate, Structure::one()), Structure::one())
    ensures |proof|::Identity::<T>(candidate, Structure::one())
{
    Structure::mul_one_right(candidate);
}

public machine group_left_cancel<T, const Structure: Group<T>>(
    factor: T,
    left: T,
    right: T
)
    requires |proof|::Identity::<T>(Structure::mul(factor, left), Structure::mul(factor, right))
    ensures |proof|::Identity::<T>(left, right)
{
    let inverse: T = Structure::inv(factor);
    Structure::mul_assoc(inverse, factor, left);
    Structure::mul_assoc(inverse, factor, right);
    Structure::mul_inv_left(factor);
    Structure::mul_one_left(left);
    Structure::mul_one_left(right);
}

public machine group_inv_unique<T, const Structure: Group<T>>(
    value: T,
    candidate: T
)
    requires |proof|::Identity::<T>(Structure::mul(value, candidate), Structure::one())
    ensures |proof|::Identity::<T>(candidate, Structure::inv(value))
{
    Structure::mul_inv_right(value);
    group_left_cancel::<T, Structure>(value, candidate, Structure::inv(value));
}

machine entry_start() {}
"#;

#[test]
fn abstract_trait_law_hierarchy_local_alias_composition_and_peak_rewrites_compile() {
    let (accepted, report) = project::check(
        "trait_law_hierarchy_pass",
        &[("main.omg", ABSTRACT_GROUP_HIERARCHY)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");
}

#[test]
fn abstract_trait_law_missing_citation_is_refused() {
    let source = ABSTRACT_GROUP_HIERARCHY.replacen(
        "    Structure::mul_assoc(inverse, factor, right);\n",
        "",
        1,
    );
    assert!(
        !source.contains("mul_assoc(inverse, factor, right)"),
        "{source}"
    );
    let (accepted, report) = project::check(
        "trait_law_hierarchy_missing_citation",
        &[("main.omg", &source)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains(UNPROVED), "{report}");
}

#[test]
fn abstract_trait_law_helper_citation_without_premise_is_refused() {
    let source = ABSTRACT_GROUP_HIERARCHY.replacen("    Structure::mul_inv_right(value);\n", "", 1);
    assert!(
        !source.contains("Structure::mul_inv_right(value);"),
        "{source}"
    );
    let (accepted, report) = project::check(
        "trait_law_hierarchy_missing_helper_premise",
        &[("main.omg", &source)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(
        !accepted && report.contains("a cited law's premise is not established at its citation"),
        "{report}"
    );
}

#[test]
fn abstract_trait_law_self_citation_is_refused() {
    let source = ABSTRACT_GROUP_HIERARCHY.replacen(
        "    Structure::mul_one_right(candidate);\n",
        "    monoid_identity_unique::<T, Structure>(candidate);\n",
        1,
    );
    let (accepted, report) = project::check(
        "trait_law_hierarchy_self_citation",
        &[("main.omg", &source)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(
        !accepted && report.contains("unsupported generic algebraic law"),
        "{report}"
    );
}

#[test]
fn abstract_trait_law_rejects_supertrait_argument_for_subtrait_helper() {
    let source = format!(
        "{ABSTRACT_GROUP_HIERARCHY}\n\
         public machine invalid_monoid_cancel<T, const Structure: Monoid<T>>(\n\
             factor: T,\n\
             left: T,\n\
             right: T\n\
         )\n\
             requires |proof|::Identity::<T>(Structure::mul(factor, left), Structure::mul(factor, right))\n\
             ensures |proof|::Identity::<T>(left, right)\n\
         {{\n\
             group_left_cancel::<T, Structure>(factor, left, right);\n\
         }}\n"
    );
    let (accepted, report) = project::check(
        "trait_law_hierarchy_wrong_subtrait",
        &[("main.omg", &source)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted, "{report}");
}

#[test]
fn abstract_trait_law_cross_module_helper_citation_checks_and_refuses_cycles() {
    const MAIN_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use group_lib.omg as group_lib;

public machine cross_module_inverse_unique<T, const Structure: |group_lib|::Group<T>>(
    value: T,
    candidate: T
)
    requires |proof|::Identity::<T>(Structure::mul(value, candidate), Structure::one())
    ensures |proof|::Identity::<T>(candidate, Structure::inv(value))
{
    Structure::mul_inv_right(value);
    |group_lib|::group_left_cancel::<T, Structure>(value, candidate, Structure::inv(value));
}
"#;
    let (accepted, report) = project::check(
        "trait_law_cross_module_helper_pass",
        &[
            ("group_lib.omg", ABSTRACT_GROUP_HIERARCHY),
            ("main.omg", MAIN_PASS),
        ],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    let main_missing_premise = MAIN_PASS.replacen("    Structure::mul_inv_right(value);\n", "", 1);
    let (accepted, report) = project::check(
        "trait_law_cross_module_helper_missing_premise",
        &[
            ("group_lib.omg", ABSTRACT_GROUP_HIERARCHY),
            ("main.omg", &main_missing_premise),
        ],
        &["--check", "--verify", "main.omg"],
    );
    assert!(
        !accepted && report.contains("a cited law's premise is not established at its citation"),
        "{report}"
    );

    const MUTUAL_CYCLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use group_lib.omg as group_lib;

public machine cycle_a<T, const Structure: |group_lib|::Group<T>>(x: T)
    ensures |proof|::Identity::<T>(x, Structure::one())
{
    cycle_b::<T, Structure>(x);
}

public machine cycle_b<T, const Structure: |group_lib|::Group<T>>(x: T)
    ensures |proof|::Identity::<T>(x, Structure::one())
{
    cycle_a::<T, Structure>(x);
}
"#;
    let (accepted, report) = project::check(
        "trait_law_mutual_cycle_refused",
        &[
            ("group_lib.omg", ABSTRACT_GROUP_HIERARCHY),
            ("main.omg", MUTUAL_CYCLE),
        ],
        &["--check", "--verify", "main.omg"],
    );
    assert!(
        !accepted && report.contains("unsupported generic algebraic law"),
        "{report}"
    );
}

#[test]
fn generic_identity_laws_check_pure_carrier_and_refuse_unchecked_generic_struct() {
    const PURE_CARRIER_PASS: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public machine identity_refl<Carrier>(value: Carrier)
    ensures |proof|::Identity::<Carrier>(value, value)
{
}

public machine identity_symm<Carrier>(left: Carrier, right: Carrier)
    requires |proof|::Identity::<Carrier>(left, right)
    ensures |proof|::Identity::<Carrier>(right, left)
{
}

public machine identity_trans<Carrier>(left: Carrier, middle: Carrier, right: Carrier)
    requires |proof|::Identity::<Carrier>(left, middle), |proof|::Identity::<Carrier>(middle, right)
    ensures |proof|::Identity::<Carrier>(left, right)
{
}
"#;
    let (accepted, report) = project::check(
        "generic_identity_pure_carrier_pass",
        &[("main.omg", PURE_CARRIER_PASS)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    const PURE_CARRIER_FALSE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public machine false_carrier_law<Carrier>(left: Carrier, right: Carrier)
    ensures |proof|::Identity::<Carrier>(left, right)
{
}
"#;
    let (accepted, report) = project::check(
        "generic_identity_pure_carrier_false",
        &[("main.omg", PURE_CARRIER_FALSE)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(
        !accepted && report.contains("no available equality proves the stated Identity"),
        "{report}"
    );

    const UNCHECKED_GENERIC_STRUCT: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

public trait Ring<T> {
    machine zero() -> T reaches none;
    machine add(a: T, b: T) -> T reaches none;
}

public data Pair<R> {
    re: R;
    im: R;
}

public machine pair_zero<R, const S: Ring<R>>() -> Pair<R> reaches none {
    Pair { re: S::zero(), im: S::zero() }
}

public machine pair_add<R, const S: Ring<R>>(a: Pair<R>, b: Pair<R>) -> Pair<R> reaches none {
    Pair { re: S::add(a.re, b.re), im: S::add(a.im, b.im) }
}

public machine false_theorem<R, const S: Ring<R>>(a: Pair<R>, b: Pair<R>)
    ensures |proof|::Identity::<Pair<R>>(pair_add::<R, S>(a, b), pair_zero::<R, S>())
{
}
"#;
    let (accepted, report) = project::check(
        "generic_identity_unchecked_struct_refused",
        &[("main.omg", UNCHECKED_GENERIC_STRUCT)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(
        !accepted
            && report.contains(
                "uninstantiated generic machine `false_theorem` declares an `Identity` ensures contract"
            ),
        "{report}"
    );
}

#[test]
fn named_nat_arithmetic_relation_shares_carrier_declaration_with_structural_laws() {
    const VALID: &str = "\
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let DividesWith(divisor: |nat|::Nat, quotient: |nat|::Nat, value: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(|nat|::mul(divisor, quotient), value);

public let SumEquals(left: |nat|::Nat, right: |nat|::Nat, total: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(|nat|::add(left, right), total);

public machine divides_self(value: |nat|::Nat)
    ensures DividesWith(value, |nat|::Nat::Succ { prev: |nat|::Nat::Zero }, value)
{
    |nat|::mul_comm(value, |nat|::Nat::Succ { prev: |nat|::Nat::Zero });
    |nat|::add_zero_right(value);
}

public machine sum_zero_right(value: |nat|::Nat)
    ensures SumEquals(value, |nat|::Nat::Zero, value)
{
    |nat|::add_zero_right(value);
}
";
    let (accepted, report) = project::check(
        "named_nat_arithmetic_relation_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    const FALSE_CLAIM: &str = "\
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

public let DividesWith(divisor: |nat|::Nat, quotient: |nat|::Nat, value: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(|nat|::mul(divisor, quotient), value);

public machine bad_divides_self(value: |nat|::Nat)
    ensures DividesWith(value, |nat|::Nat::Zero, value)
{
    |nat|::mul_comm(value, |nat|::Nat::Zero);
}
";
    let (accepted, report) = project::check(
        "named_nat_arithmetic_relation_refused",
        &[("main.omg", FALSE_CLAIM)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains(UNPROVED), "{report}");
}

#[test]
fn quotient_plain_data_recursion_and_structural_induction_and_refusals() {
    const VALID: &str = "\
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data RealList {
    case Empty;
    case Cons(head: |real|::Real, tail: RealList);
}

public machine sum_list(items: RealList) -> |real|::Real
    terminates by items
{
    let outcome: |real|::Real = match items {
        RealList::Empty -> |real|::zero(),
        RealList::Cons { head, tail } -> |real|::add(head, sum_list(tail))
    };
    outcome
}

public machine sum_abs(items: RealList) -> |real|::Real
    terminates by items
{
    let outcome: |real|::Real = match items {
        RealList::Empty -> |real|::zero(),
        RealList::Cons { head, tail } -> |real|::add(|real|::abs(head), sum_abs(tail))
    };
    outcome
}

public machine scale_list(factor: |real|::Real, items: RealList) -> RealList
    terminates by items
{
    let outcome: RealList = match items {
        RealList::Empty -> RealList::Empty,
        RealList::Cons { head, tail } -> RealList::Cons {
            head: |real|::multiply(factor, head),
            tail: scale_list(factor, tail)
        }
    };
    outcome
}

public machine sum_scale(factor: |real|::Real, items: RealList)
    terminates by items
    ensures |proof|::Identity::<|real|::Real>(
        sum_list(scale_list(factor, items)),
        |real|::multiply(factor, sum_list(items))
    )
{
    transition items {
        RealList::Empty -> empty_case(factor),
        RealList::Cons { head, tail } -> cons_case(factor, head, tail)
    }

    machine empty_case(factor: |real|::Real) {
        |real|::mul_zero_right(factor);
    }

    machine cons_case(factor: |real|::Real, head: |real|::Real, tail: RealList) {
        sum_scale(factor, tail);
        |real|::mul_add_left(factor, head, sum_list(tail));
    }
}

public machine abs_sum_le_sum_abs(items: RealList)
    terminates by items
    ensures |real|::Le(|real|::abs(sum_list(items)), sum_abs(items))
{
    transition items {
        RealList::Empty -> empty_case(),
        RealList::Cons { head, tail } -> cons_case(head, tail)
    }

    machine empty_case() {
        |real|::abs_zero();
        |real|::le_refl(|real|::zero());
    }

    machine cons_case(head: |real|::Real, tail: RealList) {
        abs_sum_le_sum_abs(tail);
        |real|::abs_add_le(head, sum_list(tail));
        |real|::add_le_add_left(|real|::abs(sum_list(tail)), sum_abs(tail), |real|::abs(head));
        |real|::le_trans(
            |real|::abs(|real|::add(head, sum_list(tail))),
            |real|::add(|real|::abs(head), |real|::abs(sum_list(tail))),
            |real|::add(|real|::abs(head), sum_abs(tail))
        );
    }
}

public machine pow_real(base: |real|::Real, exponent: |nat|::Nat) -> |real|::Real
    terminates by exponent
{
    let outcome: |real|::Real = match exponent {
        |nat|::Nat::Zero -> |real|::one(),
        |nat|::Nat::Succ { prev } -> |real|::multiply(base, pow_real(base, prev))
    };
    outcome
}

public machine pow_real_add(base: |real|::Real, left: |nat|::Nat, right: |nat|::Nat)
    terminates by left
    ensures |proof|::Identity::<|real|::Real>(
        pow_real(base, |nat|::add(left, right)),
        |real|::multiply(pow_real(base, left), pow_real(base, right))
    )
{
    transition left {
        |nat|::Nat::Zero -> zero_case(base, right),
        |nat|::Nat::Succ { prev } -> succ_case(base, prev, right)
    }

    machine zero_case(base: |real|::Real, right: |nat|::Nat) {
        |real|::mul_one_left(pow_real(base, right));
    }

    machine succ_case(base: |real|::Real, prev: |nat|::Nat, right: |nat|::Nat) {
        pow_real_add(base, prev, right);
        |real|::mul_assoc(base, pow_real(base, prev), pow_real(base, right));
    }
}
";
    let (accepted, report) = project::check(
        "quotient_plain_data_induction_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed 1: omitting the inductive hypothesis must be refused.
    let missing_ih = VALID.replace("        abs_sum_le_sum_abs(tail);\n", "");
    let (accepted, report) = project::check(
        "quotient_plain_data_induction_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");

    // Fail-closed 2: false scaling identity must be refused.
    let false_scale = VALID.replace(
        "|real|::multiply(factor, sum_list(items))",
        "sum_list(items)",
    );
    let (accepted, report) = project::check(
        "quotient_plain_data_induction_false_scale",
        &[("main.omg", &false_scale)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn quotient_record_list_identity_induction_and_refusal() {
    const VALID: &str = "\
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data PairReal {
    first: |real|::Real;
    second: |real|::Real;
}

public data PairList {
    case Empty;
    case Cons(head: PairReal, tail: PairList);
}

public machine pair_zero() -> PairReal {
    PairReal { first: |real|::zero(), second: |real|::zero() }
}

public machine pair_add(left: PairReal, right: PairReal) -> PairReal {
    PairReal {
        first: |real|::add(left.first, right.first),
        second: |real|::add(left.second, right.second)
    }
}

public machine append_pairs(left: PairList, right: PairList) -> PairList
    terminates by left
{
    let outcome: PairList = match left {
        PairList::Empty -> right,
        PairList::Cons { head, tail } -> PairList::Cons {
            head: head,
            tail: append_pairs(tail, right)
        }
    };
    outcome
}

public machine sum_pairs(items: PairList) -> PairReal
    terminates by items
{
    let outcome: PairReal = match items {
        PairList::Empty -> pair_zero(),
        PairList::Cons { head, tail } -> pair_add(head, sum_pairs(tail))
    };
    outcome
}

public machine pair_eq(left: PairReal, right: PairReal)
    requires
        |proof|::Identity::<|real|::Real>(left.first, right.first),
        |proof|::Identity::<|real|::Real>(left.second, right.second)
    ensures |proof|::Identity::<PairReal>(left, right)
{
}

public machine sum_pairs_append(left: PairList, right: PairList)
    terminates by left
    ensures |proof|::Identity::<PairReal>(
        sum_pairs(append_pairs(left, right)),
        pair_add(sum_pairs(left), sum_pairs(right))
    )
{
    transition left {
        PairList::Empty -> empty_case(right),
        PairList::Cons { head, tail } -> cons_case(head, tail, right)
    }

    machine empty_case(right: PairList) {
        |real|::add_zero_left(sum_pairs(right).first);
        |real|::add_zero_left(sum_pairs(right).second);
        pair_eq(sum_pairs(right), pair_add(pair_zero(), sum_pairs(right)));
    }

    machine cons_case(head: PairReal, tail: PairList, right: PairList) {
        sum_pairs_append(tail, right);
        |real|::add_assoc(head.first, sum_pairs(tail).first, sum_pairs(right).first);
        |real|::add_assoc(head.second, sum_pairs(tail).second, sum_pairs(right).second);
        pair_eq(
            pair_add(head, pair_add(sum_pairs(tail), sum_pairs(right))),
            pair_add(pair_add(head, sum_pairs(tail)), sum_pairs(right))
        );
    }
}

public machine cite_sum_pairs_append(left: PairList, right: PairList)
    ensures |proof|::Identity::<|real|::Real>(
        sum_pairs(append_pairs(left, right)).first,
        |real|::add(sum_pairs(left).first, sum_pairs(right).first)
    )
{
    sum_pairs_append(left, right);
}
";
    let (accepted, report) = project::check(
        "quotient_record_list_identity_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the inductive hypothesis must be refused.
    let missing_ih = VALID.replace("        sum_pairs_append(tail, right);\n", "");
    let (accepted, report) = project::check(
        "quotient_record_list_identity_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn quotient_local_callable_sequence_and_telescoping_refusal() {
    const VALID: &str = "\
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data RealSeq = machine(index: |nat|::Nat) -> |real|::Real reaches none;

public machine diff_sum(seq: RealSeq, count: |nat|::Nat) -> |real|::Real
    terminates by count
{
    let outcome: |real|::Real = match count {
        |nat|::Nat::Zero -> |real|::zero(),
        |nat|::Nat::Succ { prev } -> |real|::add(
            diff_sum(seq, prev),
            |real|::subtract(invoke seq(|nat|::Nat::Succ { prev: prev }), invoke seq(prev))
        )
    };
    outcome
}

public machine telescoping(seq: RealSeq, count: |nat|::Nat)
    terminates by count
    ensures |proof|::Identity::<|real|::Real>(
        diff_sum(seq, count),
        |real|::subtract(invoke seq(count), invoke seq(|nat|::Nat::Zero))
    )
{
    transition count {
        |nat|::Nat::Zero -> zero_case(seq),
        |nat|::Nat::Succ { prev } -> succ_case(seq, prev)
    }

    machine zero_case(seq: RealSeq) {
        |real|::add_neg_right(invoke seq(|nat|::Nat::Zero));
    }

    machine succ_case(seq: RealSeq, prev: |nat|::Nat) {
        telescoping(seq, prev);
        |real|::add_comm(
            |real|::subtract(invoke seq(prev), invoke seq(|nat|::Nat::Zero)),
            |real|::subtract(invoke seq(|nat|::Nat::Succ { prev: prev }), invoke seq(prev))
        );
        |real|::add_assoc(
            invoke seq(|nat|::Nat::Succ { prev: prev }),
            |real|::negate(invoke seq(prev)),
            |real|::subtract(invoke seq(prev), invoke seq(|nat|::Nat::Zero))
        );
        |real|::add_assoc(
            |real|::negate(invoke seq(prev)),
            invoke seq(prev),
            |real|::negate(invoke seq(|nat|::Nat::Zero))
        );
        |real|::add_neg_left(invoke seq(prev));
        |real|::add_zero_left(|real|::negate(invoke seq(|nat|::Nat::Zero)));
    }
}
";
    let (accepted, report) = project::check(
        "quotient_local_callable_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the inductive hypothesis must be refused.
    let missing_ih = VALID.replace("        telescoping(seq, prev);\n", "");
    let (accepted, report) = project::check(
        "quotient_local_callable_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn payload_recursive_nat_list_induction_and_refusal() {
    const VALID: &str = "\
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;

public data NatList {
    case Empty;
    case Cons(head: |nat|::Nat, tail: NatList);
}

public machine nat_list_append(left: NatList, right: NatList) -> NatList
    terminates by left
{
    let outcome: NatList = match left {
        NatList::Empty -> right,
        NatList::Cons { head, tail } -> NatList::Cons { head: head, tail: nat_list_append(tail, right) }
    };
    outcome
}

public machine nat_list_sum(items: NatList) -> |nat|::Nat
    terminates by items
{
    let outcome: |nat|::Nat = match items {
        NatList::Empty -> |nat|::Nat::Zero,
        NatList::Cons { head, tail } -> |nat|::add(head, nat_list_sum(tail))
    };
    outcome
}

public machine nat_list_sum_append(left: NatList, right: NatList)
    terminates by left
    ensures |proof|::Identity::<|nat|::Nat>(
        nat_list_sum(nat_list_append(left, right)),
        |nat|::add(nat_list_sum(left), nat_list_sum(right))
    )
{
    transition left {
        NatList::Empty -> empty_case(),
        NatList::Cons { head, tail } -> cons_case(head, tail, right)
    }

    machine empty_case() {
    }

    machine cons_case(head: |nat|::Nat, tail: NatList, right: NatList) {
        nat_list_sum_append(tail, right);
        |nat|::add_assoc(head, nat_list_sum(tail), nat_list_sum(right));
    }
}
";
    let (accepted, report) = project::check(
        "payload_recursive_nat_list_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the inductive hypothesis must be refused.
    let missing_ih = VALID.replace("        nat_list_sum_append(tail, right);\n", "");
    let (accepted, report) = project::check(
        "payload_recursive_nat_list_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn quotient_enum_case_split_nested_proof_steps_and_refusal() {
    const VALID: &str = "\
use {omega}/language/core/math/real.omg as real;
use {omega}/language/core/proof/foundation.omg as proof;

public data StepDirection {
    case Plus;
    case Minus;
    case Zero;
}

public machine invert_direction(direction: StepDirection) -> StepDirection {
    let outcome: StepDirection = match direction {
        StepDirection::Plus -> StepDirection::Minus,
        StepDirection::Minus -> StepDirection::Plus,
        StepDirection::Zero -> StepDirection::Zero
    };
    outcome
}

public machine direction_value(direction: StepDirection) -> |real|::Real {
    let outcome: |real|::Real = match direction {
        StepDirection::Plus -> |real|::one(),
        StepDirection::Minus -> |real|::negate(|real|::one()),
        StepDirection::Zero -> |real|::zero()
    };
    outcome
}

machine direction_invert_negates_value(direction: StepDirection)
    ensures |proof|::Identity::<|real|::Real>(
        direction_value(invert_direction(direction)),
        |real|::negate(direction_value(direction))
    )
{
    transition direction {
        StepDirection::Plus -> plus_case(),
        StepDirection::Minus -> minus_case(),
        StepDirection::Zero -> zero_case()
    }

    machine plus_case() {
    }

    machine minus_case() {
        |real|::negate_involutive(|real|::one());
    }

    machine zero_case() {
        |real|::negate_zero();
    }
}
";
    let (accepted, report) = project::check(
        "quotient_enum_case_split_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the citation in `minus_case` must be refused.
    let missing_citation = VALID.replace("        |real|::negate_involutive(|real|::one());\n", "");
    let (accepted, report) = project::check(
        "quotient_enum_case_split_missing_citation",
        &[("main.omg", &missing_citation)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn non_recursive_variant_sum_nat_helpers_and_refusal() {
    const VALID: &str = "\
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;

public data PrimePiece {
    case Sphere;
    case Handle;
    case Quotient(order_minus_two: |nat|::Nat);
}

public data PieceList {
    case Empty;
    case Cons(head: PrimePiece, tail: PieceList);
}

public data UnitTag {
    case LeftTag;
    case RightTag;
}

public machine unit_tag_weight(tag: UnitTag) -> |nat|::Nat {
    let outcome: |nat|::Nat = match tag {
        UnitTag::LeftTag -> |nat|::Nat::Zero,
        UnitTag::RightTag -> |nat|::Nat::Succ { prev: |nat|::Nat::Zero }
    };
    outcome
}

public machine piece_betti(piece: PrimePiece) -> |nat|::Nat {
    let outcome: |nat|::Nat = match piece {
        PrimePiece::Sphere -> |nat|::Nat::Zero,
        PrimePiece::Handle -> |nat|::Nat::Succ { prev: |nat|::Nat::Zero },
        PrimePiece::Quotient { order_minus_two as _ } -> |nat|::Nat::Zero
    };
    outcome
}

public machine list_append(left: PieceList, right: PieceList) -> PieceList
    terminates by left
{
    let outcome: PieceList = match left {
        PieceList::Empty -> right,
        PieceList::Cons { head, tail } -> PieceList::Cons { head: head, tail: list_append(tail, right) }
    };
    outcome
}

public machine list_betti(items: PieceList) -> |nat|::Nat
    terminates by items
{
    let outcome: |nat|::Nat = match items {
        PieceList::Empty -> |nat|::Nat::Zero,
        PieceList::Cons { head, tail } -> |nat|::add(piece_betti(head), list_betti(tail))
    };
    outcome
}

public machine unit_tag_add_zero(tag: UnitTag)
    ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(unit_tag_weight(tag), |nat|::Nat::Zero), unit_tag_weight(tag))
{
    |nat|::add_zero_right(unit_tag_weight(tag));
}

public machine list_betti_append(left: PieceList, right: PieceList)
    terminates by left
    ensures |proof|::Identity::<|nat|::Nat>(list_betti(list_append(left, right)), |nat|::add(list_betti(left), list_betti(right)))
{
    transition left {
        PieceList::Empty -> empty_case(),
        PieceList::Cons { head, tail } -> cons_case(head, tail, right)
    }

    machine empty_case() {
    }

    machine cons_case(head: PrimePiece, tail: PieceList, right: PieceList) {
        list_betti_append(tail, right);
        |nat|::add_assoc(piece_betti(head), list_betti(tail), list_betti(right));
    }
}
";
    let (accepted, report) = project::check(
        "non_recursive_variant_sum_nat_helpers_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the inductive hypothesis must be refused.
    let missing_ih = VALID.replace("        list_betti_append(tail, right);\n", "");
    let (accepted, report) = project::check(
        "non_recursive_variant_sum_nat_helpers_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn unit_enum_identity_laws_and_refusal() {
    const VALID: &str = "\
use {omega}/language/core/proof/foundation.omg as proof;

public data Rem4 {
    case R0;
    case R1;
    case R2;
    case R3;
}

public machine rem4_succ(value: Rem4) -> Rem4 {
    let outcome: Rem4 = match value {
        Rem4::R0 -> Rem4::R1,
        Rem4::R1 -> Rem4::R2,
        Rem4::R2 -> Rem4::R3,
        Rem4::R3 -> Rem4::R0
    };
    outcome
}

public machine rem4_add(left: Rem4, right: Rem4) -> Rem4 {
    let outcome: Rem4 = match left {
        Rem4::R0 -> right,
        Rem4::R1 -> rem4_succ(right),
        Rem4::R2 -> rem4_succ(rem4_succ(right)),
        Rem4::R3 -> rem4_succ(rem4_succ(rem4_succ(right)))
    };
    outcome
}

machine rem4_succ_four(value: Rem4)
    ensures |proof|::Identity::<Rem4>(rem4_succ(rem4_succ(rem4_succ(rem4_succ(value)))), value)
{
    transition value {
        Rem4::R0 -> case_zero(),
        Rem4::R1 -> case_one(),
        Rem4::R2 -> case_two(),
        Rem4::R3 -> case_three()
    }

    machine case_zero() {}
    machine case_one() {}
    machine case_two() {}
    machine case_three() {}
}

public machine rem4_add_succ_left(left: Rem4, right: Rem4)
    ensures |proof|::Identity::<Rem4>(rem4_add(rem4_succ(left), right), rem4_succ(rem4_add(left, right)))
{
    transition left {
        Rem4::R0 -> case_zero(),
        Rem4::R1 -> case_one(),
        Rem4::R2 -> case_two(),
        Rem4::R3 -> case_three(right)
    }

    machine case_zero() {}
    machine case_one() {}
    machine case_two() {}

    machine case_three(right: Rem4) {
        rem4_succ_four(right);
    }
}
";
    let (accepted, report) = project::check(
        "unit_enum_identity_laws_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the `rem4_succ_four(right)` citation in `case_three`
    // must be refused by Stage 06.
    let missing_cite = VALID.replace("        rem4_succ_four(right);\n", "");
    let (accepted, report) = project::check(
        "unit_enum_identity_laws_missing_cite",
        &[("main.omg", &missing_cite)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn nat_to_unit_enum_identity_law_and_refusal() {
    const VALID: &str = "\
use {omega}/language/core/math/nat.omg;
use {omega}/language/core/proof/foundation.omg as proof;

public data Rem4 [copy] {
    case R0;
    case R1;
    case R2;
    case R3;
}

public machine rem4_succ(value: Rem4) -> Rem4 {
    let outcome: Rem4 = match value {
        Rem4::R0 -> Rem4::R1,
        Rem4::R1 -> Rem4::R2,
        Rem4::R2 -> Rem4::R3,
        Rem4::R3 -> Rem4::R0
    };
    outcome
}

public machine rem4_add(left: Rem4, right: Rem4) -> Rem4 {
    let outcome: Rem4 = match left {
        Rem4::R0 -> right,
        Rem4::R1 -> rem4_succ(right),
        Rem4::R2 -> rem4_succ(rem4_succ(right)),
        Rem4::R3 -> rem4_succ(rem4_succ(rem4_succ(right)))
    };
    outcome
}

public machine nat_mod4(count: |nat|::Nat) -> Rem4
    terminates by count
{
    let outcome: Rem4 = match count {
        |nat|::Nat::Zero -> Rem4::R0,
        |nat|::Nat::Succ { prev } -> rem4_succ(nat_mod4(prev))
    };
    outcome
}

machine rem4_succ_four(value: Rem4)
    ensures |proof|::Identity::<Rem4>(rem4_succ(rem4_succ(rem4_succ(rem4_succ(value)))), value)
{
    transition value {
        Rem4::R0 -> case_zero(),
        Rem4::R1 -> case_one(),
        Rem4::R2 -> case_two(),
        Rem4::R3 -> case_three()
    }

    machine case_zero() {}
    machine case_one() {}
    machine case_two() {}
    machine case_three() {}
}

machine rem4_add_succ_left(left: Rem4, right: Rem4)
    ensures |proof|::Identity::<Rem4>(rem4_add(rem4_succ(left), right), rem4_succ(rem4_add(left, right)))
{
    transition left {
        Rem4::R0 -> case_zero(),
        Rem4::R1 -> case_one(),
        Rem4::R2 -> case_two(),
        Rem4::R3 -> case_three(right)
    }

    machine case_zero() {}
    machine case_one() {}
    machine case_two() {}

    machine case_three(right: Rem4) {
        rem4_succ_four(right);
    }
}

public machine nat_mod4_add_hom(left: |nat|::Nat, right: |nat|::Nat)
    terminates by left
    ensures |proof|::Identity::<Rem4>(nat_mod4(|nat|::add(left, right)), rem4_add(nat_mod4(left), nat_mod4(right)))
{
    transition left {
        |nat|::Nat::Zero -> case_zero(),
        |nat|::Nat::Succ { prev } -> case_succ(prev, right)
    }

    machine case_zero() {}

    machine case_succ(prev: |nat|::Nat, right: |nat|::Nat) {
        nat_mod4_add_hom(prev, right);
        rem4_add_succ_left(nat_mod4(prev), nat_mod4(right));
    }
}
";
    let (accepted, report) = project::check(
        "nat_to_unit_enum_identity_law_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the inductive hypothesis must be refused by Stage 06.
    let missing_ih = VALID.replace("        nat_mod4_add_hom(prev, right);\n", "");
    let (accepted, report) = project::check(
        "nat_to_unit_enum_identity_law_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn pass2_recursive_transition_nested_arm_and_refusal() {
    const VALID: &str = r#"use {omega}/language/core/math/nat.omg;
use {omega}/language/core/proof/foundation.omg as proof;

public data PrimePiece {
    case Sphere;
    case Quotient(order: |nat|::Nat);
}

public data ComponentList {
    case Empty;
    case Cons(head: PrimePiece, tail: ComponentList);
}

machine piece_weight(piece: PrimePiece) -> |nat|::Nat {
    transition piece {
        PrimePiece::Sphere -> sphere_case(),
        PrimePiece::Quotient { order } -> quotient_case()
    }

    machine sphere_case() -> |nat|::Nat {
        |nat|::Nat::Zero
    }

    machine quotient_case() -> |nat|::Nat {
        |nat|::Nat::Succ { prev: |nat|::Nat::Zero }
    }
}

public machine component_count(list: ComponentList) -> |nat|::Nat
    terminates by list
{
    transition list {
        ComponentList::Empty -> empty_case(),
        ComponentList::Cons { head, tail } -> cons_case(head, tail)
    }

    machine empty_case() -> |nat|::Nat {
        |nat|::Nat::Zero
    }

    machine cons_case(head: PrimePiece, tail: ComponentList) -> |nat|::Nat {
        |nat|::add(piece_weight(head), component_count(tail))
    }
}

public machine component_concat(left: ComponentList, right: ComponentList) -> ComponentList
    terminates by left
{
    transition left {
        ComponentList::Empty -> empty_case(right),
        ComponentList::Cons { head, tail } -> cons_case(head, tail, right)
    }

    machine empty_case(right: ComponentList) -> ComponentList {
        right
    }

    machine cons_case(head: PrimePiece, tail: ComponentList, right: ComponentList) -> ComponentList {
        ComponentList::Cons { head: head, tail: component_concat(tail, right) }
    }
}

public machine sphere_unit_count(rest: ComponentList)
    ensures |proof|::Identity::<|nat|::Nat>(
        component_count(ComponentList::Cons { head: PrimePiece::Sphere, tail: rest }),
        component_count(rest)
    )
{
}

public machine concat_count_additive(left: ComponentList, right: ComponentList)
    terminates by left
    ensures |proof|::Identity::<|nat|::Nat>(
        component_count(component_concat(left, right)),
        |nat|::add(component_count(left), component_count(right))
    )
{
    transition left {
        ComponentList::Empty -> empty_case(),
        ComponentList::Cons { head, tail } -> cons_case(head, tail, right)
    }

    machine empty_case() {}

    machine cons_case(head: PrimePiece, tail: ComponentList, right: ComponentList) {
        concat_count_additive(tail, right);
        |nat|::add_assoc(piece_weight(head), component_count(tail), component_count(right));
    }
}
"#;
    let (accepted, report) = project::check(
        "pass2_recursive_transition_nested_arm_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed: omitting the inductive hypothesis must be refused by Stage 06.
    let missing_ih = VALID.replace("        concat_count_additive(tail, right);\n", "");
    let (accepted, report) = project::check(
        "pass2_recursive_transition_nested_arm_missing_ih",
        &[("main.omg", &missing_ih)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");

    // Fail-closed: a false unit claim on a non-zero variant must be refused.
    let bogus_unit = VALID.replace(
        "head: PrimePiece::Sphere, tail: rest",
        "head: PrimePiece::Quotient { order: |nat|::Nat::Zero }, tail: rest",
    );
    let (accepted, report) = project::check(
        "pass2_recursive_transition_nested_arm_bogus_unit",
        &[("main.omg", &bogus_unit)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}

#[test]
fn out_of_order_real_citation_fast_first_admission_and_refusal() {
    const VALID: &str = r#"
use {omega}/language/core/math/real.omg;
use {omega}/language/core/proof/foundation.omg as proof;

public machine out_of_order_real_chain(
    lower: |real|::Real,
    middle: |real|::Real,
    upper: |real|::Real,
    scalar: |real|::Real,
    scale: |real|::Real
)
    requires |real|::Le(lower, middle), |real|::Le(middle, upper), |proof|::Identity::<|real|::Real>(scalar, |real|::add(|real|::add(|real|::add(lower, middle), upper), |real|::add(|real|::add(lower, middle), upper))), |real|::Le(|real|::negate(|real|::multiply(scale, scalar)), lower)
    ensures |real|::Le(|real|::negate(|real|::multiply(scale, scalar)), upper)
{
    let scaled: |real|::Real = |real|::multiply(scale, scalar);
    let neg_scaled: |real|::Real = |real|::negate(scaled);
    |real|::negate_add(scaled, scaled);
    |real|::add_comm(|real|::negate(|real|::add(scaled, scaled)), upper);
    |real|::add_assoc(upper, |real|::negate(|real|::add(scaled, scaled)), |real|::add(scaled, scaled));
    |real|::add_neg_right(|real|::add(scaled, scaled));
    |real|::add_zero_right(upper);
    // Downstream citation appears before the upstream citation establishing its premise.
    |real|::le_trans(neg_scaled, middle, upper);
    |real|::le_trans(neg_scaled, lower, middle);
}
"#;
    let (accepted, report) = project::check(
        "out_of_order_real_citation_valid",
        &[("main.omg", VALID)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(accepted, "{report}");

    // Fail-closed twin: dropping the upstream `le_trans` must be refused after full-budget escalation.
    let missing_upstream = VALID.replace("    |real|::le_trans(neg_scaled, lower, middle);\n", "");
    let (accepted, report) = project::check(
        "out_of_order_real_citation_missing_upstream",
        &[("main.omg", &missing_upstream)],
        &["--check", "--verify", "main.omg"],
    );
    assert!(!accepted && report.contains("cannot prove"), "{report}");
}
