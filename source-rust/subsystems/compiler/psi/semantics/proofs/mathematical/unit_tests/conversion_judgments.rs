// Unit tests for public conversion operand formation, strict proof irrelevance, delta congruence, and speculative spine fallback.

use super::{
    apply, default_budget, empty, lambda, pi, squash, squash_intro, two, two_one, two_zero,
    type_sort,
};
use crate::{
    Budget, Context, CoreError, Declaration, Level, Sort, Term, TermArena, check_signature,
    convertible, convertible_retaining,
};

#[test]
fn public_conversion_forms_both_operands_before_reduction() {
    let mut arena = TermArena::new();
    let context = Context::empty();
    let two = two(&mut arena);
    let zero = two_zero(&mut arena);
    let empty = empty(&mut arena);
    let good_function = lambda(&mut arena, two, two);
    let good = apply(&mut arena, good_function, zero);
    let bad_function = lambda(&mut arena, empty, two);
    let bad = apply(&mut arena, bad_function, zero);
    let shared = type_sort(&mut arena, 0);

    for (name, left, right, valid) in [
        ("formed", good, two, true),
        ("left argument", bad, two, false),
        ("right argument", two, bad, false),
        ("reflexive malformed term", bad, bad, false),
    ] {
        let observed = convertible(
            &mut arena,
            &context,
            left,
            right,
            shared,
            &mut default_budget(),
        );
        if valid {
            assert_eq!(observed, Ok(true), "{name}");
        } else {
            assert!(
                matches!(observed, Err(CoreError::ArgumentTypeMismatch { .. })),
                "{name}: {observed:?}"
            );
        }
    }

    assert!(matches!(
        convertible(&mut arena, &context, bad, bad, zero, &mut default_budget()),
        Err(CoreError::NotASort { term, .. }) if term == zero
    ));
}

#[test]
fn public_conversion_forms_both_strict_proofs_before_irrelevance() {
    let mut arena = TermArena::new();
    let context = Context::empty();
    let two = two(&mut arena);
    let zero = two_zero(&mut arena);
    let one = two_one(&mut arena);
    let proposition = squash(&mut arena, two);
    let left_proof = squash_intro(&mut arena, two, zero);
    let right_proof = squash_intro(&mut arena, two, one);
    for (name, left, right, valid) in [
        ("formed proofs", left_proof, right_proof, true),
        ("left is a value", zero, right_proof, false),
        ("right is a value", left_proof, zero, false),
        ("reflexive value", zero, zero, false),
    ] {
        let observed = convertible(
            &mut arena,
            &context,
            left,
            right,
            proposition,
            &mut default_budget(),
        );
        if valid {
            assert_eq!(observed, Ok(true), "{name}");
        } else {
            assert!(
                matches!(observed, Err(CoreError::TypeMismatch { .. })),
                "{name}: {observed:?}"
            );
        }
    }
    assert_eq!(
        convertible(&mut arena, &context, zero, one, two, &mut default_budget()),
        Ok(false)
    );
}

#[test]
fn public_retaining_conversion_checks_operands_and_keeps_opaque_heads() {
    for valid in [true, false] {
        let mut arena = TermArena::new();
        let mut budget = default_budget();
        let two = two(&mut arena);
        let zero = two_zero(&mut arena);
        let domain = if valid { two } else { empty(&mut arena) };
        let shared = type_sort(&mut arena, 0);
        let function_type = pi(&mut arena, domain, shared);
        let body = lambda(&mut arena, domain, two);
        let signature = check_signature(
            &mut arena,
            &[Declaration::definition(0, function_type, body)],
            &mut budget,
        )
        .expect("the function declaration itself is well-typed");
        let context = Context::empty().with_signature(signature);
        let function = arena.insert(Term::Constant {
            declaration: 0,
            levels: Vec::new(),
        });
        let application = apply(&mut arena, function, zero);
        for (name, left, right, opaque_equal) in [
            ("left application", application, two, false),
            ("right application", two, application, false),
            ("same application", application, application, true),
        ] {
            let ordinary = convertible(&mut arena, &context, left, right, shared, &mut budget);
            let retained = convertible_retaining(
                &mut arena,
                &context,
                left,
                right,
                shared,
                &mut budget,
                &|declaration| declaration == 0,
            );
            if valid {
                assert_eq!(ordinary, Ok(true), "{name}");
                assert_eq!(retained, Ok(opaque_equal), "{name}");
            } else {
                assert!(
                    matches!(ordinary, Err(CoreError::ArgumentTypeMismatch { .. })),
                    "{name}: {ordinary:?}"
                );
                assert!(
                    matches!(retained, Err(CoreError::ArgumentTypeMismatch { .. })),
                    "{name}: {retained:?}"
                );
            }
        }
    }
}

#[test]
fn public_conversion_checks_level_arity_before_reflexivity() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let shared = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let signature = check_signature(
        &mut arena,
        &[Declaration::assumption(2, shared)],
        &mut budget,
    )
    .unwrap();
    let context = Context::with_level_arity(2).with_signature(signature);
    let malformed = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![Level::Parameter(0)],
    });
    assert!(matches!(
        convertible(
            &mut arena,
            &context,
            malformed,
            malformed,
            shared,
            &mut budget,
        ),
        Err(CoreError::DeclarationArityMismatch {
            declaration: 0,
            expected: 2,
            supplied: 1,
        })
    ));
    assert!(matches!(
        convertible_retaining(
            &mut arena,
            &context,
            malformed,
            malformed,
            shared,
            &mut budget,
            &|_| true,
        ),
        Err(CoreError::DeclarationArityMismatch {
            declaration: 0,
            expected: 2,
            supplied: 1,
        })
    ));
}

#[test]
fn public_conversion_reuses_the_shared_types_formed_sort() {
    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let zero = two_zero(&mut arena);
    let universe = type_sort(&mut arena, 0);
    let sort_function = lambda(&mut arena, two, universe);
    let bound = arena.insert(Term::Variable(0));
    let computed_sort = apply(&mut arena, sort_function, bound);
    let function_type = pi(&mut arena, two, computed_sort);
    let function = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let shared = apply(&mut arena, function, zero);
    let signature = check_signature(
        &mut arena,
        &[
            Declaration::assumption(0, function_type),
            Declaration::assumption(0, shared),
        ],
        &mut default_budget(),
    )
    .unwrap();
    let context = Context::empty().with_signature(signature);
    let value = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    // The shared type's inferred sort takes one beta step. Neither
    // checking its two inhabitants nor comparison owes that step again.
    for (allowance, expected) in [(1, Ok(true)), (0, Err(CoreError::StepCeiling))] {
        let mut budget = Budget::new(allowance);
        assert_eq!(
            convertible(&mut arena, &context, value, value, shared, &mut budget),
            expected,
        );
        assert_eq!(budget.remaining(), 0);
    }
}

#[test]
fn conversion_closes_delta_congruent_applications_without_unfolding_shared_head() {
    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let mut theory = crate::arithmetic::IntegerTheory::default();
    let (core, _, _, pow2) = theory
        .ensure_pow2_laws(&mut arena, &mut declarations)
        .expect("emit integer pow2 theory");
    let int = arena.insert(Term::Constant {
        declaration: core.int,
        levels: Vec::new(),
    });
    let dbl = arena.insert(Term::Constant {
        declaration: core.int_double,
        levels: Vec::new(),
    });
    let odd = arena.insert(Term::Constant {
        declaration: core.int_odd,
        levels: Vec::new(),
    });
    let mut cur = arena.insert(Term::Constant {
        declaration: core.int_one,
        levels: Vec::new(),
    });
    // Build named binary prefix chain 1 -> 2 -> 4 -> 8 -> 16.
    let mut decl_8 = cur;
    let mut decl_16_index = 0u32;
    for step in 0..4 {
        let body = apply(&mut arena, dbl, cur);
        let index = declarations.len() as u32;
        declarations.push(Declaration::definition(0, int, body));
        cur = arena.insert(Term::Constant {
            declaration: index,
            levels: Vec::new(),
        });
        if step == 2 {
            decl_8 = cur;
        }
        if step == 3 {
            decl_16_index = index;
        }
    }
    let decl_16 = cur;
    let decl_17_body = apply(&mut arena, odd, decl_8);
    let decl_17_index = declarations.len() as u32;
    declarations.push(Declaration::definition(0, int, decl_17_body));
    let decl_17 = arena.insert(Term::Constant {
        declaration: decl_17_index,
        levels: Vec::new(),
    });

    let signature = check_signature(&mut arena, &declarations, &mut default_budget())
        .expect("valid integer pow2 signature");
    let context = Context::empty().with_signature(signature);

    let pow2_fn = arena.insert(Term::Constant {
        declaration: pow2.int_pow2,
        levels: Vec::new(),
    });
    let left_term = apply(&mut arena, pow2_fn, decl_16);
    let expanded_16 = apply(&mut arena, dbl, decl_8);
    let right_term = apply(&mut arena, pow2_fn, expanded_16);

    // Positive: `int_pow2 decl_16 == int_pow2 (int_double decl_8)` closes in 1 delta step
    // without unfolding `int_pow2` to 2^16 unary Nat constructors.
    let mut one_step = Budget::new(1);
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            left_term,
            right_term,
            int,
            &mut one_step
        ),
        Ok(true),
    );
    assert_eq!(one_step.remaining(), 0);

    // Zero budget still reports StepCeiling honestly.
    let mut zero_steps = Budget::new(0);
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            left_term,
            right_term,
            int,
            &mut zero_steps
        ),
        Err(CoreError::StepCeiling),
    );

    // Retention is respected: holding `decl_16` opaque prevents unfolding it.
    let mut retained_budget = Budget::new(256);
    assert_eq!(
        convertible_retaining(
            &mut arena,
            &context,
            left_term,
            right_term,
            int,
            &mut retained_budget,
            &|index| index == decl_16_index || index == pow2.int_pow2,
        ),
        Ok(false),
    );

    // Completeness: a constant function with distinct arguments still falls back to WHNF.
    let const_zero_type = pi(&mut arena, int, int);
    let int_zero = arena.insert(Term::Constant {
        declaration: core.int_zero,
        levels: Vec::new(),
    });
    let const_zero_body = lambda(&mut arena, int, int_zero);
    let const_zero_index = declarations.len() as u32;
    declarations.push(Declaration::definition(0, const_zero_type, const_zero_body));
    let signature2 = check_signature(&mut arena, &declarations, &mut default_budget())
        .expect("valid signature with const_zero");
    let context2 = Context::empty().with_signature(signature2);
    let const_zero = arena.insert(Term::Constant {
        declaration: const_zero_index,
        levels: Vec::new(),
    });
    let cz_16 = apply(&mut arena, const_zero, decl_16);
    let cz_17 = apply(&mut arena, const_zero, decl_17);
    assert_eq!(
        convertible(
            &mut arena,
            &context2,
            cz_16,
            cz_17,
            int,
            &mut default_budget()
        ),
        Ok(true),
    );

    // Negative twin: distinct arguments `int_pow2 decl_16` vs `int_pow2 decl_17` never equate.
    let bad_rhs = apply(&mut arena, pow2_fn, decl_17);
    assert_eq!(
        convertible_retaining(
            &mut arena,
            &context,
            left_term,
            bad_rhs,
            int,
            &mut Budget::new(256),
            &|index| index == pow2.int_pow2,
        ),
        Ok(false),
    );
}

#[test]
fn speculative_spine_preserves_dependent_argument_typing_on_fallback() {
    let mut arena = TermArena::new();
    let two_type = two(&mut arena);
    let zero = two_zero(&mut arena);
    let one = two_one(&mut arena);
    let sort0 = type_sort(&mut arena, 0);
    let two_to_two = pi(&mut arena, two_type, two_type);

    // T(b: Two) := case_two (λ_. Type0) Two (Two -> Two) b
    let b0 = arena.insert(Term::Variable(0));
    let ty_motive = lambda(&mut arena, two_type, sort0);
    let family_at_b = arena.insert(Term::CaseTwo {
        motive: ty_motive,
        zero_branch: two_type,
        one_branch: two_to_two,
        scrutinee: b0,
    });
    let family_to_two = pi(&mut arena, family_at_b, two_type);
    let dep_type = pi(&mut arena, two_type, family_to_two);

    // c := λ(b: Two). case_two (λb. T(b) -> Two) (λ(x: Two). x) (λ(f: Two -> Two). f Zero) b
    let case_motive = lambda(&mut arena, two_type, family_to_two);
    let zero_branch = lambda(&mut arena, two_type, b0);
    let apply_f_zero = apply(&mut arena, b0, zero);
    let one_branch = lambda(&mut arena, two_to_two, apply_f_zero);
    let c_case = arena.insert(Term::CaseTwo {
        motive: case_motive,
        zero_branch,
        one_branch,
        scrutinee: b0,
    });
    let c_body = lambda(&mut arena, two_type, c_case);

    let declarations = vec![Declaration::definition(0, dep_type, c_body)];
    let signature =
        check_signature(&mut arena, &declarations, &mut default_budget()).expect("valid dep fn");
    let context = Context::empty().with_signature(signature);
    let c = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });

    let c_zero = apply(&mut arena, c, zero);
    let left_term = apply(&mut arena, c_zero, zero);

    let const_zero_fn = lambda(&mut arena, two_type, zero);
    let const_one_fn = lambda(&mut arena, two_type, one);
    let c_one = apply(&mut arena, c, one);
    let right_equal = apply(&mut arena, c_one, const_zero_fn);
    let right_distinct = apply(&mut arena, c_one, const_one_fn);

    // Positive: `c Zero Zero` and `c One (λ_. Zero)` both reduce to `Zero`.
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            left_term,
            right_equal,
            two_type,
            &mut default_budget()
        ),
        Ok(true),
    );
    // Negative twin: `c Zero Zero` and `c One (λ_. One)` reduce to `Zero` vs `One`,
    // never failing with a type error while probing the mismatched second argument.
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            left_term,
            right_distinct,
            two_type,
            &mut default_budget()
        ),
        Ok(false),
    );
}

#[test]
fn neutral_apply_id_elim_and_box_elim_compare_heads_and_carriers_before_dependent_subterms() {
    let mut arena = TermArena::new();
    let two_type = two(&mut arena);
    let zero = two_zero(&mut arena);
    let empty_type = empty(&mut arena);
    let sort0 = type_sort(&mut arena, 0);
    let squashed_two = squash(&mut arena, two_type);
    let squash_witness = squash_intro(&mut arena, two_type, zero);

    // P : Squash Two -> Type0 (assumption 0), p0 : P (squash_intro Two Zero) (assumption 1).
    let family_type = pi(&mut arena, squashed_two, sort0);
    let family = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let family_at_witness = apply(&mut arena, family, squash_witness);
    let v0 = arena.insert(Term::Variable(0));
    let family_at_v0 = apply(&mut arena, family, v0);
    let dependent_sigma = arena.insert(Term::Sigma {
        domain: squashed_two,
        codomain: family_at_v0,
    });

    // f_sigma : (Σ s : Squash Two. P s) -> Two (decl 2)
    // f_two   : Two -> Two (decl 3)
    // q_sigma : Id dependent_sigma pair_val pair_val (decl 4)
    // q_two   : Id Two Zero Zero (decl 5)
    // box_sq  : Box (Squash Two) (decl 6)
    // box_emp : Box Empty (decl 7)
    let p0 = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let pair_val = arena.insert(Term::Pair {
        first: squash_witness,
        second: p0,
    });
    let f_sigma_type = pi(&mut arena, dependent_sigma, two_type);
    let f_two_type = pi(&mut arena, two_type, two_type);
    let id_sigma_type = arena.insert(Term::Id {
        ty: dependent_sigma,
        left: pair_val,
        right: pair_val,
    });
    let id_two_type = arena.insert(Term::Id {
        ty: two_type,
        left: zero,
        right: zero,
    });
    let box_sq_type = arena.insert(Term::Box { ty: squashed_two });
    let box_emp_type = arena.insert(Term::Box { ty: empty_type });

    let signature = check_signature(
        &mut arena,
        &[
            Declaration::assumption(0, family_type),
            Declaration::assumption(0, family_at_witness),
            Declaration::assumption(0, f_sigma_type),
            Declaration::assumption(0, f_two_type),
            Declaration::assumption(0, id_sigma_type),
            Declaration::assumption(0, id_two_type),
            Declaration::assumption(0, box_sq_type),
            Declaration::assumption(0, box_emp_type),
        ],
        &mut default_budget(),
    )
    .expect("valid signature");
    let context = Context::empty().with_signature(signature);

    let f_sigma = arena.insert(Term::Constant {
        declaration: 2,
        levels: Vec::new(),
    });
    let f_two = arena.insert(Term::Constant {
        declaration: 3,
        levels: Vec::new(),
    });
    let q_sigma = arena.insert(Term::Constant {
        declaration: 4,
        levels: Vec::new(),
    });
    let q_two = arena.insert(Term::Constant {
        declaration: 5,
        levels: Vec::new(),
    });
    let box_sq = arena.insert(Term::Constant {
        declaration: 6,
        levels: Vec::new(),
    });
    let box_emp = arena.insert(Term::Constant {
        declaration: 7,
        levels: Vec::new(),
    });

    // 1. Neutral `Apply` with distinct functions whose domains differ: comparing `pair_val` vs `zero`
    //    at `dependent_sigma` would crash with `NotAPair` if arguments were compared before functions.
    let app_left = apply(&mut arena, f_sigma, pair_val);
    let app_right = apply(&mut arena, f_two, zero);
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            app_left,
            app_right,
            two_type,
            &mut default_budget()
        ),
        Ok(false),
    );
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            app_left,
            app_left,
            two_type,
            &mut default_budget()
        ),
        Ok(true),
    );

    // 2. Neutral `IdEliminate` over incompatible identity carriers (`dependent_sigma` vs `Two`):
    //    comparing motives/endpoints before carriers would crash with `NotAPair`.
    let id_sigma_motive_inner_dom = arena.insert(Term::Id {
        ty: dependent_sigma,
        left: pair_val,
        right: v0,
    });
    let id_sigma_motive_inner = lambda(&mut arena, id_sigma_motive_inner_dom, two_type);
    let id_sigma_motive = lambda(&mut arena, dependent_sigma, id_sigma_motive_inner);
    let id_elim_left = arena.insert(Term::IdEliminate {
        motive: id_sigma_motive,
        base: zero,
        endpoint: pair_val,
        proof: q_sigma,
    });
    let id_two_motive_inner_dom = arena.insert(Term::Id {
        ty: two_type,
        left: zero,
        right: v0,
    });
    let id_two_motive_inner = lambda(&mut arena, id_two_motive_inner_dom, two_type);
    let id_two_motive = lambda(&mut arena, two_type, id_two_motive_inner);
    let id_elim_right = arena.insert(Term::IdEliminate {
        motive: id_two_motive,
        base: zero,
        endpoint: zero,
        proof: q_two,
    });
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            id_elim_left,
            id_elim_right,
            two_type,
            &mut default_budget()
        ),
        Ok(false),
    );
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            id_elim_left,
            id_elim_left,
            two_type,
            &mut default_budget()
        ),
        Ok(true),
    );

    // 3. Neutral `BoxEliminate` over distinct strict payloads (`Squash Two` vs `Empty`):
    //    must check payload equality before comparing motives/bodies.
    let box_sq_motive = lambda(&mut arena, box_sq_type, two_type);
    let box_sq_body = lambda(&mut arena, squashed_two, zero);
    let box_elim_left = arena.insert(Term::BoxEliminate {
        motive: box_sq_motive,
        body: box_sq_body,
        scrutinee: box_sq,
    });
    let box_emp_motive = lambda(&mut arena, box_emp_type, two_type);
    let empty_elim_two = arena.insert(Term::EmptyEliminate {
        ty: two_type,
        scrutinee: v0,
    });
    let box_emp_body = lambda(&mut arena, empty_type, empty_elim_two);
    let box_elim_right = arena.insert(Term::BoxEliminate {
        motive: box_emp_motive,
        body: box_emp_body,
        scrutinee: box_emp,
    });
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            box_elim_left,
            box_elim_right,
            two_type,
            &mut default_budget()
        ),
        Ok(false),
    );
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            box_elim_left,
            box_elim_left,
            two_type,
            &mut default_budget()
        ),
        Ok(true),
    );
}
