// Tests single-item proof evidence checking across pairs, dependent eliminators, strict sorts, level arity, and assumption closures.

use super::{
    CoreError, Declaration, MathematicalProofEvidence, TermArena, TermHandle,
    proof_evidence_assumption_closure, verify_mathematical_proof_evidence,
};
use crate::unit_tests::{
    default_budget, lambda, pi, polymorphic_identity_declaration, strict_sort, type_sort, variable,
};
use crate::{Level, Sort, Term};

macro_rules! term {
    (Apply => $function:expr => $argument:expr) => {
        Term::Apply {
            function: $function,
            argument: $argument,
        }
    };
    (Constant => $declaration:expr => $levels:expr) => {
        Term::Constant {
            declaration: $declaration,
            levels: $levels,
        }
    };
}

fn polymorphic_identity(arena: &mut TermArena) -> (TermHandle, TermHandle) {
    let type_zero = type_sort(arena, 0);
    let bound = variable(arena, 0);
    let inner = lambda(arena, bound, bound);
    let identity = lambda(arena, type_zero, inner);
    let codomain_domain = variable(arena, 0);
    let codomain_body = variable(arena, 1);
    let codomain = pi(arena, codomain_domain, codomain_body);
    let expected = pi(arena, type_zero, codomain);
    (identity, expected)
}

// Every proposition checks an argument against a computationally
// equal type. Rechecking every shrinking pair tail repeats that work.
fn nested_pair_proof_evidence(arena: &mut TermArena, count: usize) -> MathematicalProofEvidence {
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let empty = arena.insert(Term::Empty);
    let strict = strict_sort(arena, 0);
    let domain_function = lambda(arena, two, two);
    let domain = arena.insert(Term::Apply {
        function: domain_function,
        argument: zero,
    });
    let truth = pi(arena, empty, empty);
    let predicate_type = pi(arena, domain, strict);
    let predicate_body = lambda(arena, domain, truth);
    let predicate = Declaration::definition(0, predicate_type, predicate_body);
    let constant = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let proposition = arena.insert(Term::Apply {
        function: constant,
        argument: zero,
    });
    let bound = variable(arena, 0);
    let proof = lambda(arena, empty, bound);
    let mut expected = proposition;
    let mut term = proof;
    for _ in 0..count {
        expected = arena.insert(Term::Sigma {
            domain: proposition,
            codomain: expected,
        });
        term = arena.insert(Term::Pair {
            first: proof,
            second: term,
        });
    }
    MathematicalProofEvidence::with_signature(vec![predicate], Vec::new(), term, expected)
}

#[test]
fn nested_pair_proofs_fit_the_default_checking_budget() {
    let mut arena = TermArena::new();
    let proof_evidence = nested_pair_proof_evidence(&mut arena, 384);
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();
}

#[test]
fn a_malformed_pair_target_is_formed_before_its_components_are_used() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let missing = variable(&mut arena, 1);
    let expected = arena.insert(Term::Sigma {
        domain: two,
        codomain: missing,
    });
    let term = arena.insert(Term::Pair {
        first: zero,
        second: zero,
    });
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, expected);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::UnboundVariable { .. })
    ));
}

#[test]
fn dependent_pair_components_keep_their_actual_target() {
    for invalid in 0..3 {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let one = arena.insert(Term::TwoOne);
        let type_zero = type_sort(&mut arena, 0);
        let function = pi(&mut arena, two, two);
        let motive = lambda(&mut arena, two, type_zero);
        let bound = variable(&mut arena, 0);
        let selected = arena.insert(Term::CaseTwo {
            motive,
            zero_branch: two,
            one_branch: function,
            scrutinee: bound,
        });
        let expected = arena.insert(Term::Sigma {
            domain: two,
            codomain: selected,
        });
        let identity = lambda(&mut arena, two, bound);
        let first = if invalid == 2 { type_zero } else { one };
        let second = if invalid == 1 { zero } else { identity };
        let term = arena.insert(Term::Pair { first, second });
        let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, expected);
        let checked =
            verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget());
        assert_eq!(checked.is_ok(), invalid == 0, "case {invalid}: {checked:?}");
    }
}

#[test]
fn lambda_annotations_cannot_hide_an_ill_typed_argument() {
    for valid in [true, false] {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let empty = arena.insert(Term::Empty);
        let domain = if valid { two } else { empty };
        let function = lambda(&mut arena, domain, two);
        let annotation = arena.insert(Term::Apply {
            function,
            argument: zero,
        });
        let term = lambda(&mut arena, annotation, zero);
        let expected = pi(&mut arena, two, two);
        let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, expected);
        let checked =
            verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget());
        if valid {
            checked.expect("a well-typed computational annotation remains valid");
        } else {
            assert!(
                matches!(
                    checked,
                    Err(CoreError::TypeMismatch { .. } | CoreError::ArgumentTypeMismatch { .. })
                ),
                "the annotation must type-check before conversion: {checked:?}"
            );
        }
    }
}

#[test]
fn a_complete_proof_evidence_verifies() {
    let mut arena = TermArena::new();
    let (identity, expected) = polymorphic_identity(&mut arena);
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), identity, expected);
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();
}

#[test]
fn the_context_is_part_of_the_checked_judgment() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let proof_evidence = MathematicalProofEvidence::closed(vec![type_zero], bound, type_zero);
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), bound, type_zero);
    assert_eq!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::UnboundVariable {
            index: 0,
            context_depth: 0,
        })
    );
}

#[test]
fn dependent_context_bindings_check_formation_under_their_prefix() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let shifted = variable(&mut arena, 1);
    let proof_evidence = MathematicalProofEvidence::closed(vec![type_zero, bound], bound, shifted);
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let not_a_type = lambda(&mut arena, type_zero, bound);
    let proof_evidence = MathematicalProofEvidence::closed(vec![not_a_type], bound, type_zero);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::NotASort { .. })
    ));
}

#[test]
fn a_tampered_term_or_claimed_type_rejects() {
    let mut arena = TermArena::new();
    let (identity, expected) = polymorphic_identity(&mut arena);
    let type_zero = type_sort(&mut arena, 0);

    let bound = variable(&mut arena, 0);
    let wrong_inner = pi(&mut arena, bound, type_zero);
    let wrong_expected = pi(&mut arena, type_zero, wrong_inner);
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), identity, wrong_expected);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::TypeMismatch { .. })
    ));

    let free_variable = variable(&mut arena, 0);
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), free_variable, expected);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::UnboundVariable { .. })
    ));
}

#[test]
fn a_proof_evidence_carries_dependent_two_elimination() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 1);
    let b_binding = variable(&mut arena, 1);
    let two_binding = arena.insert(Term::Two);
    let motive_domain = arena.insert(Term::Two);
    let motive_body = type_sort(&mut arena, 0);
    let motive = lambda(&mut arena, motive_domain, motive_body);
    let a_under = variable(&mut arena, 5);
    let b_under = variable(&mut arena, 4);
    let s_under = variable(&mut arena, 0);
    let family_body = arena.insert(Term::CaseTwo {
        motive,
        zero_branch: a_under,
        one_branch: b_under,
        scrutinee: s_under,
    });
    let family_domain = arena.insert(Term::Two);
    let family = lambda(&mut arena, family_domain, family_body);
    let a_term = variable(&mut arena, 2);
    let b_term = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 0);
    let term = arena.insert(Term::CaseTwo {
        motive: family,
        zero_branch: a_term,
        one_branch: b_term,
        scrutinee,
    });
    let expected = arena.insert(term!(Apply => family => scrutinee));
    let proof_evidence = MathematicalProofEvidence::closed(
        vec![type_zero, type_zero, a_binding, b_binding, two_binding],
        term,
        expected,
    );
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let zero = arena.insert(Term::TwoZero);
    let wrong_expected = arena.insert(term!(Apply => family => zero));
    let proof_evidence = MathematicalProofEvidence::closed(
        vec![type_zero, type_zero, a_binding, b_binding, two_binding],
        term,
        wrong_expected,
    );
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn a_proof_evidence_carries_identity_elimination() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let x_binding = variable(&mut arena, 0);
    let predicate_binding = {
        let domain = variable(&mut arena, 1);
        pi(&mut arena, domain, type_zero)
    };
    let y_binding = variable(&mut arena, 2);
    let proof_binding = {
        let ty = variable(&mut arena, 3);
        let x = variable(&mut arena, 2);
        let y = variable(&mut arena, 0);
        arena.insert(Term::Id {
            ty,
            left: x,
            right: y,
        })
    };
    let hypothesis_binding = {
        let predicate = variable(&mut arena, 2);
        let x = variable(&mut arena, 3);
        arena.insert(term!(Apply => predicate => x))
    };
    let motive = {
        let domain = variable(&mut arena, 5);
        let inner_domain = {
            let ty = variable(&mut arena, 6);
            let x = variable(&mut arena, 5);
            let bound = variable(&mut arena, 0);
            arena.insert(Term::Id {
                ty,
                left: x,
                right: bound,
            })
        };
        let body = {
            let domain = {
                let predicate = variable(&mut arena, 5);
                let x = variable(&mut arena, 6);
                arena.insert(term!(Apply => predicate => x))
            };
            let codomain = {
                let predicate = variable(&mut arena, 6);
                let bound_y = variable(&mut arena, 2);
                arena.insert(term!(Apply => predicate => bound_y))
            };
            pi(&mut arena, domain, codomain)
        };
        let inner = lambda(&mut arena, inner_domain, body);
        lambda(&mut arena, domain, inner)
    };
    let base = {
        let domain = {
            let predicate = variable(&mut arena, 3);
            let x = variable(&mut arena, 4);
            arena.insert(term!(Apply => predicate => x))
        };
        let bound = variable(&mut arena, 0);
        lambda(&mut arena, domain, bound)
    };
    let endpoint = variable(&mut arena, 2);
    let proof = variable(&mut arena, 1);
    let elimination = arena.insert(Term::IdEliminate {
        motive,
        base,
        endpoint,
        proof,
    });
    let hypothesis = variable(&mut arena, 0);
    let term = arena.insert(term!(Apply => elimination => hypothesis));
    let expected = {
        let predicate = variable(&mut arena, 3);
        let y = variable(&mut arena, 2);
        arena.insert(term!(Apply => predicate => y))
    };
    let proof_evidence = MathematicalProofEvidence::closed(
        vec![
            type_zero,
            x_binding,
            predicate_binding,
            y_binding,
            proof_binding,
            hypothesis_binding,
        ],
        term,
        expected,
    );
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let wrong_expected = {
        let predicate = variable(&mut arena, 3);
        let x = variable(&mut arena, 4);
        arena.insert(term!(Apply => predicate => x))
    };
    let proof_evidence = MathematicalProofEvidence::closed(
        vec![
            type_zero,
            x_binding,
            predicate_binding,
            y_binding,
            proof_binding,
            hypothesis_binding,
        ],
        term,
        wrong_expected,
    );
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn a_proof_evidence_carries_native_inductive_elimination() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    // Native `Nat : Type 0` with `zero : Nat`, `succ : Nat -> Nat`, `Nat.rec`.
    let nat_head = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let succ_type = pi(&mut arena, nat_head, nat_head);
    let signature =
        crate::declare_inductive_family(&mut arena, 0, 0, 0, type_zero, &[nat_head, succ_type]);

    let zero = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let succ = arena.insert(Term::Constant {
        declaration: 2,
        levels: Vec::new(),
    });
    let rec = arena.insert(Term::Constant {
        declaration: 3,
        levels: vec![Level::Constant(0)],
    });
    let one = arena.insert(term!(Apply => succ => zero));

    // Context: `P : Nat -> Type 0, mz : P zero, ms : Π(n:Nat). P n -> P (succ n), t : Nat`
    // Indices: t = 0, ms = 1, mz = 2, P = 3.
    let p_binding = pi(&mut arena, nat_head, type_zero);
    let mz_binding = {
        let p = variable(&mut arena, 0);
        arena.insert(term!(Apply => p => zero))
    };
    let ms_binding = {
        // Under [P, mz]: P = 1; under n: P = 2, n = 0; under ih: P = 3, n = 1.
        let ih_ty = {
            let p = variable(&mut arena, 2);
            let n = variable(&mut arena, 0);
            arena.insert(term!(Apply => p => n))
        };
        let return_type = {
            let p = variable(&mut arena, 3);
            let n = variable(&mut arena, 1);
            let sn = arena.insert(term!(Apply => succ => n));
            arena.insert(term!(Apply => p => sn))
        };
        let inner = pi(&mut arena, ih_ty, return_type);
        pi(&mut arena, nat_head, inner)
    };

    let p = variable(&mut arena, 3);
    let mz = variable(&mut arena, 2);
    let ms = variable(&mut arena, 1);
    let t = variable(&mut arena, 0);
    let app1 = arena.insert(term!(Apply => rec => p));
    let app2 = arena.insert(term!(Apply => app1 => mz));
    let app3 = arena.insert(term!(Apply => app2 => ms));
    let term = arena.insert(term!(Apply => app3 => one));
    let expected = arena.insert(term!(Apply => p => one));
    let context = vec![p_binding, mz_binding, ms_binding, nat_head];
    let proof_evidence = MathematicalProofEvidence::with_signature(
        signature.clone(),
        context.clone(),
        term,
        expected,
    );
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let wrong_expected = arena.insert(term!(Apply => p => t));
    let proof_evidence =
        MathematicalProofEvidence::with_signature(signature, context, term, wrong_expected);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn strict_sorts_flow_through_the_proof_evidence() {
    let mut arena = TermArena::new();
    let strict_zero = strict_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let shifted = variable(&mut arena, 1);
    let proof_evidence =
        MathematicalProofEvidence::closed(vec![strict_zero, bound], bound, shifted);
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let identity_body = lambda(&mut arena, type_zero, bound);
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), bound, identity_body);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::NotASort { .. })
    ));
}

#[test]
fn a_proof_evidence_is_parametric_over_its_level_arity() {
    let mut arena = TermArena::new();
    let type_u = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let bound = variable(&mut arena, 0);
    let inner = lambda(&mut arena, bound, bound);
    let identity = lambda(&mut arena, type_u, inner);
    let codomain_domain = variable(&mut arena, 0);
    let codomain_body = variable(&mut arena, 1);
    let codomain = pi(&mut arena, codomain_domain, codomain_body);
    let expected = pi(&mut arena, type_u, codomain);
    let proof_evidence = MathematicalProofEvidence {
        signature: Vec::new(),
        level_arity: 1,
        context: Vec::new(),
        term: identity,
        expected,
    };
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();

    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), identity, expected);
    assert_eq!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::UnboundLevelParameter { index: 0, arity: 0 })
    );

    let mut arena = TermArena::new();
    let type_v = arena.insert(Term::Sort(Sort::Type(Level::Parameter(1))));
    let bound = variable(&mut arena, 0);
    let proof_evidence = MathematicalProofEvidence {
        signature: Vec::new(),
        level_arity: 1,
        context: vec![type_v],
        term: bound,
        expected: type_v,
    };
    assert_eq!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::UnboundLevelParameter { index: 1, arity: 1 })
    );
}

fn instantiated_identity_type(arena: &mut TermArena, level: Level) -> TermHandle {
    let type_u = arena.insert(Term::Sort(Sort::Type(level)));
    let bound_a = variable(arena, 0);
    let inner_a = variable(arena, 1);
    let inner_pi = pi(arena, bound_a, inner_a);
    pi(arena, type_u, inner_pi)
}

#[test]
fn a_signed_proof_evidence_verifies_its_declaration_closure() {
    let mut arena = TermArena::new();
    let declaration = polymorphic_identity_declaration(&mut arena);
    let evidence = arena.insert(term!(Constant => 0 => vec![Level::Constant(0)]));
    let expected = instantiated_identity_type(&mut arena, Level::Constant(0));
    let proof_evidence = MathematicalProofEvidence::with_signature(
        vec![declaration],
        Vec::new(),
        evidence,
        expected,
    );
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();
}

#[test]
fn a_forged_declaration_index_never_verifies() {
    let mut arena = TermArena::new();
    let declaration = polymorphic_identity_declaration(&mut arena);
    let forged = arena.insert(term!(Constant => 1 => vec![Level::Constant(0)]));
    let expected = instantiated_identity_type(&mut arena, Level::Constant(0));
    let proof_evidence =
        MathematicalProofEvidence::with_signature(vec![declaration], Vec::new(), forged, expected);
    assert_eq!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::UnknownDeclaration {
            declaration: 1,
            signature_len: 1,
        })
    );
}

#[test]
fn an_unchecked_signature_entry_never_verifies() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let two = arena.insert(Term::Two);
    let sound = Declaration::definition(0, type_zero, two);
    let two = arena.insert(Term::Two);
    let type_zero = type_sort(&mut arena, 0);
    let unsound = Declaration::definition(0, two, type_zero);
    let evidence = arena.insert(term!(Constant => 1 => Vec::new()));
    let two = arena.insert(Term::Two);
    let proof_evidence =
        MathematicalProofEvidence::with_signature(vec![sound, unsound], Vec::new(), evidence, two);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn the_proof_evidence_records_its_exact_assumption_closure() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let axiom = Declaration::assumption(0, type_zero);
    let axiom_constant = arena.insert(term!(Constant => 0 => Vec::new()));
    let type_zero = type_sort(&mut arena, 0);
    let uses = Declaration::definition(0, type_zero, axiom_constant);
    let evidence = arena.insert(term!(Constant => 1 => Vec::new()));
    let type_zero = type_sort(&mut arena, 0);
    let proof_evidence = MathematicalProofEvidence::with_signature(
        vec![axiom, uses],
        Vec::new(),
        evidence,
        type_zero,
    );
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget()).unwrap();
    assert_eq!(
        proof_evidence_assumption_closure(&arena, &proof_evidence),
        vec![0]
    );
}

#[test]
fn inductive_level_arity_overflow_and_malformed_prefix_headers_fail_closed() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    // An inductive at `level_arity == u32::MAX` must fail with `LevelOverflow`
    // rather than wrapping `level_arity + 1` to `0` and admitting an unbound recursor level.
    let void_const = arena.insert(term!(Constant => 0 => Vec::new()));
    let motive_sort = arena.insert(Term::Sort(Sort::Type(Level::Parameter(u32::MAX))));
    let motive_type = pi(&mut arena, void_const, motive_sort);
    let v0 = variable(&mut arena, 0);
    let v1 = variable(&mut arena, 1);
    let motive_applied = arena.insert(term!(Apply => v1 => v0));
    let major_pi = pi(&mut arena, void_const, motive_applied);
    let wrapped_rec_type = pi(&mut arena, motive_type, major_pi);
    let overflow_block = vec![
        Declaration::inductive(u32::MAX, 0, 0, type_zero),
        Declaration::recursor(0, 0, wrapped_rec_type),
    ];
    assert_eq!(
        crate::check_signature(&mut arena, &overflow_block, &mut default_budget()).unwrap_err(),
        CoreError::LevelOverflow,
    );

    // Malformed inductive header claiming an out-of-range block must fail closed
    // in `proof_evidence_type_signature_prefix`.
    let malformed = MathematicalProofEvidence::with_signature(
        vec![Declaration::mutual_inductive(
            0,
            u32::MAX,
            0,
            0,
            0,
            type_zero,
        )],
        Vec::new(),
        void_const,
        void_const,
    );
    assert_eq!(
        crate::proof_evidence_type_signature_prefix(&arena, &malformed),
        Err(CoreError::InvalidInductiveDeclaration),
    );
}

#[test]
fn abstraction_rejects_inductive_declarations_and_preserves_recursor_iota_in_judgment_types() {
    let mut arena = TermArena::new();
    let type_zero = type_sort(&mut arena, 0);
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let unit_const = arena.insert(term!(Constant => 0 => Vec::new()));
    // Inductive Unit : Type0 with one constructor `tt : Unit` and recursor `Unit.rec`.
    let mut signature =
        crate::declare_inductive_family(&mut arena, 0, 0, 0, type_zero, &[unit_const]);
    let tt = arena.insert(term!(Constant => 1 => Vec::new()));
    let unit_rec = arena.insert(term!(Constant => 2 => vec![Level::Constant(1)]));

    // Abstracting an inductive, constructor, or recursor as an assumption must be refused.
    for non_assumption in [0u32, 1, 2] {
        assert_eq!(
            crate::quantify_declaration_parameters(
                &mut arena,
                &signature,
                &[non_assumption],
                unit_const,
                &mut default_budget(),
            ),
            Err(crate::ProofEvidenceAbstractionError::NotAnAssumption(
                non_assumption
            )),
        );
    }

    // Add an ordinary assumption `x : Unit` (index 3), and build a judgment type whose
    // well-formedness relies on iota-reducing `Unit.rec (λ_. Type0) Two tt` to `Two`:
    // `Id (Unit.rec (λ_. Type0) Two tt) TwoZero TwoZero`.
    signature.push(Declaration::assumption(0, unit_const));
    let motive = lambda(&mut arena, unit_const, type_zero);
    let rec_motive = arena.insert(term!(Apply => unit_rec => motive));
    let rec_minor = arena.insert(term!(Apply => rec_motive => two));
    let computed_two = arena.insert(term!(Apply => rec_minor => tt));
    let judgment_type = arena.insert(Term::Id {
        ty: computed_two,
        left: zero,
        right: zero,
    });

    let abstracted = crate::abstract_judgment_type(
        &mut arena,
        crate::MathematicalJudgmentType {
            signature: &signature,
            level_arity: 0,
            context: &[],
            ty: judgment_type,
        },
        &[3],
        &mut default_budget(),
    )
    .expect("abstract_judgment_type must preserve recursor iota reduction");
    assert_eq!(abstracted.signature.len(), 3);
}

#[test]
fn checked_signature_prefix_reuses_valid_prefixes_resets_delta_and_fails_closed() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let type_zero = type_sort(&mut arena, 0);

    // Build signature: [0: bit_zero = TwoZero, 1..4: inductive Unit { tt }, 4: unit_val = tt]
    let mut declarations = vec![Declaration::definition(0, two, zero)];
    let unit_ty = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let unit_block = crate::declare_inductive_family(&mut arena, 1, 0, 0, type_zero, &[unit_ty]);
    declarations.extend(unit_block);
    let unit_tt = arena.insert(Term::Constant {
        declaration: 2,
        levels: Vec::new(),
    });
    declarations.push(Declaration::definition(0, unit_ty, unit_tt));
    assert_eq!(declarations.len(), 5);

    let prefix = super::CheckedSignaturePrefix::check_and_seal_with_attribution(
        &mut arena,
        &declarations,
        &mut default_budget(),
    )
    .expect("valid signature should check and seal");
    let sealed_len = arena.len();

    // 1. Valid prefix of length 1 (`bit_zero : Two`) verifies and delta resets cleanly.
    let bit_zero = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let refl_zero = arena.insert(Term::Refl {
        ty: two,
        value: zero,
    });
    let eq_bit_zero = arena.insert(Term::Id {
        ty: two,
        left: bit_zero,
        right: zero,
    });
    let prefix_evidence = MathematicalProofEvidence::with_signature(
        declarations[..1].to_vec(),
        Vec::new(),
        refl_zero,
        eq_bit_zero,
    );
    prefix
        .verify_prefix_proof_evidence(&mut arena, &prefix_evidence, &mut default_budget())
        .expect("valid prefix proof evidence should verify");
    assert!(arena.len() > sealed_len);
    prefix.reset_delta(&mut arena);
    assert_eq!(arena.len(), sealed_len);

    // 2. Valid extended signature beyond sealed prefix verifies delta declarations.
    let mut extended = declarations.clone();
    extended.push(Declaration::definition(0, two, one));
    let extra_one = arena.insert(Term::Constant {
        declaration: 5,
        levels: Vec::new(),
    });
    let refl_one = arena.insert(Term::Refl {
        ty: two,
        value: one,
    });
    let eq_extra_one = arena.insert(Term::Id {
        ty: two,
        left: extra_one,
        right: one,
    });
    let extended_evidence =
        MathematicalProofEvidence::with_signature(extended, Vec::new(), refl_one, eq_extra_one);
    prefix
        .verify_prefix_proof_evidence(&mut arena, &extended_evidence, &mut default_budget())
        .expect("extended signature beyond sealed prefix should verify");
    prefix.reset_delta(&mut arena);
    assert_eq!(arena.len(), sealed_len);

    // 3. Fail-closed: ill-typed proof under valid prefix must be refused.
    let eq_false = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: one,
    });
    let bad_proof = MathematicalProofEvidence::with_signature(
        declarations[..1].to_vec(),
        Vec::new(),
        refl_zero,
        eq_false,
    );
    assert!(
        prefix
            .verify_prefix_proof_evidence(&mut arena, &bad_proof, &mut default_budget())
            .is_err(),
        "false equality must be refused under CheckedSignaturePrefix"
    );

    // 4. Fail-closed: splitting inside the Unit inductive block (len=2) must NOT reuse a partial block.
    let truncated_block = MathematicalProofEvidence::with_signature(
        declarations[..2].to_vec(),
        Vec::new(),
        zero,
        two,
    );
    assert!(
        prefix
            .verify_prefix_proof_evidence(&mut arena, &truncated_block, &mut default_budget())
            .is_err(),
        "truncated inductive block prefix must fail closed"
    );

    // 5. Fail-closed: mismatched arena falls back to full verification and still rejects bad proof.
    let mut other_arena = TermArena::new();
    let other_two = other_arena.insert(Term::Two);
    let other_zero = other_arena.insert(Term::TwoZero);
    let other_one = other_arena.insert(Term::TwoOne);
    let other_refl = other_arena.insert(Term::Refl {
        ty: other_two,
        value: other_zero,
    });
    let other_false = other_arena.insert(Term::Id {
        ty: other_two,
        left: other_zero,
        right: other_one,
    });
    let other_bad = MathematicalProofEvidence::closed(Vec::new(), other_refl, other_false);
    assert!(
        prefix
            .verify_prefix_proof_evidence(&mut other_arena, &other_bad, &mut default_budget())
            .is_err(),
        "mismatched arena must fall back and fail closed"
    );
}
