// Unit tests verifying iterative assumption-closure traversal on deep telescopes and signature-isolated shared term DAGs.

use super::{constant, default_budget, pi, two, type_sort};
use crate::{
    Declaration, MathematicalProofEvidence, Term, TermArena, check_signature,
    judgment_assumption_closure, proof_evidence_assumption_closure,
    verify_mathematical_proof_evidence,
};

#[test]
fn proof_evidence_assumption_closure_stays_on_callers_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let universe = type_sort(&mut arena, 0);
        let abstract_type = constant(&mut arena, 0, Vec::new());
        let signature = vec![
            Declaration::assumption(0, universe),
            Declaration::assumption(0, universe),
            Declaration::definition(0, universe, abstract_type),
        ];
        let mut term = constant(&mut arena, 2, Vec::new());
        let domain = two(&mut arena);
        for _ in 0..131_072 {
            term = pi(&mut arena, domain, term);
        }
        let proof_evidence =
            MathematicalProofEvidence::with_signature(signature, Vec::new(), term, universe);
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut default_budget())
            .expect("deep closed telescope has its declared universe");
        assert_eq!(
            proof_evidence_assumption_closure(&arena, &proof_evidence),
            vec![0],
            "the definition's body contributes its axiom; unused declarations do not"
        );
    })
    .join()
    .expect("default-stack assumption traversal");
}

#[test]
fn shared_term_graph_retains_exact_signature_dependencies() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let universe = type_sort(&mut arena, 0);
        let first = constant(&mut arena, 0, Vec::new());
        let second = constant(&mut arena, 1, Vec::new());
        let alias = constant(&mut arena, 2, Vec::new());
        let mut graph = alias;
        for _ in 0..131_072 {
            graph = arena.insert(Term::Pi {
                domain: graph,
                codomain: graph,
            });
        }
        for (body, expected) in [(first, 0), (second, 1)] {
            let declarations = [
                Declaration::assumption(0, universe),
                Declaration::assumption(0, universe),
                Declaration::definition(0, universe, body),
            ];
            let signature = check_signature(&mut arena, &declarations, &mut default_budget())
                .expect("each independent signature is well formed");
            assert_eq!(
                judgment_assumption_closure(&arena, &signature, &[graph, alias, graph]),
                vec![expected],
                "equal term handles cannot reuse another signature's assumption closure"
            );
        }
    })
    .join()
    .expect("default-stack shared graph traversal");
}

#[test]
fn delta_closure_scratch_and_carrier_sort_fast_path_match_reference_and_fail_closed() {
    use crate::arithmetic::{CheckedIntegerPrefix, IntegerTheoryTier};
    use crate::signature::{
        check_signature, check_signature_extension_delta_with_scratch,
        declaration_assumption_closure_count_beyond_prefix_delta,
        declaration_assumption_closure_count_beyond_prefix_delta_with_scratch,
    };
    use crate::typing::VerifyScratch;

    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Core);
    let (mut arena, prefix_declarations, theory) = prefix.instantiate();
    let frozen_len = u32::try_from(arena.len()).expect("prefix arena len fits in u32");
    let prefix_decl_len = prefix_declarations.len();
    let checked_prefix = check_signature(&mut arena, &prefix_declarations, &mut default_budget())
        .expect("core integer prefix signature must verify");
    let int_type = constant(
        &mut arena,
        theory.core().expect("core integer theory").int,
        Vec::new(),
    );
    let two_type = arena.insert(Term::Two);
    let sort_zero = type_sort(&mut arena, 0);

    // Extra declarations exercising all 3 carrier-sort fast paths (`Two`, `Sort`,
    // and level-0 `Constant` whose checked type is `Sort`) plus an assumption chain.
    let extra_decls = [
        Declaration::assumption(0, int_type),
        Declaration::assumption(0, two_type),
        Declaration::assumption(0, sort_zero),
        Declaration::definition(
            0,
            int_type,
            constant(&mut arena, prefix_decl_len as u32, Vec::new()),
        ),
    ];
    let def_handle = constant(&mut arena, (prefix_decl_len + 3) as u32, Vec::new());
    let mut scratch = VerifyScratch::default();
    let mut budget = default_budget();
    let delta_signature = checked_prefix.fork_delta_reusing(Vec::new(), extra_decls.len());
    check_signature_extension_delta_with_scratch(
        &mut arena,
        delta_signature,
        &extra_decls,
        &mut budget,
        &mut scratch,
    )
    .expect("valid carrier-sort delta extension must verify");

    let mut all_declarations = prefix_declarations.to_vec();
    all_declarations.extend_from_slice(&extra_decls);
    let reference_count = crate::signature::declaration_assumption_closure_count(
        &arena,
        &all_declarations,
        [def_handle],
    );
    let pooled_count = declaration_assumption_closure_count_beyond_prefix_delta(
        &arena,
        &extra_decls,
        [def_handle],
        frozen_len,
        prefix_decl_len,
    );
    let scratch_count = declaration_assumption_closure_count_beyond_prefix_delta_with_scratch(
        &arena,
        &extra_decls,
        [def_handle],
        frozen_len,
        prefix_decl_len,
        &mut scratch,
    );
    assert_eq!(reference_count, 1);
    assert_eq!(pooled_count, reference_count);
    assert_eq!(scratch_count, reference_count);

    // Negative twin: a non-sort constant (`TwoZero`) as a declaration type must fail closed.
    let two_zero = arena.insert(Term::TwoZero);
    let invalid_decl = [Declaration::assumption(0, two_zero)];
    let invalid_delta = checked_prefix.fork_delta_reusing(Vec::new(), invalid_decl.len());
    let error = check_signature_extension_delta_with_scratch(
        &mut arena,
        invalid_delta,
        &invalid_decl,
        &mut default_budget(),
        &mut scratch,
    )
    .expect_err("non-sort declaration type must be rejected by delta signature check");
    assert!(matches!(error.error, crate::CoreError::NotASort { .. }));
}
