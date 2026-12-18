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
