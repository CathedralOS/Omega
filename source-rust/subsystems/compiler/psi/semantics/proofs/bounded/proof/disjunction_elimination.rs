// Unit tests for `DisjunctionElimination` arity, branch conclusions, and local-assumption scoping.

use super::{
    ProofError, ProofEvidenceAcceptance, ProofNode, ProofRule, Proposition, PropositionContext,
    accept_proof_evidence,
};
use crate::proof::assumption_proof;
use semantic_vocabulary::PropositionId;

fn atom(index: u64) -> Proposition {
    Proposition::Atom(PropositionId::new(index).expect("nonzero atom"))
}

fn fixture() -> (Vec<Proposition>, ProofNode) {
    let left = atom(1);
    let right = atom(2);
    let goal = atom(3);
    let disjunction = Proposition::Disjunction(vec![left.clone(), right.clone()]);
    let implications: Vec<_> = [left.clone(), right.clone()]
        .into_iter()
        .map(|premise| Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(goal.clone()),
        })
        .collect();
    let branches = [left, right]
        .into_iter()
        .enumerate()
        .map(|(index, premise)| {
            std::sync::Arc::new(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ImplicationElimination {
                    implication: std::sync::Arc::new(assumption_proof(
                        implications[index].clone(),
                        index + 1,
                    )),
                    premise: std::sync::Arc::new(assumption_proof(premise, 3)),
                },
            })
        })
        .collect();
    let proof = ProofNode {
        conclusion: goal,
        rule: ProofRule::DisjunctionElimination {
            disjunction: std::sync::Arc::new(assumption_proof(disjunction.clone(), 0)),
            branches,
        },
    };
    (
        vec![
            disjunction,
            implications[0].clone(),
            implications[1].clone(),
        ],
        proof,
    )
}

fn check(
    assumptions: &[Proposition],
    proof: &ProofNode,
) -> Result<ProofEvidenceAcceptance, ProofError> {
    accept_proof_evidence(
        &PropositionContext::default(),
        &proof.conclusion,
        assumptions,
        &[],
        proof,
    )
}

#[test]
fn elimination_requires_every_branch_and_the_common_conclusion() {
    let (assumptions, proof) = fixture();
    for count in [0, 1, 3] {
        let mut malformed = proof.clone();
        let ProofRule::DisjunctionElimination { branches, .. } = &mut malformed.rule else {
            unreachable!()
        };
        branches.resize(count, branches[0].clone());
        assert_eq!(
            check(&assumptions, &malformed),
            Err(ProofError::DisjunctionArityMismatch)
        );
    }
    let mut wrong_conclusion = proof.clone();
    let ProofRule::DisjunctionElimination { branches, .. } = &mut wrong_conclusion.rule else {
        unreachable!()
    };
    branches[0] = std::sync::Arc::new(assumption_proof(atom(1), 3));
    assert_eq!(
        check(&assumptions, &wrong_conclusion),
        Err(ProofError::DisjunctionBranchConclusionMismatch)
    );

    let mut wrong_premise = proof;
    let ProofRule::DisjunctionElimination { disjunction, .. } = &mut wrong_premise.rule else {
        unreachable!()
    };
    *disjunction = std::sync::Arc::new(assumption_proof(assumptions[1].clone(), 1));
    assert_eq!(
        check(&assumptions, &wrong_premise),
        Err(ProofError::RulePremiseMismatch("disjunction elimination"))
    );
}

#[test]
fn branches_cannot_reuse_another_case_or_an_unproved_disjunction() {
    let (assumptions, proof) = fixture();
    let mut swapped = proof.clone();
    let ProofRule::DisjunctionElimination { branches, .. } = &mut swapped.rule else {
        unreachable!()
    };
    branches.swap(0, 1);
    assert!(matches!(
        check(&assumptions, &swapped),
        Err(ProofError::AssumptionConclusionMismatch(3, _))
    ));

    let mut leaked = proof.clone();
    let ProofRule::DisjunctionElimination { branches, .. } = &mut leaked.rule else {
        unreachable!()
    };
    let ProofRule::ImplicationElimination { premise, .. } =
        &mut std::sync::Arc::make_mut(&mut branches[1]).rule
    else {
        unreachable!()
    };
    std::sync::Arc::make_mut(premise).rule = ProofRule::Assumption { index: 4 };
    assert_eq!(
        check(&assumptions, &leaked),
        Err(ProofError::UnknownAssumption(4))
    );

    let mut unproved = proof;
    let ProofRule::DisjunctionElimination { disjunction, .. } = &mut unproved.rule else {
        unreachable!()
    };
    std::sync::Arc::make_mut(disjunction).rule = ProofRule::Assumption { index: 3 };
    assert_eq!(
        check(&assumptions, &unproved),
        Err(ProofError::UnknownAssumption(3))
    );
}
