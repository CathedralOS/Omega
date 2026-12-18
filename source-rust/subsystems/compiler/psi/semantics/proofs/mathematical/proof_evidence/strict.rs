// Lifts non-dependent proof evidence contexts and conclusions into `Squash` propositions and composes with abstraction.

//! Scalar proof evidence records use ordinary identity types internally. Their
//! logical use must expose only Strict conclusions, without extracting a
//! relevant value from a Strict premise.

use crate::proof_evidence::{
    verify_mathematical_proof_evidence_returning_signature,
    verify_proof_evidence_judgment_with_signature,
};
use crate::typing::InferredTypes;
use crate::{
    AbstractedProofEvidence, Budget, CoreError, MathematicalProofEvidence,
    ProofEvidenceAbstractionError, Signature, Term, TermArena, TermHandle,
    verify_mathematical_proof_evidence,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrictProofEvidenceError {
    Kernel(CoreError),
    DependentPremise(usize),
    DependentConclusion,
    ContextOverflow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrictAndAbstractError {
    Strict(StrictProofEvidenceError),
    Abstraction(ProofEvidenceAbstractionError),
}

impl std::fmt::Display for StrictAndAbstractError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{self:?}")
    }
}

impl std::error::Error for StrictAndAbstractError {}

impl From<CoreError> for StrictProofEvidenceError {
    fn from(error: CoreError) -> Self {
        Self::Kernel(error)
    }
}

impl std::fmt::Display for StrictProofEvidenceError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{self:?}")
    }
}

impl std::error::Error for StrictProofEvidenceError {}

const UNVISITED_EXTENT: u32 = u32::MAX;

fn context_independent(
    arena: &TermArena,
    root: TermHandle,
    free_variables: &mut Vec<u32>,
    pending: &mut Vec<(TermHandle, bool)>,
    budget: &mut Budget,
) -> Result<bool, StrictProofEvidenceError> {
    if arena.required_bindings(root) == Some(0) {
        budget.consume()?;
        return Ok(true);
    }
    if free_variables.is_empty() {
        free_variables.resize(arena.len() + 1, UNVISITED_EXTENT);
    }
    pending.clear();
    pending.push((root, false));
    while let Some((handle, finish)) = pending.pop() {
        budget.consume()?;
        let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
        let slot = handle.arena_index() as usize;
        if free_variables[slot] != UNVISITED_EXTENT {
            continue;
        }
        if !finish {
            pending.push((handle, true));
            pending.extend(node.children().map(|child| (child, false)));
            continue;
        }
        let extent = match node {
            Term::Variable(index) => {
                let next = index
                    .checked_add(1)
                    .ok_or(StrictProofEvidenceError::ContextOverflow)?;
                if next == UNVISITED_EXTENT {
                    return Err(StrictProofEvidenceError::ContextOverflow);
                }
                next
            }
            _ => node
                .subterms()
                .iter()
                .map(|(child, binders)| {
                    let child_extent = free_variables[child.arena_index() as usize];
                    debug_assert_ne!(
                        child_extent, UNVISITED_EXTENT,
                        "the verified type's child was visited"
                    );
                    child_extent.saturating_sub(binders)
                })
                .max()
                .unwrap_or(0),
        };
        free_variables[slot] = extent;
    }
    Ok(free_variables[root.arena_index() as usize] == 0)
}

/// Lift `p₁: P₁, …, pₙ: Pₙ ⊢ t: Q` to the same judgment over
/// `h₁: Squash P₁, …, hₙ: Squash Pₙ ⊢ Squash Q`. Each elimination targets
/// the Strict conclusion; the relevant witnesses remain inside its function.
/// Premise and conclusion types must not depend on the proof witnesses.
/// Signature assumptions and definitions retain their original identities.
pub fn strict_proof_evidence_context(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    budget: &mut Budget,
) -> Result<MathematicalProofEvidence, StrictProofEvidenceError> {
    let (strict, _) = strict_proof_evidence_context_checked(arena, proof_evidence, budget)?;
    Ok(strict)
}

/// Lift `proof_evidence` to Strict premises and conclusion, prepend closed
/// `hypotheses` to the Strict context, and abstract `selected` assumptions
/// without re-checking the unchanged source signature between stages.
pub fn strict_and_abstract_proof_evidence(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    hypotheses: &[TermHandle],
    selected: &[u32],
    budget: &mut Budget,
) -> Result<AbstractedProofEvidence, StrictAndAbstractError> {
    let (mut strict, checked) =
        strict_proof_evidence_context_checked(arena, proof_evidence, budget)
            .map_err(StrictAndAbstractError::Strict)?;
    if !hypotheses.is_empty() {
        strict.context.splice(0..0, hypotheses.iter().copied());
    }
    crate::proof_evidence_abstraction::abstract_proof_evidence_assumptions_with_signature(
        arena, &strict, checked, selected, budget,
    )
    .map_err(StrictAndAbstractError::Abstraction)
}

fn strict_proof_evidence_context_checked(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    budget: &mut Budget,
) -> Result<
    (
        MathematicalProofEvidence,
        Option<(Signature, InferredTypes)>,
    ),
    StrictProofEvidenceError,
> {
    let mut checked =
        verify_mathematical_proof_evidence_returning_signature(arena, proof_evidence, budget)?;
    let mut free_variables = Vec::new();
    let mut pending = Vec::new();
    for (index, premise) in proof_evidence.context.iter().copied().enumerate() {
        if !context_independent(arena, premise, &mut free_variables, &mut pending, budget)? {
            return Err(StrictProofEvidenceError::DependentPremise(index));
        }
    }
    if !context_independent(
        arena,
        proof_evidence.expected,
        &mut free_variables,
        &mut pending,
        budget,
    )? {
        return Err(StrictProofEvidenceError::DependentConclusion);
    }
    let count = u32::try_from(proof_evidence.context.len())
        .map_err(|_| StrictProofEvidenceError::ContextOverflow)?;
    let expected = arena.insert(Term::Squash {
        ty: proof_evidence.expected,
    });
    let mut term = arena.insert(Term::SquashIntro {
        ty: proof_evidence.expected,
        value: proof_evidence.term,
    });
    if let Some(last_binder) = count.checked_sub(1) {
        // At this point the original witness prefix follows all new Strict
        // binders. That prefix offsets the selected binder to the same index.
        let scrutinee = arena.insert(Term::Variable(last_binder));
        for premise in proof_evidence.context.iter().copied().rev() {
            let function = arena.insert(Term::Lambda {
                domain: premise,
                body: term,
            });
            term = arena.insert(Term::SquashElim {
                proposition: expected,
                function,
                scrutinee,
            });
        }
    }
    let strict = MathematicalProofEvidence {
        signature: proof_evidence.signature.clone(),
        level_arity: proof_evidence.level_arity,
        context: proof_evidence
            .context
            .iter()
            .map(|premise| arena.insert(Term::Squash { ty: *premise }))
            .collect(),
        term,
        expected,
    };
    if let Some((signature, inferred)) = checked.as_mut()
        && arena.is_all_valid_and_interned()
    {
        verify_proof_evidence_judgment_with_signature(
            arena,
            signature,
            inferred,
            strict.level_arity,
            &strict.context,
            strict.term,
            strict.expected,
            budget,
        )?;
    } else {
        verify_mathematical_proof_evidence(arena, &strict, budget)?;
    }
    Ok((strict, checked))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn context_independent_reuses_hoisted_pending_and_free_variables_across_many_premises() {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        // Build a 72-node closed DAG: Pi(Two, Pi(Two, ... Two))
        let mut closed_chain = two;
        for _ in 0..71 {
            closed_chain = arena.insert(Term::Pi {
                domain: two,
                codomain: closed_chain,
            });
        }
        let mut free_variables = Vec::new();
        let mut pending = Vec::new();
        let mut budget = Budget::new(10_000);
        for _ in 0..70 {
            assert!(
                context_independent(
                    &arena,
                    closed_chain,
                    &mut free_variables,
                    &mut pending,
                    &mut budget
                )
                .unwrap()
            );
        }
        // Dependent term with a free variable at depth 0 must be rejected even with populated scratch.
        let free_var = arena.insert(Term::Variable(0));
        let dependent_pi = arena.insert(Term::Pi {
            domain: free_var,
            codomain: two,
        });
        free_variables.clear();
        assert!(
            !context_independent(
                &arena,
                dependent_pi,
                &mut free_variables,
                &mut pending,
                &mut budget
            )
            .unwrap()
        );
    }
}
