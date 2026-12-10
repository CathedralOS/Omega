//! Scalar proof certificates use ordinary identity types internally. Their
//! logical use must expose only Strict conclusions, without extracting a
//! relevant value from a Strict premise.

use crate::certificate::{
    verify_certificate_judgment_with_signature, verify_mathematical_certificate_returning_signature,
};
use crate::typing::InferredTypes;
use crate::{
    AbstractedCertificate, Budget, CertificateAbstractionError, CoreError, MathematicalCertificate,
    Signature, Term, TermArena, TermHandle, verify_mathematical_certificate,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrictCertificateError {
    Kernel(CoreError),
    DependentPremise(usize),
    DependentConclusion,
    ContextOverflow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrictAndAbstractError {
    Strict(StrictCertificateError),
    Abstraction(CertificateAbstractionError),
}

impl std::fmt::Display for StrictAndAbstractError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{self:?}")
    }
}

impl std::error::Error for StrictAndAbstractError {}

impl From<CoreError> for StrictCertificateError {
    fn from(error: CoreError) -> Self {
        Self::Kernel(error)
    }
}

impl std::fmt::Display for StrictCertificateError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{self:?}")
    }
}

impl std::error::Error for StrictCertificateError {}

const UNVISITED_EXTENT: u32 = u32::MAX;

fn context_independent(
    arena: &TermArena,
    root: TermHandle,
    free_variables: &mut [u32],
    budget: &mut Budget,
) -> Result<bool, StrictCertificateError> {
    let mut pending = vec![(root, false)];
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
                    .ok_or(StrictCertificateError::ContextOverflow)?;
                if next == UNVISITED_EXTENT {
                    return Err(StrictCertificateError::ContextOverflow);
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
pub fn strict_certificate_context(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    budget: &mut Budget,
) -> Result<MathematicalCertificate, StrictCertificateError> {
    let (strict, _) = strict_certificate_context_checked(arena, certificate, budget)?;
    Ok(strict)
}

/// Lift `certificate` to Strict premises and conclusion, prepend closed
/// `hypotheses` to the Strict context, and abstract `selected` assumptions
/// without re-checking the unchanged source signature between stages.
pub fn strict_and_abstract_certificate(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    hypotheses: &[TermHandle],
    selected: &[u32],
    budget: &mut Budget,
) -> Result<AbstractedCertificate, StrictAndAbstractError> {
    let (mut strict, checked) = strict_certificate_context_checked(arena, certificate, budget)
        .map_err(StrictAndAbstractError::Strict)?;
    strict.context.splice(0..0, hypotheses.iter().copied());
    crate::certificate_abstraction::abstract_certificate_assumptions_with_signature(
        arena, &strict, checked, selected, budget,
    )
    .map_err(StrictAndAbstractError::Abstraction)
}

fn strict_certificate_context_checked(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    budget: &mut Budget,
) -> Result<(MathematicalCertificate, Option<(Signature, InferredTypes)>), StrictCertificateError> {
    let mut checked =
        verify_mathematical_certificate_returning_signature(arena, certificate, budget)?;
    let mut free_variables = vec![UNVISITED_EXTENT; arena.len() + 1];
    for (index, premise) in certificate.context.iter().copied().enumerate() {
        if !context_independent(arena, premise, &mut free_variables, budget)? {
            return Err(StrictCertificateError::DependentPremise(index));
        }
    }
    if !context_independent(arena, certificate.expected, &mut free_variables, budget)? {
        return Err(StrictCertificateError::DependentConclusion);
    }
    let count = u32::try_from(certificate.context.len())
        .map_err(|_| StrictCertificateError::ContextOverflow)?;
    let expected = arena.insert(Term::Squash {
        ty: certificate.expected,
    });
    let mut term = arena.insert(Term::SquashIntro {
        ty: certificate.expected,
        value: certificate.term,
    });
    if let Some(last_binder) = count.checked_sub(1) {
        // At this point the original witness prefix follows all new Strict
        // binders. That prefix offsets the selected binder to the same index.
        let scrutinee = arena.insert(Term::Variable(last_binder));
        for premise in certificate.context.iter().copied().rev() {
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
    let strict = MathematicalCertificate {
        signature: certificate.signature.clone(),
        level_arity: certificate.level_arity,
        context: certificate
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
        verify_certificate_judgment_with_signature(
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
        verify_mathematical_certificate(arena, &strict, budget)?;
    }
    Ok((strict, checked))
}
