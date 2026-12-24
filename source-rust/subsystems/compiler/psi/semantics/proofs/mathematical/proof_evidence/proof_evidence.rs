// Packages self-contained mathematical proof evidence records for single and batched kernel verification.
//
// A `MathematicalProofEvidence` bundles a signature, universe-level arity,
// local context, proof term, and expected type against one `TermArena`. When
// the caller's arena is already valid and hash-consed, single-item verification
// authenticates only the root handles before checking the signature and
// judgment in place; otherwise it deduplicates reachable terms in place via
// `batch::share_proof_evidence_in_place` so error handles stay caller-owned.
//
// This module also owns assumption-closure queries and
// `proof_evidence_type_signature_prefix`, which computes the shortest valid
// signature prefix covering the context and expected type without splitting any
// referenced inductive block.

#[path = "batch/batch.rs"]
mod batch;
pub use batch::{MathematicalProofEvidenceBatchError, verify_mathematical_proof_evidence_batch};

use super::conversion::Budget;
use super::signature::{
    Declaration, Signature, declaration_assumption_closure, declaration_assumption_closure_count,
};
use super::term::{TermArena, TermHandle};
use super::typing::{Context, CoreError, InferredTypes, JudgmentStack, VerifyScratch};

/// The judgment to check: under these declarations and context bindings,
/// the proof term must have the expected type. Handles refer to one term arena.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathematicalProofEvidence {
    pub signature: Vec<Declaration>, // global declarations checked in order before the judgment
    pub level_arity: u32, // universe parameters bound across `context`, `term`, and `expected`
    pub context: Vec<TermHandle>, // local binder types in outermost-to-innermost order
    pub term: TermHandle, // proof term checked against `expected` under `signature` and `context`
    pub expected: TermHandle, // target proposition/type that `term` must inhabit
}

impl MathematicalProofEvidence {
    pub fn closed(context: Vec<TermHandle>, term: TermHandle, expected: TermHandle) -> Self {
        Self {
            signature: Vec::new(),
            level_arity: 0,
            context,
            term,
            expected,
        }
    }

    pub fn with_signature(
        signature: Vec<Declaration>,
        context: Vec<TermHandle>,
        term: TermHandle,
        expected: TermHandle,
    ) -> Self {
        Self {
            signature,
            level_arity: 0,
            context,
            term,
            expected,
        }
    }
}

pub(crate) fn verify_proof_evidence_judgment_with_signature(
    arena: &mut TermArena,
    signature: &Signature,
    inferred: &mut InferredTypes,
    level_arity: u32,
    context_bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    let mut stack = JudgmentStack::new();
    verify_proof_evidence_judgment_with_stack(
        arena,
        signature.clone(),
        &mut stack,
        inferred,
        level_arity,
        context_bindings,
        term,
        expected,
        budget,
    )
    .map(|_| ())
}

pub(crate) fn verify_proof_evidence_judgment_with_scratch(
    arena: &mut TermArena,
    signature: &Signature,
    scratch: &mut VerifyScratch,
    level_arity: u32,
    context_bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    verify_proof_evidence_judgment_with_stack(
        arena,
        signature.clone(),
        &mut scratch.stack,
        &mut scratch.inferred,
        level_arity,
        context_bindings,
        term,
        expected,
        budget,
    )
    .map(|_| ())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_proof_evidence_judgment_with_scratch_owned(
    arena: &mut TermArena,
    signature: Signature,
    scratch: &mut VerifyScratch,
    level_arity: u32,
    context_bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<Signature, CoreError> {
    verify_proof_evidence_judgment_with_stack(
        arena,
        signature,
        &mut scratch.stack,
        &mut scratch.inferred,
        level_arity,
        context_bindings,
        term,
        expected,
        budget,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_proof_evidence_judgment_with_stack(
    arena: &mut TermArena,
    signature: Signature,
    stack: &mut JudgmentStack,
    inferred: &mut InferredTypes,
    level_arity: u32,
    context_bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<Signature, CoreError> {
    for &binding in context_bindings {
        arena.try_node(binding).ok_or(CoreError::DummyTerm)?;
    }
    arena.try_node(term).ok_or(CoreError::DummyTerm)?;
    arena.try_node(expected).ok_or(CoreError::DummyTerm)?;
    let mut context = Context::with_level_arity(level_arity).with_signature(signature);
    if level_arity == 0 {
        inferred.clear_scoped();
        crate::typing::check_proof_evidence_context_with_stack(
            arena,
            &mut context,
            context_bindings,
            term,
            expected,
            budget,
            stack,
            inferred,
        )?;
        Ok(context.into_signature())
    } else {
        let result = crate::typing::check_proof_evidence_context(
            arena,
            context,
            context_bindings,
            term,
            expected,
            budget,
        );
        result.map(|()| Signature::new())
    }
}

fn verify_shared_proof_evidence_returning_signature(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    budget: &mut Budget,
) -> Result<(Signature, InferredTypes), CoreError> {
    let mut inferred = InferredTypes::for_arena(arena);
    let signature = crate::signature::check_signature_with_cache(
        arena,
        &proof_evidence.signature,
        budget,
        &mut inferred,
    )
    .map_err(|failure| failure.error)?;
    verify_proof_evidence_judgment_with_signature(
        arena,
        &signature,
        &mut inferred,
        proof_evidence.level_arity,
        &proof_evidence.context,
        proof_evidence.term,
        proof_evidence.expected,
        budget,
    )?;
    Ok((signature, inferred))
}

pub(crate) fn verify_mathematical_proof_evidence_returning_signature(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    budget: &mut Budget,
) -> Result<Option<(Signature, InferredTypes)>, CoreError> {
    if arena.is_all_valid_and_interned() {
        // Every handle already in the arena is acyclic, non-dummy, and
        // canonically hash-consed; authenticating each proof evidence root handle
        // validates the entire reachable DAG without re-walking or cloning.
        for declaration in &proof_evidence.signature {
            arena.try_node(declaration.ty).ok_or(CoreError::DummyTerm)?;
            if let Some(body) = declaration.body {
                arena.try_node(body).ok_or(CoreError::DummyTerm)?;
            }
        }
        for &binding in &proof_evidence.context {
            arena.try_node(binding).ok_or(CoreError::DummyTerm)?;
        }
        arena
            .try_node(proof_evidence.term)
            .ok_or(CoreError::DummyTerm)?;
        arena
            .try_node(proof_evidence.expected)
            .ok_or(CoreError::DummyTerm)?;
        return verify_shared_proof_evidence_returning_signature(arena, proof_evidence, budget)
            .map(Some);
    }
    // Keep shared syntax and inferred error terms in the caller's arena.
    let shared = batch::share_proof_evidence_in_place(arena, proof_evidence)?;
    verify_shared_proof_evidence_returning_signature(arena, &shared, budget)?;
    Ok(None)
}

pub fn verify_mathematical_proof_evidence(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    verify_mathematical_proof_evidence_returning_signature(arena, proof_evidence, budget)
        .map(|_| ())
}

pub fn proof_evidence_assumption_closure(
    arena: &TermArena,
    proof_evidence: &MathematicalProofEvidence,
) -> Vec<u32> {
    let roots = proof_evidence
        .context
        .iter()
        .copied()
        .chain([proof_evidence.term, proof_evidence.expected]);
    declaration_assumption_closure(arena, &proof_evidence.signature, roots)
}

pub fn proof_evidence_assumption_closure_count(
    arena: &TermArena,
    proof_evidence: &MathematicalProofEvidence,
) -> usize {
    let roots = proof_evidence
        .context
        .iter()
        .copied()
        .chain([proof_evidence.term, proof_evidence.expected]);
    declaration_assumption_closure_count(arena, &proof_evidence.signature, roots)
}

/// A required type does not change when its proof appends private declarations.
/// Keep the whole original prefix through its last dependency, so opaque
/// declarations retain their positions and distinct types never collapse.
pub fn proof_evidence_type_signature_prefix(
    arena: &TermArena,
    proof_evidence: &MathematicalProofEvidence,
) -> Result<usize, CoreError> {
    let mut pending = Vec::with_capacity(proof_evidence.context.len() + 1);
    pending.extend_from_slice(&proof_evidence.context);
    pending.push(proof_evidence.expected);
    let mut visited = vec![0u64; (arena.len() + 65) / 64];
    let mut required = 0;
    while let Some(handle) = pending.pop() {
        let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
        if arena.is_all_valid_and_interned() && arena.has_constants(handle) == Some(false) {
            continue;
        }
        let slot = handle.arena_index() as usize;
        let word = slot / 64;
        if word >= visited.len() {
            visited.resize(word + 1, 0);
        }
        let bit = 1u64 << (slot % 64);
        if visited[word] & bit != 0 {
            continue;
        }
        visited[word] |= bit;
        if let crate::Term::Constant { declaration, .. } = node {
            let index = *declaration as usize;
            let row = proof_evidence
                .signature
                .get(index)
                .ok_or(CoreError::UnknownDeclaration {
                    declaration: *declaration,
                    signature_len: proof_evidence.signature.len(),
                })?;
            required = required.max(index + 1);
            if let crate::DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_constructors,
                ..
            } = row.kind
            {
                if num_mutual == 0 || mutual_index >= num_mutual {
                    return Err(CoreError::InvalidInductiveDeclaration);
                }
                let block_base = index
                    .checked_sub(mutual_index as usize)
                    .ok_or(CoreError::InvalidInductiveDeclaration)?;
                let block_len = (num_mutual as usize)
                    .checked_mul(2)
                    .and_then(|two_nm| two_nm.checked_add(num_constructors as usize))
                    .ok_or(CoreError::InvalidInductiveDeclaration)?;
                let block_end = block_base
                    .checked_add(block_len)
                    .ok_or(CoreError::InvalidInductiveDeclaration)?;
                if block_end > proof_evidence.signature.len() {
                    return Err(CoreError::InvalidInductiveDeclaration);
                }
                required = required.max(block_end);
            }
            pending.push(row.ty);
            pending.extend(row.body);
        }
        pending.extend(node.children());
    }
    Ok(required)
}

#[cfg(test)]
mod tests;
