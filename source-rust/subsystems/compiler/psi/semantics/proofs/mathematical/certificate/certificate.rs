#[path = "batch/batch.rs"]
mod batch;
pub use batch::{MathematicalCertificateBatchError, verify_mathematical_certificates};

use std::collections::BTreeSet;

use super::conversion::Budget;
use super::signature::{
    Declaration, Signature, declaration_assumption_closure, declaration_assumption_closure_count,
};
use super::term::{TermArena, TermHandle};
use super::typing::{Context, CoreError, InferredTypes};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathematicalCertificate {
    pub signature: Vec<Declaration>,
    pub level_arity: u32,
    pub context: Vec<TermHandle>,
    pub term: TermHandle,
    pub expected: TermHandle,
}

impl MathematicalCertificate {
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

pub(crate) fn verify_certificate_judgment_with_signature(
    arena: &mut TermArena,
    signature: &Signature,
    inferred: &mut InferredTypes,
    level_arity: u32,
    context_bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    for &binding in context_bindings {
        arena.try_node(binding).ok_or(CoreError::DummyTerm)?;
    }
    arena.try_node(term).ok_or(CoreError::DummyTerm)?;
    arena.try_node(expected).ok_or(CoreError::DummyTerm)?;
    let context = Context::with_level_arity(level_arity).with_signature(signature.clone());
    if level_arity == 0 {
        inferred.clear_scoped();
        crate::typing::check_certificate_context_with_cache(
            arena,
            context,
            context_bindings,
            term,
            expected,
            budget,
            inferred,
        )
    } else {
        crate::typing::check_certificate_context(
            arena,
            context,
            context_bindings,
            term,
            expected,
            budget,
        )
    }
}

fn verify_shared_certificate_returning_signature(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    budget: &mut Budget,
) -> Result<(Signature, InferredTypes), CoreError> {
    let mut inferred = InferredTypes::for_arena(arena);
    let signature = crate::signature::check_signature_with_cache(
        arena,
        &certificate.signature,
        budget,
        &mut inferred,
    )
    .map_err(|failure| failure.error)?;
    verify_certificate_judgment_with_signature(
        arena,
        &signature,
        &mut inferred,
        certificate.level_arity,
        &certificate.context,
        certificate.term,
        certificate.expected,
        budget,
    )?;
    Ok((signature, inferred))
}

pub(crate) fn verify_mathematical_certificate_returning_signature(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    budget: &mut Budget,
) -> Result<Option<(Signature, InferredTypes)>, CoreError> {
    if arena.is_all_valid_and_interned() {
        // Every handle already in the arena is acyclic, non-dummy, and
        // canonically hash-consed; authenticating each certificate root handle
        // validates the entire reachable DAG without re-walking or cloning.
        for declaration in &certificate.signature {
            arena.try_node(declaration.ty).ok_or(CoreError::DummyTerm)?;
            if let Some(body) = declaration.body {
                arena.try_node(body).ok_or(CoreError::DummyTerm)?;
            }
        }
        for &binding in &certificate.context {
            arena.try_node(binding).ok_or(CoreError::DummyTerm)?;
        }
        arena
            .try_node(certificate.term)
            .ok_or(CoreError::DummyTerm)?;
        arena
            .try_node(certificate.expected)
            .ok_or(CoreError::DummyTerm)?;
        return verify_shared_certificate_returning_signature(arena, certificate, budget).map(Some);
    }
    // Keep shared syntax and inferred error terms in the caller's arena.
    let shared = batch::share_certificate_in_place(arena, certificate)?;
    verify_shared_certificate_returning_signature(arena, &shared, budget)?;
    Ok(None)
}

pub fn verify_mathematical_certificate(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    verify_mathematical_certificate_returning_signature(arena, certificate, budget).map(|_| ())
}

pub fn certificate_assumption_closure(
    arena: &TermArena,
    certificate: &MathematicalCertificate,
) -> BTreeSet<u32> {
    let roots = certificate
        .context
        .iter()
        .copied()
        .chain([certificate.term, certificate.expected]);
    declaration_assumption_closure(arena, &certificate.signature, roots)
}

pub fn certificate_assumption_closure_count(
    arena: &TermArena,
    certificate: &MathematicalCertificate,
) -> usize {
    let roots = certificate
        .context
        .iter()
        .copied()
        .chain([certificate.term, certificate.expected]);
    declaration_assumption_closure_count(arena, &certificate.signature, roots)
}

/// A required type does not change when its proof appends private declarations.
/// Keep the whole original prefix through its last dependency, so opaque
/// declarations retain their positions and distinct types never collapse.
pub fn certificate_type_signature_prefix(
    arena: &TermArena,
    certificate: &MathematicalCertificate,
) -> Result<usize, CoreError> {
    let mut pending = Vec::with_capacity(certificate.context.len() + 1);
    pending.extend_from_slice(&certificate.context);
    pending.push(certificate.expected);
    let mut visited = vec![0u64; (arena.len() + 65) / 64];
    let mut required = 0;
    while let Some(handle) = pending.pop() {
        let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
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
            let row = certificate
                .signature
                .get(index)
                .ok_or(CoreError::UnknownDeclaration {
                    declaration: *declaration,
                    signature_len: certificate.signature.len(),
                })?;
            required = required.max(index + 1);
            if let crate::DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_constructors,
                ..
            } = row.kind
            {
                let block_base = index.saturating_sub(mutual_index as usize);
                required =
                    required.max(block_base + 2 * num_mutual as usize + num_constructors as usize);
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
