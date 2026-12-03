#[path = "batch/batch.rs"]
mod batch;
pub use batch::{MathematicalCertificateBatchError, verify_mathematical_certificates};

use std::collections::BTreeSet;

use super::conversion::Budget;
use super::signature::{Declaration, Signature, judgment_assumption_closure};
use super::term::{TermArena, TermHandle};
use super::typing::{Context, CoreError};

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

pub fn verify_mathematical_certificate(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    // Keep shared syntax and inferred error terms in the caller's arena.
    let certificate = batch::share_certificate_in_place(arena, certificate)?;
    let mut inferred = crate::typing::InferredTypes::new();
    let signature = crate::signature::check_signature_with_cache(
        arena,
        &certificate.signature,
        budget,
        &mut inferred,
    )
    .map_err(|failure| failure.error)?;
    let context = Context::with_level_arity(certificate.level_arity).with_signature(signature);
    if certificate.level_arity == 0 {
        inferred.clear_scoped();
        crate::typing::check_certificate_context_with_cache(
            arena,
            context,
            &certificate.context,
            certificate.term,
            certificate.expected,
            budget,
            &mut inferred,
        )
    } else {
        crate::typing::check_certificate_context(
            arena,
            context,
            &certificate.context,
            certificate.term,
            certificate.expected,
            budget,
        )
    }
}

pub fn certificate_assumption_closure(
    arena: &TermArena,
    certificate: &MathematicalCertificate,
) -> BTreeSet<u32> {
    let signature = Signature::from_declarations(certificate.signature.clone());
    let roots: Vec<TermHandle> = certificate
        .context
        .iter()
        .copied()
        .chain([certificate.term, certificate.expected])
        .collect();
    judgment_assumption_closure(arena, &signature, &roots)
}

/// A required type does not change when its proof appends private declarations.
/// Keep the whole original prefix through its last dependency, so opaque
/// declarations retain their positions and distinct types never collapse.
pub fn certificate_type_signature_prefix(
    arena: &TermArena,
    certificate: &MathematicalCertificate,
) -> Result<usize, CoreError> {
    let mut pending = certificate.context.clone();
    pending.push(certificate.expected);
    let mut visited = Vec::new();
    let mut required = 0;
    while let Some(handle) = pending.pop() {
        let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
        match visited.binary_search_by_key(
            &(handle.arena_index(), handle.generation()),
            |saved: &TermHandle| (saved.arena_index(), saved.generation()),
        ) {
            Ok(_) => continue,
            Err(position) => visited.insert(position, handle),
        }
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
