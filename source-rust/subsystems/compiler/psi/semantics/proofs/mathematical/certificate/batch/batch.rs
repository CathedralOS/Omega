use super::MathematicalCertificate;
use crate::substitution::FastHashMap;
use crate::term::MAX_SUBTERMS;
use crate::{
    Budget, Context, CoreError, Declaration, Signature, Term, TermArena, TermHandle,
    check_signature,
};

#[derive(Debug)]
pub struct MathematicalCertificateBatchError {
    pub ordinal: usize,
    pub error: CoreError,
}

pub fn verify_mathematical_certificates(
    certificates: &[(&TermArena, &MathematicalCertificate)],
    budget: &mut Budget,
) -> Result<(), MathematicalCertificateBatchError> {
    let mut destination = TermArena::new();
    let mut imported = ImportedTerms::new(&mut destination);
    let mut signatures: Vec<(Vec<Declaration>, Signature)> = Vec::new();
    for (ordinal, (source, certificate)) in certificates.iter().enumerate() {
        let certificate = imported
            .certificate(source, certificate)
            .map_err(|error| MathematicalCertificateBatchError { ordinal, error })?;
        let result = (|| {
            let signature = if let Some((_, signature)) = signatures
                .iter()
                .find(|(declarations, _)| *declarations == certificate.signature)
            {
                signature.clone()
            } else {
                let signature = check_signature(imported.arena, &certificate.signature, budget)?;
                signatures.push((certificate.signature.clone(), signature.clone()));
                signature
            };
            crate::typing::check_certificate_context(
                imported.arena,
                Context::with_level_arity(certificate.level_arity).with_signature(signature),
                &certificate.context,
                certificate.term,
                certificate.expected,
                budget,
            )
        })();
        result.map_err(|error| MathematicalCertificateBatchError { ordinal, error })?;
    }
    Ok(())
}

pub(super) fn share_certificate_in_place(
    arena: &mut TermArena,
    certificate: &MathematicalCertificate,
) -> Result<MathematicalCertificate, CoreError> {
    // Validate every original edge before allocation can fill a vacant slot.
    // The postorder then lets parents reuse the canonical handles of their children.
    let mut pending: Vec<_> = certificate
        .signature
        .iter()
        .flat_map(|declaration| std::iter::once(declaration.ty).chain(declaration.body))
        .chain(certificate.context.iter().copied())
        .chain([certificate.term, certificate.expected])
        .map(|root| (root, false))
        .collect();
    let mut visited = Vec::new();
    let mut postorder = Vec::new();
    while let Some((handle, leaving)) = pending.pop() {
        let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
        let slot = handle.arena_index() as usize;
        if leaving {
            visited[slot] = 2;
            postorder.push(handle);
            continue;
        }
        if slot >= visited.len() {
            visited.resize(slot + 1, 0);
        }
        match visited[slot] {
            2 => continue,
            1 => return Err(CoreError::DummyTerm),
            _ => (),
        }
        visited[slot] = 1;
        pending.push((handle, true));
        pending.extend(node.subterms().iter().map(|(child, _)| (child, false)));
    }

    let mut canonical = vec![TermHandle::invalid(); visited.len()];
    let mut syntax = FastHashMap::with_capacity_and_hasher(postorder.len(), Default::default());
    for handle in postorder {
        let node = arena.node(handle);
        let slots = node.subterms();
        let mut children = [handle; MAX_SUBTERMS];
        let mut changed = false;
        for (index, (child, _)) in slots.iter().enumerate() {
            children[index] = canonical[child.arena_index() as usize];
            changed |= children[index] != child;
        }
        let shared = if changed {
            let term = node.with_children(&children[..slots.len()]);
            if let Some(&existing) = syntax.get(&term) {
                existing
            } else {
                let inserted = arena.insert(term.clone());
                syntax.insert(term, inserted);
                inserted
            }
        } else if let Some(&existing) = syntax.get(node) {
            existing
        } else {
            syntax.insert(node.clone(), handle);
            handle
        };
        canonical[handle.arena_index() as usize] = shared;
    }
    let shared = |handle: TermHandle| canonical[handle.arena_index() as usize];
    let mut certificate = certificate.clone();
    for declaration in &mut certificate.signature {
        declaration.ty = shared(declaration.ty);
        declaration.body = declaration.body.map(shared);
    }
    for binding in &mut certificate.context {
        *binding = shared(*binding);
    }
    certificate.term = shared(certificate.term);
    certificate.expected = shared(certificate.expected);
    Ok(certificate)
}

struct ImportedTerms<'arena> {
    arena: &'arena mut TermArena,
    by_syntax: FastHashMap<Term, TermHandle>,
}
impl<'arena> ImportedTerms<'arena> {
    fn new(arena: &'arena mut TermArena) -> Self {
        Self {
            arena,
            by_syntax: FastHashMap::default(),
        }
    }

    fn certificate(
        &mut self,
        source: &TermArena,
        certificate: &MathematicalCertificate,
    ) -> Result<MathematicalCertificate, CoreError> {
        let mut local = FastHashMap::default();
        Ok(MathematicalCertificate {
            signature: certificate
                .signature
                .iter()
                .map(|declaration| {
                    Ok(Declaration {
                        level_arity: declaration.level_arity,
                        ty: self.term(source, declaration.ty, &mut local)?,
                        body: declaration
                            .body
                            .map(|body| self.term(source, body, &mut local))
                            .transpose()?,
                        kind: declaration.kind.clone(),
                    })
                })
                .collect::<Result<_, CoreError>>()?,
            level_arity: certificate.level_arity,
            context: certificate
                .context
                .iter()
                .map(|&term| self.term(source, term, &mut local))
                .collect::<Result<_, CoreError>>()?,
            term: self.term(source, certificate.term, &mut local)?,
            expected: self.term(source, certificate.expected, &mut local)?,
        })
    }
    fn term(
        &mut self,
        source: &TermArena,
        handle: TermHandle,
        local: &mut FastHashMap<TermHandle, Option<TermHandle>>,
    ) -> Result<TermHandle, CoreError> {
        enum Pending {
            Enter(TermHandle),
            Finish { original: TermHandle, node: Term },
        }
        let mut pending = vec![Pending::Enter(handle)];
        while let Some(work) = pending.pop() {
            match work {
                Pending::Enter(original) => {
                    if let Some(term) = local.get(&original) {
                        term.ok_or(CoreError::DummyTerm)?;
                        continue;
                    }
                    local.insert(original, None);
                    let node = source
                        .try_node(original)
                        .cloned()
                        .ok_or(CoreError::DummyTerm)?;
                    let slots = node.subterms();
                    pending.push(Pending::Finish { original, node });
                    for (child, _) in slots.iter().rev() {
                        pending.push(Pending::Enter(child));
                    }
                }
                Pending::Finish { original, node } => {
                    let slots = node.subterms();
                    let mut children = [original; MAX_SUBTERMS];
                    for (index, (child, _)) in slots.iter().enumerate() {
                        children[index] = local
                            .get(&child)
                            .copied()
                            .flatten()
                            .expect("each preceding child import completed");
                    }
                    let term = node.with_children(&children[..slots.len()]);
                    let term = *self
                        .by_syntax
                        .entry(term.clone())
                        .or_insert_with(|| self.arena.insert(term));
                    local.insert(original, Some(term));
                }
            }
        }
        Ok(local
            .get(&handle)
            .copied()
            .flatten()
            .expect("the finite root import completed"))
    }
}

#[cfg(test)]
mod tests;
