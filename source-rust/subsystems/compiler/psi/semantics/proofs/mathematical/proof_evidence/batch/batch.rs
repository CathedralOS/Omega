use super::MathematicalProofEvidence;
use crate::substitution::FastHashMap;
use crate::term::MAX_SUBTERMS;
use crate::{
    Budget, Context, CoreError, Declaration, Signature, Term, TermArena, TermHandle,
    check_signature,
};

#[derive(Debug)]
pub struct MathematicalProofEvidenceBatchError {
    pub ordinal: usize,
    pub error: CoreError,
}

pub fn verify_mathematical_proof_evidence_batch(
    proof_evidence: &[(&TermArena, &MathematicalProofEvidence)],
    budget: &mut Budget,
) -> Result<(), MathematicalProofEvidenceBatchError> {
    let mut destination = TermArena::new();
    let mut imported = ImportedTerms::new(&mut destination);
    let mut signatures: Vec<(Vec<Declaration>, Signature)> = Vec::new();
    for (ordinal, (source, proof_evidence)) in proof_evidence.iter().enumerate() {
        let proof_evidence = imported
            .proof_evidence(source, proof_evidence)
            .map_err(|error| MathematicalProofEvidenceBatchError { ordinal, error })?;
        let result = (|| {
            let signature = if let Some((_, signature)) = signatures
                .iter()
                .find(|(declarations, _)| *declarations == proof_evidence.signature)
            {
                signature.clone()
            } else {
                let signature = check_signature(imported.arena, &proof_evidence.signature, budget)?;
                signatures.push((proof_evidence.signature.clone(), signature.clone()));
                signature
            };
            crate::typing::check_proof_evidence_context(
                imported.arena,
                Context::with_level_arity(proof_evidence.level_arity).with_signature(signature),
                &proof_evidence.context,
                proof_evidence.term,
                proof_evidence.expected,
                budget,
            )
        })();
        result.map_err(|error| MathematicalProofEvidenceBatchError { ordinal, error })?;
    }
    Ok(())
}

pub(super) fn share_proof_evidence_in_place(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
) -> Result<MathematicalProofEvidence, CoreError> {
    // Validate every original edge before allocation can fill a vacant slot.
    // The postorder then lets parents reuse the canonical handles of their children.
    let mut pending: Vec<_> = proof_evidence
        .signature
        .iter()
        .flat_map(|declaration| std::iter::once(declaration.ty).chain(declaration.body))
        .chain(proof_evidence.context.iter().copied())
        .chain([proof_evidence.term, proof_evidence.expected])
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
    let mut proof_evidence = proof_evidence.clone();
    for declaration in &mut proof_evidence.signature {
        declaration.ty = shared(declaration.ty);
        declaration.body = declaration.body.map(shared);
    }
    for binding in &mut proof_evidence.context {
        *binding = shared(*binding);
    }
    proof_evidence.term = shared(proof_evidence.term);
    proof_evidence.expected = shared(proof_evidence.expected);
    Ok(proof_evidence)
}

struct ImportedTerms<'arena> {
    arena: &'arena mut TermArena,
    by_syntax: FastHashMap<Term, TermHandle>,
    visited: Vec<u8>,
    mapped: Vec<TermHandle>,
    pending: Vec<(TermHandle, bool)>,
}
impl<'arena> ImportedTerms<'arena> {
    fn new(arena: &'arena mut TermArena) -> Self {
        Self {
            arena,
            by_syntax: FastHashMap::default(),
            visited: Vec::new(),
            mapped: Vec::new(),
            pending: Vec::new(),
        }
    }

    fn proof_evidence(
        &mut self,
        source: &TermArena,
        proof_evidence: &MathematicalProofEvidence,
    ) -> Result<MathematicalProofEvidence, CoreError> {
        let slots = source.len() + 1;
        self.visited.clear();
        self.visited.resize(slots, 0);
        if self.mapped.len() < slots {
            self.mapped.resize(slots, TermHandle::invalid());
        }
        Ok(MathematicalProofEvidence {
            signature: proof_evidence
                .signature
                .iter()
                .map(|declaration| {
                    Ok(Declaration {
                        level_arity: declaration.level_arity,
                        ty: self.term(source, declaration.ty)?,
                        body: declaration
                            .body
                            .map(|body| self.term(source, body))
                            .transpose()?,
                        kind: declaration.kind.clone(),
                    })
                })
                .collect::<Result<_, CoreError>>()?,
            level_arity: proof_evidence.level_arity,
            context: proof_evidence
                .context
                .iter()
                .map(|&term| self.term(source, term))
                .collect::<Result<_, CoreError>>()?,
            term: self.term(source, proof_evidence.term)?,
            expected: self.term(source, proof_evidence.expected)?,
        })
    }

    fn term(&mut self, source: &TermArena, handle: TermHandle) -> Result<TermHandle, CoreError> {
        self.pending.clear();
        self.pending.push((handle, false));
        while let Some((original, leaving)) = self.pending.pop() {
            let node = source.try_node(original).ok_or(CoreError::DummyTerm)?;
            let slot = original.arena_index() as usize;
            if slot >= self.visited.len() {
                self.visited.resize(slot + 1, 0);
                self.mapped.resize(slot + 1, TermHandle::invalid());
            }
            if leaving {
                let slots = node.subterms();
                let mut children = [original; MAX_SUBTERMS];
                for (index, (child, _)) in slots.iter().enumerate() {
                    children[index] = self.mapped[child.arena_index() as usize];
                }
                let term = node.with_children(&children[..slots.len()]);
                let imported = if let Some(&existing) = self.by_syntax.get(&term) {
                    existing
                } else {
                    let inserted = self.arena.insert(term.clone());
                    self.by_syntax.insert(term, inserted);
                    inserted
                };
                self.visited[slot] = 2;
                self.mapped[slot] = imported;
                continue;
            }
            match self.visited[slot] {
                2 => continue,
                1 => return Err(CoreError::DummyTerm),
                _ => (),
            }
            self.visited[slot] = 1;
            self.pending.push((original, true));
            for (child, _) in node.subterms().iter().rev() {
                self.pending.push((child, false));
            }
        }
        Ok(self.mapped[handle.arena_index() as usize])
    }
}

#[cfg(test)]
mod tests;
