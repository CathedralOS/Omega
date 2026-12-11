use super::MathematicalProofEvidence;
use crate::term::MAX_SUBTERMS;
use crate::{
    Budget, Context, CoreError, Declaration, Signature, Term, TermArena, TermHandle,
    check_signature,
};

/// Handle-indexed open-addressed table deduplicating `Term` values stored in a
/// `TermArena` without cloning `Term` nodes into hash-map keys.
#[derive(Default)]
struct TermSyntaxTable {
    entries: Vec<(u64, TermHandle)>,
    buckets: Vec<u32>,
}

impl TermSyntaxTable {
    fn with_capacity(capacity: usize) -> Self {
        if capacity == 0 {
            return Self::default();
        }
        let bucket_len = capacity.saturating_mul(2).next_power_of_two().max(16);
        Self {
            entries: Vec::with_capacity(capacity),
            buckets: vec![0u32; bucket_len],
        }
    }

    #[inline]
    fn find(&self, arena: &TermArena, term: &Term, hash: u64) -> Option<TermHandle> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (entry_hash, handle) = self.entries[(entry - 1) as usize];
            if entry_hash == hash && arena.node(handle).fast_eq(term) {
                return Some(handle);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, hash: u64, handle: TermHandle) {
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(16);
            self.buckets.clear();
            self.buckets.resize(new_len, 0);
            let mask = new_len - 1;
            for (index, &(entry_hash, _)) in self.entries.iter().enumerate() {
                let mut slot = (entry_hash as usize) & mask;
                while self.buckets[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                self.buckets[slot] = (index + 1) as u32;
            }
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.buckets[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.entries.push((hash, handle));
        debug_assert!(self.entries.len() <= u32::MAX as usize);
        self.buckets[slot] = self.entries.len() as u32;
    }
}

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
    let mut syntax = TermSyntaxTable::with_capacity(postorder.len());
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
            let hash = term.fast_hash();
            if let Some(existing) = syntax.find(arena, &term, hash) {
                existing
            } else {
                let inserted = arena.insert(term);
                syntax.insert(hash, inserted);
                inserted
            }
        } else {
            let hash = node.fast_hash();
            if let Some(existing) = syntax.find(arena, node, hash) {
                existing
            } else {
                syntax.insert(hash, handle);
                handle
            }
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
    by_syntax: TermSyntaxTable,
    visited: Vec<u8>,
    mapped: Vec<TermHandle>,
    pending: Vec<(TermHandle, bool)>,
}
impl<'arena> ImportedTerms<'arena> {
    fn new(arena: &'arena mut TermArena) -> Self {
        Self {
            arena,
            by_syntax: TermSyntaxTable::default(),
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
                let imported = if self.arena.is_all_valid_and_interned() {
                    // Interned destination arenas already deduplicate by syntax in O(1).
                    self.arena.insert(term)
                } else {
                    let hash = term.fast_hash();
                    if let Some(existing) = self.by_syntax.find(self.arena, &term, hash) {
                        existing
                    } else {
                        let inserted = self.arena.insert(term);
                        self.by_syntax.insert(hash, inserted);
                        inserted
                    }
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
