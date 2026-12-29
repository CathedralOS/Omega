// Verifies batches of proof evidence across caller arenas while sharing checked signature prefixes.
//
// Each batch item is imported into a single destination `TermArena` via
// `ImportedTerms`, reusing the source-to-destination handle map when consecutive
// items share the same source arena pointer. Checked signatures are indexed in
// `SignaturePrefixTable`, a flat child/sibling trie with zero hash maps, so
// shared declaration prefixes are checked once and only the divergent suffix is
// extended via `check_signature_extension_with_scratch`.
//
// `SignaturePrefixTable` marks `is_block_end` only at atomic declaration
// boundaries (never inside a multi-entry inductive block), preventing a
// truncated signature from reusing a partial inductive block prefix.
// `share_proof_evidence_in_place` provides the same bottom-up DAG deduplication
// for single-item verification when the caller's arena is not already interned.

use super::{
    MathematicalProofEvidence, ProofEvidenceJudgment, ProofEvidenceScratch,
    verify_proof_evidence_judgment,
};
use crate::signature::{DeclarationKind, check_signature_extension_with_scratch};
use crate::term::MAX_SUBTERMS;
use crate::typing::VerifyScratch;
use crate::{Budget, CoreError, Declaration, Signature, Term, TermArena, TermHandle};

/// Handle-indexed open-addressed table deduplicating `Term` values stored in a
/// `TermArena` without cloning `Term` nodes into hash-map keys.
#[derive(Default)]
struct TermSyntaxTable {
    entries: Vec<(u64, TermHandle)>, // `(fast_hash, interned_handle)` pairs; 1-indexed by `buckets`
    buckets: Vec<u32>, // power-of-two linear-probe table storing `entry_index + 1` (0 = empty)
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
        self.find_by(hash, |handle| {
            arena.node(handle).stored_eq(term, arena.columns())
        })
    }

    fn find_by(&self, hash: u64, matches: impl Fn(TermHandle) -> bool) -> Option<TermHandle> {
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
            if entry_hash == hash && matches(handle) {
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

const NO_NODE: u32 = u32::MAX;

struct PrefixTrieNode {
    declaration: Declaration,
    first_child: u32,
    next_sibling: u32,
    /// Index into `SignaturePrefixTable::signatures` for a checked signature
    /// whose prefix up to this node matches the trie path.
    owner_signature: u32,
    /// Materialized exact-length `Signature` at this node once sliced.
    exact_signature: Option<Signature>,
    /// True only when this node terminates an atomic declaration block
    /// (never inside a multi-entry inductive block).
    is_block_end: bool,
}

/// Flat trie prefix table for checked signatures in a batch (zero `HashMap`/`BTreeMap`).
///
/// Walks the shared declaration prefix in `O(prefix_len + divergence_fanout)`
/// without duplicating prefix declaration vectors, and only reuses prefixes that
/// end on a valid atomic declaration block boundary.
#[derive(Default)]
struct SignaturePrefixTable {
    root_first_child: u32, // head of root sibling list, or `NO_NODE` when empty
    nodes: Vec<PrefixTrieNode>, // flat trie arena indexed by `u32` node IDs
    signatures: Vec<Signature>, // checked full signatures referenced by `owner_signature`
}

impl SignaturePrefixTable {
    fn new() -> Self {
        Self {
            root_first_child: NO_NODE,
            nodes: Vec::new(),
            signatures: Vec::new(),
        }
    }

    #[inline]
    fn is_block_boundary(declarations: &[Declaration], index: usize) -> bool {
        index == 0
            || index == declarations.len()
            || matches!(
                declarations[index].kind,
                DeclarationKind::Ordinary
                    | DeclarationKind::Inductive {
                        mutual_index: 0,
                        ..
                    }
            )
    }

    #[inline]
    fn find_child(&self, first_child: u32, declaration: &Declaration) -> u32 {
        let mut child = first_child;
        while child != NO_NODE {
            let node = &self.nodes[child as usize];
            if node.declaration == *declaration {
                return child;
            }
            child = node.next_sibling;
        }
        NO_NODE
    }

    /// Returns `(node_index, prefix_len)` for the deepest cached atomic block
    /// boundary matching a prefix of `declarations`.
    fn find_longest_prefix(&self, declarations: &[Declaration]) -> Option<(u32, usize)> {
        let mut first_child = self.root_first_child;
        let mut best: Option<(u32, usize)> = None;
        for (depth, declaration) in declarations.iter().enumerate() {
            let child = self.find_child(first_child, declaration);
            if child == NO_NODE {
                break;
            }
            let node = &self.nodes[child as usize];
            if node.is_block_end {
                best = Some((child, depth + 1));
            }
            first_child = node.first_child;
        }
        best
    }

    fn materialize_signature(&mut self, node_index: u32, prefix_len: usize) -> Signature {
        let node = &mut self.nodes[node_index as usize];
        if let Some(exact) = &node.exact_signature {
            return exact.clone();
        }
        let owner = &self.signatures[node.owner_signature as usize];
        let materialized = if owner.len() == prefix_len {
            owner.clone()
        } else {
            owner.prefix(prefix_len)
        };
        node.exact_signature = Some(materialized.clone());
        materialized
    }

    fn insert_from(
        &mut self,
        declarations: &[Declaration],
        mut parent: u32,
        start_index: usize,
        signature: Signature,
    ) {
        if declarations.is_empty() || start_index >= declarations.len() {
            return;
        }
        let signature_index = self.signatures.len() as u32;
        self.signatures.push(signature.clone());
        for (offset, declaration) in declarations[start_index..].iter().enumerate() {
            let index = start_index + offset;
            let first_child = if parent == NO_NODE {
                self.root_first_child
            } else {
                self.nodes[parent as usize].first_child
            };
            let existing = self.find_child(first_child, declaration);
            let node_index = if existing != NO_NODE {
                existing
            } else {
                let new_index = self.nodes.len() as u32;
                let is_block_end = Self::is_block_boundary(declarations, index + 1);
                self.nodes.push(PrefixTrieNode {
                    declaration: declaration.clone(),
                    first_child: NO_NODE,
                    next_sibling: first_child,
                    owner_signature: signature_index,
                    exact_signature: None,
                    is_block_end,
                });
                if parent == NO_NODE {
                    self.root_first_child = new_index;
                } else {
                    self.nodes[parent as usize].first_child = new_index;
                }
                new_index
            };
            if index + 1 == declarations.len() {
                let node = &mut self.nodes[node_index as usize];
                node.is_block_end = true;
                node.exact_signature = Some(signature.clone());
            }
            parent = node_index;
        }
    }
}

pub fn verify_mathematical_proof_evidence_batch(
    proof_evidence: &[(&TermArena, &MathematicalProofEvidence)],
    budget: &mut Budget,
) -> Result<(), MathematicalProofEvidenceBatchError> {
    let mut destination = TermArena::new();
    let mut imported = ImportedTerms::new(&mut destination);
    let mut signature_table = SignaturePrefixTable::new();
    let mut pooled_scratch = VerifyScratch::acquire(imported.arena);
    let scratch = pooled_scratch.get_mut();
    let mut previous_source: Option<*const TermArena> = None;

    for (ordinal, (source, proof_evidence)) in proof_evidence.iter().enumerate() {
        let source_pointer = std::ptr::from_ref(*source);
        let proof_evidence = if previous_source == Some(source_pointer) {
            imported.proof_evidence_reusing_source(source, proof_evidence)
        } else {
            previous_source = Some(source_pointer);
            imported.proof_evidence(source, proof_evidence)
        }
        .map_err(|error| MathematicalProofEvidenceBatchError { ordinal, error })?;

        let result = (|| {
            scratch.inferred.reset_for_arena(imported.arena);
            let signature_len = proof_evidence.signature.len();
            let signature = if signature_len == 0 {
                Signature::new()
            } else if let Some((node_index, prefix_len)) =
                signature_table.find_longest_prefix(&proof_evidence.signature)
            {
                let base_sig = signature_table.materialize_signature(node_index, prefix_len);
                if prefix_len == signature_len {
                    base_sig
                } else {
                    let checked_signature = check_signature_extension_with_scratch(
                        imported.arena,
                        base_sig,
                        &proof_evidence.signature,
                        prefix_len,
                        budget,
                        scratch,
                    )
                    .map_err(|failure| failure.error)?;
                    signature_table.insert_from(
                        &proof_evidence.signature,
                        node_index,
                        prefix_len,
                        checked_signature.clone(),
                    );
                    checked_signature
                }
            } else {
                let checked_signature = check_signature_extension_with_scratch(
                    imported.arena,
                    Signature::new(),
                    &proof_evidence.signature,
                    0,
                    budget,
                    scratch,
                )
                .map_err(|failure| failure.error)?;
                signature_table.insert_from(
                    &proof_evidence.signature,
                    NO_NODE,
                    0,
                    checked_signature.clone(),
                );
                checked_signature
            };
            verify_proof_evidence_judgment(
                imported.arena,
                signature,
                ProofEvidenceScratch::Pooled(scratch),
                ProofEvidenceJudgment::from_evidence(&proof_evidence),
                budget,
            )
            .map(|_| ())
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
            let term = node.with_children(arena, &children[..slots.len()]);
            let hash = term.fast_hash();
            if let Some(existing) = syntax.find(arena, &term, hash) {
                existing
            } else {
                let inserted = arena.insert(term);
                syntax.insert(hash, inserted);
                inserted
            }
        } else {
            let hash = node.stored_hash(arena.columns());
            if let Some(existing) =
                syntax.find_by(hash, |other| node.same_syntax(arena.node(other), arena))
            {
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
    by_syntax: TermSyntaxTable, // fallback dedup table when `arena` is not self-interning
    visited: Vec<u8>,           // 0 = unvisited, 1 = on stack (cycle guard), 2 = mapped
    dirty_visited: Vec<u32>,    // touched slots in `visited`, cleared in O(touched) between arenas
    mapped: Vec<TermHandle>,    // destination handle per visited source arena slot
    pending: Vec<(TermHandle, bool)>, // iterative postorder worklist `(handle, leaving)`
}
impl<'arena> ImportedTerms<'arena> {
    fn new(arena: &'arena mut TermArena) -> Self {
        Self {
            arena,
            by_syntax: TermSyntaxTable::default(),
            visited: Vec::new(),
            dirty_visited: Vec::new(),
            mapped: Vec::new(),
            pending: Vec::new(),
        }
    }

    #[inline]
    fn reset_visited(&mut self) {
        for &slot in &self.dirty_visited {
            self.visited[slot as usize] = 0;
        }
        self.dirty_visited.clear();
    }

    fn proof_evidence(
        &mut self,
        source: &TermArena,
        proof_evidence: &MathematicalProofEvidence,
    ) -> Result<MathematicalProofEvidence, CoreError> {
        self.reset_visited();
        self.proof_evidence_reusing_source(source, proof_evidence)
    }

    fn proof_evidence_reusing_source(
        &mut self,
        source: &TermArena,
        proof_evidence: &MathematicalProofEvidence,
    ) -> Result<MathematicalProofEvidence, CoreError> {
        let slots = source.len() + 1;
        if self.visited.len() < slots {
            self.visited.resize(slots, 0);
        }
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
                let term = node.with_children(source, &children[..slots.len()]);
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
            self.dirty_visited.push(slot as u32);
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
