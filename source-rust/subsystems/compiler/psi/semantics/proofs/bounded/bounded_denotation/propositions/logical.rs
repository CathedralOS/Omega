// Iterative syntax interning and bottom-up proposition denotation for logical connectives.

use super::denotation::{FlatIndexMap, flat_index_hash};
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SyntaxKey(u32);

#[derive(Clone, Copy, PartialEq, Eq)]
enum LogicalKind {
    Conjunction,
    Disjunction,
    Implication,
}

#[derive(Clone, Copy)]
struct LogicalEntry {
    hash: u64,
    kind: LogicalKind,
    start: u32,
    len: u32,
    key: SyntaxKey,
}

#[derive(Default)]
pub(super) struct LogicalTable {
    atoms: FlatIndexMap<Proposition, SyntaxKey>,
    key_pool: Vec<SyntaxKey>, // Flat pool of child `SyntaxKey` slices referenced by `LogicalEntry`.
    logical_entries: Vec<LogicalEntry>,
    logical_buckets: Vec<u32>, // Power-of-two table storing 1-based indices into `logical_entries` (0 = empty); grown at 70% load.
    terms: Vec<Option<TermHandle>>, // Indexed by `SyntaxKey.0`; populated once on first denotation.
}

impl LogicalTable {
    pub(super) fn clear(&mut self) {
        self.atoms.clear();
        // Release oversized scratch buffers so one wide proposition does not pin memory across proofs.
        if self.key_pool.capacity() > 512 {
            self.key_pool = Vec::new();
        } else {
            self.key_pool.clear();
        }
        if !self.logical_entries.is_empty() {
            if self.logical_entries.capacity() > 256 || self.logical_buckets.len() > 512 {
                self.logical_entries = Vec::new();
                self.logical_buckets = Vec::new();
            } else {
                self.logical_entries.clear();
                if !self.logical_buckets.is_empty() {
                    self.logical_buckets.fill(0);
                }
            }
        }
        if self.terms.capacity() > 512 {
            self.terms = Vec::new();
        } else {
            self.terms.clear();
        }
    }

    #[inline]
    fn hash_logical(kind: LogicalKind, children: &[SyntaxKey]) -> u64 {
        let mut hash_state: u64 = match kind {
            LogicalKind::Conjunction => 0x9e37_79b9_7f4a_7c15,
            LogicalKind::Disjunction => 0xbf58_476d_1ce4_e5b9,
            LogicalKind::Implication => 0x94d0_49bb_1331_11eb,
        };
        hash_state ^= (children.len() as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        for &child in children {
            hash_state = hash_state.rotate_left(5) ^ (child.0 as u64);
            hash_state = hash_state.wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        hash_state ^ (hash_state >> 32)
    }

    fn alloc(&mut self) -> SyntaxKey {
        let syntax_key = SyntaxKey(u32::try_from(self.terms.len()).expect("syntax key count"));
        self.terms.push(None);
        syntax_key
    }

    fn intern_atom(&mut self, proposition: &Proposition) -> SyntaxKey {
        let hash = flat_index_hash(proposition);
        let terms = &mut self.terms;
        *self.atoms.get_or_insert_with_hash(
            hash,
            proposition,
            || proposition.clone(),
            || {
                let syntax_key = SyntaxKey(u32::try_from(terms.len()).expect("syntax key count"));
                terms.push(None);
                syntax_key
            },
        )
    }

    #[cold]
    #[inline(never)]
    fn grow_logical_buckets(&mut self, new_cap: usize) {
        self.logical_buckets.clear();
        self.logical_buckets.resize(new_cap, 0);
        let mask = new_cap - 1;
        for (entry_index, entry) in self.logical_entries.iter().enumerate() {
            let mut slot = (entry.hash as usize) & mask;
            while self.logical_buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.logical_buckets[slot] = (entry_index + 1) as u32;
        }
    }

    fn intern_logical(&mut self, kind: LogicalKind, children: &[SyntaxKey]) -> SyntaxKey {
        let hash = Self::hash_logical(kind, children);
        if !self.logical_buckets.is_empty() {
            let mask = self.logical_buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let bucket = self.logical_buckets[slot];
                if bucket == 0 {
                    if (self.logical_entries.len() + 1) * 10 < self.logical_buckets.len() * 7 {
                        let syntax_key = self.alloc();
                        let start = u32::try_from(self.key_pool.len()).expect("syntax pool count");
                        let len = u32::try_from(children.len()).expect("logical arity");
                        self.key_pool.extend_from_slice(children);
                        self.logical_entries.push(LogicalEntry {
                            hash,
                            kind,
                            start,
                            len,
                            key: syntax_key,
                        });
                        self.logical_buckets[slot] = self.logical_entries.len() as u32;
                        return syntax_key;
                    }
                    break;
                }
                let entry = self.logical_entries[(bucket - 1) as usize];
                if entry.hash == hash && entry.kind == kind && entry.len as usize == children.len()
                {
                    let start = entry.start as usize;
                    if &self.key_pool[start..start + children.len()] == children {
                        return entry.key;
                    }
                }
                slot = (slot + 1) & mask;
            }
        }
        let new_cap = (self.logical_buckets.len() * 2).max(32);
        self.grow_logical_buckets(new_cap);
        let mask = self.logical_buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.logical_buckets[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        let syntax_key = self.alloc();
        let start = u32::try_from(self.key_pool.len()).expect("syntax pool count");
        let len = u32::try_from(children.len()).expect("logical arity");
        self.key_pool.extend_from_slice(children);
        self.logical_entries.push(LogicalEntry {
            hash,
            kind,
            start,
            len,
            key: syntax_key,
        });
        self.logical_buckets[slot] = self.logical_entries.len() as u32;
        syntax_key
    }

    #[inline]
    fn get(&self, syntax_key: SyntaxKey) -> Option<TermHandle> {
        self.terms[syntax_key.0 as usize]
    }

    #[inline]
    fn publish(&mut self, syntax_key: SyntaxKey, term: TermHandle) {
        let slot = &mut self.terms[syntax_key.0 as usize];
        debug_assert!(slot.is_none() || *slot == Some(term));
        *slot = Some(term);
    }
}

#[derive(Clone, Copy)]
enum Work<'a> {
    Enter(&'a Proposition),
    Close(LogicalKind, usize),
}

struct InlineStack<T: Copy, const N: usize> {
    inline: [T; N],
    inline_len: usize,
    overflow: Vec<T>,
}

impl<T: Copy, const N: usize> InlineStack<T, N> {
    #[inline]
    fn new(fill: T) -> Self {
        Self {
            inline: [fill; N],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.inline_len + self.overflow.len()
    }

    #[inline]
    fn push(&mut self, item: T) {
        if self.overflow.is_empty() && self.inline_len < N {
            self.inline[self.inline_len] = item;
            self.inline_len += 1;
        } else {
            self.overflow.push(item);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<T> {
        if let Some(item) = self.overflow.pop() {
            Some(item)
        } else if self.inline_len > 0 {
            self.inline_len -= 1;
            Some(self.inline[self.inline_len])
        } else {
            None
        }
    }
}

pub(super) fn denote(
    denotation: &mut Denotation,
    prop: &Proposition,
) -> Result<TermHandle, BoundedDenotationError> {
    if !matches!(
        prop,
        Proposition::Conjunction(_) | Proposition::Disjunction(_) | Proposition::Implication { .. }
    ) {
        let key = denotation.denotations.intern_atom(prop);
        if let Some(term) = denotation.denotations.get(key) {
            return Ok(term);
        }
        let term = denotation.denote_leaf(prop)?;
        denotation.denotations.publish(key, term);
        return Ok(term);
    }

    let mut work: InlineStack<Work<'_>, 32> = InlineStack::new(Work::Enter(prop));
    work.push(Work::Enter(prop));
    let mut values: InlineStack<(SyntaxKey, TermHandle), 16> =
        InlineStack::new((SyntaxKey(0), TermHandle::invalid()));

    while let Some(item) = work.pop() {
        match item {
            Work::Enter(current_prop) => match current_prop {
                Proposition::Conjunction(cs) => {
                    if cs.len() < 2 {
                        return Err(BoundedDenotationError::ProofEvidence(
                            ProofError::RuleConclusionMismatch("conjunction arity"),
                        ));
                    }
                    work.push(Work::Close(LogicalKind::Conjunction, cs.len()));
                    for child in cs.iter().rev() {
                        work.push(Work::Enter(child));
                    }
                }
                Proposition::Disjunction(cs) => {
                    if cs.len() < 2 {
                        return Err(BoundedDenotationError::ProofEvidence(
                            ProofError::RuleConclusionMismatch("disjunction arity"),
                        ));
                    }
                    work.push(Work::Close(LogicalKind::Disjunction, cs.len()));
                    for child in cs.iter().rev() {
                        work.push(Work::Enter(child));
                    }
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    work.push(Work::Close(LogicalKind::Implication, 2));
                    work.push(Work::Enter(conclusion));
                    work.push(Work::Enter(premise));
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {
                    let key = denotation.denotations.intern_atom(current_prop);
                    let term = if let Some(term) = denotation.denotations.get(key) {
                        term
                    } else {
                        let term = denotation.denote_leaf(current_prop)?;
                        denotation.denotations.publish(key, term);
                        term
                    };
                    values.push((key, term));
                }
            },
            Work::Close(kind, count) => {
                let (key, term) = if count <= 16 {
                    let mut child_keys = [SyntaxKey(0); 16];
                    let mut child_terms = [TermHandle::invalid(); 16];
                    for child_index in (0..count).rev() {
                        let (child_key, child_term) = values.pop().expect("logical child");
                        child_keys[child_index] = child_key;
                        child_terms[child_index] = child_term;
                    }
                    let key = denotation
                        .denotations
                        .intern_logical(kind, &child_keys[..count]);
                    let term = if let Some(term) = denotation.denotations.get(key) {
                        term
                    } else {
                        let term = match kind {
                            LogicalKind::Conjunction => {
                                denotation.conjunction_terms_slice(&child_terms[..count])
                            }
                            LogicalKind::Disjunction => {
                                denotation.disjunction_terms_slice(&child_terms[..count])
                            }
                            LogicalKind::Implication => {
                                denotation.pi(child_terms[0], child_terms[1])
                            }
                        };
                        denotation.denotations.publish(key, term);
                        term
                    };
                    (key, term)
                } else {
                    let mut child_keys = vec![SyntaxKey(0); count];
                    let mut child_terms = vec![TermHandle::invalid(); count];
                    for child_index in (0..count).rev() {
                        let (child_key, child_term) = values.pop().expect("logical child");
                        child_keys[child_index] = child_key;
                        child_terms[child_index] = child_term;
                    }
                    let key = denotation.denotations.intern_logical(kind, &child_keys);
                    let term = if let Some(term) = denotation.denotations.get(key) {
                        term
                    } else {
                        let term = match kind {
                            LogicalKind::Conjunction => {
                                denotation.conjunction_terms_slice(&child_terms)
                            }
                            LogicalKind::Disjunction => {
                                denotation.disjunction_terms_slice(&child_terms)
                            }
                            LogicalKind::Implication => {
                                denotation.pi(child_terms[0], child_terms[1])
                            }
                        };
                        denotation.denotations.publish(key, term);
                        term
                    };
                    (key, term)
                };
                values.push((key, term));
            }
        }
    }

    let (_, root_term) = values.pop().expect("root proposition term");
    debug_assert_eq!(values.len(), 0);
    Ok(root_term)
}
