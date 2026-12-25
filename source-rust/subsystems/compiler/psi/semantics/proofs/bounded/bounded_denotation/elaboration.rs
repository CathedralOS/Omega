// Iteratively elaborates `ProofNode` DAGs into de Bruijn `mathematical_kernel`
// terms with scope-aware memoization and rule-by-rule premise validation.

use super::*;

// ============================================================================
// Iterative ProofNode elaboration
// ============================================================================

const EMPTY_TERM_BUCKET: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct ScopedTermEntry {
    scope_id: u64,
    node_address: usize,
    term: TermHandle,
    uses_local: bool,
}

#[derive(Clone, Copy)]
struct AmbientTermEntry {
    node_address: usize,
    depth: u32,
    term: TermHandle,
}

enum ElaboratedTermHit {
    Exact { term: TermHandle, uses_local: bool },
    AmbientShift { term: TermHandle, shift_amount: u32 },
}

#[derive(Default)]
struct ElaborationTermTable {
    scoped_entries: Vec<ScopedTermEntry>, // Exact `(scope_id, node_address)` memo hits.
    scoped_buckets: Vec<u32>, // Open-addressed index into `scoped_entries` (`EMPTY_TERM_BUCKET` = empty).
    scoped_dirty_buckets: Vec<u32>, // Occupied bucket indices in `scoped_buckets` for O(entries) clear.
    ambient_entries: Vec<AmbientTermEntry>, // Scope-independent (`!uses_local`) hits reusable at any `depth >= entry.depth`.
    ambient_buckets: Vec<u32>,              // Open-addressed index into `ambient_entries`.
    ambient_dirty_buckets: Vec<u32>, // Occupied bucket indices in `ambient_buckets` for O(entries) clear.
}

impl ElaborationTermTable {
    pub(super) fn clear(&mut self) {
        if !self.scoped_entries.is_empty() {
            self.scoped_entries.clear();
            for bucket_index in self.scoped_dirty_buckets.drain(..) {
                self.scoped_buckets[bucket_index as usize] = EMPTY_TERM_BUCKET;
            }
        }
        if !self.ambient_entries.is_empty() {
            self.ambient_entries.clear();
            for bucket_index in self.ambient_dirty_buckets.drain(..) {
                self.ambient_buckets[bucket_index as usize] = EMPTY_TERM_BUCKET;
            }
        }
    }

    fn hash_scoped_key(scope_id: u64, node_address: usize) -> usize {
        let mixed = scope_id.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (node_address as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn hash_node_address(node_address: usize) -> usize {
        let mixed = (node_address as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn lookup(
        &self,
        scope_id: u64,
        node_address: usize,
        current_depth: u32,
    ) -> Option<ElaboratedTermHit> {
        if !self.scoped_buckets.is_empty() {
            let bucket_mask = self.scoped_buckets.len() - 1;
            let mut bucket_index = Self::hash_scoped_key(scope_id, node_address) & bucket_mask;
            for _ in 0..self.scoped_buckets.len() {
                let entry_slot = self.scoped_buckets[bucket_index];
                if entry_slot == EMPTY_TERM_BUCKET {
                    break;
                }
                let entry = self.scoped_entries[entry_slot as usize];
                if entry.scope_id == scope_id && entry.node_address == node_address {
                    return Some(ElaboratedTermHit::Exact {
                        term: entry.term,
                        uses_local: entry.uses_local,
                    });
                }
                bucket_index = (bucket_index + 1) & bucket_mask;
            }
        }
        if !self.ambient_buckets.is_empty() {
            let bucket_mask = self.ambient_buckets.len() - 1;
            let mut bucket_index = Self::hash_node_address(node_address) & bucket_mask;
            for _ in 0..self.ambient_buckets.len() {
                let entry_slot = self.ambient_buckets[bucket_index];
                if entry_slot == EMPTY_TERM_BUCKET {
                    break;
                }
                let entry = self.ambient_entries[entry_slot as usize];
                if entry.node_address == node_address {
                    return (current_depth >= entry.depth).then(|| {
                        ElaboratedTermHit::AmbientShift {
                            term: entry.term,
                            shift_amount: current_depth - entry.depth,
                        }
                    });
                }
                bucket_index = (bucket_index + 1) & bucket_mask;
            }
        }
        None
    }

    fn insert_scoped(
        &mut self,
        scope_id: u64,
        node_address: usize,
        term: TermHandle,
        uses_local: bool,
    ) {
        self.ensure_scoped_bucket_capacity();
        let bucket_mask = self.scoped_buckets.len() - 1;
        let mut bucket_index = Self::hash_scoped_key(scope_id, node_address) & bucket_mask;
        loop {
            let entry_slot = self.scoped_buckets[bucket_index];
            if entry_slot == EMPTY_TERM_BUCKET {
                let next_entry_slot = u32::try_from(self.scoped_entries.len())
                    .expect("ElaborationTermTable scoped entry overflow");
                self.scoped_entries.push(ScopedTermEntry {
                    scope_id,
                    node_address,
                    term,
                    uses_local,
                });
                self.scoped_buckets[bucket_index] = next_entry_slot;
                self.scoped_dirty_buckets.push(bucket_index as u32);
                return;
            }
            let entry = &mut self.scoped_entries[entry_slot as usize];
            if entry.scope_id == scope_id && entry.node_address == node_address {
                entry.term = term;
                entry.uses_local = uses_local;
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    fn record_elaborated(
        &mut self,
        scope_id: u64,
        node_address: usize,
        depth: u32,
        term: TermHandle,
        uses_local: bool,
    ) {
        self.insert_scoped(scope_id, node_address, term, uses_local);
        if uses_local {
            return;
        }
        self.ensure_ambient_bucket_capacity();
        let bucket_mask = self.ambient_buckets.len() - 1;
        let mut bucket_index = Self::hash_node_address(node_address) & bucket_mask;
        loop {
            let entry_slot = self.ambient_buckets[bucket_index];
            if entry_slot == EMPTY_TERM_BUCKET {
                let next_entry_slot = u32::try_from(self.ambient_entries.len())
                    .expect("ElaborationTermTable ambient entry overflow");
                self.ambient_entries.push(AmbientTermEntry {
                    node_address,
                    depth,
                    term,
                });
                self.ambient_buckets[bucket_index] = next_entry_slot;
                self.ambient_dirty_buckets.push(bucket_index as u32);
                return;
            }
            let entry = &mut self.ambient_entries[entry_slot as usize];
            if entry.node_address == node_address {
                // Keep the shallowest depth seen so later lookups at any deeper
                // scope can shift upward (`current_depth - entry.depth >= 0`).
                if depth < entry.depth {
                    entry.depth = depth;
                    entry.term = term;
                }
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    fn ensure_scoped_bucket_capacity(&mut self) {
        let next_entry_count = self.scoped_entries.len() + 1;
        if self.scoped_buckets.is_empty() || next_entry_count * 10 > self.scoped_buckets.len() * 7 {
            let next_capacity = if self.scoped_buckets.is_empty() {
                16
            } else {
                self.scoped_buckets.len() * 2
            };
            let mut next_buckets = vec![EMPTY_TERM_BUCKET; next_capacity];
            let mut next_dirty = Vec::with_capacity(self.scoped_entries.len().max(16));
            let bucket_mask = next_capacity - 1;
            for (entry_index, entry) in self.scoped_entries.iter().enumerate() {
                let mut bucket_index =
                    Self::hash_scoped_key(entry.scope_id, entry.node_address) & bucket_mask;
                while next_buckets[bucket_index] != EMPTY_TERM_BUCKET {
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                next_buckets[bucket_index] =
                    u32::try_from(entry_index).expect("ElaborationTermTable scoped index overflow");
                next_dirty.push(bucket_index as u32);
            }
            self.scoped_buckets = next_buckets;
            self.scoped_dirty_buckets = next_dirty;
        }
    }

    fn ensure_ambient_bucket_capacity(&mut self) {
        let next_entry_count = self.ambient_entries.len() + 1;
        if self.ambient_buckets.is_empty() || next_entry_count * 10 > self.ambient_buckets.len() * 7
        {
            let next_capacity = if self.ambient_buckets.is_empty() {
                16
            } else {
                self.ambient_buckets.len() * 2
            };
            let mut next_buckets = vec![EMPTY_TERM_BUCKET; next_capacity];
            let mut next_dirty = Vec::with_capacity(self.ambient_entries.len().max(16));
            let bucket_mask = next_capacity - 1;
            for (entry_index, entry) in self.ambient_entries.iter().enumerate() {
                let mut bucket_index = Self::hash_node_address(entry.node_address) & bucket_mask;
                while next_buckets[bucket_index] != EMPTY_TERM_BUCKET {
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                next_buckets[bucket_index] = u32::try_from(entry_index)
                    .expect("ElaborationTermTable ambient index overflow");
                next_dirty.push(bucket_index as u32);
            }
            self.ambient_buckets = next_buckets;
            self.ambient_dirty_buckets = next_dirty;
        }
    }
}

#[derive(Default)]
pub(super) struct ElaborationScratch {
    pub(super) context_bindings: Vec<TermHandle>,
    pub(super) local_roster: Vec<Proposition>,
    pub(super) local_positions: Vec<u32>,
    term_table: ElaborationTermTable,
}

impl ElaborationScratch {
    pub(super) fn clear(&mut self) {
        if self.context_bindings.capacity() > 512 {
            self.context_bindings = Vec::new();
        } else {
            self.context_bindings.clear();
        }
        if self.local_roster.capacity() > 128 {
            self.local_roster = Vec::new();
        } else {
            self.local_roster.clear();
        }
        if self.local_positions.capacity() > 128 {
            self.local_positions = Vec::new();
        } else {
            self.local_positions.clear();
        }
        self.term_table.clear();
    }
}

pub(super) struct Elaboration<'a> {
    pub(super) denotation: Denotation,
    pub(super) context: &'a PropositionContext,
    pub(super) ambient_assumptions: &'a [Proposition],
    pub(super) axioms: &'a [Proposition],
    pub(super) machine_parameter_values: &'a [ValueId],
    pub(super) ambient: usize, // Count of ambient assumptions; local hypotheses start at `index >= ambient`.
    pub(super) context_bindings: Vec<TermHandle>,
    pub(super) expected: TermHandle,
    pub(super) root_goal_proof_addr: usize,
    pub(super) local_roster: Vec<Proposition>, // Hypotheses pushed by `ImplicationIntroduction` / `DisjunctionElimination`.
    pub(super) local_positions: Vec<u32>, // Binder depth where each local hypothesis was introduced.
    term_table: ElaborationTermTable,
    pub(super) depth: u32, // Total active binders (`ambient + axioms + local/intermediate`).
    pub(super) scope_id: u64, // Monotonic ID identifying the current binder stack for memoization.
    pub(super) next_scope: u64, // Next unused `scope_id`; never decremented on scope exit.
    pub(super) prevalidated: bool,
    pub(super) steps: u64, // Elaboration step counter capped at `MAX_ELABORATION_NODES`.
    pub(super) rules: crate::proof::AcceptedRuleSet,
    pub(super) assumptions: PremiseRoster,
    pub(super) semantic_axioms: PremiseRoster,
}

macro_rules! proof_evidence_error {
    ($e:expr) => {
        BoundedDenotationError::ProofEvidence($e)
    };
}

pub(super) struct ChildEvidence<'p> {
    inline: [Option<(&'p ProofNode, TermHandle)>; 3],
    inline_pos: usize,
    inline_len: usize,
    overflow: std::vec::IntoIter<(&'p ProofNode, TermHandle)>,
}

impl ChildEvidence<'_> {
    fn take(&mut self, expected: &ProofNode) -> TermHandle {
        let (child_proof, term) = if self.inline_pos < self.inline_len {
            let entry = self.inline[self.inline_pos]
                .take()
                .expect("one elaborated child in order");
            self.inline_pos += 1;
            entry
        } else {
            self.overflow.next().expect("one elaborated child in order")
        };
        assert!(
            std::ptr::eq(child_proof, expected),
            "child evidence matches scheduled premise"
        );
        term
    }
    fn finish(mut self) {
        assert!(
            self.inline_pos == self.inline_len && self.overflow.next().is_none(),
            "all child evidence consumed"
        );
    }
}

pub(super) struct Children<'p> {
    pub(super) fixed: [Option<&'p ProofNode>; 3],
    pub(super) remaining: &'p [std::sync::Arc<ProofNode>],
}
impl<'p> Children<'p> {
    fn fixed(nodes: [Option<&'p ProofNode>; 3]) -> Self {
        Self {
            fixed: nodes,
            remaining: &[],
        }
    }
    fn slice(nodes: &'p [std::sync::Arc<ProofNode>]) -> Self {
        Self {
            fixed: [None; 3],
            remaining: nodes,
        }
    }
    fn len(&self) -> usize {
        self.fixed.iter().filter(|node| node.is_some()).count() + self.remaining.len()
    }
    fn next(&mut self) -> Option<&'p ProofNode> {
        for slot in &mut self.fixed {
            if let Some(node) = slot.take() {
                return Some(node);
            }
        }
        let (head, tail) = self.remaining.split_first()?;
        self.remaining = tail;
        Some(head)
    }
}

pub(super) struct PartialNode<'p> {
    pub(super) proof: &'p ProofNode,
    pub(super) children: Children<'p>,
    pub(super) awaiting: Option<&'p ProofNode>,
    inline_evidence: [Option<(&'p ProofNode, TermHandle)>; 3],
    inline_len: usize,
    overflow_evidence: Vec<(&'p ProofNode, TermHandle)>,
    pub(super) uses_local: bool,
}

impl<'p> PartialNode<'p> {
    fn new(proof: &'p ProofNode) -> Result<Self, BoundedDenotationError> {
        use ProofRule::*;
        let children = match &proof.rule {
            IntegerFloatExact
            | StructuralCaseExhaustion
            | Primitive(_)
            | Assumption { .. }
            | SemanticAxiom { .. }
            | IntegerCorrelatedForbiddenRoots { .. } => Children::fixed([None; 3]),
            ConjunctionIntroduction(cs) => {
                let Proposition::Conjunction(exp) = &proof.conclusion else {
                    return Err(proof_evidence_error!(ProofError::RuleConclusionMismatch(
                        "conjunction introduction"
                    )));
                };
                if cs.len() != exp.len() {
                    return Err(proof_evidence_error!(ProofError::ConjunctionArityMismatch));
                }
                Children::slice(cs)
            }
            FloatIntegerConversion { premise, computed } => {
                Children::fixed([Some(premise), computed.as_deref(), None])
            }
            IeeeFloatOrderChain(cs)
            | FloatMeaningNormalization(cs)
            | IntegerMathRemainderZero(cs) => Children::slice(cs),
            ConjunctionElimination {
                conjunction: first_child,
                ..
            } => Children::fixed([Some(first_child), None, None]),
            EqualitySymmetry {
                equality: first_child,
            }
            | PredicateDenotation {
                premise: first_child,
            }
            | IntegerOrderDiscreteness {
                relation: first_child,
            }
            | IntegerOrderWeakening {
                relation: first_child,
            }
            | IntegerMathOrderTranslation {
                relation: first_child,
                ..
            }
            | IntegerPowerOfTwoOrder { order: first_child }
            | IntegerAffineBound {
                root_bound: first_child,
                ..
            }
            | IntegerCastBound {
                root_bound: first_child,
                ..
            } => Children::fixed([Some(first_child), None, None]),
            DisjunctionIntroduction { disjunct, index } => {
                let Proposition::Disjunction(ds) = &proof.conclusion else {
                    return Err(proof_evidence_error!(ProofError::RuleConclusionMismatch(
                        "disjunction introduction"
                    )));
                };
                if *index >= ds.len() {
                    return Err(proof_evidence_error!(ProofError::UnknownDisjunct(*index)));
                }
                Children::fixed([Some(disjunct), None, None])
            }
            ImplicationElimination {
                implication: first_child,
                premise: second_child,
            }
            | EqualityTransitivity {
                left_equals_middle: first_child,
                middle_equals_right: second_child,
            }
            | IntegerMultiplyOrder {
                nonnegative: first_child,
                relation: second_child,
            }
            | IntegerSubtractOrder {
                difference: first_child,
                positive: second_child,
            }
            | IntegerAddOrder {
                sum: first_child,
                positive: second_child,
            }
            | IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: first_child,
                middle_less_or_equal_right: second_child,
            }
            | IntegerStrictOrderTransitivity {
                left_to_middle: first_child,
                middle_to_right: second_child,
            }
            | IntegerOrderAntisymmetry {
                forward: first_child,
                backward: second_child,
            }
            | IntegerOrderSubstitution {
                relation: first_child,
                equality: second_child,
                ..
            }
            | IntegerExactAddDefinitionBound {
                left_bound: first_child,
                right_bound: second_child,
                ..
            }
            | IntegerExactSubtractDefinitionBound {
                left_bound: first_child,
                right_bound: second_child,
                ..
            } => Children::fixed([Some(first_child), Some(second_child), None]),
            IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => Children::fixed([Some(smaller), Some(larger), Some(order)]),
            ValueEqualityTransport {
                premise,
                equalities,
            } => Children {
                fixed: [Some(premise), None, None],
                remaining: equalities,
            },
            ImplicationIntroduction { .. } | DisjunctionElimination { .. } => unreachable!(),
        };
        let count = children.len();
        Ok(Self {
            proof,
            children,
            awaiting: None,
            inline_evidence: [None; 3],
            inline_len: 0,
            overflow_evidence: if count > 3 {
                Vec::with_capacity(count - 3)
            } else {
                Vec::new()
            },
            uses_local: false,
        })
    }

    fn push_evidence(&mut self, entry: (&'p ProofNode, TermHandle)) {
        if self.inline_len < 3 {
            self.inline_evidence[self.inline_len] = Some(entry);
            self.inline_len += 1;
        } else {
            self.overflow_evidence.push(entry);
        }
    }

    fn next_child(&mut self) -> Option<&'p ProofNode> {
        let child_node = self.children.next()?;
        self.awaiting = Some(child_node);
        Some(child_node)
    }

    fn finish(
        self,
        e: &mut Elaboration<'_>,
        subjects: &[u32],
        budget: &mut Budget,
        skip_disjunction_ascribe: bool,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let mut ops = ChildEvidence {
            inline: self.inline_evidence,
            inline_pos: 0,
            inline_len: self.inline_len,
            overflow: self.overflow_evidence.into_iter(),
        };
        let term = e.finish_regular(
            self.proof,
            &mut ops,
            subjects,
            budget,
            skip_disjunction_ascribe,
        )?;
        ops.finish();
        Ok(term)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Scope {
    pub(super) depth: u32,
    pub(super) roster: usize,
    pub(super) positions: usize,
    pub(super) scope_id: u64,
}
impl Scope {
    fn current(elaboration: &Elaboration<'_>) -> Self {
        Self {
            depth: elaboration.depth,
            roster: elaboration.local_roster.len(),
            positions: elaboration.local_positions.len(),
            scope_id: elaboration.scope_id,
        }
    }
    fn restore(self, e: &mut Elaboration<'_>) {
        e.depth = self.depth;
        e.local_positions.truncate(self.positions);
        e.local_roster.truncate(self.roster);
        e.scope_id = self.scope_id;
    }
    fn close_hypothesis(self, e: &mut Elaboration<'_>) {
        assert_eq!(
            (e.depth, e.local_roster.len(), e.local_positions.len()),
            (self.depth + 1, self.roster + 1, self.positions + 1)
        );
        self.restore(e);
    }
    fn close_intermediate(self, e: &mut Elaboration<'_>) {
        assert_eq!(
            (e.depth, e.local_roster.len(), e.local_positions.len()),
            (self.depth + 1, self.roster, self.positions)
        );
        self.restore(e);
    }
    fn assert_current(self, e: &Elaboration<'_>) {
        assert_eq!(
            (e.depth, e.local_roster.len(), e.local_positions.len()),
            (self.depth, self.roster, self.positions)
        );
    }
}

#[derive(Clone, Copy)]
pub(super) struct Case<'p> {
    pub(super) disjuncts: &'p [Proposition],
    pub(super) branches: &'p [std::sync::Arc<ProofNode>],
    pub(super) scrutinee: TermHandle,
    pub(super) conclusion: TermHandle,
}
#[derive(Clone, Copy)]
pub(super) struct CaseParts<'p> {
    pub(super) case: Case<'p>,
    pub(super) first: TermHandle,
    pub(super) rest: TermHandle,
    pub(super) zero: TermHandle,
}

impl<'a> Elaboration<'a> {
    /// `denotation` may already declare what the propositions name, such as
    /// a theorem's sum inputs.
    pub(super) fn new(
        denotation: Denotation,
        context: &'a PropositionContext,
        goal: &Proposition,
        assumptions: &'a [Proposition],
        semantic_axioms: &'a [Proposition],
        machine_parameter_values: &'a [ValueId],
        prevalidated: bool,
    ) -> Result<Self, BoundedDenotationError> {
        let mut elab = Self::uninitialized(
            denotation,
            ElaborationScratch::default(),
            context,
            assumptions,
            semantic_axioms,
            machine_parameter_values,
            prevalidated,
        );
        elab.initialize(goal)?;
        Ok(elab)
    }

    pub(super) fn uninitialized(
        denotation: Denotation,
        mut scratch: ElaborationScratch,
        context: &'a PropositionContext,
        assumptions: &'a [Proposition],
        semantic_axioms: &'a [Proposition],
        machine_parameter_values: &'a [ValueId],
        prevalidated: bool,
    ) -> Self {
        scratch.clear();
        Self {
            denotation,
            context,
            ambient_assumptions: assumptions,
            axioms: semantic_axioms,
            machine_parameter_values,
            ambient: assumptions.len(),
            context_bindings: scratch.context_bindings,
            expected: TermHandle::invalid(),
            root_goal_proof_addr: 0,
            local_roster: scratch.local_roster,
            local_positions: scratch.local_positions,
            term_table: scratch.term_table,
            depth: 0,
            scope_id: 0,
            next_scope: 1,
            prevalidated,
            steps: 0,
            rules: crate::proof::AcceptedRuleSet::default(),
            assumptions: PremiseRoster::default(),
            semantic_axioms: PremiseRoster::default(),
        }
    }

    pub(super) fn initialize(&mut self, goal: &Proposition) -> Result<(), BoundedDenotationError> {
        if !self.prevalidated {
            for prop in std::iter::once(goal)
                .chain(self.ambient_assumptions)
                .chain(self.axioms)
            {
                self.context.validate(prop).map_err(|error| {
                    proof_evidence_error!(ProofError::MalformedProposition(error))
                })?;
            }
        }
        let total = self.ambient_assumptions.len() + self.axioms.len();
        self.context_bindings.reserve(total);
        for prop in self.ambient_assumptions.iter().chain(self.axioms) {
            self.context_bindings.push(self.denotation.denote(prop)?);
        }
        self.expected = self.denotation.denote(goal)?;
        self.depth =
            u32::try_from(total).map_err(|_| BoundedDenotationError::DepthLimitExceeded)?;
        Ok(())
    }

    pub(super) fn into_reusable_parts(self) -> (Denotation, ElaborationScratch, TermHandle) {
        (
            self.denotation,
            ElaborationScratch {
                context_bindings: self.context_bindings,
                local_roster: self.local_roster,
                local_positions: self.local_positions,
                term_table: self.term_table,
            },
            self.expected,
        )
    }

    fn position_at(&self, index: usize) -> u32 {
        if index < self.ambient {
            u32::try_from(index).expect("ambient index fits in u32")
        } else {
            self.local_positions[index - self.ambient]
        }
    }

    pub(super) fn proof_term(&mut self, term: Term) -> TermHandle {
        self.denotation.arena.insert(term)
    }
    pub(super) fn variable(&mut self, pos: u32) -> TermHandle {
        self.denotation.arena.insert_variable(self.depth - 1 - pos)
    }
    pub(super) fn push_hypothesis(&mut self, prop: &Proposition) -> Scope {
        let scope = Scope::current(self);
        self.local_roster.push(prop.clone());
        self.local_positions.push(self.depth);
        self.depth += 1;
        self.scope_id = self.next_scope;
        self.next_scope += 1;
        scope
    }
    pub(super) fn enter(&mut self, proof: &ProofNode) -> Result<(), BoundedDenotationError> {
        self.steps += 1;
        if self.steps > MAX_ELABORATION_NODES {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        if self.prevalidated {
            return Ok(());
        }
        if crate::proof::cites_validated_premise_split(
            proof,
            self.ambient_assumptions,
            &self.local_roster,
            self.axioms,
        ) {
            return Ok(());
        }
        self.context
            .validate(&proof.conclusion)
            .map_err(|error| proof_evidence_error!(ProofError::MalformedProposition(error)))
    }

    pub(super) fn node(&mut self, proof: &ProofNode) -> Result<TermHandle, BoundedDenotationError> {
        self.theorem_node(proof, &[], &mut Budget::default())
    }

    pub(super) fn theorem_node(
        &mut self,
        proof: &ProofNode,
        subjects: &[u32],
        budget: &mut Budget,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let initial_scope = Scope::current(self);
        let elaboration_result = self.drive(proof, subjects, budget);
        if elaboration_result.is_ok() {
            initial_scope.assert_current(self);
        } else {
            initial_scope.restore(self);
        }
        elaboration_result
    }

    pub(super) fn drive(
        &mut self,
        proof: &ProofNode,
        subjects: &[u32],
        budget: &mut Budget,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let mut term_table = std::mem::take(&mut self.term_table);
        term_table.clear();
        let result = self.drive_with_table(&mut term_table, proof, subjects, budget);
        self.term_table = term_table;
        result
    }

    fn drive_with_table(
        &mut self,
        term_table: &mut ElaborationTermTable,
        proof: &ProofNode,
        subjects: &[u32],
        budget: &mut Budget,
    ) -> Result<TermHandle, BoundedDenotationError> {
        enum W<'p> {
            Node(&'p ProofNode),
            Case(Case<'p>),
        }
        enum P<'p> {
            Children(PartialNode<'p>),
            Imp(&'p ProofNode, &'p ProofNode, TermHandle, Scope),
            Disj(
                &'p ProofNode,
                &'p ProofNode,
                &'p [std::sync::Arc<ProofNode>],
            ),
            DisjDone(&'p ProofNode, &'p [std::sync::Arc<ProofNode>]),
            CaseZero(Case<'p>, TermHandle, Scope),
            CaseOne(CaseParts<'p>, Scope, bool),
        }
        let (mut pending, mut current) = (Vec::new(), W::Node(proof));
        // Within one `scope_id`, `depth`, `roster`, and `positions` are
        // identical, so a shared `Arc<ProofNode>` elaborates to the exact
        // same de Bruijn `TermHandle`. Nodes that cite only ambient premises
        // (`!uses_local`) are also reusable across sibling and deeper scopes
        // by shifting their free de Bruijn variables when `self.depth` grows.
        'drive: loop {
            let (mut value, mut val_uses_local) = match current {
                W::Node(node_ref) => {
                    let node_address = node_ref as *const ProofNode as usize;
                    match term_table.lookup(self.scope_id, node_address, self.depth) {
                        Some(ElaboratedTermHit::Exact {
                            term: cached,
                            uses_local,
                        }) => {
                            self.steps += 1;
                            if self.steps > MAX_ELABORATION_NODES {
                                return Err(BoundedDenotationError::DepthLimitExceeded);
                            }
                            (cached, uses_local)
                        }
                        Some(ElaboratedTermHit::AmbientShift {
                            term: cached_term,
                            shift_amount,
                        }) => {
                            self.steps += 1;
                            if self.steps > MAX_ELABORATION_NODES {
                                return Err(BoundedDenotationError::DepthLimitExceeded);
                            }
                            let term = if shift_amount == 0 {
                                cached_term
                            } else {
                                shift(&mut self.denotation.arena, cached_term, 0, shift_amount)
                            };
                            term_table.insert_scoped(self.scope_id, node_address, term, false);
                            (term, false)
                        }
                        None => {
                            self.enter(node_ref)?;
                            match &node_ref.rule {
                                ProofRule::ImplicationIntroduction { body } => {
                                    let Proposition::Implication { premise, .. } =
                                        &node_ref.conclusion
                                    else {
                                        return Err(proof_evidence_error!(
                                            ProofError::RuleConclusionMismatch(
                                                "implication introduction"
                                            )
                                        ));
                                    };
                                    let dom = self.denotation.denote(premise)?;
                                    let sc = self.push_hypothesis(premise);
                                    pending.push(P::Imp(node_ref, body, dom, sc));
                                    current = W::Node(body);
                                    continue 'drive;
                                }
                                ProofRule::DisjunctionElimination {
                                    disjunction,
                                    branches,
                                } => {
                                    pending.push(P::Disj(node_ref, disjunction, branches));
                                    current = W::Node(disjunction);
                                    continue 'drive;
                                }
                                ProofRule::IntegerFloatExact
                                | ProofRule::StructuralCaseExhaustion
                                | ProofRule::FloatIntegerConversion { .. }
                                | ProofRule::ValueEqualityTransport { .. }
                                | ProofRule::PredicateDenotation { .. }
                                | ProofRule::Primitive(_)
                                | ProofRule::SemanticAxiom { .. }
                                | ProofRule::Assumption { .. }
                                | ProofRule::ConjunctionIntroduction(_)
                                | ProofRule::ConjunctionElimination { .. }
                                | ProofRule::DisjunctionIntroduction { .. }
                                | ProofRule::ImplicationElimination { .. }
                                | ProofRule::EqualityTransitivity { .. }
                                | ProofRule::EqualitySymmetry { .. }
                                | ProofRule::IntegerOrderWeakening { .. }
                                | ProofRule::IntegerOrderDiscreteness { .. }
                                | ProofRule::IntegerMathOrderTranslation { .. }
                                | ProofRule::IntegerMultiplyOrder { .. }
                                | ProofRule::IntegerOrderAntisymmetry { .. }
                                | ProofRule::IntegerSubtractOrder { .. }
                                | ProofRule::IntegerAddOrder { .. }
                                | ProofRule::IntegerSubtractAntitone { .. }
                                | ProofRule::IntegerLessOrEqualTransitivity { .. }
                                | ProofRule::IntegerStrictOrderTransitivity { .. }
                                | ProofRule::IntegerOrderSubstitution { .. }
                                | ProofRule::IntegerAffineBound { .. }
                                | ProofRule::IntegerExactAddDefinitionBound { .. }
                                | ProofRule::IntegerExactSubtractDefinitionBound { .. }
                                | ProofRule::IntegerCastBound { .. }
                                | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
                                | ProofRule::IntegerPowerOfTwoOrder { .. }
                                | ProofRule::IeeeFloatOrderChain(_)
                                | ProofRule::FloatMeaningNormalization(_)
                                | ProofRule::IntegerMathRemainderZero(_) => {
                                    let mut node = PartialNode::new(node_ref)?;
                                    if let Some(child_node) = node.next_child() {
                                        pending.push(P::Children(node));
                                        current = W::Node(child_node);
                                        continue 'drive;
                                    }
                                    let uses_local = matches!(
                                        node_ref.rule,
                                        ProofRule::Assumption { index } if index >= self.ambient
                                    );
                                    let term = node.finish(self, subjects, budget, false)?;
                                    term_table.record_elaborated(
                                        self.scope_id,
                                        node_address,
                                        self.depth,
                                        term,
                                        uses_local,
                                    );
                                    (term, uses_local)
                                }
                            }
                        }
                    }
                }
                W::Case(case) => {
                    assert!(
                        case.disjuncts.len() >= 2 && case.disjuncts.len() == case.branches.len()
                    );
                    let first = self.denotation.denote(&case.disjuncts[0])?;
                    let sc = self.push_hypothesis(&case.disjuncts[0]);
                    pending.push(P::CaseZero(case, first, sc));
                    current = W::Node(&case.branches[0]);
                    continue 'drive;
                }
            };
            loop {
                let Some(pending_frame) = pending.pop() else {
                    return Ok(value);
                };
                match pending_frame {
                    P::Children(mut node) => {
                        let child_proof = node.awaiting.take().expect("scheduled child");
                        node.uses_local |= val_uses_local;
                        node.push_evidence((child_proof, value));
                        if let Some(child_node) = node.next_child() {
                            pending.push(P::Children(node));
                            current = W::Node(child_node);
                            continue 'drive;
                        }
                        let done_ptr = node.proof as *const ProofNode as usize;
                        let uses_local = node.uses_local
                            || matches!(
                                node.proof.rule,
                                ProofRule::Assumption { index } if index >= self.ambient
                            );
                        let in_checking_position = pending.iter().all(|frame| match frame {
                            P::Imp(..) => true,
                            P::Children(parent) => matches!(
                                parent.proof.rule,
                                ProofRule::ConjunctionIntroduction(_)
                                    | ProofRule::DisjunctionIntroduction { .. }
                            ),
                            P::Disj(..) | P::DisjDone(..) | P::CaseZero(..) | P::CaseOne(..) => {
                                false
                            }
                        });
                        let skip_ascribe = in_checking_position
                            && matches!(node.proof.rule, ProofRule::DisjunctionIntroduction { .. });
                        value = node.finish(self, subjects, budget, skip_ascribe)?;
                        val_uses_local = uses_local;
                        if !skip_ascribe {
                            term_table.record_elaborated(
                                self.scope_id,
                                done_ptr,
                                self.depth,
                                value,
                                uses_local,
                            );
                        }
                    }
                    P::Imp(node_ref, body, dom, sc) => {
                        sc.close_hypothesis(self);
                        let term = self.denotation.lam(dom, value);
                        let Proposition::Implication { conclusion, .. } = &node_ref.conclusion
                        else {
                            unreachable!()
                        };
                        if &body.conclusion != conclusion.as_ref() {
                            return Err(proof_evidence_error!(
                                ProofError::ImplicationConclusionMismatch
                            ));
                        }
                        self.rules
                            .insert(AcceptedProofRule::ImplicationIntroduction);
                        value = term;
                        val_uses_local = true;
                        term_table.insert_scoped(
                            self.scope_id,
                            node_ref as *const ProofNode as usize,
                            value,
                            true,
                        );
                    }
                    P::Disj(node_ref, disj, branches) => {
                        let Proposition::Disjunction(ds) = &disj.conclusion else {
                            return Err(proof_evidence_error!(ProofError::RulePremiseMismatch(
                                "disjunction elimination"
                            )));
                        };
                        if branches.len() != ds.len() {
                            return Err(proof_evidence_error!(
                                ProofError::DisjunctionArityMismatch
                            ));
                        }
                        let conclusion = if self.scope_id == 0
                            && (node_ref as *const ProofNode as usize) == self.root_goal_proof_addr
                        {
                            self.expected
                        } else {
                            self.denotation.denote(&node_ref.conclusion)?
                        };
                        pending.push(P::DisjDone(node_ref, branches));
                        current = W::Case(Case {
                            disjuncts: ds,
                            branches,
                            scrutinee: value,
                            conclusion,
                        });
                        continue 'drive;
                    }
                    P::DisjDone(node_ref, bs) => {
                        if bs
                            .iter()
                            .any(|branch| branch.conclusion != node_ref.conclusion)
                        {
                            return Err(proof_evidence_error!(
                                ProofError::DisjunctionBranchConclusionMismatch
                            ));
                        }
                        self.rules.insert(AcceptedProofRule::DisjunctionElimination);
                        val_uses_local = true;
                        term_table.insert_scoped(
                            self.scope_id,
                            node_ref as *const ProofNode as usize,
                            value,
                            true,
                        );
                    }
                    P::CaseZero(case, first, sc) => {
                        sc.close_hypothesis(self);
                        let zero = self.denotation.lam(first, value);
                        let rest = if case.disjuncts.len() == 2 {
                            self.denotation.denote(&case.disjuncts[1])?
                        } else {
                            self.denotation.disjunction(&case.disjuncts[1..])?
                        };
                        let parts = CaseParts {
                            case,
                            first,
                            rest,
                            zero,
                        };
                        if case.disjuncts.len() == 2 {
                            let sc = self.push_hypothesis(&case.disjuncts[1]);
                            pending.push(P::CaseOne(parts, sc, false));
                            current = W::Node(&case.branches[1]);
                        } else {
                            let sc = Scope::current(self);
                            self.depth += 1;
                            self.scope_id = self.next_scope;
                            self.next_scope += 1;
                            let bound = self.denotation.var(0);
                            pending.push(P::CaseOne(parts, sc, true));
                            current = W::Case(Case {
                                disjuncts: &case.disjuncts[1..],
                                branches: &case.branches[1..],
                                scrutinee: bound,
                                conclusion: case.conclusion,
                            });
                        }
                        continue 'drive;
                    }
                    P::CaseOne(parts, sc, nested) => {
                        if nested {
                            sc.close_intermediate(self);
                        } else {
                            sc.close_hypothesis(self);
                        }
                        let one = self.denotation.lam(parts.rest, value);
                        let (tag, payload) = (
                            self.proof_term(Term::Fst {
                                pair: parts.case.scrutinee,
                            }),
                            self.proof_term(Term::Snd {
                                pair: parts.case.scrutinee,
                            }),
                        );
                        value = self.denotation.tagged_sum_elim_with(
                            parts.first,
                            parts.rest,
                            tag,
                            payload,
                            parts.zero,
                            one,
                            parts.case.conclusion,
                        );
                        val_uses_local = true;
                    }
                }
            }
        }
    }

    pub(super) fn finish_regular(
        &mut self,
        proof: &ProofNode,
        ops: &mut ChildEvidence<'_>,
        subjects: &[u32],
        budget: &mut Budget,
        skip_disjunction_ascribe: bool,
    ) -> Result<TermHandle, BoundedDenotationError> {
        match &proof.rule {
            ProofRule::StructuralCaseExhaustion => {
                let term = if crate::proof::boolean_case_exhaustion(&proof.conclusion) {
                    let goal = self.denotation.denote(&proof.conclusion)?;
                    let truth = self.denotation.denote(&Proposition::Truth)?;
                    let witness = self
                        .denotation
                        .refl(self.denotation.two, self.denotation.two_zero);
                    self.denotation
                        .oriented_evidence(truth, goal, witness)?
                        .ok_or(proof_evidence_error!(ProofError::RuleConclusionMismatch(
                            "Boolean case exhaustion"
                        )))?
                } else {
                    self.denotation.data_case_exhaustion(&proof.conclusion)?
                };
                self.rules
                    .insert(AcceptedProofRule::StructuralCaseExhaustion);
                Ok(term)
            }
            ProofRule::IntegerFloatExact => {
                crate::check_integer_float_exact(self.context, &proof.conclusion).map_err(
                    |expected| {
                        proof_evidence_error!(ProofError::FloatIntegerConversion(Box::new(
                            expected
                        )))
                    },
                )?;
                let Proposition::IntegerIeeeFloatExact { source, target } = &proof.conclusion
                else {
                    return Err(proof_evidence_error!(ProofError::RuleConclusionMismatch(
                        "integer-to-float exactness",
                    )));
                };
                let term = self
                    .denotation
                    .integer_float_exact_evidence(source, *target)?;
                self.rules.insert(AcceptedProofRule::IntegerFloatExact);
                Ok(term)
            }
            ProofRule::FloatIntegerConversion { premise, computed } => {
                crate::check_float_integer_conversion(
                    self.context,
                    &proof.conclusion,
                    &premise.conclusion,
                    computed.as_ref().map(|premise| &premise.conclusion),
                )
                .map_err(|expected| {
                    proof_evidence_error!(ProofError::FloatIntegerConversion(Box::new(expected)))
                })?;
                let prem_ev = ops.take(premise);
                let comp_ev = computed
                    .as_ref()
                    .map(|child| (&child.conclusion, ops.take(child)));
                let term = self.denotation.float_integer_conversion_evidence(
                    &proof.conclusion,
                    &premise.conclusion,
                    prem_ev,
                    comp_ev,
                )?;
                self.rules.insert(AcceptedProofRule::FloatIntegerConversion);
                Ok(term)
            }
            ProofRule::FloatMeaningNormalization(ps) => {
                crate::check_float_meaning_normalization(
                    &proof.conclusion,
                    ps.iter().map(|premise| &premise.conclusion),
                )
                .map_err(|expected| {
                    proof_evidence_error!(ProofError::FloatMeaningNormalization(Box::new(expected)))
                })?;
                let term = if ps.len() <= 3 {
                    let mut inline = [self.denotation.two_zero; 3];
                    for (slot, premise) in inline.iter_mut().zip(ps.iter()) {
                        *slot = ops.take(premise);
                    }
                    self.denotation.float_meaning_normalization_evidence(
                        &proof.conclusion,
                        ps,
                        &inline[..ps.len()],
                    )?
                } else {
                    let evs: Vec<_> = ps.iter().map(|premise| ops.take(premise)).collect();
                    self.denotation.float_meaning_normalization_evidence(
                        &proof.conclusion,
                        ps,
                        &evs,
                    )?
                };
                self.rules
                    .insert(AcceptedProofRule::FloatMeaningNormalization);
                Ok(term)
            }
            ProofRule::IeeeFloatOrderChain(ps) => {
                crate::ieee_float_rules::check_chain(
                    &proof.conclusion,
                    ps.iter().map(|premise| &premise.conclusion),
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                let pairs: Vec<(&Proposition, TermHandle)> = ps
                    .iter()
                    .map(|premise| (&premise.conclusion, ops.take(premise)))
                    .collect();
                let term = self
                    .denotation
                    .ieee_float_order_chain_evidence(&proof.conclusion, &pairs)?;
                self.rules.insert(AcceptedProofRule::IeeeFloatOrderChain);
                Ok(term)
            }
            ProofRule::IntegerMathRemainderZero(ps) => {
                crate::proof::math_remainder_zero::check(
                    &proof.conclusion,
                    ps.iter().map(|premise| &premise.conclusion),
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                let pairs: Vec<(&Proposition, TermHandle)> = ps
                    .iter()
                    .map(|premise| (&premise.conclusion, ops.take(premise)))
                    .collect();
                let term = self
                    .denotation
                    .math_remainder_zero_evidence(&proof.conclusion, &pairs)?;
                self.rules
                    .insert(AcceptedProofRule::IntegerMathRemainderZero);
                Ok(term)
            }
            ProofRule::Primitive(judgment) => {
                decide_primitive(self.context, &proof.conclusion, *judgment).map_err(
                    |expected| proof_evidence_error!(ProofError::PrimitiveJudgment(expected)),
                )?;
                self.rules.insert(AcceptedProofRule::Primitive);
                let denoted = self.denotation.denote(&proof.conclusion)?;
                if let Some(ev) = self.denotation.closed_inhabitant(denoted)? {
                    return Ok(ev);
                }
                if *judgment == crate::PrimitiveJudgment::ClosedIntegerRelation
                    && let Some(parts) = crate::kernel::reconstruction_parts(&proof.conclusion)
                {
                    return self.denotation.quotient_reconstruction(parts);
                }
                // An open word decision holds for every admissible input. Bind
                // the theorem's exact subjects and their carrier evidence in
                // the decision before applying it at these subjects. A
                // signature assumption mentioning fixed local inputs cannot
                // be exported as a proof for arbitrary inputs.
                let relation = match &proof.conclusion {
                    Proposition::Implication { conclusion, .. } => conclusion.as_ref(),
                    relation @ Proposition::Truth
                    | relation @ Proposition::Falsehood
                    | relation @ Proposition::Atom(_)
                    | relation @ Proposition::CpuSupports(_)
                    | relation @ Proposition::Equal(..)
                    | relation @ Proposition::LessThan(..)
                    | relation @ Proposition::LessOrEqual(..)
                    | relation @ Proposition::IntegerMathEqual(..)
                    | relation @ Proposition::IntegerMathLessThan(..)
                    | relation @ Proposition::IntegerMathLessOrEqual(..)
                    | relation @ Proposition::IeeeFloatComparison { .. }
                    | relation @ Proposition::ScalarIeeeFloatComparison { .. }
                    | relation @ Proposition::StructuralCaseMembership { .. }
                    | relation @ Proposition::Conjunction(_)
                    | relation @ Proposition::Disjunction(_)
                    | relation @ Proposition::ContentConservation(_)
                    | relation @ Proposition::FloatIntegerConversion(_)
                    | relation @ Proposition::IeeeFloatIntegerExact { .. }
                    | relation @ Proposition::IntegerIeeeFloatExact { .. }
                    | relation @ Proposition::DeclarationIdentity(_)
                    | relation @ Proposition::IsMere(_)
                    | relation @ Proposition::Squash(_)
                    | relation @ Proposition::Boxed(_)
                    | relation @ Proposition::Universal { .. }
                    | relation @ Proposition::PortWritten { .. }
                    | relation @ Proposition::ModelSpecificWritten { .. } => relation,
                };
                if *judgment == crate::PrimitiveJudgment::ClosedIntegerRelation
                    && !subjects.is_empty()
                    && let semantic_vocabulary::scalar_comparison_operands!(left, right) = relation
                    && left.scalar_type() == right.scalar_type()
                    && left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(|integer| integer.bits().is_some() && !integer.is_address())
                {
                    let denotation = &mut self.denotation;
                    let ty = mathematical_kernel::quantify_declaration_parameters(
                        &mut denotation.arena,
                        &denotation.declarations,
                        subjects,
                        denoted,
                        budget,
                    )
                    .map_err(|_| {
                        BoundedDenotationError::Unsupported(
                            "cannot bind a decided word relation to its theorem subjects",
                        )
                    })?;
                    let mut evidence = denotation.decision(ty)?;
                    for &subject in subjects {
                        let actual = denotation.constant(subject);
                        evidence = denotation.app(evidence, actual);
                    }
                    return Ok(evidence);
                }
                self.denotation.decision(denoted)
            }
            ProofRule::Assumption { index } => self.cited(*index, &proof.conclusion),
            ProofRule::SemanticAxiom { index } => {
                let Some(ax) = self.axioms.get(*index) else {
                    return Err(proof_evidence_error!(ProofError::UnknownSemanticAxiom(
                        *index
                    )));
                };
                if !propositions_match(ax, &proof.conclusion) {
                    return Err(proof_evidence_error!(
                        ProofError::SemanticAxiomConclusionMismatch(
                            *index,
                            crate::StatementMismatch::between(&proof.conclusion, ax)
                        )
                    ));
                }
                Self::same_denotation(&mut self.denotation, ax, &proof.conclusion)?;
                self.rules.insert(AcceptedProofRule::SemanticAxiom);
                self.semantic_axioms.record(*index, ax);
                let decl_pos = u32::try_from(self.ambient + *index)
                    .map_err(|_| BoundedDenotationError::DepthLimitExceeded)?;
                Ok(self.variable(decl_pos))
            }
            ProofRule::ConjunctionIntroduction(cs) => {
                let Proposition::Conjunction(exp) = &proof.conclusion else {
                    unreachable!()
                };
                if cs
                    .iter()
                    .zip(exp)
                    .any(|(child, expected)| &child.conclusion != expected)
                {
                    return Err(proof_evidence_error!(
                        ProofError::ConjunctConclusionMismatch
                    ));
                }
                self.rules
                    .insert(AcceptedProofRule::ConjunctionIntroduction);
                match cs.as_slice() {
                    [first, second] => {
                        let (ta, tb) = (ops.take(first), ops.take(second));
                        Ok(self.denotation.pair(ta, tb))
                    }
                    [first, second, child] => {
                        let (ta, tb, tc) = (ops.take(first), ops.take(second), ops.take(child));
                        let tail = self.denotation.pair(tb, tc);
                        Ok(self.denotation.pair(ta, tail))
                    }
                    _ => {
                        let mut terms: Vec<_> = cs.iter().map(|child| ops.take(child)).collect();
                        let mut term = terms.pop().expect("arity");
                        while let Some(head_fn) = terms.pop() {
                            term = self.denotation.pair(head_fn, term);
                        }
                        Ok(term)
                    }
                }
            }
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct,
            } => {
                let pair = ops.take(conjunction);
                let Proposition::Conjunction(cs) = &conjunction.conclusion else {
                    return Err(proof_evidence_error!(ProofError::RulePremiseMismatch(
                        "conjunction elimination"
                    )));
                };
                let sel =
                    cs.get(*conjunct)
                        .ok_or(proof_evidence_error!(ProofError::UnknownConjunct(
                            *conjunct
                        )))?;
                if *sel != proof.conclusion {
                    return Err(proof_evidence_error!(
                        ProofError::ConjunctConclusionMismatch
                    ));
                }
                self.rules.insert(AcceptedProofRule::ConjunctionElimination);
                let (last, mut term) = (cs.len() - 1, pair);
                for _ in 0..(*conjunct).min(last) {
                    term = self.proof_term(Term::Snd { pair: term });
                }
                if *conjunct < last {
                    term = self.proof_term(Term::Fst { pair: term });
                }
                Ok(term)
            }
            ProofRule::DisjunctionIntroduction { disjunct, index } => {
                let Proposition::Disjunction(ds) = &proof.conclusion else {
                    unreachable!()
                };
                let ev = ops.take(disjunct);
                if ds[*index] != disjunct.conclusion {
                    return Err(proof_evidence_error!(
                        ProofError::DisjunctConclusionMismatch
                    ));
                }
                self.rules
                    .insert(AcceptedProofRule::DisjunctionIntroduction);
                let pair = self.disjunction_intro(ds.len(), *index, ev);
                if skip_disjunction_ascribe {
                    return Ok(pair);
                }
                // The kernel infers an unannotated pair's type as a plain product, which
                // loses the tag-indexed family of a disjunction. Where the introduction is
                // inferred, as inside an implication proof applied on the spot, that product
                // differs from the denoted disjunction, so the pair is ascribed its type.
                let ty = if self.scope_id == 0
                    && (proof as *const ProofNode as usize) == self.root_goal_proof_addr
                {
                    self.expected
                } else {
                    self.denotation.denote(&proof.conclusion)?
                };
                Ok(self.denotation.ascribe(ty, pair))
            }
            ProofRule::ImplicationElimination {
                implication,
                premise,
            } => {
                let (head_fn, first) = (ops.take(implication), ops.take(premise));
                let Proposition::Implication {
                    premise: req,
                    conclusion,
                } = &implication.conclusion
                else {
                    return Err(proof_evidence_error!(ProofError::RulePremiseMismatch(
                        "implication elimination"
                    )));
                };
                if premise.conclusion != **req {
                    return Err(proof_evidence_error!(
                        ProofError::ImplicationPremiseMismatch
                    ));
                }
                if &proof.conclusion != conclusion.as_ref() {
                    return Err(proof_evidence_error!(
                        ProofError::ImplicationConclusionMismatch
                    ));
                }
                self.rules.insert(AcceptedProofRule::ImplicationElimination);
                Ok(self.denotation.app(head_fn, first))
            }
            ProofRule::EqualitySymmetry { equality } => {
                let ev = ops.take(equality);
                let Proposition::Equal(left_term, right_term) = &equality.conclusion else {
                    return Err(proof_evidence_error!(ProofError::RulePremiseMismatch(
                        "equality symmetry"
                    )));
                };
                if !matches!(&proof.conclusion, Proposition::Equal(gl, gr) if gl == right_term && gr == left_term)
                {
                    return Err(proof_evidence_error!(
                        ProofError::EqualityConclusionMismatch
                    ));
                }
                let (pt, gt) = (
                    self.denotation.denote(&equality.conclusion)?,
                    self.denotation.denote(&proof.conclusion)?,
                );
                let evidence = self
                    .denotation
                    .symmetry_evidence(pt, gt, ev)
                    .ok_or(BoundedDenotationError::Unsupported("equality symmetry"))?;
                self.rules.insert(AcceptedProofRule::EqualitySymmetry);
                Ok(evidence)
            }
            ProofRule::EqualityTransitivity {
                left_equals_middle: first,
                middle_equals_right: second,
            } => {
                let (head_fn, second_ev) = (ops.take(first), ops.take(second));
                equality_rules::equality_transitivity_relation(
                    &first.conclusion,
                    &second.conclusion,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                let (ft, st, gt) = (
                    self.denotation.denote(&first.conclusion)?,
                    self.denotation.denote(&second.conclusion)?,
                    self.denotation.denote(&proof.conclusion)?,
                );
                let evidence = self
                    .denotation
                    .transitivity_evidence(ft, head_fn, st, second_ev, gt)
                    .ok_or(BoundedDenotationError::Unsupported("equality transitivity"))?;
                self.rules.insert(AcceptedProofRule::EqualityTransitivity);
                Ok(evidence)
            }
            ProofRule::PredicateDenotation { premise } => {
                let ev = ops.take(premise);
                if let Some(bridge) = equality_rules::predicate_denotation_relation(
                    self.context,
                    &premise.conclusion,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?
                {
                    self.rules.insert(AcceptedProofRule::PredicateDenotation);
                    return self.denotation.integer_comparison_evidence(bridge, ev);
                }
                let (pt, gt) = (
                    self.denotation.denote(&premise.conclusion)?,
                    self.denotation.denote(&proof.conclusion)?,
                );
                let evidence = match self.denotation.numeric_comparison_evidence(
                    &premise.conclusion,
                    &proof.conclusion,
                    ev,
                )? {
                    Some(evidence) => evidence,
                    None => self
                        .denotation
                        .oriented_evidence(pt, gt, ev)?
                        .ok_or(BoundedDenotationError::Unsupported("predicate denotation"))?,
                };
                self.rules.insert(AcceptedProofRule::PredicateDenotation);
                Ok(evidence)
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                let prem_ev = ops.take(premise);
                let mut inline_eqs = [self.denotation.two_zero; 3];
                let mut overflow_eqs = Vec::new();
                if equalities.len() <= 3 {
                    for (slot, eq) in inline_eqs.iter_mut().zip(equalities.iter()) {
                        *slot = ops.take(eq);
                    }
                } else {
                    overflow_eqs.reserve_exact(equalities.len());
                    for eq in equalities {
                        overflow_eqs.push(ops.take(eq));
                    }
                }
                let eq_evs: &[TermHandle] = if equalities.len() <= 3 {
                    &inline_eqs[..equalities.len()]
                } else {
                    &overflow_eqs
                };
                if !self.prevalidated {
                    equality_rules::value_equality_transport_relation(
                        self.context,
                        &premise.conclusion,
                        equalities.iter().map(|expected| &expected.conclusion),
                        &proof.conclusion,
                    )
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                }
                let evidence = self
                    .denotation
                    .compositional_transport(
                        &premise.conclusion,
                        prem_ev,
                        equalities,
                        eq_evs,
                        &proof.conclusion,
                    )?
                    .ok_or_else(|| {
                        if equalities
                            .iter()
                            .any(|eq| matches!(eq.conclusion, Proposition::DeclarationIdentity(_)))
                        {
                            BoundedDenotationError::Unsupported("float meaning equality transport")
                        } else {
                            BoundedDenotationError::Unsupported("value equality transport")
                        }
                    })?;
                self.rules.insert(AcceptedProofRule::ValueEqualityTransport);
                Ok(evidence)
            }
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            } => {
                let (de, pe) = (ops.take(difference), ops.take(positive));
                subtract_order::check(
                    &difference.conclusion,
                    &positive.conclusion,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules.insert(AcceptedProofRule::IntegerSubtractOrder);
                self.denotation.subtraction_evidence(
                    &difference.conclusion,
                    de,
                    pe,
                    &proof.conclusion,
                )
            }
            ProofRule::IntegerAddOrder { sum, positive } => {
                let (se, pe) = (ops.take(sum), ops.take(positive));
                add_order::check(&sum.conclusion, &positive.conclusion, &proof.conclusion)
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules.insert(AcceptedProofRule::IntegerAddOrder);
                self.denotation
                    .addition_order_evidence(&sum.conclusion, se, pe, &proof.conclusion)
            }
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => {
                let (se, le, oe) = (ops.take(smaller), ops.take(larger), ops.take(order));
                subtract_antitone::check(
                    &smaller.conclusion,
                    &larger.conclusion,
                    &order.conclusion,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules
                    .insert(AcceptedProofRule::IntegerSubtractAntitone);
                self.denotation
                    .subtraction_antitone_evidence(
                        &smaller.conclusion,
                        se,
                        &larger.conclusion,
                        le,
                        &order.conclusion,
                        oe,
                        &proof.conclusion,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer subtract antitone",
                    ))
            }
            ProofRule::IntegerOrderDiscreteness { relation } => {
                let ev = ops.take(relation);
                order_discreteness::check(&relation.conclusion, &proof.conclusion)
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules
                    .insert(AcceptedProofRule::IntegerOrderDiscreteness);
                if !matches!(
                    (&relation.conclusion, &proof.conclusion),
                    (Proposition::LessOrEqual(..), Proposition::LessThan(..))
                ) {
                    return self.denotation.successor_evidence(
                        &relation.conclusion,
                        ev,
                        &proof.conclusion,
                    );
                }
                self.denotation
                    .discreteness_evidence(&relation.conclusion, ev, &proof.conclusion)
            }
            ProofRule::IntegerOrderWeakening { relation } => {
                let ev = ops.take(relation);
                integer_order_rules::order_weakening(&relation.conclusion, &proof.conclusion)
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                let (pt, gt) = (
                    self.denotation.denote(&relation.conclusion)?,
                    self.denotation.denote(&proof.conclusion)?,
                );
                self.rules.insert(AcceptedProofRule::IntegerOrderWeakening);
                self.denotation.weakening_evidence(pt, ev, gt)?.ok_or(
                    BoundedDenotationError::Unsupported("integer order weakening"),
                )
            }
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: first,
                middle_less_or_equal_right: second,
            }
            | ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: first,
                middle_to_right: second,
            } => {
                let (head_fn, second_ev) = (ops.take(first), ops.take(second));
                let rule = if matches!(
                    &proof.rule,
                    ProofRule::IntegerLessOrEqualTransitivity { .. }
                ) {
                    integer_order_rules::less_or_equal_transitivity(
                        &first.conclusion,
                        &second.conclusion,
                        &proof.conclusion,
                    )
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                    AcceptedProofRule::IntegerLessOrEqualTransitivity
                } else {
                    strict_order_transitivity::check(
                        &first.conclusion,
                        &second.conclusion,
                        &proof.conclusion,
                    )
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                    AcceptedProofRule::IntegerStrictOrderTransitivity
                };
                let (ft, st, gt) = (
                    self.denotation.denote(&first.conclusion)?,
                    self.denotation.denote(&second.conclusion)?,
                    self.denotation.denote(&proof.conclusion)?,
                );
                self.rules.insert(rule);
                self.denotation
                    .order_transitivity_evidence(ft, head_fn, st, second_ev, gt)?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer order transitivity",
                    ))
            }
            ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                let (fe, be) = (ops.take(forward), ops.take(backward));
                integer_order_rules::order_antisymmetry(
                    &forward.conclusion,
                    &backward.conclusion,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules
                    .insert(AcceptedProofRule::IntegerOrderAntisymmetry);
                let concl = self.denotation.denote(&proof.conclusion)?;
                self.denotation
                    .order_antisymmetry_evidence(&forward.conclusion, fe, be, concl)
            }
            ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                let ev = ops.take(relation);
                integer_order_rules::math_order_translation(
                    &relation.conclusion,
                    addend,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules
                    .insert(AcceptedProofRule::IntegerMathOrderTranslation);
                self.denotation
                    .mathematical_order_translation(&relation.conclusion, addend, ev)
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative,
                relation,
            } => {
                let (nonnegative_ev, relation_ev) = (ops.take(nonnegative), ops.take(relation));
                integer_order_rules::multiply_order(
                    &nonnegative.conclusion,
                    &relation.conclusion,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules.insert(AcceptedProofRule::IntegerMultiplyOrder);
                self.denotation.multiply_order_evidence(
                    &nonnegative.conclusion,
                    nonnegative_ev,
                    &relation.conclusion,
                    relation_ev,
                    &proof.conclusion,
                )
            }
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => {
                let (re, ee) = (ops.take(relation), ops.take(equality));
                let substitution = integer_order_rules::endpoint_substitution(
                    &relation.conclusion,
                    &equality.conclusion,
                    *endpoint,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                let (rt, et, gt) = (
                    self.denotation.denote(&relation.conclusion)?,
                    self.denotation.denote(&equality.conclusion)?,
                    self.denotation.denote(&proof.conclusion)?,
                );
                self.rules
                    .insert(AcceptedProofRule::IntegerOrderSubstitution);
                if let Some(evidence) = self
                    .denotation
                    .order_substitution_evidence(rt, re, et, ee, *endpoint, gt)?
                {
                    return Ok(evidence);
                }
                // Only the existing whole-endpoint rule could restate its mathematical
                // result across an exact source operation. Check the substitution first.
                if !matches!(substitution, integer_order_rules::Substitution::Endpoint)
                    || crate::proof::mathematical_order(&relation.conclusion).is_none()
                {
                    return Err(BoundedDenotationError::Unsupported(
                        "integer order substitution",
                    ));
                }
                let lifted = crate::proof::lift_exact_integer_order(&proof.conclusion).ok_or(
                    BoundedDenotationError::Unsupported("integer order substitution"),
                )?;
                let mathematical = self.denotation.denote(&lifted)?;
                let evidence = self
                    .denotation
                    .order_substitution_evidence(rt, re, et, ee, *endpoint, mathematical)?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer order substitution",
                    ))?;
                self.denotation
                    .exact_order_correspondence(&lifted, evidence, &proof.conclusion)?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer order substitution",
                    ))
            }
            ProofRule::IntegerAffineBound {
                root_bound,
                witness,
            } => {
                let root = ops.take(root_bound);
                let (rule, cited) = integer_bound_rules::affine_bound_relation(
                    self.context,
                    self.axioms,
                    &root_bound.conclusion,
                    witness,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                if let Some(ev) = self.denotation.unsigned_subtract_bound_evidence(
                    &root_bound.conclusion,
                    root,
                    witness,
                    &proof.conclusion,
                )? {
                    self.rules.insert(AcceptedProofRule::IntegerAffineBound);
                    return Ok(ev);
                }
                let defs = cited
                    .iter()
                    .map(|&axiom_idx| self.cited_axiom(axiom_idx))
                    .collect::<Result<Vec<_>, _>>()?;
                let rb = &root_bound.conclusion;
                if rule == AcceptedProofRule::IntegerQuotientAtMostDividend {
                    let ev = self
                        .denotation
                        .quotient_at_most_dividend_evidence(rb, root, &defs, &proof.conclusion)?
                        .ok_or(BoundedDenotationError::Unsupported(
                            "integer quotient at most dividend",
                        ))?;
                    self.rules.insert(rule);
                    return Ok(ev);
                }
                if rule == AcceptedProofRule::IntegerRemainderWithinDividend {
                    let ev = self
                        .denotation
                        .remainder_within_dividend_evidence(rb, root, &defs, &proof.conclusion)?
                        .ok_or(BoundedDenotationError::Unsupported(
                            "integer remainder within dividend",
                        ))?;
                    self.rules.insert(rule);
                    return Ok(ev);
                }
                if rule == AcceptedProofRule::IntegerMultipleRemainder {
                    let ev = self
                        .denotation
                        .multiple_remainder_evidence(rb, root, witness, &defs, &proof.conclusion)?
                        .ok_or(BoundedDenotationError::Unsupported(
                            "integer multiple remainder",
                        ))?;
                    self.rules.insert(rule);
                    return Ok(ev);
                }
                if rule == AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix {
                    let ev = self
                        .denotation
                        .bitwise_prefix_evidence(rb, root, witness, &defs, &proof.conclusion)?
                        .ok_or(BoundedDenotationError::Unsupported(
                            "integer bitwise literal within prefix",
                        ))?;
                    self.rules.insert(rule);
                    return Ok(ev);
                }
                let derived = if let Some(ev) =
                    self.denotation.correlated_remainder_bound_evidence(
                        rb,
                        root,
                        witness,
                        &defs,
                        &proof.conclusion,
                    )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_remainder_bound_evidence(
                    rb,
                    root,
                    witness,
                    &defs,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_quotient_bound_evidence(
                    rb,
                    root,
                    witness,
                    &defs,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_multiply_bound_evidence(
                    rb,
                    root,
                    witness,
                    &defs,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.correlated_add_sub_bound_evidence(
                    false,
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                    &defs,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.correlated_add_sub_bound_evidence(
                    true,
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                    &defs,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.correlated_multiply_bound_evidence(
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                    &defs,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_binary_bound_evidence(
                    &BINARY_BOUND_SPECS[0],
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_binary_bound_evidence(
                    &BINARY_BOUND_SPECS[1],
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_saturating_binary_bound_evidence(
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_wrapping_additive_bound_evidence(
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else if let Some(ev) = self.denotation.direct_shift_bound_evidence(
                    rb,
                    root,
                    witness,
                    &proof.conclusion,
                )? {
                    Some(ev)
                } else {
                    self.denotation.chain_bound_evidence(
                        rb,
                        root,
                        witness,
                        &defs,
                        &proof.conclusion,
                    )?
                };
                let Some(ev) = derived else {
                    return Err(BoundedDenotationError::Unsupported("integer affine bound"));
                };
                self.rules.insert(rule);
                Ok(ev)
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            }
            | ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => {
                let is_add = matches!(
                    &proof.rule,
                    ProofRule::IntegerExactAddDefinitionBound { .. }
                );
                let (operation, rule, spec) = if is_add {
                    (
                        integer_bound_rules::ExactDefinitionOperation::Add,
                        AcceptedProofRule::IntegerExactAddDefinitionBound,
                        &BINARY_BOUND_SPECS[0],
                    )
                } else {
                    (
                        integer_bound_rules::ExactDefinitionOperation::Subtract,
                        AcceptedProofRule::IntegerExactSubtractDefinitionBound,
                        &BINARY_BOUND_SPECS[1],
                    )
                };
                let (left_term, right_term) = (ops.take(left_bound), ops.take(right_bound));
                integer_bound_rules::exact_definition_bound_relation(
                    self.context,
                    self.axioms,
                    &left_bound.conclusion,
                    &right_bound.conclusion,
                    *definition_axiom,
                    &proof.conclusion,
                    operation,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                let (def, var) = self.cited_axiom(*definition_axiom)?;
                self.rules.insert(rule);
                self.denotation
                    .exact_binary_definition_bound_evidence(
                        spec,
                        &left_bound.conclusion,
                        left_term,
                        &right_bound.conclusion,
                        right_term,
                        &def,
                        var,
                        &proof.conclusion,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer exact binary definition bound",
                    ))
            }
            ProofRule::IntegerCastBound {
                root_bound,
                witness,
            } => {
                let root = ops.take(root_bound);
                let (cited_axiom_indexes, chain) = integer_bound_rules::cast_bound_relation(
                    self.context,
                    self.axioms,
                    &root_bound.conclusion,
                    witness,
                    &proof.conclusion,
                )
                .map_err(BoundedDenotationError::ProofEvidence)?;
                let mut axiom_evidence = Vec::with_capacity(cited_axiom_indexes.len());
                for &axiom_index in &cited_axiom_indexes {
                    let (_, evidence_term) = self.cited_axiom(axiom_index)?;
                    axiom_evidence.push(evidence_term);
                }
                self.rules.insert(AcceptedProofRule::IntegerCastBound);
                self.denotation
                    .cast_bound_evidence(
                        &root_bound.conclusion,
                        root,
                        &chain,
                        &axiom_evidence,
                        self.axioms,
                        &proof.conclusion,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported("integer cast bound"))
            }
            ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
                let (citations, checked_relation) =
                    integer_bound_rules::correlated_forbidden_roots_relation(
                        self.context,
                        self.ambient_assumptions,
                        self.axioms,
                        self.machine_parameter_values,
                        witness,
                        &proof.conclusion,
                    )
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                let mut axiom_evidence = Vec::with_capacity(citations.semantic_axioms.len());
                let mut assumption_evidence = Vec::with_capacity(citations.assumptions.len());
                for citation_index in citations.semantic_axioms {
                    let (proposition, evidence_term) = self.cited_axiom(citation_index)?;
                    axiom_evidence.push((proposition, evidence_term));
                }
                for citation_index in citations.assumptions {
                    let (proposition, evidence_term) = self.ambient_premise(citation_index)?;
                    assumption_evidence.push((proposition, evidence_term));
                }
                self.rules
                    .insert(AcceptedProofRule::IntegerCorrelatedForbiddenRoots);
                self.denotation
                    .correlated_forbidden_roots_evidence(
                        witness,
                        &checked_relation,
                        &axiom_evidence,
                        &assumption_evidence,
                        &proof.conclusion,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer correlated forbidden roots",
                    ))
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => {
                let ev = ops.take(order);
                crate::proof::power_of_two_order::check(&order.conclusion, &proof.conclusion)
                    .map_err(BoundedDenotationError::ProofEvidence)?;
                self.rules.insert(AcceptedProofRule::IntegerPowerOfTwoOrder);
                self.denotation.power_of_two_order_evidence(
                    &order.conclusion,
                    ev,
                    &proof.conclusion,
                )
            }
            ProofRule::DisjunctionElimination { .. }
            | ProofRule::ImplicationIntroduction { .. } => unreachable!(),
        }
    }

    pub(super) fn cited(
        &mut self,
        assumption_index: usize,
        conclusion: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let assumption = if assumption_index < self.ambient {
            self.ambient_assumptions.get(assumption_index)
        } else {
            self.local_roster.get(assumption_index - self.ambient)
        };
        let Some(assumption) = assumption else {
            return Err(proof_evidence_error!(ProofError::UnknownAssumption(
                assumption_index
            )));
        };
        if !propositions_match(assumption, conclusion) {
            return Err(proof_evidence_error!(
                ProofError::AssumptionConclusionMismatch(
                    assumption_index,
                    crate::StatementMismatch::between(conclusion, assumption)
                )
            ));
        }
        Self::same_denotation(&mut self.denotation, assumption, conclusion)?;
        self.rules.insert(AcceptedProofRule::Assumption);
        if assumption_index < self.ambient {
            self.assumptions.record(
                assumption_index,
                &self.ambient_assumptions[assumption_index],
            );
        }
        let binder_position = self.position_at(assumption_index);
        Ok(self.variable(binder_position))
    }

    pub(super) fn same_denotation(
        denotation: &mut Denotation,
        a: &Proposition,
        b: &Proposition,
    ) -> Result<(), BoundedDenotationError> {
        if a == b {
            return Ok(());
        }
        let (ra, rb) = (denotation.denote(a)?, denotation.denote(b)?);
        if denotation.arena.structurally_equal(ra, rb) {
            Ok(())
        } else {
            Err(BoundedDenotationError::Unsupported(
                "integer-math-normalized citation across denotation shapes",
            ))
        }
    }

    pub(super) fn ambient_premise(
        &mut self,
        premise_index: usize,
    ) -> Result<(Proposition, TermHandle), BoundedDenotationError> {
        let Some(premise) = self.ambient_assumptions.get(premise_index).cloned() else {
            return Err(proof_evidence_error!(ProofError::UnknownAssumption(
                premise_index
            )));
        };
        self.assumptions.record(premise_index, &premise);
        let binder_position = self.position_at(premise_index);
        Ok((premise, self.variable(binder_position)))
    }

    pub(super) fn cited_axiom(
        &mut self,
        axiom_index: usize,
    ) -> Result<(Proposition, TermHandle), BoundedDenotationError> {
        let Some(axiom) = self.axioms.get(axiom_index).cloned() else {
            return Err(proof_evidence_error!(ProofError::UnknownSemanticAxiom(
                axiom_index
            )));
        };
        self.semantic_axioms.record(axiom_index, &axiom);
        let binder_position = u32::try_from(self.ambient + axiom_index)
            .map_err(|_| BoundedDenotationError::DepthLimitExceeded)?;
        Ok((axiom, self.variable(binder_position)))
    }

    pub(super) fn disjunction_intro(
        &mut self,
        rem: usize,
        idx: usize,
        mut term: TermHandle,
    ) -> TermHandle {
        let two_zero = self.denotation.two_zero;
        let two_one = self.denotation.two_one;
        let is_last = idx + 1 >= rem;
        let leading_ones = if is_last { rem.saturating_sub(1) } else { idx };
        if !is_last {
            term = self.denotation.pair(two_zero, term);
        }
        for _ in 0..leading_ones {
            term = self.denotation.pair(two_one, term);
        }
        term
    }

    pub(super) fn finish(self, term: TermHandle) -> BoundedDenotation {
        BoundedDenotation {
            arena: self.denotation.arena,
            proof_evidence: MathematicalProofEvidence {
                signature: self.denotation.declarations,
                level_arity: 0,
                context: self.context_bindings,
                term,
                expected: self.expected,
            },
            rules: self.rules.into_vec(),
            assumptions: self.assumptions.premises,
            semantic_axioms: self.semantic_axioms.premises,
        }
    }
}

impl Denotation {
    // The division theorem has the order (quotient * divisor) + remainder = dividend.
    // Transport it to the exact input syntax without introducing a decision axiom.
    fn quotient_reconstruction(
        &mut self,
        parts: crate::kernel::Reconstruction<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, multiplication, _, division) = self.integer_div_laws()?;
        let integer = self.constant(core.int);
        let dividend = self.math_term(parts.dividend)?;
        let divisor = self.math_term(parts.divisor)?;
        let law = self.constant(division.int_quot_rem_eq);
        let mut proof = self.arena.apply_binary(law, dividend, divisor);
        let quotient = self.int_quot_terms(dividend, divisor)?;
        let remainder = self.int_rem_terms(dividend, divisor)?;
        let mut product = self.binary_terms(BinaryOp::Mul, quotient, divisor)?;
        let mut sum = self.binary_terms(BinaryOp::Add, product, remainder)?;
        if parts.divisor_first {
            let commutativity = self.constant(multiplication.int_mul_comm);
            let swap = self.arena.apply_binary(commutativity, divisor, quotient);
            let reversed = self.binary_terms(BinaryOp::Mul, divisor, quotient)?;
            let reordered = self.binary_terms(BinaryOp::Add, reversed, remainder)?;
            let add = self.constant(core.int_add);
            let unchanged = self.refl(integer, remainder);
            let (_, transport) = self.source_binary_congruence(
                integer, add, reordered, reversed, remainder, product, swap, remainder, unchanged,
            )?;
            proof = self.transitivity(integer, reordered, sum, dividend, transport, proof);
            product = reversed;
            sum = reordered;
        }
        if parts.remainder_first {
            let commutativity = self.constant(order.int_add_comm);
            let swap = self.arena.apply_binary(commutativity, remainder, product);
            let reordered = self.binary_terms(BinaryOp::Add, remainder, product)?;
            proof = self.transitivity(integer, reordered, sum, dividend, swap, proof);
            sum = reordered;
        }
        if parts.dividend_first {
            proof = self.symmetry(integer, sum, dividend, proof);
        }
        Ok(proof)
    }
}

#[cfg(test)]
mod elaboration_term_table_tests {
    use super::{ElaboratedTermHit, ElaborationTermTable};
    use mathematical_kernel::{Term, TermArena};

    #[test]
    fn ambient_lookup_at_shallower_depth_misses_without_underflow() {
        let mut arena = TermArena::new();
        let deep_term = arena.insert(Term::TwoZero);
        let shallow_term = arena.insert(Term::TwoOne);
        let mut table = ElaborationTermTable::default();

        table.record_elaborated(1, 0x1000, 3, deep_term, false);
        assert!(table.lookup(2, 0x1000, 1).is_none());
        assert!(matches!(
            table.lookup(2, 0x1000, 5),
            Some(ElaboratedTermHit::AmbientShift {
                term,
                shift_amount: 2,
            }) if term == deep_term
        ));

        table.record_elaborated(2, 0x1000, 1, shallow_term, false);
        assert!(matches!(
            table.lookup(3, 0x1000, 4),
            Some(ElaboratedTermHit::AmbientShift {
                term,
                shift_amount: 3,
            }) if term == shallow_term
        ));
    }
}
