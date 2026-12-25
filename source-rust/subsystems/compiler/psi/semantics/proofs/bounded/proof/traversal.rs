// Iterative DAG traversal and scope-aware memoization for local bounded proof checking.

use std::sync::Arc;

use super::{
    AcceptanceBuilder, AssumptionScope, ProofError, ProofNode, ProofRule, Proposition,
    PropositionContext, ValueId, check_node_locally,
};

const FLAT_SCOPE_PTR_INLINE_CAP: usize = 16;

// We start inline with 16 slots so small proof DAGs never heap-allocate, and
// spill to a `u32` epoch-stamped open-addressed table once a proof exceeds
// that threshold so `clear()` is O(1) with zero `memset` or reallocation.
struct FlatScopePtrSet {
    inline_keys: [(u64, usize); FLAT_SCOPE_PTR_INLINE_CAP],
    inline_len: u8, // Valid entries occupy `inline_keys[..inline_len]`.
    spilled: bool,
    epoch: u32, // Never 0; wrapped rollover clears `bucket_epochs`.
    keys: Vec<(u64, usize)>,
    buckets: Vec<u32>,       // Power-of-two length; stores index into `keys`.
    bucket_epochs: Vec<u32>, // Matches `buckets.len()`; slot is occupied iff `== epoch`.
}

impl FlatScopePtrSet {
    #[inline]
    fn new() -> Self {
        Self {
            inline_keys: [(0, 0); FLAT_SCOPE_PTR_INLINE_CAP],
            inline_len: 0,
            spilled: false,
            epoch: 1,
            keys: Vec::new(),
            buckets: Vec::new(),
            bucket_epochs: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.inline_len = 0;
        if self.spilled {
            self.spilled = false;
            self.keys.clear();
            if self.epoch == u32::MAX {
                self.epoch = 1;
                self.bucket_epochs.fill(0);
            } else {
                self.epoch += 1;
            }
        }
    }

    #[inline]
    fn hash_key(key: (u64, usize)) -> usize {
        let mixed = key.0.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (key.1 as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }

    #[inline]
    fn contains(&self, key: (u64, usize)) -> bool {
        if !self.spilled {
            return self.inline_keys[..usize::from(self.inline_len)].contains(&key);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            if self.bucket_epochs[slot] != self.epoch {
                return false;
            }
            if self.keys[self.buckets[slot] as usize] == key {
                return true;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, key: (u64, usize)) -> bool {
        if !self.spilled {
            let count = usize::from(self.inline_len);
            if self.inline_keys[..count].contains(&key) {
                return false;
            }
            if count < FLAT_SCOPE_PTR_INLINE_CAP {
                self.inline_keys[count] = key;
                self.inline_len = (count + 1) as u8;
                return true;
            }
            self.keys.clear();
            self.keys.extend_from_slice(&self.inline_keys);
            self.keys.push(key);
            let target_cap = self.buckets.len().max(64);
            self.rebuild_buckets(target_cap);
            self.spilled = true;
            return true;
        }
        // Grow before load crosses 3/4 so linear-probe runs stay short.
        if (self.keys.len() + 1) * 4 >= self.buckets.len() * 3 {
            let next_cap = self.buckets.len() * 2;
            self.rebuild_buckets(next_cap);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            if self.bucket_epochs[slot] != self.epoch {
                let entry_index = self.keys.len() as u32;
                self.keys.push(key);
                self.buckets[slot] = entry_index;
                self.bucket_epochs[slot] = self.epoch;
                return true;
            }
            if self.keys[self.buckets[slot] as usize] == key {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rebuild_buckets(&mut self, cap: usize) {
        if self.buckets.len() < cap {
            self.buckets.resize(cap, 0);
            self.bucket_epochs.resize(cap, 0);
        }
        if self.epoch == u32::MAX {
            self.epoch = 1;
            self.bucket_epochs.fill(0);
        } else {
            self.epoch += 1;
        }
        let mask = self.buckets.len() - 1;
        for (idx, &key) in self.keys.iter().enumerate() {
            let mut slot = Self::hash_key(key) & mask;
            while self.bucket_epochs[slot] == self.epoch {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = idx as u32;
            self.bucket_epochs[slot] = self.epoch;
        }
    }
}

struct TraversalScratch {
    scope_stack: Vec<u64>,
    uses_local_stack: Vec<bool>,
    verified_in_scope: FlatScopePtrSet,
}

impl TraversalScratch {
    fn new() -> Self {
        Self {
            scope_stack: Vec::new(),
            uses_local_stack: Vec::new(),
            verified_in_scope: FlatScopePtrSet::new(),
        }
    }

    fn reset(&mut self) {
        self.scope_stack.clear();
        self.uses_local_stack.clear();
        self.verified_in_scope.clear();
    }
}

std::thread_local! {
    static TRAVERSAL_SCRATCH_POOL: std::cell::RefCell<Option<TraversalScratch>> =
        const { std::cell::RefCell::new(None) };
}

struct TraversalScratchGuard {
    scratch: Option<TraversalScratch>,
}

impl TraversalScratchGuard {
    fn acquire() -> Self {
        let mut scratch = TRAVERSAL_SCRATCH_POOL
            .with(|slot| slot.borrow_mut().take())
            .unwrap_or_else(TraversalScratch::new);
        scratch.reset();
        Self {
            scratch: Some(scratch),
        }
    }

    fn get_mut(&mut self) -> &mut TraversalScratch {
        self.scratch
            .as_mut()
            .expect("pooled traversal scratch stays live until drop")
    }
}

impl Drop for TraversalScratchGuard {
    fn drop(&mut self) {
        if let Some(mut scratch) = self.scratch.take() {
            scratch.reset();
            let _ = TRAVERSAL_SCRATCH_POOL.try_with(|slot| {
                if let Ok(mut cell) = slot.try_borrow_mut()
                    && cell.is_none()
                {
                    *cell = Some(scratch);
                }
            });
        }
    }
}

enum Action<'proof> {
    Enter(&'proof ProofNode),
    Post(&'proof ProofNode),
    Children(&'proof [Arc<ProofNode>]),
    Cases(&'proof ProofNode, &'proof [Arc<ProofNode>]),
    Branches(&'proof [Proposition], &'proof [Arc<ProofNode>]),
    PushAssumption(&'proof Proposition),
    PopAssumption,
}

fn is_leaf_rule(rule: &ProofRule) -> bool {
    matches!(
        rule,
        ProofRule::IntegerFloatExact
            | ProofRule::StructuralCaseExhaustion
            | ProofRule::Primitive(_)
            | ProofRule::SemanticAxiom { .. }
            | ProofRule::Assumption { .. }
            | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
    )
}

pub(super) fn check_node(
    context: &PropositionContext,
    ambient_assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[ValueId],
    proof: &ProofNode,
    root_validated: bool,
    acceptance: &mut AcceptanceBuilder,
) -> Result<(), ProofError> {
    let root_ptr = proof as *const ProofNode as usize;
    // Leaf proofs have no children and never open a local scope, so we check
    // them directly without allocating the traversal stack or memoization set.
    if is_leaf_rule(&proof.rule) {
        let assumptions = AssumptionScope {
            ambient: ambient_assumptions,
            local: &[],
        };
        if !root_validated && !assumptions.cites_validated_premise(proof, semantic_axioms) {
            context
                .validate(&proof.conclusion)
                .map_err(ProofError::MalformedProposition)?;
        }
        return check_node_locally(
            context,
            assumptions,
            semantic_axioms,
            machine_parameter_values,
            proof,
            acceptance,
        );
    }
    let ambient_count = ambient_assumptions.len();
    let mut local_assumptions: Vec<&Proposition> = Vec::new();
    let mut pending = vec![Action::Enter(proof)];
    // Shared `Arc<ProofNode>` sub-DAGs that cite only ambient assumptions are
    // valid in every scope, so we key them under scope 0 even if we first verify
    // them inside a branch. Nodes that depend on a local hypothesis stay keyed
    // to their active scope ID. `AcceptanceBuilder` deduplicates recorded sets,
    // so skipping already-verified nodes preserves soundness and premise tracking.
    let mut scratch_guard = TraversalScratchGuard::acquire();
    let scratch = scratch_guard.get_mut();
    let scope_stack = &mut scratch.scope_stack;
    scope_stack.push(0);
    let mut next_scope: u64 = 1;
    let verified_in_scope = &mut scratch.verified_in_scope;
    let uses_local_stack = &mut scratch.uses_local_stack;
    uses_local_stack.push(false);
    while let Some(action) = pending.pop() {
        match action {
            Action::Enter(proof) => {
                let node_address = proof as *const ProofNode as usize;
                let scope = *scope_stack.last().expect("active scope");
                if verified_in_scope.contains((0, node_address)) {
                    continue;
                }
                if scope != 0 && verified_in_scope.contains((scope, node_address)) {
                    *uses_local_stack.last_mut().expect("parent frame") = true;
                    continue;
                }
                let assumptions = AssumptionScope {
                    ambient: ambient_assumptions,
                    local: &local_assumptions,
                };
                if !(root_validated && node_address == root_ptr)
                    && !assumptions.cites_validated_premise(proof, semantic_axioms)
                {
                    context
                        .validate(&proof.conclusion)
                        .map_err(ProofError::MalformedProposition)?;
                }
                uses_local_stack.push(false);
                pending.push(Action::Post(proof));
                schedule_children(proof, &mut pending)?;
            }
            Action::Post(proof) => {
                let assumptions = AssumptionScope {
                    ambient: ambient_assumptions,
                    local: &local_assumptions,
                };
                check_node_locally(
                    context,
                    assumptions,
                    semantic_axioms,
                    machine_parameter_values,
                    proof,
                    acceptance,
                )?;
                let mut node_uses_local = uses_local_stack.pop().expect("active node frame");
                match &proof.rule {
                    ProofRule::Assumption { index } if *index >= ambient_count => {
                        node_uses_local = true;
                    }
                    ProofRule::IntegerCorrelatedForbiddenRoots { witness }
                        if witness.lower_bound_axiom
                            >= semantic_axioms.len().saturating_add(ambient_count)
                            || witness.upper_bound_axiom
                                >= semantic_axioms.len().saturating_add(ambient_count) =>
                    {
                        node_uses_local = true;
                    }
                    ProofRule::ImplicationIntroduction { .. }
                    | ProofRule::DisjunctionElimination { .. } => {
                        node_uses_local = true;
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
                    | ProofRule::IntegerMathRemainderZero(_) => {}
                }
                *uses_local_stack.last_mut().expect("parent frame") |= node_uses_local;
                let key_scope = if node_uses_local {
                    *scope_stack.last().expect("active scope")
                } else {
                    0
                };
                verified_in_scope.insert((key_scope, proof as *const ProofNode as usize));
            }
            Action::Children(children) => {
                if let Some((first, remaining)) = children.split_first() {
                    if !remaining.is_empty() {
                        pending.push(Action::Children(remaining));
                    }
                    pending.push(Action::Enter(first));
                }
            }
            Action::Cases(disjunction, branches) => {
                let Proposition::Disjunction(disjuncts) = &disjunction.conclusion else {
                    return Err(ProofError::RulePremiseMismatch("disjunction elimination"));
                };
                if branches.len() != disjuncts.len() {
                    return Err(ProofError::DisjunctionArityMismatch);
                }
                pending.push(Action::Branches(disjuncts, branches));
            }
            Action::Branches(disjuncts, branches) => {
                if let Some((first, remaining)) = branches.split_first() {
                    let (disjunct, remaining_disjuncts) =
                        disjuncts.split_first().expect("checked case arity");
                    if !remaining.is_empty() {
                        pending.push(Action::Branches(remaining_disjuncts, remaining));
                    }
                    pending.push(Action::PopAssumption);
                    pending.push(Action::Enter(first));
                    pending.push(Action::PushAssumption(disjunct));
                }
            }
            Action::PushAssumption(proposition) => {
                local_assumptions.push(proposition);
                scope_stack.push(next_scope);
                next_scope += 1;
            }
            Action::PopAssumption => {
                debug_assert!(!local_assumptions.is_empty());
                local_assumptions.pop().expect("scheduled local assumption");
                scope_stack.pop().expect("scheduled scope");
            }
        }
    }
    debug_assert!(local_assumptions.is_empty());
    Ok(())
}

// Pushes child actions in reverse evaluation order because `pending` is a LIFO stack.
fn schedule_children<'proof>(
    proof: &'proof ProofNode,
    pending: &mut Vec<Action<'proof>>,
) -> Result<(), ProofError> {
    match &proof.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::FloatIntegerConversion { premise, computed } => {
            if let Some(computed) = computed {
                pending.push(Action::Enter(computed));
            }
            pending.push(Action::Enter(premise));
        }
        ProofRule::IeeeFloatOrderChain(children)
        | ProofRule::FloatMeaningNormalization(children)
        | ProofRule::IntegerMathRemainderZero(children) => {
            pending.push(Action::Children(children));
        }
        ProofRule::ConjunctionIntroduction(children) => {
            let Proposition::Conjunction(expected) = &proof.conclusion else {
                return Err(ProofError::RuleConclusionMismatch(
                    "conjunction introduction",
                ));
            };
            if children.len() != expected.len() {
                return Err(ProofError::ConjunctionArityMismatch);
            }
            pending.push(Action::Children(children));
        }
        ProofRule::ConjunctionElimination { conjunction, .. } => {
            pending.push(Action::Enter(conjunction));
        }
        ProofRule::DisjunctionIntroduction { disjunct, index } => {
            let Proposition::Disjunction(disjuncts) = &proof.conclusion else {
                return Err(ProofError::RuleConclusionMismatch(
                    "disjunction introduction",
                ));
            };
            disjuncts
                .get(*index)
                .ok_or(ProofError::UnknownDisjunct(*index))?;
            pending.push(Action::Enter(disjunct));
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            pending.push(Action::Cases(disjunction, branches));
            pending.push(Action::Enter(disjunction));
        }
        ProofRule::ImplicationIntroduction { body } => {
            let Proposition::Implication { premise, .. } = &proof.conclusion else {
                return Err(ProofError::RuleConclusionMismatch(
                    "implication introduction",
                ));
            };
            pending.push(Action::PopAssumption);
            pending.push(Action::Enter(body));
            pending.push(Action::PushAssumption(premise));
        }
        ProofRule::ImplicationElimination {
            implication,
            premise,
        } => {
            pending.push(Action::Enter(premise));
            pending.push(Action::Enter(implication));
        }
        ProofRule::EqualitySymmetry { equality } => {
            pending.push(Action::Enter(equality));
        }
        ProofRule::PredicateDenotation { premise } => {
            pending.push(Action::Enter(premise));
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            pending.push(Action::Children(equalities));
            pending.push(Action::Enter(premise));
        }
        ProofRule::IntegerMultiplyOrder {
            nonnegative,
            relation,
        } => {
            pending.push(Action::Enter(relation));
            pending.push(Action::Enter(nonnegative));
        }
        ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
            pending.push(Action::Enter(backward));
            pending.push(Action::Enter(forward));
        }
        ProofRule::IntegerSubtractOrder {
            difference,
            positive,
        } => {
            pending.push(Action::Enter(positive));
            pending.push(Action::Enter(difference));
        }
        ProofRule::IntegerAddOrder { sum, positive } => {
            pending.push(Action::Enter(positive));
            pending.push(Action::Enter(sum));
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            pending.push(Action::Enter(order));
            pending.push(Action::Enter(larger));
            pending.push(Action::Enter(smaller));
        }
        ProofRule::IntegerMathOrderTranslation { relation, .. }
        | ProofRule::IntegerOrderWeakening { relation }
        | ProofRule::IntegerOrderDiscreteness { relation }
        | ProofRule::IntegerPowerOfTwoOrder { order: relation } => {
            pending.push(Action::Enter(relation));
        }
        ProofRule::EqualityTransitivity {
            left_equals_middle,
            middle_equals_right,
        } => {
            pending.push(Action::Enter(middle_equals_right));
            pending.push(Action::Enter(left_equals_middle));
        }
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle,
            middle_less_or_equal_right,
        } => {
            pending.push(Action::Enter(middle_less_or_equal_right));
            pending.push(Action::Enter(left_less_or_equal_middle));
        }
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle,
            middle_to_right,
        } => {
            pending.push(Action::Enter(middle_to_right));
            pending.push(Action::Enter(left_to_middle));
        }
        ProofRule::IntegerOrderSubstitution {
            relation, equality, ..
        } => {
            pending.push(Action::Enter(equality));
            pending.push(Action::Enter(relation));
        }
        ProofRule::IntegerAffineBound { root_bound, .. }
        | ProofRule::IntegerCastBound { root_bound, .. } => {
            pending.push(Action::Enter(root_bound));
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            ..
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            ..
        } => {
            pending.push(Action::Enter(right_bound));
            pending.push(Action::Enter(left_bound));
        }
    }
    Ok(())
}

#[cfg(test)]
mod flat_scope_ptr_set_tests {
    use super::FlatScopePtrSet;

    #[test]
    fn flat_scope_ptr_set_handles_inline_spill_and_rehash() {
        let mut set = FlatScopePtrSet::new();
        assert!(!set.contains((0, 0)));
        assert!(set.insert((0, 0)));
        assert!(!set.insert((0, 0)));
        assert!(set.contains((0, 0)));
        for step_index in 1..80usize {
            let key = ((step_index % 7) as u64, step_index * 16);
            assert!(!set.contains(key));
            assert!(set.insert(key));
            assert!(!set.insert(key));
            assert!(set.contains(key));
        }
        assert!(set.contains((0, 0)));
        assert!(!set.contains((99, 9999)));
    }

    #[test]
    fn correlated_forbidden_roots_citing_local_assumption_is_not_cached_globally() {
        use super::{AcceptanceBuilder, check_node};
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
            ScalarType, ValueId,
        };
        use std::sync::Arc;
        use terminal_psi::{
            CorrelatedAffineBranchWitness, CorrelatedAffineStepWitness,
            IntegerCorrelatedForbiddenRootWitness, ProofNode, ProofRule,
        };

        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let make_value =
            |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(i8_ty));
        let lit = |literal_value: i128| {
            ScalarTerm::integer(i8_ty, IntegerValue::Signed(literal_value)).unwrap()
        };
        let step = |definition_axiom: usize| CorrelatedAffineStepWitness {
            definition_axiom,
            literal_axiom: None,
        };
        let root = make_value(100);
        let dividend = make_value(101);
        let product = make_value(102);
        let divisor = make_value(103);
        let semantic_axioms = vec![
            Proposition::Equal(
                dividend.clone(),
                ScalarTerm::exact_integer_multiply(i8_ty, root.clone(), lit(-2)).unwrap(),
            ),
            Proposition::Equal(
                product.clone(),
                ScalarTerm::exact_integer_multiply(i8_ty, root.clone(), lit(2)).unwrap(),
            ),
            Proposition::Equal(
                divisor.clone(),
                ScalarTerm::exact_integer_add(i8_ty, product, lit(1)).unwrap(),
            ),
        ];
        // Ambient assumption 0 gives `root <= 0`; the lower bound `-1 <= root` is only
        // introduced locally in the first implication branch, NOT in the second branch.
        let ambient_upper = Proposition::LessOrEqual(root.clone(), lit(0));
        let local_lower = Proposition::LessOrEqual(lit(-1), root.clone());
        let unrelated_local = Proposition::LessOrEqual(lit(-100), root.clone());
        let correlated_conclusion = Proposition::Disjunction(vec![
            Proposition::LessOrEqual(divisor.clone(), lit(-2)),
            Proposition::LessOrEqual(lit(1), divisor.clone()),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(divisor.clone(), lit(-1)),
                Proposition::LessOrEqual(lit(-127), dividend.clone()),
            ]),
        ]);
        // Ledger layout inside each implication:
        //   0..3 = semantic_axioms, 3 = ambient_upper (ambient 0), 4 = local assumption (local 0)
        let shared_correlated = Arc::new(ProofNode {
            conclusion: correlated_conclusion.clone(),
            rule: ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: Box::new(IntegerCorrelatedForbiddenRootWitness {
                    dividend: CorrelatedAffineBranchWitness {
                        root: root.clone(),
                        target: dividend,
                        steps: vec![step(0)],
                    },
                    divisor: CorrelatedAffineBranchWitness {
                        root,
                        target: divisor,
                        steps: vec![step(1), step(2)],
                    },
                    definition_axiom_count: 3,
                    lower_bound_axiom: 4,
                    upper_bound_axiom: 3,
                    conclusion: Proposition::Conjunction(vec![
                        local_lower.clone(),
                        ambient_upper.clone(),
                    ]),
                }),
            },
        });
        let first_branch = Arc::new(ProofNode {
            conclusion: Proposition::Implication {
                premise: Box::new(local_lower),
                conclusion: Box::new(correlated_conclusion.clone()),
            },
            rule: ProofRule::ImplicationIntroduction {
                body: Arc::clone(&shared_correlated),
            },
        });
        let second_branch = Arc::new(ProofNode {
            conclusion: Proposition::Implication {
                premise: Box::new(unrelated_local),
                conclusion: Box::new(correlated_conclusion),
            },
            rule: ProofRule::ImplicationIntroduction {
                body: shared_correlated,
            },
        });
        let context = PropositionContext::from_value_types(
            [100, 101, 102, 103].map(|id| (ValueId::new(id).unwrap(), ScalarType::Integer(i8_ty))),
        )
        .unwrap();
        let parameters = [ValueId::new(100).unwrap()];

        // Positive twin: first branch alone is locally valid.
        let mut acceptance = AcceptanceBuilder::default();
        check_node(
            &context,
            std::slice::from_ref(&ambient_upper),
            &semantic_axioms,
            &parameters,
            &first_branch,
            false,
            &mut acceptance,
        )
        .expect("correlated forbidden roots using local assumption verifies in its own scope");

        // Negative twin: sharing the exact same `Arc<ProofNode>` into a sibling branch
        // with a different local assumption must fail instead of hitting a global cache entry.
        let combined_goal = Proposition::Conjunction(vec![
            first_branch.conclusion.clone(),
            second_branch.conclusion.clone(),
        ]);
        let combined_proof = ProofNode {
            conclusion: combined_goal,
            rule: ProofRule::ConjunctionIntroduction(vec![first_branch, second_branch]),
        };
        let mut combined_acceptance = AcceptanceBuilder::default();
        assert!(
            check_node(
                &context,
                std::slice::from_ref(&ambient_upper),
                &semantic_axioms,
                &parameters,
                &combined_proof,
                false,
                &mut combined_acceptance,
            )
            .is_err(),
            "shared correlated forbidden-roots node citing a local assumption must not bypass checking in a sibling scope"
        );
    }
}
