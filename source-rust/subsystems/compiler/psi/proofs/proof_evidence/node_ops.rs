// Iterative, stack-safe `Drop` and `PartialEq` for `ProofNode` and `ProofRule` DAGs.

use super::nodes::{ProofNode, ProofRule};
use std::sync::Arc;

impl Eq for ProofNode {}
impl Eq for ProofRule {}

impl PartialEq for ProofNode {
    fn eq(&self, other: &Self) -> bool {
        proof_nodes_equal(self, other)
    }
}

impl PartialEq for ProofRule {
    fn eq(&self, other: &Self) -> bool {
        proof_rules_equal(self, other)
    }
}

const fn is_leaf_rule(rule: &ProofRule) -> bool {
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

// Single-element hot slot plus overflow stack: linear chains (the common case
// in deep proofs) stay in `next` without touching heap capacity in `stack`.
struct PendingWork<T> {
    next: Option<T>,
    stack: Vec<T>,
}

impl<T> PendingWork<T> {
    const fn new() -> Self {
        Self {
            next: None,
            stack: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, item: T) {
        if let Some(previous) = self.next.replace(item) {
            self.stack.push(previous);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<T> {
        self.next.take().or_else(|| self.stack.pop())
    }
}

// Cap the thread-local drop buffer so a one-off huge DAG drop doesn't pin megabytes forever.
const RETAINED_DROP_STACK_MAX_CAPACITY: usize = 4096;
const RETAINED_DROP_STACK_TARGET_CAPACITY: usize = 256;

thread_local! {
    // Re-entrancy guard: while we are already draining a `ProofRule` iteratively on this thread,
    // any nested `ProofRule::drop` (e.g. from `Arc::try_unwrap` releasing a node whose rule was
    // already swapped to a leaf, or panic unwinding) must bail out instead of borrowing TLS twice.
    static DROP_ACTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static DROP_STACK: std::cell::RefCell<Vec<ProofRule>> = const { std::cell::RefCell::new(Vec::new()) };
    // Leaf placeholder swapped into `Arc<ProofNode>` slots so we can move the real child out
    // without allocating a fresh `Arc` per edge.
    static DROP_SENTINEL: Arc<ProofNode> = Arc::new(ProofNode {
        conclusion: semantic_vocabulary::Proposition::Truth,
        rule: ProofRule::IntegerFloatExact,
    });
}

struct ThreadDropGuard {
    work: PendingWork<ProofRule>,
}

impl Drop for ThreadDropGuard {
    fn drop(&mut self) {
        let mut retained = std::mem::take(&mut self.work.stack);
        retained.clear();
        if retained.capacity() > RETAINED_DROP_STACK_MAX_CAPACITY {
            retained.shrink_to(RETAINED_DROP_STACK_TARGET_CAPACITY);
        }
        let _ = DROP_STACK.try_with(|cell| {
            *cell.borrow_mut() = retained;
        });
        let _ = DROP_ACTIVE.try_with(|active| active.set(false));
    }
}

impl Drop for ProofRule {
    fn drop(&mut self) {
        if is_leaf_rule(self) {
            return;
        }
        match DROP_ACTIVE.try_with(std::cell::Cell::get) {
            Ok(true) => return,
            Ok(false) => {
                let ran_with_tls = DROP_SENTINEL.try_with(|sentinel| {
                    let retained_stack =
                        DROP_STACK.try_with(|cell| cell.take()).unwrap_or_default();
                    let _ = DROP_ACTIVE.try_with(|active| active.set(true));
                    let mut guard = ThreadDropGuard {
                        work: PendingWork {
                            next: None,
                            stack: retained_stack,
                        },
                    };
                    drain_rule_children(self, &mut guard.work, sentinel);
                    while let Some(mut rule) = guard.work.pop() {
                        drain_rule_children(&mut rule, &mut guard.work, sentinel);
                    }
                });
                if ran_with_tls.is_ok() {
                    return;
                }
            }
            Err(_) => {}
        }
        // TLS can be torn down during thread exit; fall back to a process-wide sentinel and local stack.
        let sentinel = fallback_drop_leaf_sentinel();
        let mut stack = PendingWork::new();
        drain_rule_children(self, &mut stack, sentinel);
        while let Some(mut rule) = stack.pop() {
            drain_rule_children(&mut rule, &mut stack, sentinel);
        }
    }
}

fn fallback_drop_leaf_sentinel() -> &'static Arc<ProofNode> {
    static SENTINEL: std::sync::OnceLock<Arc<ProofNode>> = std::sync::OnceLock::new();
    SENTINEL.get_or_init(|| {
        Arc::new(ProofNode {
            conclusion: semantic_vocabulary::Proposition::Truth,
            rule: ProofRule::IntegerFloatExact,
        })
    })
}

fn push_owned_arc_node_rule(arc: Arc<ProofNode>, stack: &mut PendingWork<ProofRule>) {
    // Take each child `Arc` by value so non-unique references decrement
    // immediately before later siblings are inspected. That ensures the final
    // sibling observes refcount 1 and hands its inner rule to the iterative
    // stack rather than dropping recursively on the host stack.
    if let Ok(mut node) = Arc::try_unwrap(arc)
        && !is_leaf_rule(&node.rule)
    {
        let extracted = std::mem::replace(&mut node.rule, ProofRule::IntegerFloatExact);
        stack.push(extracted);
    }
}

fn push_arc_node_rule(
    arc: &mut Arc<ProofNode>,
    stack: &mut PendingWork<ProofRule>,
    sentinel: &Arc<ProofNode>,
) {
    let taken = std::mem::replace(arc, Arc::clone(sentinel));
    push_owned_arc_node_rule(taken, stack);
}

fn drain_rule_children(
    rule: &mut ProofRule,
    stack: &mut PendingWork<ProofRule>,
    sentinel: &Arc<ProofNode>,
) {
    match rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::FloatIntegerConversion { premise, computed } => {
            push_arc_node_rule(premise, stack, sentinel);
            if let Some(computed) = computed.take() {
                push_owned_arc_node_rule(computed, stack);
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            push_arc_node_rule(premise, stack, sentinel);
            for equality in equalities.drain(..) {
                push_owned_arc_node_rule(equality, stack);
            }
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::ConjunctionElimination {
            conjunction: premise,
            ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerAffineBound {
            root_bound: premise,
            ..
        }
        | ProofRule::IntegerCastBound {
            root_bound: premise,
            ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => {
            push_arc_node_rule(premise, stack, sentinel);
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes)
        | ProofRule::IntegerMathRemainderZero(nodes) => {
            for node in nodes.drain(..) {
                push_owned_arc_node_rule(node, stack);
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            push_arc_node_rule(disjunction, stack, sentinel);
            for branch in branches.drain(..) {
                push_owned_arc_node_rule(branch, stack);
            }
        }
        ProofRule::ImplicationElimination {
            implication: first,
            premise: second,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: first,
            equality: second,
            ..
        }
        | ProofRule::IntegerExactAddDefinitionBound {
            left_bound: first,
            right_bound: second,
            ..
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound: first,
            right_bound: second,
            ..
        } => {
            push_arc_node_rule(first, stack, sentinel);
            push_arc_node_rule(second, stack, sentinel);
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            push_arc_node_rule(smaller, stack, sentinel);
            push_arc_node_rule(larger, stack, sentinel);
            push_arc_node_rule(order, stack, sentinel);
        }
    }
}

fn proof_nodes_equal(left: &ProofNode, right: &ProofNode) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    if left.conclusion != right.conclusion {
        return false;
    }
    proof_rules_equal(&left.rule, &right.rule)
}

struct Comparison<'a> {
    pending: PendingWork<(&'a ProofNode, &'a ProofNode)>,
    shared: arena::HandleKeyMap<(*const ProofNode, *const ProofNode), ()>,
}

impl<'a> Comparison<'a> {
    fn push(&mut self, left: &'a Arc<ProofNode>, right: &'a Arc<ProofNode>) {
        if Arc::ptr_eq(left, right) {
            return;
        }
        // Two separate allocations can describe the same diamond. Queue
        // each shared pair once, keeping both DAGs borrowed until we finish.
        // Unique edges on a chain need no table entry.
        if (Arc::strong_count(left) > 1 || Arc::strong_count(right) > 1)
            && self
                .shared
                .insert((Arc::as_ptr(left), Arc::as_ptr(right)), ())
                .is_some()
        {
            return;
        }
        self.pending.push((left, right));
    }
}

fn proof_rules_equal(left: &ProofRule, right: &ProofRule) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    let mut stack = Comparison {
        pending: PendingWork::new(),
        shared: arena::HandleKeyMap::default(),
    };
    if !compare_rules_step(left, right, &mut stack) {
        return false;
    }
    while let Some((left, right)) = stack.pending.pop() {
        if left.conclusion != right.conclusion {
            return false;
        }
        if !compare_rules_step(&left.rule, &right.rule, &mut stack) {
            return false;
        }
    }
    true
}

fn compare_rules_step<'a>(
    left: &'a ProofRule,
    right: &'a ProofRule,
    stack: &mut Comparison<'a>,
) -> bool {
    match (left, right) {
        (ProofRule::IntegerFloatExact, ProofRule::IntegerFloatExact)
        | (ProofRule::StructuralCaseExhaustion, ProofRule::StructuralCaseExhaustion) => true,
        (
            ProofRule::FloatIntegerConversion {
                premise: left_premise,
                computed: left_computed,
            },
            ProofRule::FloatIntegerConversion {
                premise: right_premise,
                computed: right_computed,
            },
        ) => {
            match (left_computed, right_computed) {
                (Some(left_computed), Some(right_computed)) => {
                    stack.push(left_computed, right_computed);
                }
                (None, None) => {}
                _ => return false,
            }
            stack.push(left_premise, right_premise);
            true
        }
        (
            ProofRule::ValueEqualityTransport {
                premise: left_premise,
                equalities: left_equalities,
            },
            ProofRule::ValueEqualityTransport {
                premise: right_premise,
                equalities: right_equalities,
            },
        ) => {
            if left_equalities.len() != right_equalities.len() {
                return false;
            }
            for (left_eq, right_eq) in left_equalities.iter().zip(right_equalities.iter()).rev() {
                stack.push(left_eq, right_eq);
            }
            stack.push(left_premise, right_premise);
            true
        }
        (
            ProofRule::PredicateDenotation {
                premise: left_premise,
            },
            ProofRule::PredicateDenotation {
                premise: right_premise,
            },
        )
        | (
            ProofRule::ImplicationIntroduction { body: left_premise },
            ProofRule::ImplicationIntroduction {
                body: right_premise,
            },
        )
        | (
            ProofRule::EqualitySymmetry {
                equality: left_premise,
            },
            ProofRule::EqualitySymmetry {
                equality: right_premise,
            },
        )
        | (
            ProofRule::IntegerOrderWeakening {
                relation: left_premise,
            },
            ProofRule::IntegerOrderWeakening {
                relation: right_premise,
            },
        )
        | (
            ProofRule::IntegerOrderDiscreteness {
                relation: left_premise,
            },
            ProofRule::IntegerOrderDiscreteness {
                relation: right_premise,
            },
        )
        | (
            ProofRule::IntegerPowerOfTwoOrder {
                order: left_premise,
            },
            ProofRule::IntegerPowerOfTwoOrder {
                order: right_premise,
            },
        ) => {
            stack.push(left_premise, right_premise);
            true
        }
        (ProofRule::Primitive(left), ProofRule::Primitive(right)) => left == right,
        (ProofRule::SemanticAxiom { index: left }, ProofRule::SemanticAxiom { index: right })
        | (ProofRule::Assumption { index: left }, ProofRule::Assumption { index: right }) => {
            left == right
        }
        (ProofRule::ConjunctionIntroduction(left), ProofRule::ConjunctionIntroduction(right))
        | (ProofRule::IeeeFloatOrderChain(left), ProofRule::IeeeFloatOrderChain(right))
        | (
            ProofRule::FloatMeaningNormalization(left),
            ProofRule::FloatMeaningNormalization(right),
        )
        | (ProofRule::IntegerMathRemainderZero(left), ProofRule::IntegerMathRemainderZero(right)) =>
        {
            if left.len() != right.len() {
                return false;
            }
            for (left_node, right_node) in left.iter().zip(right.iter()).rev() {
                stack.push(left_node, right_node);
            }
            true
        }
        (
            ProofRule::ConjunctionElimination {
                conjunction: left_conj,
                conjunct: left_index,
            },
            ProofRule::ConjunctionElimination {
                conjunction: right_conj,
                conjunct: right_index,
            },
        ) => {
            if left_index != right_index {
                return false;
            }
            stack.push(left_conj, right_conj);
            true
        }
        (
            ProofRule::DisjunctionIntroduction {
                disjunct: left_disjunct,
                index: left_index,
            },
            ProofRule::DisjunctionIntroduction {
                disjunct: right_disjunct,
                index: right_index,
            },
        ) => {
            if left_index != right_index {
                return false;
            }
            stack.push(left_disjunct, right_disjunct);
            true
        }
        (
            ProofRule::DisjunctionElimination {
                disjunction: left_disj,
                branches: left_branches,
            },
            ProofRule::DisjunctionElimination {
                disjunction: right_disj,
                branches: right_branches,
            },
        ) => {
            if left_branches.len() != right_branches.len() {
                return false;
            }
            for (left_branch, right_branch) in left_branches.iter().zip(right_branches.iter()).rev()
            {
                stack.push(left_branch, right_branch);
            }
            stack.push(left_disj, right_disj);
            true
        }
        (
            ProofRule::ImplicationElimination {
                implication: left_a,
                premise: left_b,
            },
            ProofRule::ImplicationElimination {
                implication: right_a,
                premise: right_b,
            },
        )
        | (
            ProofRule::EqualityTransitivity {
                left_equals_middle: left_a,
                middle_equals_right: left_b,
            },
            ProofRule::EqualityTransitivity {
                left_equals_middle: right_a,
                middle_equals_right: right_b,
            },
        )
        | (
            ProofRule::IntegerMultiplyOrder {
                nonnegative: left_a,
                relation: left_b,
            },
            ProofRule::IntegerMultiplyOrder {
                nonnegative: right_a,
                relation: right_b,
            },
        )
        | (
            ProofRule::IntegerOrderAntisymmetry {
                forward: left_a,
                backward: left_b,
            },
            ProofRule::IntegerOrderAntisymmetry {
                forward: right_a,
                backward: right_b,
            },
        )
        | (
            ProofRule::IntegerSubtractOrder {
                difference: left_a,
                positive: left_b,
            },
            ProofRule::IntegerSubtractOrder {
                difference: right_a,
                positive: right_b,
            },
        )
        | (
            ProofRule::IntegerAddOrder {
                sum: left_a,
                positive: left_b,
            },
            ProofRule::IntegerAddOrder {
                sum: right_a,
                positive: right_b,
            },
        )
        | (
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: left_a,
                middle_less_or_equal_right: left_b,
            },
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: right_a,
                middle_less_or_equal_right: right_b,
            },
        )
        | (
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: left_a,
                middle_to_right: left_b,
            },
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: right_a,
                middle_to_right: right_b,
            },
        ) => {
            stack.push(left_b, right_b);
            stack.push(left_a, right_a);
            true
        }
        (
            ProofRule::IntegerMathOrderTranslation {
                relation: left_relation,
                addend: left_addend,
            },
            ProofRule::IntegerMathOrderTranslation {
                relation: right_relation,
                addend: right_addend,
            },
        ) => {
            if left_addend != right_addend {
                return false;
            }
            stack.push(left_relation, right_relation);
            true
        }
        (
            ProofRule::IntegerSubtractAntitone {
                smaller: left_smaller,
                larger: left_larger,
                order: left_order,
            },
            ProofRule::IntegerSubtractAntitone {
                smaller: right_smaller,
                larger: right_larger,
                order: right_order,
            },
        ) => {
            stack.push(left_order, right_order);
            stack.push(left_larger, right_larger);
            stack.push(left_smaller, right_smaller);
            true
        }
        (
            ProofRule::IntegerOrderSubstitution {
                relation: left_relation,
                equality: left_equality,
                endpoint: left_endpoint,
            },
            ProofRule::IntegerOrderSubstitution {
                relation: right_relation,
                equality: right_equality,
                endpoint: right_endpoint,
            },
        ) => {
            if left_endpoint != right_endpoint {
                return false;
            }
            stack.push(left_equality, right_equality);
            stack.push(left_relation, right_relation);
            true
        }
        (
            ProofRule::IntegerAffineBound {
                root_bound: left_root,
                witness: left_witness,
            },
            ProofRule::IntegerAffineBound {
                root_bound: right_root,
                witness: right_witness,
            },
        ) => {
            if left_witness != right_witness {
                return false;
            }
            stack.push(left_root, right_root);
            true
        }
        (
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: left_a,
                right_bound: left_b,
                definition_axiom: left_axiom,
            },
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: right_a,
                right_bound: right_b,
                definition_axiom: right_axiom,
            },
        )
        | (
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: left_a,
                right_bound: left_b,
                definition_axiom: left_axiom,
            },
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: right_a,
                right_bound: right_b,
                definition_axiom: right_axiom,
            },
        ) => {
            if left_axiom != right_axiom {
                return false;
            }
            stack.push(left_b, right_b);
            stack.push(left_a, right_a);
            true
        }
        (
            ProofRule::IntegerCastBound {
                root_bound: left_root,
                witness: left_witness,
            },
            ProofRule::IntegerCastBound {
                root_bound: right_root,
                witness: right_witness,
            },
        ) => {
            if left_witness != right_witness {
                return false;
            }
            stack.push(left_root, right_root);
            true
        }
        (
            ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: left_witness,
            },
            ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: right_witness,
            },
        ) => left_witness == right_witness,
        _ => false,
    }
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = DROP_STACK.try_with(|cell| {
        if let Ok(mut stack) = cell.try_borrow_mut()
            && stack.is_empty()
        {
            *stack = Vec::new();
        }
    });
}

#[cfg(test)]
mod tests {
    use super::super::nodes::{PrimitiveJudgment, ProofNode, ProofRule};
    use semantic_vocabulary::Proposition;
    use std::sync::Arc;

    const SMALL_STACK_BYTES: usize = 1024 * 1024;
    const DEEP_CHAIN: usize = 32_768;

    fn run_on_small_stack(body: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK_BYTES)
            .spawn(body)
            .expect("spawn small-stack proof-node test thread")
            .join()
            .expect("small-stack proof-node test must not overflow the stack");
    }

    #[test]
    fn deep_shared_proof_node_clones_compares_and_drops_on_one_mib_stack() {
        run_on_small_stack(|| {
            let mut left = ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
            };
            let mut right = ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
            };
            for _ in 0..DEEP_CHAIN {
                left = ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::IntegerOrderWeakening {
                        relation: Arc::new(left),
                    },
                };
                right = ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::IntegerOrderWeakening {
                        relation: Arc::new(right),
                    },
                };
            }
            let cloned = left.clone();
            assert_eq!(left, cloned);
            assert_ne!(left, right);
            drop(cloned);
            drop(left);
            drop(right);
        });
    }

    #[test]
    fn deep_arc_proof_node_compares_and_drops_on_one_mib_stack() {
        run_on_small_stack(|| {
            let mut left = ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
            };
            let mut right = ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
            };
            for index in 0..DEEP_CHAIN {
                left = ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::ConjunctionElimination {
                        conjunction: Arc::new(left),
                        conjunct: index,
                    },
                };
                right = ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::ConjunctionElimination {
                        conjunction: Arc::new(right),
                        conjunct: index,
                    },
                };
            }
            assert_eq!(left, right);
            drop(left);
            drop(right);
        });
    }

    #[test]
    fn independent_diamonds_compare_and_drop_on_one_mib_stack() {
        fn diamond(leaf: PrimitiveJudgment) -> Arc<ProofNode> {
            let mut node = Arc::new(ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(leaf),
            });
            for _ in 0..DEEP_CHAIN {
                node = Arc::new(ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::EqualityTransitivity {
                        left_equals_middle: Arc::clone(&node),
                        middle_equals_right: node,
                    },
                });
            }
            node
        }

        run_on_small_stack(|| {
            let left = diamond(PrimitiveJudgment::Truth);
            let right = diamond(PrimitiveJudgment::Truth);
            assert!(left == right);
            assert!(left == Arc::clone(&left));
            assert!(left != diamond(PrimitiveJudgment::ReflexiveEquality));
        });
    }

    #[test]
    fn one_shared_premise_must_match_every_distinct_counterpart() {
        let leaf = |kind| {
            Arc::new(ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(kind),
            })
        };
        let common = leaf(PrimitiveJudgment::Truth);
        let shared = ProofRule::ConjunctionIntroduction(vec![Arc::clone(&common), common]);
        let distinct = ProofRule::ConjunctionIntroduction(vec![
            leaf(PrimitiveJudgment::Truth),
            leaf(PrimitiveJudgment::Truth),
        ]);
        let different = ProofRule::ConjunctionIntroduction(vec![
            leaf(PrimitiveJudgment::ReflexiveEquality),
            leaf(PrimitiveJudgment::Truth),
        ]);
        assert_eq!(shared, distinct);
        assert_ne!(shared, different);
        assert_ne!(different, shared);
    }

    #[test]
    fn proof_rule_stays_compact() {
        assert!(
            std::mem::size_of::<ProofRule>() <= 40,
            "ProofRule grew unexpectedly to {} bytes",
            std::mem::size_of::<ProofRule>(),
        );
    }
}
