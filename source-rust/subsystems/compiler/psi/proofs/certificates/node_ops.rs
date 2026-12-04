use super::nodes::{ProofNode, ProofRule};
use super::witnesses::{
    IntegerAffineWitness, IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
};
use semantic_vocabulary::{IntegerMathTerm, Proposition};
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

impl Clone for ProofNode {
    fn clone(&self) -> Self {
        clone_proof_node(self)
    }
}

impl Clone for ProofRule {
    fn clone(&self) -> Self {
        clone_proof_rule(self)
    }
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

impl Drop for ProofRule {
    fn drop(&mut self) {
        if is_leaf_rule(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_rule_children(self, &mut stack);
        while let Some(mut rule) = stack.pop() {
            drain_rule_children(&mut rule, &mut stack);
        }
    }
}

fn push_node_rule(node: &mut ProofNode, stack: &mut Vec<ProofRule>) {
    if !is_leaf_rule(&node.rule) {
        let extracted = std::mem::replace(&mut node.rule, ProofRule::IntegerFloatExact);
        stack.push(extracted);
    }
}

fn push_arc_node_rule(arc: &mut Arc<ProofNode>, stack: &mut Vec<ProofRule>) {
    if let Some(node) = Arc::get_mut(arc) {
        push_node_rule(node, stack);
    }
}

fn drain_rule_children(rule: &mut ProofRule, stack: &mut Vec<ProofRule>) {
    match rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::FloatIntegerConversion { premise, computed } => {
            push_node_rule(premise, stack);
            if let Some(computed) = computed {
                push_node_rule(computed, stack);
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            push_arc_node_rule(premise, stack);
            for equality in equalities {
                push_arc_node_rule(equality, stack);
            }
        }
        ProofRule::PredicateDenotation { premise }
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
            push_node_rule(premise, stack);
        }
        ProofRule::ConjunctionElimination { conjunction, .. } => {
            push_arc_node_rule(conjunction, stack);
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => {
            for node in nodes {
                push_node_rule(node, stack);
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            push_node_rule(disjunction, stack);
            for branch in branches {
                push_node_rule(branch, stack);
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
            push_node_rule(first, stack);
            push_node_rule(second, stack);
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            push_node_rule(smaller, stack);
            push_node_rule(larger, stack);
            push_node_rule(order, stack);
        }
    }
}

fn proof_nodes_equal(left: &ProofNode, right: &ProofNode) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    let mut stack = vec![(left, right)];
    while let Some((left, right)) = stack.pop() {
        if std::ptr::eq(left, right) {
            continue;
        }
        if left.conclusion != right.conclusion {
            return false;
        }
        if !compare_rules_step(&left.rule, &right.rule, &mut stack) {
            return false;
        }
    }
    true
}

fn proof_rules_equal(left: &ProofRule, right: &ProofRule) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    let mut stack = Vec::new();
    if !compare_rules_step(left, right, &mut stack) {
        return false;
    }
    while let Some((left, right)) = stack.pop() {
        if std::ptr::eq(left, right) {
            continue;
        }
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
    stack: &mut Vec<(&'a ProofNode, &'a ProofNode)>,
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
                    stack.push((left_computed, right_computed));
                }
                (None, None) => {}
                _ => return false,
            }
            stack.push((left_premise, right_premise));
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
                if !Arc::ptr_eq(left_eq, right_eq) {
                    stack.push((left_eq, right_eq));
                }
            }
            if !Arc::ptr_eq(left_premise, right_premise) {
                stack.push((left_premise, right_premise));
            }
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
            stack.push((left_premise, right_premise));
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
        ) => {
            if left.len() != right.len() {
                return false;
            }
            for (left_node, right_node) in left.iter().zip(right.iter()).rev() {
                stack.push((left_node, right_node));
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
            if !Arc::ptr_eq(left_conj, right_conj) {
                stack.push((left_conj, right_conj));
            }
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
            stack.push((left_disjunct, right_disjunct));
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
                stack.push((left_branch, right_branch));
            }
            stack.push((left_disj, right_disj));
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
            stack.push((left_b, right_b));
            stack.push((left_a, right_a));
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
            stack.push((left_relation, right_relation));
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
            stack.push((left_order, right_order));
            stack.push((left_larger, right_larger));
            stack.push((left_smaller, right_smaller));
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
            stack.push((left_equality, right_equality));
            stack.push((left_relation, right_relation));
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
            stack.push((left_root, right_root));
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
            stack.push((left_b, right_b));
            stack.push((left_a, right_a));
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
            stack.push((left_root, right_root));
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

enum CloneFrame {
    WrapNode(Proposition),
    FloatIntegerConversion { has_computed: bool },
    PredicateDenotation,
    ConjunctionIntroduction { count: usize },
    DisjunctionIntroduction { index: usize },
    DisjunctionElimination { branch_count: usize },
    ImplicationIntroduction,
    ImplicationElimination,
    EqualityTransitivity,
    EqualitySymmetry,
    IntegerOrderWeakening,
    IntegerOrderDiscreteness,
    IntegerMathOrderTranslation { addend: IntegerMathTerm },
    IntegerMultiplyOrder,
    IntegerOrderAntisymmetry,
    IntegerSubtractOrder,
    IntegerAddOrder,
    IntegerSubtractAntitone,
    IntegerLessOrEqualTransitivity,
    IntegerStrictOrderTransitivity,
    IntegerOrderSubstitution { endpoint: usize },
    IntegerAffineBound { witness: IntegerAffineWitness },
    IntegerExactAddDefinitionBound { definition_axiom: usize },
    IntegerExactSubtractDefinitionBound { definition_axiom: usize },
    IntegerCastBound { witness: IntegerCastChainWitness },
    IntegerPowerOfTwoOrder,
    IeeeFloatOrderChain { count: usize },
    FloatMeaningNormalization { count: usize },
}

enum CloneWork<'a> {
    VisitNode(&'a ProofNode),
    VisitRule(&'a ProofRule),
    Build(CloneFrame),
}

fn clone_proof_node(root: &ProofNode) -> ProofNode {
    let mut work = vec![CloneWork::VisitNode(root)];
    let mut built_nodes: Vec<ProofNode> = Vec::new();
    let mut built_rules: Vec<ProofRule> = Vec::new();
    run_clone(&mut work, &mut built_nodes, &mut built_rules);
    built_nodes.pop().expect("root proof node must be cloned")
}

fn clone_proof_rule(root: &ProofRule) -> ProofRule {
    let mut work = vec![CloneWork::VisitRule(root)];
    let mut built_nodes: Vec<ProofNode> = Vec::new();
    let mut built_rules: Vec<ProofRule> = Vec::new();
    run_clone(&mut work, &mut built_nodes, &mut built_rules);
    built_rules.pop().expect("root proof rule must be cloned")
}

fn run_clone<'a>(
    work: &mut Vec<CloneWork<'a>>,
    built_nodes: &mut Vec<ProofNode>,
    built_rules: &mut Vec<ProofRule>,
) {
    while let Some(task) = work.pop() {
        match task {
            CloneWork::VisitNode(node) => {
                work.push(CloneWork::Build(CloneFrame::WrapNode(
                    node.conclusion.clone(),
                )));
                work.push(CloneWork::VisitRule(&node.rule));
            }
            CloneWork::VisitRule(rule) => match rule {
                ProofRule::IntegerFloatExact => built_rules.push(ProofRule::IntegerFloatExact),
                ProofRule::StructuralCaseExhaustion => {
                    built_rules.push(ProofRule::StructuralCaseExhaustion);
                }
                ProofRule::Primitive(judgment) => built_rules.push(ProofRule::Primitive(*judgment)),
                ProofRule::SemanticAxiom { index } => {
                    built_rules.push(ProofRule::SemanticAxiom { index: *index });
                }
                ProofRule::Assumption { index } => {
                    built_rules.push(ProofRule::Assumption { index: *index });
                }
                ProofRule::ValueEqualityTransport {
                    premise,
                    equalities,
                } => {
                    built_rules.push(ProofRule::ValueEqualityTransport {
                        premise: Arc::clone(premise),
                        equalities: equalities.iter().map(Arc::clone).collect(),
                    });
                }
                ProofRule::ConjunctionElimination {
                    conjunction,
                    conjunct,
                } => {
                    built_rules.push(ProofRule::ConjunctionElimination {
                        conjunction: Arc::clone(conjunction),
                        conjunct: *conjunct,
                    });
                }
                ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
                    let witness: IntegerCorrelatedForbiddenRootWitness = witness.clone();
                    built_rules.push(ProofRule::IntegerCorrelatedForbiddenRoots { witness });
                }
                ProofRule::FloatIntegerConversion { premise, computed } => {
                    work.push(CloneWork::Build(CloneFrame::FloatIntegerConversion {
                        has_computed: computed.is_some(),
                    }));
                    if let Some(computed) = computed {
                        work.push(CloneWork::VisitNode(computed));
                    }
                    work.push(CloneWork::VisitNode(premise));
                }
                ProofRule::PredicateDenotation { premise } => {
                    work.push(CloneWork::Build(CloneFrame::PredicateDenotation));
                    work.push(CloneWork::VisitNode(premise));
                }
                ProofRule::ConjunctionIntroduction(nodes) => {
                    work.push(CloneWork::Build(CloneFrame::ConjunctionIntroduction {
                        count: nodes.len(),
                    }));
                    for node in nodes.iter().rev() {
                        work.push(CloneWork::VisitNode(node));
                    }
                }
                ProofRule::DisjunctionIntroduction { disjunct, index } => {
                    work.push(CloneWork::Build(CloneFrame::DisjunctionIntroduction {
                        index: *index,
                    }));
                    work.push(CloneWork::VisitNode(disjunct));
                }
                ProofRule::DisjunctionElimination {
                    disjunction,
                    branches,
                } => {
                    work.push(CloneWork::Build(CloneFrame::DisjunctionElimination {
                        branch_count: branches.len(),
                    }));
                    for branch in branches.iter().rev() {
                        work.push(CloneWork::VisitNode(branch));
                    }
                    work.push(CloneWork::VisitNode(disjunction));
                }
                ProofRule::ImplicationIntroduction { body } => {
                    work.push(CloneWork::Build(CloneFrame::ImplicationIntroduction));
                    work.push(CloneWork::VisitNode(body));
                }
                ProofRule::ImplicationElimination {
                    implication,
                    premise,
                } => {
                    work.push(CloneWork::Build(CloneFrame::ImplicationElimination));
                    work.push(CloneWork::VisitNode(premise));
                    work.push(CloneWork::VisitNode(implication));
                }
                ProofRule::EqualityTransitivity {
                    left_equals_middle,
                    middle_equals_right,
                } => {
                    work.push(CloneWork::Build(CloneFrame::EqualityTransitivity));
                    work.push(CloneWork::VisitNode(middle_equals_right));
                    work.push(CloneWork::VisitNode(left_equals_middle));
                }
                ProofRule::EqualitySymmetry { equality } => {
                    work.push(CloneWork::Build(CloneFrame::EqualitySymmetry));
                    work.push(CloneWork::VisitNode(equality));
                }
                ProofRule::IntegerOrderWeakening { relation } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerOrderWeakening));
                    work.push(CloneWork::VisitNode(relation));
                }
                ProofRule::IntegerOrderDiscreteness { relation } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerOrderDiscreteness));
                    work.push(CloneWork::VisitNode(relation));
                }
                ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerMathOrderTranslation {
                        addend: addend.clone(),
                    }));
                    work.push(CloneWork::VisitNode(relation));
                }
                ProofRule::IntegerMultiplyOrder {
                    nonnegative,
                    relation,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerMultiplyOrder));
                    work.push(CloneWork::VisitNode(relation));
                    work.push(CloneWork::VisitNode(nonnegative));
                }
                ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerOrderAntisymmetry));
                    work.push(CloneWork::VisitNode(backward));
                    work.push(CloneWork::VisitNode(forward));
                }
                ProofRule::IntegerSubtractOrder {
                    difference,
                    positive,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerSubtractOrder));
                    work.push(CloneWork::VisitNode(positive));
                    work.push(CloneWork::VisitNode(difference));
                }
                ProofRule::IntegerAddOrder { sum, positive } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerAddOrder));
                    work.push(CloneWork::VisitNode(positive));
                    work.push(CloneWork::VisitNode(sum));
                }
                ProofRule::IntegerSubtractAntitone {
                    smaller,
                    larger,
                    order,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerSubtractAntitone));
                    work.push(CloneWork::VisitNode(order));
                    work.push(CloneWork::VisitNode(larger));
                    work.push(CloneWork::VisitNode(smaller));
                }
                ProofRule::IntegerLessOrEqualTransitivity {
                    left_less_or_equal_middle,
                    middle_less_or_equal_right,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerLessOrEqualTransitivity));
                    work.push(CloneWork::VisitNode(middle_less_or_equal_right));
                    work.push(CloneWork::VisitNode(left_less_or_equal_middle));
                }
                ProofRule::IntegerStrictOrderTransitivity {
                    left_to_middle,
                    middle_to_right,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerStrictOrderTransitivity));
                    work.push(CloneWork::VisitNode(middle_to_right));
                    work.push(CloneWork::VisitNode(left_to_middle));
                }
                ProofRule::IntegerOrderSubstitution {
                    relation,
                    equality,
                    endpoint,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerOrderSubstitution {
                        endpoint: *endpoint,
                    }));
                    work.push(CloneWork::VisitNode(equality));
                    work.push(CloneWork::VisitNode(relation));
                }
                ProofRule::IntegerAffineBound {
                    root_bound,
                    witness,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerAffineBound {
                        witness: witness.clone(),
                    }));
                    work.push(CloneWork::VisitNode(root_bound));
                }
                ProofRule::IntegerExactAddDefinitionBound {
                    left_bound,
                    right_bound,
                    definition_axiom,
                } => {
                    work.push(CloneWork::Build(
                        CloneFrame::IntegerExactAddDefinitionBound {
                            definition_axiom: *definition_axiom,
                        },
                    ));
                    work.push(CloneWork::VisitNode(right_bound));
                    work.push(CloneWork::VisitNode(left_bound));
                }
                ProofRule::IntegerExactSubtractDefinitionBound {
                    left_bound,
                    right_bound,
                    definition_axiom,
                } => {
                    work.push(CloneWork::Build(
                        CloneFrame::IntegerExactSubtractDefinitionBound {
                            definition_axiom: *definition_axiom,
                        },
                    ));
                    work.push(CloneWork::VisitNode(right_bound));
                    work.push(CloneWork::VisitNode(left_bound));
                }
                ProofRule::IntegerCastBound {
                    root_bound,
                    witness,
                } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerCastBound {
                        witness: witness.clone(),
                    }));
                    work.push(CloneWork::VisitNode(root_bound));
                }
                ProofRule::IntegerPowerOfTwoOrder { order } => {
                    work.push(CloneWork::Build(CloneFrame::IntegerPowerOfTwoOrder));
                    work.push(CloneWork::VisitNode(order));
                }
                ProofRule::IeeeFloatOrderChain(nodes) => {
                    work.push(CloneWork::Build(CloneFrame::IeeeFloatOrderChain {
                        count: nodes.len(),
                    }));
                    for node in nodes.iter().rev() {
                        work.push(CloneWork::VisitNode(node));
                    }
                }
                ProofRule::FloatMeaningNormalization(nodes) => {
                    work.push(CloneWork::Build(CloneFrame::FloatMeaningNormalization {
                        count: nodes.len(),
                    }));
                    for node in nodes.iter().rev() {
                        work.push(CloneWork::VisitNode(node));
                    }
                }
            },
            CloneWork::Build(frame) => match frame {
                CloneFrame::WrapNode(conclusion) => {
                    let rule = built_rules.pop().expect("cloned rule for proof node");
                    built_nodes.push(ProofNode { conclusion, rule });
                }
                CloneFrame::FloatIntegerConversion { has_computed } => {
                    let computed = has_computed
                        .then(|| Box::new(built_nodes.pop().expect("cloned computed premise")));
                    let premise = Box::new(built_nodes.pop().expect("cloned conversion premise"));
                    built_rules.push(ProofRule::FloatIntegerConversion { premise, computed });
                }
                CloneFrame::PredicateDenotation => {
                    let premise = Box::new(built_nodes.pop().expect("cloned premise"));
                    built_rules.push(ProofRule::PredicateDenotation { premise });
                }
                CloneFrame::ConjunctionIntroduction { count } => {
                    let start = built_nodes.len() - count;
                    built_rules.push(ProofRule::ConjunctionIntroduction(
                        built_nodes.drain(start..).collect(),
                    ));
                }
                CloneFrame::DisjunctionIntroduction { index } => {
                    let disjunct = Box::new(built_nodes.pop().expect("cloned disjunct"));
                    built_rules.push(ProofRule::DisjunctionIntroduction { disjunct, index });
                }
                CloneFrame::DisjunctionElimination { branch_count } => {
                    let start = built_nodes.len() - branch_count;
                    let branches = built_nodes.drain(start..).collect();
                    let disjunction = Box::new(built_nodes.pop().expect("cloned disjunction"));
                    built_rules.push(ProofRule::DisjunctionElimination {
                        disjunction,
                        branches,
                    });
                }
                CloneFrame::ImplicationIntroduction => {
                    let body = Box::new(built_nodes.pop().expect("cloned implication body"));
                    built_rules.push(ProofRule::ImplicationIntroduction { body });
                }
                CloneFrame::ImplicationElimination => {
                    let premise = Box::new(built_nodes.pop().expect("cloned premise"));
                    let implication = Box::new(built_nodes.pop().expect("cloned implication"));
                    built_rules.push(ProofRule::ImplicationElimination {
                        implication,
                        premise,
                    });
                }
                CloneFrame::EqualityTransitivity => {
                    let middle_equals_right = Box::new(built_nodes.pop().expect("cloned right"));
                    let left_equals_middle = Box::new(built_nodes.pop().expect("cloned left"));
                    built_rules.push(ProofRule::EqualityTransitivity {
                        left_equals_middle,
                        middle_equals_right,
                    });
                }
                CloneFrame::EqualitySymmetry => {
                    let equality = Box::new(built_nodes.pop().expect("cloned equality"));
                    built_rules.push(ProofRule::EqualitySymmetry { equality });
                }
                CloneFrame::IntegerOrderWeakening => {
                    let relation = Box::new(built_nodes.pop().expect("cloned relation"));
                    built_rules.push(ProofRule::IntegerOrderWeakening { relation });
                }
                CloneFrame::IntegerOrderDiscreteness => {
                    let relation = Box::new(built_nodes.pop().expect("cloned relation"));
                    built_rules.push(ProofRule::IntegerOrderDiscreteness { relation });
                }
                CloneFrame::IntegerMathOrderTranslation { addend } => {
                    let relation = Box::new(built_nodes.pop().expect("cloned relation"));
                    built_rules.push(ProofRule::IntegerMathOrderTranslation { relation, addend });
                }
                CloneFrame::IntegerMultiplyOrder => {
                    let relation = Box::new(built_nodes.pop().expect("cloned relation"));
                    let nonnegative = Box::new(built_nodes.pop().expect("cloned nonnegative"));
                    built_rules.push(ProofRule::IntegerMultiplyOrder {
                        nonnegative,
                        relation,
                    });
                }
                CloneFrame::IntegerOrderAntisymmetry => {
                    let backward = Box::new(built_nodes.pop().expect("cloned backward"));
                    let forward = Box::new(built_nodes.pop().expect("cloned forward"));
                    built_rules.push(ProofRule::IntegerOrderAntisymmetry { forward, backward });
                }
                CloneFrame::IntegerSubtractOrder => {
                    let positive = Box::new(built_nodes.pop().expect("cloned positive"));
                    let difference = Box::new(built_nodes.pop().expect("cloned difference"));
                    built_rules.push(ProofRule::IntegerSubtractOrder {
                        difference,
                        positive,
                    });
                }
                CloneFrame::IntegerAddOrder => {
                    let positive = Box::new(built_nodes.pop().expect("cloned positive"));
                    let sum = Box::new(built_nodes.pop().expect("cloned sum"));
                    built_rules.push(ProofRule::IntegerAddOrder { sum, positive });
                }
                CloneFrame::IntegerSubtractAntitone => {
                    let order = Box::new(built_nodes.pop().expect("cloned order"));
                    let larger = Box::new(built_nodes.pop().expect("cloned larger"));
                    let smaller = Box::new(built_nodes.pop().expect("cloned smaller"));
                    built_rules.push(ProofRule::IntegerSubtractAntitone {
                        smaller,
                        larger,
                        order,
                    });
                }
                CloneFrame::IntegerLessOrEqualTransitivity => {
                    let middle_less_or_equal_right =
                        Box::new(built_nodes.pop().expect("cloned right"));
                    let left_less_or_equal_middle =
                        Box::new(built_nodes.pop().expect("cloned left"));
                    built_rules.push(ProofRule::IntegerLessOrEqualTransitivity {
                        left_less_or_equal_middle,
                        middle_less_or_equal_right,
                    });
                }
                CloneFrame::IntegerStrictOrderTransitivity => {
                    let middle_to_right = Box::new(built_nodes.pop().expect("cloned right"));
                    let left_to_middle = Box::new(built_nodes.pop().expect("cloned left"));
                    built_rules.push(ProofRule::IntegerStrictOrderTransitivity {
                        left_to_middle,
                        middle_to_right,
                    });
                }
                CloneFrame::IntegerOrderSubstitution { endpoint } => {
                    let equality = Box::new(built_nodes.pop().expect("cloned equality"));
                    let relation = Box::new(built_nodes.pop().expect("cloned relation"));
                    built_rules.push(ProofRule::IntegerOrderSubstitution {
                        relation,
                        equality,
                        endpoint,
                    });
                }
                CloneFrame::IntegerAffineBound { witness } => {
                    let root_bound = Box::new(built_nodes.pop().expect("cloned root bound"));
                    built_rules.push(ProofRule::IntegerAffineBound {
                        root_bound,
                        witness,
                    });
                }
                CloneFrame::IntegerExactAddDefinitionBound { definition_axiom } => {
                    let right_bound = Box::new(built_nodes.pop().expect("cloned right bound"));
                    let left_bound = Box::new(built_nodes.pop().expect("cloned left bound"));
                    built_rules.push(ProofRule::IntegerExactAddDefinitionBound {
                        left_bound,
                        right_bound,
                        definition_axiom,
                    });
                }
                CloneFrame::IntegerExactSubtractDefinitionBound { definition_axiom } => {
                    let right_bound = Box::new(built_nodes.pop().expect("cloned right bound"));
                    let left_bound = Box::new(built_nodes.pop().expect("cloned left bound"));
                    built_rules.push(ProofRule::IntegerExactSubtractDefinitionBound {
                        left_bound,
                        right_bound,
                        definition_axiom,
                    });
                }
                CloneFrame::IntegerCastBound { witness } => {
                    let root_bound = Box::new(built_nodes.pop().expect("cloned root bound"));
                    built_rules.push(ProofRule::IntegerCastBound {
                        root_bound,
                        witness,
                    });
                }
                CloneFrame::IntegerPowerOfTwoOrder => {
                    let order = Box::new(built_nodes.pop().expect("cloned order"));
                    built_rules.push(ProofRule::IntegerPowerOfTwoOrder { order });
                }
                CloneFrame::IeeeFloatOrderChain { count } => {
                    let start = built_nodes.len() - count;
                    built_rules.push(ProofRule::IeeeFloatOrderChain(
                        built_nodes.drain(start..).collect(),
                    ));
                }
                CloneFrame::FloatMeaningNormalization { count } => {
                    let start = built_nodes.len() - count;
                    built_rules.push(ProofRule::FloatMeaningNormalization(
                        built_nodes.drain(start..).collect(),
                    ));
                }
            },
        }
    }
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
    fn deep_boxed_proof_node_clones_compares_and_drops_on_one_mib_stack() {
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
                        relation: Box::new(left),
                    },
                };
                right = ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::IntegerOrderWeakening {
                        relation: Box::new(right),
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
}
