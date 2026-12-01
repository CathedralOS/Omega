/*
    Iterative `Clone`, `PartialEq`, `Eq`, and `Drop` for `ProofNode` and
    `ProofRule`.

    Bounded proof certificates can nest tens of thousands of rules deep.
    Deriving `Clone`, `PartialEq`, or relying on Rust's recursive default
    destructor consumes one call-stack frame per level and overflows ordinary
    1 MiB thread stacks (`PIPELINE-ARCHITECTURE-ENFORCEMENT`). Moving those
    operations onto explicit heap stacks keeps proof-tree handling bounded by
    available memory instead of thread stack size.
*/

use std::collections::HashSet;
use std::sync::Arc;

use super::{ProofNode, ProofRule};

impl ProofRule {
    fn is_leaf(&self) -> bool {
        matches!(
            self,
            Self::IntegerFloatExact
                | Self::StructuralCaseExhaustion
                | Self::Primitive(_)
                | Self::SemanticAxiom { .. }
                | Self::Assumption { .. }
                | Self::IntegerCorrelatedForbiddenRoots { .. }
        )
    }
}

fn push_box_rule(child: &mut ProofNode, stack: &mut Vec<ProofRule>) {
    if !child.rule.is_leaf() {
        stack.push(std::mem::replace(
            &mut child.rule,
            ProofRule::IntegerFloatExact,
        ));
    }
}

fn push_vec_rules(children: &mut Vec<ProofNode>, stack: &mut Vec<ProofRule>) {
    for child in children.drain(..) {
        let ProofNode {
            conclusion: _,
            rule,
        } = child;
        if !rule.is_leaf() {
            stack.push(rule);
        }
    }
}

fn push_arc_rule(child: &mut Arc<ProofNode>, stack: &mut Vec<ProofRule>) {
    if let Some(node) = Arc::get_mut(child) {
        push_box_rule(node, stack);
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
            push_box_rule(premise, stack);
            if let Some(computed) = computed {
                push_box_rule(computed, stack);
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            // Drain `equalities` before checking `premise` so if both hold the
            // same `Arc<ProofNode>`, `premise` sees the final strong count of 1.
            for mut equality in equalities.drain(..) {
                push_arc_rule(&mut equality, stack);
            }
            push_arc_rule(premise, stack);
        }
        ProofRule::ConjunctionElimination { conjunction, .. } => {
            push_arc_rule(conjunction, stack);
        }
        ProofRule::PredicateDenotation { premise } => push_box_rule(premise, stack),
        ProofRule::ConjunctionIntroduction(children)
        | ProofRule::IeeeFloatOrderChain(children)
        | ProofRule::FloatMeaningNormalization(children) => push_vec_rules(children, stack),
        ProofRule::DisjunctionIntroduction { disjunct, .. } => push_box_rule(disjunct, stack),
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            push_box_rule(disjunction, stack);
            push_vec_rules(branches, stack);
        }
        ProofRule::ImplicationIntroduction { body } => push_box_rule(body, stack),
        ProofRule::ImplicationElimination {
            implication,
            premise,
        } => {
            push_box_rule(implication, stack);
            push_box_rule(premise, stack);
        }
        ProofRule::EqualityTransitivity {
            left_equals_middle,
            middle_equals_right,
        } => {
            push_box_rule(left_equals_middle, stack);
            push_box_rule(middle_equals_right, stack);
        }
        ProofRule::EqualitySymmetry { equality } => push_box_rule(equality, stack),
        ProofRule::IntegerOrderWeakening { relation }
        | ProofRule::IntegerOrderDiscreteness { relation }
        | ProofRule::IntegerMathOrderTranslation { relation, .. } => {
            push_box_rule(relation, stack);
        }
        ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
            push_box_rule(forward, stack);
            push_box_rule(backward, stack);
        }
        ProofRule::IntegerSubtractOrder {
            difference,
            positive,
        } => {
            push_box_rule(difference, stack);
            push_box_rule(positive, stack);
        }
        ProofRule::IntegerAddOrder { sum, positive } => {
            push_box_rule(sum, stack);
            push_box_rule(positive, stack);
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            push_box_rule(smaller, stack);
            push_box_rule(larger, stack);
            push_box_rule(order, stack);
        }
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle,
            middle_less_or_equal_right,
        } => {
            push_box_rule(left_less_or_equal_middle, stack);
            push_box_rule(middle_less_or_equal_right, stack);
        }
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle,
            middle_to_right,
        } => {
            push_box_rule(left_to_middle, stack);
            push_box_rule(middle_to_right, stack);
        }
        ProofRule::IntegerOrderSubstitution {
            relation, equality, ..
        } => {
            push_box_rule(relation, stack);
            push_box_rule(equality, stack);
        }
        ProofRule::IntegerAffineBound { root_bound, .. }
        | ProofRule::IntegerCastBound { root_bound, .. } => push_box_rule(root_bound, stack),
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
            push_box_rule(left_bound, stack);
            push_box_rule(right_bound, stack);
        }
        ProofRule::IntegerPowerOfTwoOrder { order } => push_box_rule(order, stack),
    }
}

impl Drop for ProofRule {
    fn drop(&mut self) {
        if self.is_leaf() {
            return;
        }
        let mut stack = Vec::new();
        drain_rule_children(self, &mut stack);
        while let Some(mut rule) = stack.pop() {
            drain_rule_children(&mut rule, &mut stack);
        }
    }
}

fn schedule_clone_children<'a>(
    node: &'a ProofNode,
    pending: &mut Vec<(&'a ProofNode, bool)>,
) -> Option<&'a ProofNode> {
    match &node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::ValueEqualityTransport { .. }
        | ProofRule::Primitive(_)
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::Assumption { .. }
        | ProofRule::ConjunctionElimination { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => None,
        ProofRule::FloatIntegerConversion { premise, computed } => {
            pending.push((node, true));
            if let Some(computed) = computed {
                pending.push((premise, false));
                Some(computed)
            } else {
                Some(premise)
            }
        }
        ProofRule::PredicateDenotation { premise } => {
            pending.push((node, true));
            Some(premise)
        }
        ProofRule::ConjunctionIntroduction(children)
        | ProofRule::IeeeFloatOrderChain(children)
        | ProofRule::FloatMeaningNormalization(children) => {
            let (last, rest) = children.split_last()?;
            pending.push((node, true));
            pending.extend(rest.iter().map(|child| (child, false)));
            Some(last)
        }
        ProofRule::DisjunctionIntroduction { disjunct, .. } => {
            pending.push((node, true));
            Some(disjunct)
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            pending.push((node, true));
            if let Some((last, rest)) = branches.split_last() {
                pending.push((disjunction, false));
                pending.extend(rest.iter().map(|branch| (branch, false)));
                Some(last)
            } else {
                Some(disjunction)
            }
        }
        ProofRule::ImplicationIntroduction { body } => {
            pending.push((node, true));
            Some(body)
        }
        ProofRule::ImplicationElimination {
            implication,
            premise,
        } => {
            pending.push((node, true));
            pending.push((implication, false));
            Some(premise)
        }
        ProofRule::EqualityTransitivity {
            left_equals_middle,
            middle_equals_right,
        } => {
            pending.push((node, true));
            pending.push((left_equals_middle, false));
            Some(middle_equals_right)
        }
        ProofRule::EqualitySymmetry { equality } => {
            pending.push((node, true));
            Some(equality)
        }
        ProofRule::IntegerOrderWeakening { relation }
        | ProofRule::IntegerOrderDiscreteness { relation }
        | ProofRule::IntegerMathOrderTranslation { relation, .. } => {
            pending.push((node, true));
            Some(relation)
        }
        ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
            pending.push((node, true));
            pending.push((forward, false));
            Some(backward)
        }
        ProofRule::IntegerSubtractOrder {
            difference,
            positive,
        } => {
            pending.push((node, true));
            pending.push((difference, false));
            Some(positive)
        }
        ProofRule::IntegerAddOrder { sum, positive } => {
            pending.push((node, true));
            pending.push((sum, false));
            Some(positive)
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            pending.push((node, true));
            pending.push((smaller, false));
            pending.push((larger, false));
            Some(order)
        }
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle,
            middle_less_or_equal_right,
        } => {
            pending.push((node, true));
            pending.push((left_less_or_equal_middle, false));
            Some(middle_less_or_equal_right)
        }
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle,
            middle_to_right,
        } => {
            pending.push((node, true));
            pending.push((left_to_middle, false));
            Some(middle_to_right)
        }
        ProofRule::IntegerOrderSubstitution {
            relation, equality, ..
        } => {
            pending.push((node, true));
            pending.push((relation, false));
            Some(equality)
        }
        ProofRule::IntegerAffineBound { root_bound, .. }
        | ProofRule::IntegerCastBound { root_bound, .. } => {
            pending.push((node, true));
            Some(root_bound)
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
            pending.push((node, true));
            pending.push((left_bound, false));
            Some(right_bound)
        }
        ProofRule::IntegerPowerOfTwoOrder { order } => {
            pending.push((node, true));
            Some(order)
        }
    }
}

fn pop_cloned_vec(copies: &mut Vec<ProofNode>, count: usize) -> Vec<ProofNode> {
    let mut cloned = Vec::with_capacity(count);
    for _ in 0..count {
        cloned.push(copies.pop().expect("cloned proof child"));
    }
    cloned
}

fn build_cloned_rule(rule: &ProofRule, copies: &mut Vec<ProofNode>) -> ProofRule {
    match rule {
        ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
        ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
        ProofRule::FloatIntegerConversion { computed, .. } => {
            let premise = Box::new(copies.pop().expect("cloned premise"));
            let computed = computed
                .as_ref()
                .map(|_| Box::new(copies.pop().expect("cloned computed")));
            ProofRule::FloatIntegerConversion { premise, computed }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => ProofRule::ValueEqualityTransport {
            premise: Arc::clone(premise),
            equalities: equalities.iter().map(Arc::clone).collect(),
        },
        ProofRule::PredicateDenotation { .. } => ProofRule::PredicateDenotation {
            premise: Box::new(copies.pop().expect("cloned premise")),
        },
        ProofRule::Primitive(judgment) => ProofRule::Primitive(*judgment),
        ProofRule::SemanticAxiom { index } => ProofRule::SemanticAxiom { index: *index },
        ProofRule::Assumption { index } => ProofRule::Assumption { index: *index },
        ProofRule::ConjunctionIntroduction(children) => {
            ProofRule::ConjunctionIntroduction(pop_cloned_vec(copies, children.len()))
        }
        ProofRule::ConjunctionElimination {
            conjunction,
            conjunct,
        } => ProofRule::ConjunctionElimination {
            conjunction: Arc::clone(conjunction),
            conjunct: *conjunct,
        },
        ProofRule::DisjunctionIntroduction { index, .. } => ProofRule::DisjunctionIntroduction {
            disjunct: Box::new(copies.pop().expect("cloned disjunct")),
            index: *index,
        },
        ProofRule::DisjunctionElimination { branches, .. } => {
            let disjunction = Box::new(copies.pop().expect("cloned disjunction"));
            let branches = pop_cloned_vec(copies, branches.len());
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            }
        }
        ProofRule::ImplicationIntroduction { .. } => ProofRule::ImplicationIntroduction {
            body: Box::new(copies.pop().expect("cloned body")),
        },
        ProofRule::ImplicationElimination { .. } => {
            let implication = Box::new(copies.pop().expect("cloned implication"));
            let premise = Box::new(copies.pop().expect("cloned premise"));
            ProofRule::ImplicationElimination {
                implication,
                premise,
            }
        }
        ProofRule::EqualityTransitivity { .. } => {
            let left_equals_middle = Box::new(copies.pop().expect("cloned left_equals_middle"));
            let middle_equals_right = Box::new(copies.pop().expect("cloned middle_equals_right"));
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            }
        }
        ProofRule::EqualitySymmetry { .. } => ProofRule::EqualitySymmetry {
            equality: Box::new(copies.pop().expect("cloned equality")),
        },
        ProofRule::IntegerOrderWeakening { .. } => ProofRule::IntegerOrderWeakening {
            relation: Box::new(copies.pop().expect("cloned relation")),
        },
        ProofRule::IntegerOrderDiscreteness { .. } => ProofRule::IntegerOrderDiscreteness {
            relation: Box::new(copies.pop().expect("cloned relation")),
        },
        ProofRule::IntegerMathOrderTranslation { addend, .. } => {
            ProofRule::IntegerMathOrderTranslation {
                relation: Box::new(copies.pop().expect("cloned relation")),
                addend: addend.clone(),
            }
        }
        ProofRule::IntegerOrderAntisymmetry { .. } => {
            let forward = Box::new(copies.pop().expect("cloned forward"));
            let backward = Box::new(copies.pop().expect("cloned backward"));
            ProofRule::IntegerOrderAntisymmetry { forward, backward }
        }
        ProofRule::IntegerSubtractOrder { .. } => {
            let difference = Box::new(copies.pop().expect("cloned difference"));
            let positive = Box::new(copies.pop().expect("cloned positive"));
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            }
        }
        ProofRule::IntegerAddOrder { .. } => {
            let sum = Box::new(copies.pop().expect("cloned sum"));
            let positive = Box::new(copies.pop().expect("cloned positive"));
            ProofRule::IntegerAddOrder { sum, positive }
        }
        ProofRule::IntegerSubtractAntitone { .. } => {
            let smaller = Box::new(copies.pop().expect("cloned smaller"));
            let larger = Box::new(copies.pop().expect("cloned larger"));
            let order = Box::new(copies.pop().expect("cloned order"));
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            }
        }
        ProofRule::IntegerLessOrEqualTransitivity { .. } => {
            let left_less_or_equal_middle =
                Box::new(copies.pop().expect("cloned left_less_or_equal_middle"));
            let middle_less_or_equal_right =
                Box::new(copies.pop().expect("cloned middle_less_or_equal_right"));
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            }
        }
        ProofRule::IntegerStrictOrderTransitivity { .. } => {
            let left_to_middle = Box::new(copies.pop().expect("cloned left_to_middle"));
            let middle_to_right = Box::new(copies.pop().expect("cloned middle_to_right"));
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            }
        }
        ProofRule::IntegerOrderSubstitution { endpoint, .. } => {
            let relation = Box::new(copies.pop().expect("cloned relation"));
            let equality = Box::new(copies.pop().expect("cloned equality"));
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint: *endpoint,
            }
        }
        ProofRule::IntegerAffineBound { witness, .. } => ProofRule::IntegerAffineBound {
            root_bound: Box::new(copies.pop().expect("cloned root_bound")),
            witness: witness.clone(),
        },
        ProofRule::IntegerExactAddDefinitionBound {
            definition_axiom, ..
        } => {
            let left_bound = Box::new(copies.pop().expect("cloned left_bound"));
            let right_bound = Box::new(copies.pop().expect("cloned right_bound"));
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom: *definition_axiom,
            }
        }
        ProofRule::IntegerExactSubtractDefinitionBound {
            definition_axiom, ..
        } => {
            let left_bound = Box::new(copies.pop().expect("cloned left_bound"));
            let right_bound = Box::new(copies.pop().expect("cloned right_bound"));
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom: *definition_axiom,
            }
        }
        ProofRule::IntegerCastBound { witness, .. } => ProofRule::IntegerCastBound {
            root_bound: Box::new(copies.pop().expect("cloned root_bound")),
            witness: witness.clone(),
        },
        ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
            ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: witness.clone(),
            }
        }
        ProofRule::IntegerPowerOfTwoOrder { .. } => ProofRule::IntegerPowerOfTwoOrder {
            order: Box::new(copies.pop().expect("cloned order")),
        },
        ProofRule::IeeeFloatOrderChain(children) => {
            ProofRule::IeeeFloatOrderChain(pop_cloned_vec(copies, children.len()))
        }
        ProofRule::FloatMeaningNormalization(children) => {
            ProofRule::FloatMeaningNormalization(pop_cloned_vec(copies, children.len()))
        }
    }
}

impl Clone for ProofNode {
    fn clone(&self) -> Self {
        let mut pending = Vec::new();
        let mut copies = Vec::new();
        let mut next = (self, false);
        loop {
            let (node, visited) = next;
            if !visited && let Some(child) = schedule_clone_children(node, &mut pending) {
                next = (child, false);
                continue;
            }
            let copy = ProofNode {
                conclusion: node.conclusion.clone(),
                rule: build_cloned_rule(&node.rule, &mut copies),
            };
            let Some(following) = pending.pop() else {
                debug_assert!(copies.is_empty());
                return copy;
            };
            copies.push(copy);
            next = following;
        }
    }
}

impl Clone for ProofRule {
    fn clone(&self) -> Self {
        // Each direct child uses the iterative `ProofNode::clone`, so stack
        // depth stays O(1).
        match self {
            Self::IntegerFloatExact => Self::IntegerFloatExact,
            Self::StructuralCaseExhaustion => Self::StructuralCaseExhaustion,
            Self::FloatIntegerConversion { premise, computed } => Self::FloatIntegerConversion {
                premise: Box::new((**premise).clone()),
                computed: computed.as_ref().map(|node| Box::new((**node).clone())),
            },
            Self::ValueEqualityTransport {
                premise,
                equalities,
            } => Self::ValueEqualityTransport {
                premise: Arc::clone(premise),
                equalities: equalities.iter().map(Arc::clone).collect(),
            },
            Self::PredicateDenotation { premise } => Self::PredicateDenotation {
                premise: Box::new((**premise).clone()),
            },
            Self::Primitive(judgment) => Self::Primitive(*judgment),
            Self::SemanticAxiom { index } => Self::SemanticAxiom { index: *index },
            Self::Assumption { index } => Self::Assumption { index: *index },
            Self::ConjunctionIntroduction(children) => {
                Self::ConjunctionIntroduction(children.iter().map(ProofNode::clone).collect())
            }
            Self::ConjunctionElimination {
                conjunction,
                conjunct,
            } => Self::ConjunctionElimination {
                conjunction: Arc::clone(conjunction),
                conjunct: *conjunct,
            },
            Self::DisjunctionIntroduction { disjunct, index } => Self::DisjunctionIntroduction {
                disjunct: Box::new((**disjunct).clone()),
                index: *index,
            },
            Self::DisjunctionElimination {
                disjunction,
                branches,
            } => Self::DisjunctionElimination {
                disjunction: Box::new((**disjunction).clone()),
                branches: branches.iter().map(ProofNode::clone).collect(),
            },
            Self::ImplicationIntroduction { body } => Self::ImplicationIntroduction {
                body: Box::new((**body).clone()),
            },
            Self::ImplicationElimination {
                implication,
                premise,
            } => Self::ImplicationElimination {
                implication: Box::new((**implication).clone()),
                premise: Box::new((**premise).clone()),
            },
            Self::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => Self::EqualityTransitivity {
                left_equals_middle: Box::new((**left_equals_middle).clone()),
                middle_equals_right: Box::new((**middle_equals_right).clone()),
            },
            Self::EqualitySymmetry { equality } => Self::EqualitySymmetry {
                equality: Box::new((**equality).clone()),
            },
            Self::IntegerOrderWeakening { relation } => Self::IntegerOrderWeakening {
                relation: Box::new((**relation).clone()),
            },
            Self::IntegerOrderDiscreteness { relation } => Self::IntegerOrderDiscreteness {
                relation: Box::new((**relation).clone()),
            },
            Self::IntegerMathOrderTranslation { relation, addend } => {
                Self::IntegerMathOrderTranslation {
                    relation: Box::new((**relation).clone()),
                    addend: addend.clone(),
                }
            }
            Self::IntegerOrderAntisymmetry { forward, backward } => {
                Self::IntegerOrderAntisymmetry {
                    forward: Box::new((**forward).clone()),
                    backward: Box::new((**backward).clone()),
                }
            }
            Self::IntegerSubtractOrder {
                difference,
                positive,
            } => Self::IntegerSubtractOrder {
                difference: Box::new((**difference).clone()),
                positive: Box::new((**positive).clone()),
            },
            Self::IntegerAddOrder { sum, positive } => Self::IntegerAddOrder {
                sum: Box::new((**sum).clone()),
                positive: Box::new((**positive).clone()),
            },
            Self::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => Self::IntegerSubtractAntitone {
                smaller: Box::new((**smaller).clone()),
                larger: Box::new((**larger).clone()),
                order: Box::new((**order).clone()),
            },
            Self::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => Self::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Box::new((**left_less_or_equal_middle).clone()),
                middle_less_or_equal_right: Box::new((**middle_less_or_equal_right).clone()),
            },
            Self::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => Self::IntegerStrictOrderTransitivity {
                left_to_middle: Box::new((**left_to_middle).clone()),
                middle_to_right: Box::new((**middle_to_right).clone()),
            },
            Self::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => Self::IntegerOrderSubstitution {
                relation: Box::new((**relation).clone()),
                equality: Box::new((**equality).clone()),
                endpoint: *endpoint,
            },
            Self::IntegerAffineBound {
                root_bound,
                witness,
            } => Self::IntegerAffineBound {
                root_bound: Box::new((**root_bound).clone()),
                witness: witness.clone(),
            },
            Self::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => Self::IntegerExactAddDefinitionBound {
                left_bound: Box::new((**left_bound).clone()),
                right_bound: Box::new((**right_bound).clone()),
                definition_axiom: *definition_axiom,
            },
            Self::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => Self::IntegerExactSubtractDefinitionBound {
                left_bound: Box::new((**left_bound).clone()),
                right_bound: Box::new((**right_bound).clone()),
                definition_axiom: *definition_axiom,
            },
            Self::IntegerCastBound {
                root_bound,
                witness,
            } => Self::IntegerCastBound {
                root_bound: Box::new((**root_bound).clone()),
                witness: witness.clone(),
            },
            Self::IntegerCorrelatedForbiddenRoots { witness } => {
                Self::IntegerCorrelatedForbiddenRoots {
                    witness: witness.clone(),
                }
            }
            Self::IntegerPowerOfTwoOrder { order } => Self::IntegerPowerOfTwoOrder {
                order: Box::new((**order).clone()),
            },
            Self::IeeeFloatOrderChain(children) => {
                Self::IeeeFloatOrderChain(children.iter().map(ProofNode::clone).collect())
            }
            Self::FloatMeaningNormalization(children) => {
                Self::FloatMeaningNormalization(children.iter().map(ProofNode::clone).collect())
            }
        }
    }
}

fn push_arc_pair<'a>(
    left: &'a Arc<ProofNode>,
    right: &'a Arc<ProofNode>,
    stack: &mut Vec<(&'a ProofNode, &'a ProofNode)>,
    seen_arcs: &mut Option<HashSet<(usize, usize)>>,
) {
    if Arc::ptr_eq(left, right) {
        return;
    }
    let key = (Arc::as_ptr(left) as usize, Arc::as_ptr(right) as usize);
    if seen_arcs.get_or_insert_with(HashSet::new).insert(key) {
        stack.push((left.as_ref(), right.as_ref()));
    }
}

fn eq_rule_step<'a>(
    left: &'a ProofRule,
    right: &'a ProofRule,
    stack: &mut Vec<(&'a ProofNode, &'a ProofNode)>,
    seen_arcs: &mut Option<HashSet<(usize, usize)>>,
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
                (Some(a), Some(b)) => stack.push((a, b)),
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
            for (a, b) in left_equalities.iter().zip(right_equalities.iter()).rev() {
                push_arc_pair(a, b, stack, seen_arcs);
            }
            push_arc_pair(left_premise, right_premise, stack, seen_arcs);
            true
        }
        (
            ProofRule::PredicateDenotation {
                premise: left_premise,
            },
            ProofRule::PredicateDenotation {
                premise: right_premise,
            },
        ) => {
            stack.push((left_premise, right_premise));
            true
        }
        (ProofRule::Primitive(a), ProofRule::Primitive(b)) => a == b,
        (ProofRule::SemanticAxiom { index: a }, ProofRule::SemanticAxiom { index: b })
        | (ProofRule::Assumption { index: a }, ProofRule::Assumption { index: b }) => a == b,
        (ProofRule::ConjunctionIntroduction(a), ProofRule::ConjunctionIntroduction(b))
        | (ProofRule::IeeeFloatOrderChain(a), ProofRule::IeeeFloatOrderChain(b))
        | (ProofRule::FloatMeaningNormalization(a), ProofRule::FloatMeaningNormalization(b)) => {
            if a.len() != b.len() {
                return false;
            }
            stack.extend(a.iter().zip(b.iter()).rev());
            true
        }
        (
            ProofRule::ConjunctionElimination {
                conjunction: left_conjunction,
                conjunct: left_conjunct,
            },
            ProofRule::ConjunctionElimination {
                conjunction: right_conjunction,
                conjunct: right_conjunct,
            },
        ) => {
            if left_conjunct != right_conjunct {
                return false;
            }
            push_arc_pair(left_conjunction, right_conjunction, stack, seen_arcs);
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
                disjunction: left_disjunction,
                branches: left_branches,
            },
            ProofRule::DisjunctionElimination {
                disjunction: right_disjunction,
                branches: right_branches,
            },
        ) => {
            if left_branches.len() != right_branches.len() {
                return false;
            }
            stack.extend(left_branches.iter().zip(right_branches.iter()).rev());
            stack.push((left_disjunction, right_disjunction));
            true
        }
        (
            ProofRule::ImplicationIntroduction { body: a },
            ProofRule::ImplicationIntroduction { body: b },
        ) => {
            stack.push((a, b));
            true
        }
        (
            ProofRule::ImplicationElimination {
                implication: left_implication,
                premise: left_premise,
            },
            ProofRule::ImplicationElimination {
                implication: right_implication,
                premise: right_premise,
            },
        ) => {
            stack.push((left_premise, right_premise));
            stack.push((left_implication, right_implication));
            true
        }
        (
            ProofRule::EqualityTransitivity {
                left_equals_middle: a1,
                middle_equals_right: a2,
            },
            ProofRule::EqualityTransitivity {
                left_equals_middle: b1,
                middle_equals_right: b2,
            },
        ) => {
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::EqualitySymmetry { equality: a },
            ProofRule::EqualitySymmetry { equality: b },
        ) => {
            stack.push((a, b));
            true
        }
        (
            ProofRule::IntegerOrderWeakening { relation: a },
            ProofRule::IntegerOrderWeakening { relation: b },
        )
        | (
            ProofRule::IntegerOrderDiscreteness { relation: a },
            ProofRule::IntegerOrderDiscreteness { relation: b },
        ) => {
            stack.push((a, b));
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
            ProofRule::IntegerOrderAntisymmetry {
                forward: a1,
                backward: a2,
            },
            ProofRule::IntegerOrderAntisymmetry {
                forward: b1,
                backward: b2,
            },
        ) => {
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerSubtractOrder {
                difference: a1,
                positive: a2,
            },
            ProofRule::IntegerSubtractOrder {
                difference: b1,
                positive: b2,
            },
        ) => {
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerAddOrder {
                sum: a1,
                positive: a2,
            },
            ProofRule::IntegerAddOrder {
                sum: b1,
                positive: b2,
            },
        ) => {
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerSubtractAntitone {
                smaller: a1,
                larger: a2,
                order: a3,
            },
            ProofRule::IntegerSubtractAntitone {
                smaller: b1,
                larger: b2,
                order: b3,
            },
        ) => {
            stack.push((a3, b3));
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: a1,
                middle_less_or_equal_right: a2,
            },
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: b1,
                middle_less_or_equal_right: b2,
            },
        ) => {
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: a1,
                middle_to_right: a2,
            },
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: b1,
                middle_to_right: b2,
            },
        ) => {
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerOrderSubstitution {
                relation: a1,
                equality: a2,
                endpoint: left_endpoint,
            },
            ProofRule::IntegerOrderSubstitution {
                relation: b1,
                equality: b2,
                endpoint: right_endpoint,
            },
        ) => {
            if left_endpoint != right_endpoint {
                return false;
            }
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerAffineBound {
                root_bound: a,
                witness: left_witness,
            },
            ProofRule::IntegerAffineBound {
                root_bound: b,
                witness: right_witness,
            },
        ) => {
            if left_witness != right_witness {
                return false;
            }
            stack.push((a, b));
            true
        }
        (
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: a1,
                right_bound: a2,
                definition_axiom: left_axiom,
            },
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: b1,
                right_bound: b2,
                definition_axiom: right_axiom,
            },
        )
        | (
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: a1,
                right_bound: a2,
                definition_axiom: left_axiom,
            },
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: b1,
                right_bound: b2,
                definition_axiom: right_axiom,
            },
        ) => {
            if left_axiom != right_axiom {
                return false;
            }
            stack.push((a2, b2));
            stack.push((a1, b1));
            true
        }
        (
            ProofRule::IntegerCastBound {
                root_bound: a,
                witness: left_witness,
            },
            ProofRule::IntegerCastBound {
                root_bound: b,
                witness: right_witness,
            },
        ) => {
            if left_witness != right_witness {
                return false;
            }
            stack.push((a, b));
            true
        }
        (
            ProofRule::IntegerCorrelatedForbiddenRoots { witness: a },
            ProofRule::IntegerCorrelatedForbiddenRoots { witness: b },
        ) => a == b,
        (
            ProofRule::IntegerPowerOfTwoOrder { order: a },
            ProofRule::IntegerPowerOfTwoOrder { order: b },
        ) => {
            stack.push((a, b));
            true
        }
        _ => false,
    }
}

fn eq_proof_stack(
    mut stack: Vec<(&ProofNode, &ProofNode)>,
    mut seen_arcs: Option<HashSet<(usize, usize)>>,
) -> bool {
    while let Some((left, right)) = stack.pop() {
        if std::ptr::eq(left, right) {
            continue;
        }
        if left.conclusion != right.conclusion {
            return false;
        }
        if !eq_rule_step(&left.rule, &right.rule, &mut stack, &mut seen_arcs) {
            return false;
        }
    }
    true
}

impl PartialEq for ProofNode {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        eq_proof_stack(vec![(self, other)], None)
    }
}

impl Eq for ProofNode {}

impl PartialEq for ProofRule {
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        let mut stack = Vec::new();
        let mut seen_arcs = None;
        if !eq_rule_step(self, other, &mut stack, &mut seen_arcs) {
            return false;
        }
        eq_proof_stack(stack, seen_arcs)
    }
}

impl Eq for ProofRule {}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use semantic_vocabulary::Proposition;

    use crate::{PrimitiveJudgment, ProofNode, ProofRule};

    const DEEP_CHAIN: usize = 32_768;

    fn run_on_one_mib_stack(body: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .name("proof-node-one-mib-stack".to_owned())
            .stack_size(1024 * 1024)
            .spawn(body)
            .expect("spawn 1 MiB stack thread")
            .join()
            .expect("1 MiB stack thread finished without overflow");
    }

    fn leaf(index: usize) -> ProofNode {
        ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Assumption { index },
        }
    }

    fn deep_boxed_chain(depth: usize, leaf_index: usize) -> ProofNode {
        let mut node = leaf(leaf_index);
        for step in 0..depth {
            node = ProofNode {
                conclusion: Proposition::Truth,
                rule: if step % 2 == 0 {
                    ProofRule::ImplicationIntroduction {
                        body: Box::new(node),
                    }
                } else {
                    ProofRule::IntegerOrderWeakening {
                        relation: Box::new(node),
                    }
                },
            };
        }
        node
    }

    fn deep_vec_chain(depth: usize, leaf_index: usize) -> ProofNode {
        let mut node = leaf(leaf_index);
        for step in 0..depth {
            node = ProofNode {
                conclusion: Proposition::Truth,
                rule: if step % 2 == 0 {
                    ProofRule::ConjunctionIntroduction(vec![
                        ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                        },
                        node,
                    ])
                } else {
                    ProofRule::DisjunctionElimination {
                        disjunction: Box::new(node),
                        branches: vec![ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::IntegerFloatExact,
                        }],
                    }
                },
            };
        }
        node
    }

    fn deep_arc_chain(depth: usize, leaf_index: usize) -> ProofNode {
        let mut node = leaf(leaf_index);
        for step in 0..depth {
            let shared = Arc::new(node);
            node = ProofNode {
                conclusion: Proposition::Truth,
                rule: if step % 2 == 0 {
                    ProofRule::ConjunctionElimination {
                        conjunction: shared,
                        conjunct: 0,
                    }
                } else {
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::clone(&shared),
                        equalities: vec![shared],
                    }
                },
            };
        }
        node
    }

    #[test]
    fn deep_boxed_proof_node_clones_compares_and_drops_on_one_mib_stack() {
        run_on_one_mib_stack(|| {
            let tree = deep_boxed_chain(DEEP_CHAIN, 1);
            let cloned = tree.clone();
            let different = deep_boxed_chain(DEEP_CHAIN, 2);
            assert_eq!(tree, cloned);
            assert_ne!(tree, different);
            assert_eq!(tree.rule, cloned.rule);
            assert_ne!(tree.rule, different.rule);
            let cloned_rule = tree.rule.clone();
            assert_eq!(tree.rule, cloned_rule);
            drop(cloned_rule);
            drop(different);
            drop(cloned);
            drop(tree);
        });
    }

    #[test]
    fn deep_vec_proof_node_clones_compares_and_drops_on_one_mib_stack() {
        run_on_one_mib_stack(|| {
            let tree = deep_vec_chain(DEEP_CHAIN, 3);
            let cloned = tree.clone();
            let different = deep_vec_chain(DEEP_CHAIN, 4);
            assert_eq!(tree, cloned);
            assert_ne!(tree, different);
            drop(different);
            drop(cloned);
            drop(tree);
        });
    }

    #[test]
    fn deep_arc_proof_node_clones_compares_and_drops_on_one_mib_stack() {
        run_on_one_mib_stack(|| {
            let tree = deep_arc_chain(DEEP_CHAIN, 5);
            let cloned = tree.clone();
            let rebuilt = deep_arc_chain(DEEP_CHAIN, 5);
            let different = deep_arc_chain(DEEP_CHAIN, 6);
            assert_eq!(tree, cloned);
            assert_eq!(tree, rebuilt);
            assert_ne!(tree, different);
            drop(different);
            drop(rebuilt);
            drop(cloned);
            drop(tree);
        });
    }
}
