// Support for `premise_order`: turns a selected path or positive cycle from
// Bellman-Ford into balanced mathematical-order proof evidence checked by the kernel.
use super::super::super::{ProofRule, chain_math, node};
use super::offset::{Edge, Relation, Subject, constant};
use super::{IntegerMathTerm as Term, Premise, ProofNode, Proposition, Prover, Step, math_order};
use bignum::BigInt;
use semantic_vocabulary::IntegerValue;
use std::sync::Arc;

fn weak(left: Term, right: Term) -> Proposition {
    Proposition::IntegerMathLessOrEqual(left, right)
}

/// Transitivity alone suffices when the written endpoints already line up.
fn chains_to(goal: &Proposition, premises: &[ProofNode]) -> bool {
    let Some((goal_strict, start, end)) = math_order(goal) else {
        return false;
    };
    let mut previous = start;
    let mut strict = false;
    for premise in premises {
        let Some((step_strict, left, right)) = math_order(&premise.conclusion) else {
            return false;
        };
        if left != previous {
            return false;
        }
        previous = right;
        strict |= step_strict;
    }
    previous == end && (strict || !goal_strict)
}

fn lifted(proposition: &Proposition) -> Proposition {
    proof_admission::lift_fixed_integer_relation(proposition).unwrap_or_else(|| proposition.clone())
}

// Normalized weak-order segment proving `left + distance <= right` over
// mathematical integers; adjacent segments join in a balanced binary tree.
struct Segment {
    proof: ProofNode, // Proves `left.shifted(&distance) <= right.shifted(&0)`.
    left: Subject,    // Starting subject of this segment.
    right: Subject,   // Ending subject of this segment.
    distance: BigInt, // Accumulated shift `right - left >= distance`.
}

impl Prover<'_> {
    pub(super) fn order_proof_evidence(
        &self,
        goal: &Proposition,
        selected: &[Step],
    ) -> Option<ProofNode> {
        let math_goal = lifted(goal);
        let premises = self.order_premises(selected)?;
        let count = premises.len();
        let proof = if chains_to(&math_goal, &premises) {
            let mut proof = balanced(&mut premises.into_iter().map(Some), count, &chain_math)?;
            if matches!(math_goal, Proposition::IntegerMathLessOrEqual(..))
                && let Some((true, left, right)) = math_order(&proof.conclusion)
            {
                proof = node(
                    weak(left.clone(), right.clone()),
                    ProofRule::IntegerOrderWeakening {
                        relation: Arc::new(proof),
                    },
                );
            }
            proof
        } else {
            let span = self.shifted_span(premises)?;
            let edge = Edge::of(&math_goal)?;
            let (strict, left, right) = math_order(&math_goal)?;
            let middle = span.left.shifted(&span.distance.add(&edge.right.offset));
            let ending = self.align(
                span.proof,
                &edge.right.offset,
                weak(middle.clone(), right.clone()),
            )?;
            if ending.conclusion == math_goal {
                ending
            } else {
                let front = if strict {
                    Proposition::IntegerMathLessThan(left.clone(), middle)
                } else {
                    weak(left.clone(), middle)
                };
                chain_math(self.closed(front)?, ending)?
            }
        };
        if proof.conclusion != math_goal {
            return None;
        }
        Some(if &proof.conclusion == goal {
            proof
        } else {
            proof_admission::restate_integer_relation(goal.clone(), proof, self.assumptions.len())
        })
    }

    pub(super) fn order_cycle(&self, selected: &[Step]) -> Option<ProofNode> {
        let span = self.shifted_span(self.order_premises(selected)?)?;
        // The kernel independently cancels the repeated subject to
        // refute this order by its positive constant difference.
        let negation = self.closed(Proposition::Implication {
            premise: Box::new(span.proof.conclusion.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        })?;
        Some(node(
            Proposition::Falsehood,
            ProofRule::ImplicationElimination {
                implication: Arc::new(negation),
                premise: Arc::new(span.proof),
            },
        ))
    }

    fn order_premises(&self, selected: &[Step]) -> Option<Vec<ProofNode>> {
        selected
            .iter()
            .map(|step| self.order_premise(step))
            .collect()
    }

    fn shifted_span(&self, premises: Vec<ProofNode>) -> Option<Segment> {
        let count = premises.len();
        let mut edges = premises.into_iter().map(|proof| self.normalize_edge(proof));
        balanced(&mut edges, count, &|left, right| {
            self.join_bounds(left, right)
        })
    }

    fn order_premise(&self, step: &Step) -> Option<ProofNode> {
        let bound;
        let (proposition, mut proof) = match step.premise {
            Premise::Fact(index) => {
                let fact = &self.facts[index];
                (fact.proposition(), fact.proof(&self.facts))
            }
            Premise::Carrier(subject, direction) => {
                bound = subject.carrier_bound(direction)?;
                let rule = proof_admission::PrimitiveJudgment::IntegerCarrierBound;
                proof_admission::decide_primitive(self.context, &bound, rule).ok()?;
                (&bound, super::super::super::primitive(bound.clone(), rule))
            }
        };
        if let Some(math) = proof_admission::lift_fixed_integer_relation(proposition) {
            proof = proof_admission::restate_integer_relation(math, proof, self.assumptions.len());
        }
        if let Proposition::IntegerMathEqual(left, right) = &proof.conclusion {
            let original = Edge::of(proposition)?;
            let source = if step.reverse {
                &original.right
            } else {
                &original.left
            };
            let edge = Edge::of(&proof.conclusion)?;
            let (from, to) =
                if edge.left.subject == source.subject && edge.left.offset == source.offset {
                    (left, right)
                } else {
                    (right, left)
                };
            let (from, to) = (from.clone(), to.clone());
            proof = self.order_from_math_equality(proof, from, to)?;
        }
        Some(proof)
    }

    pub(in crate::proofs::prove) fn order_from_math_equality(
        &self,
        equality: ProofNode,
        from: Term,
        to: Term,
    ) -> Option<ProofNode> {
        let reflexive = self.closed(weak(from.clone(), from.clone()))?;
        Some(node(
            weak(from, to),
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(reflexive),
                equality: Arc::new(equality),
                endpoint: 1,
            },
        ))
    }

    fn normalize_edge(&self, mut proof: ProofNode) -> Option<Segment> {
        let edge = Edge::of(&proof.conclusion)?;
        let distance = edge.required();
        if edge.relation == Relation::LessThan {
            let (_, left, right) = math_order(&proof.conclusion)?;
            let successor = Term::Add(
                Box::new(left.clone()),
                Box::new(Term::literal(IntegerValue::Unsigned(1))),
            );
            proof = node(
                weak(successor, right.clone()),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(proof),
                },
            );
        }
        let target = weak(
            edge.left.subject.shifted(&distance),
            edge.right.subject.shifted(&BigInt::zero()),
        );
        let proof = self.align(proof, &edge.right.offset.negate(), target)?;
        Some(Segment {
            proof,
            left: edge.left.subject,
            right: edge.right.subject,
            distance,
        })
    }

    fn align(&self, proof: ProofNode, by: &BigInt, target: Proposition) -> Option<ProofNode> {
        if proof.conclusion == target {
            return Some(proof);
        }
        self.translate_mathematical_order(proof, constant(by), &target)
    }

    fn join_bounds(&self, first: Segment, second: Segment) -> Option<Segment> {
        let distance = first.distance.add(&second.distance);
        let target = weak(
            first.left.shifted(&distance),
            first.right.shifted(&second.distance),
        );
        let first_proof = self.align(first.proof, &second.distance, target)?;
        Some(Segment {
            proof: chain_math(first_proof, second.proof)?,
            left: first.left,
            right: second.right,
            distance,
        })
    }
}

/// Balance long paths so transitivity adds only logarithmic proof depth.
fn balanced<T>(
    edges: &mut impl Iterator<Item = Option<T>>,
    count: usize,
    join: &impl Fn(T, T) -> Option<T>,
) -> Option<T> {
    match count {
        0 => None,
        1 => edges.next()?,
        _ => join(
            balanced(edges, count / 2, join)?,
            balanced(edges, count - count / 2, join)?,
        ),
    }
}
