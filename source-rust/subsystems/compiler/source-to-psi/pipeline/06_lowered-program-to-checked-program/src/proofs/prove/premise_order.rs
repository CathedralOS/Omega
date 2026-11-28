//! Transitivity between integer subjects whose carriers can differ.
//! Each edge cites one fact in this scope. Construct the certificate only for
//! the selected path so branches of the search never copy a proof tree.

use super::{
    BoundFactCursor, IntegerMathTerm, ProofNode, ProofRule, Proposition, Prover, chain_math, node,
};
use semantic_vocabulary::{IntegerCarrier, IntegerType, ScalarTerm, ValueId};

/// Read a bare subject only when its mathematical integer value is preserved.
fn fixed(id: ValueId, integer: IntegerType) -> Option<ValueId> {
    (integer.carrier() == IntegerCarrier::Fixed && !integer.is_address()).then_some(id)
}

fn subject(term: &ScalarTerm) -> Option<ValueId> {
    match term {
        ScalarTerm::Value { id, scalar_type } => {
            let integer = scalar_type.as_integer()?;
            fixed(*id, integer)
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Relation {
    Equal,
    LessOrEqual,
    LessThan,
}

struct Edge {
    left: ValueId,
    right: ValueId,
    relation: Relation,
}

impl Edge {
    fn of(proposition: &Proposition) -> Option<Self> {
        use Relation::{Equal, LessOrEqual, LessThan};
        let (left, right, relation) = match proposition {
            Proposition::IntegerMathEqual(l, r) => (math_subject(l)?, math_subject(r)?, Equal),
            Proposition::IntegerMathLessThan(l, r) => {
                (math_subject(l)?, math_subject(r)?, LessThan)
            }
            Proposition::IntegerMathLessOrEqual(l, r) => {
                (math_subject(l)?, math_subject(r)?, LessOrEqual)
            }
            Proposition::Equal(l, r) => (subject(l)?, subject(r)?, Equal),
            Proposition::LessThan(l, r) => (subject(l)?, subject(r)?, LessThan),
            Proposition::LessOrEqual(l, r) => (subject(l)?, subject(r)?, LessOrEqual),
            _ => return None,
        };
        Some(Self {
            left,
            right,
            relation,
        })
    }

    fn destination(&self, from: ValueId) -> Option<ValueId> {
        if from == self.left {
            Some(self.right)
        } else if self.relation == Relation::Equal && from == self.right {
            Some(self.left)
        } else {
            None
        }
    }
}

fn math_subject(term: &IntegerMathTerm) -> Option<ValueId> {
    match term {
        IntegerMathTerm::MathValue { value, source_type } => fixed(*value, *source_type),
        _ => None,
    }
}

struct Step {
    fact: usize,
    from: ValueId,
    parent: Option<usize>,
}

impl Prover<'_> {
    pub(super) fn premise_order(&self, goal: &Proposition) -> Option<ProofNode> {
        let goal_edge = Edge::of(goal)?;
        if goal_edge.relation == Relation::Equal {
            return None;
        }
        let strict_goal = goal_edge.relation == Relation::LessThan;
        // One carrier already has its own order search. Try this graph for
        // mixed goals and for same-carrier goals with a mixed premise.
        if !matches!(
            goal,
            Proposition::IntegerMathLessThan(..) | Proposition::IntegerMathLessOrEqual(..)
        ) && !self.bound_facts.has_mathematical_relation
        {
            return None;
        }
        let mut seen = self.bounds.like([false; 2]);
        let mut steps = Vec::<Step>::new();
        let mut queue = vec![(goal_edge.left, false, None)];
        let mut position = 0;
        while let Some(&(at, strict_path, parent)) = queue.get(position) {
            position += 1;
            let mut cursor = BoundFactCursor::default();
            while let Some(fact) = self.bound_facts.next(at, &mut cursor) {
                let Some(edge) = Edge::of(self.facts[fact].proposition()) else {
                    continue;
                };
                let Some(right) = edge.destination(at) else {
                    continue;
                };
                let strict_path = strict_path || edge.relation == Relation::LessThan;
                let Some(visited) = seen.get_mut(right) else {
                    continue;
                };
                if std::mem::replace(&mut visited[usize::from(strict_path)], true) {
                    continue;
                }
                let edge = steps.len();
                steps.push(Step {
                    fact,
                    from: at,
                    parent,
                });
                if right == goal_edge.right && (strict_path || !strict_goal) {
                    return self.order_path(goal, &steps, edge, strict_path && !strict_goal);
                }
                queue.push((right, strict_path, Some(edge)));
            }
        }
        None
    }

    fn order_path(
        &self,
        goal: &Proposition,
        steps: &[Step],
        mut edge: usize,
        weaken: bool,
    ) -> Option<ProofNode> {
        let mut selected = Vec::new();
        loop {
            let step = &steps[edge];
            let fact = &self.facts[step.fact];
            let proof = fact.proof(&self.facts);
            let math = proof_admission::lift_fixed_integer_relation(fact.proposition());
            let proof = match math {
                Some(math) => {
                    proof_admission::restate_integer_relation(math, proof, self.assumptions.len())
                }
                None => proof,
            };
            selected.push(self.orient_order_step(proof, step.from)?);
            match step.parent {
                Some(parent) => edge = parent,
                None => break,
            }
        }
        let count = selected.len();
        let mut proof = chain_path(&mut selected.into_iter().rev(), count)?;
        if weaken {
            let (_, left, right) = math_order(&proof.conclusion)?;
            proof = node(
                Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                ProofRule::IntegerOrderWeakening {
                    relation: Box::new(proof),
                },
            );
        }
        if &proof.conclusion != goal {
            proof = proof_admission::restate_integer_relation(
                goal.clone(),
                proof,
                self.assumptions.len(),
            );
        }
        Some(proof)
    }

    /// An equality step is a weak order in either direction. Substitute the
    /// opposite subject in the reflexive order on the path's current subject.
    fn orient_order_step(&self, proof: ProofNode, from: ValueId) -> Option<ProofNode> {
        let Proposition::IntegerMathEqual(left, right) = &proof.conclusion else {
            return Some(proof);
        };
        let (from, to) = if math_subject(left)? == from {
            (left, right)
        } else if math_subject(right)? == from {
            (right, left)
        } else {
            return None;
        };
        let reflexive = self.closed(Proposition::IntegerMathLessOrEqual(
            from.clone(),
            from.clone(),
        ))?;
        Some(node(
            Proposition::IntegerMathLessOrEqual(from.clone(), to.clone()),
            ProofRule::IntegerOrderSubstitution {
                relation: Box::new(reflexive),
                equality: Box::new(proof),
                endpoint: 1,
            },
        ))
    }
}

pub(super) fn math_order(
    proposition: &Proposition,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    match proposition {
        Proposition::IntegerMathLessThan(left, right) => Some((true, left, right)),
        Proposition::IntegerMathLessOrEqual(left, right) => Some((false, left, right)),
        _ => None,
    }
}

/// Balance the transitivity tree so even a long chain has logarithmic depth.
fn chain_path(edges: &mut impl Iterator<Item = ProofNode>, count: usize) -> Option<ProofNode> {
    if count == 1 {
        return edges.next();
    }
    let first = chain_path(edges, count / 2)?;
    let second = chain_path(edges, count - count / 2)?;
    chain_math(first, second)
}
