// Support for `counterexample`: splits a single scaled summand (`rest + count * k`)
// out of a failed weighted order goal and pins `count` to its least feasible value
// so the residual difference-constraint graph can solve for `rest`.

use super::edge_rows::EdgeRows;
use super::{
    AtomRelation, BigInt, CounterexampleSubject, Edge, Graph, IntegerMathTerm, IntegerType,
    OrderAtom, OrderTerm, Proposition, parse_math_term,
};

pub(super) struct WeightedTerm {
    pub(super) subject: (CounterexampleSubject, IntegerType), // Scaled factor pinned before solving the residual graph.
    offset: BigInt, // Additive constant inside `(subject + offset) * coefficient`.
    coefficient: BigInt, // Constant multiplier folded into the goal's offset once `subject` is pinned.
    on_left: bool,       // True when the weighted sum came from the goal's left side.
}

impl WeightedTerm {
    pub(super) fn split_goal(goal: &Proposition) -> Option<(OrderAtom, Self)> {
        let (left, right, relation) = match goal {
            Proposition::IntegerMathLessThan(left, right) => (left, right, AtomRelation::LessThan),
            Proposition::IntegerMathLessOrEqual(left, right) => {
                (left, right, AtomRelation::LessOrEqual)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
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
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        if let Some((left, term)) = Self::split_sum(left, true) {
            return Some((
                OrderAtom {
                    left,
                    right: parse_math_term(right)?,
                    relation,
                },
                term,
            ));
        }
        let (right, term) = Self::split_sum(right, false)?;
        Some((
            OrderAtom {
                left: parse_math_term(left)?,
                right,
                relation,
            },
            term,
        ))
    }

    fn split_sum(sum: &IntegerMathTerm, on_left: bool) -> Option<(OrderTerm, Self)> {
        let IntegerMathTerm::Add(left_term, right_term) = sum else {
            return None;
        };
        let (remainder, product) = if matches!(left_term.as_ref(), IntegerMathTerm::Multiply(..)) {
            (right_term, left_term)
        } else {
            (left_term, right_term)
        };
        let IntegerMathTerm::Multiply(left_factor, right_factor) = product.as_ref() else {
            return None;
        };
        let (factor, coefficient) = match (
            parse_math_term(left_factor)?,
            parse_math_term(right_factor)?,
        ) {
            (
                factor,
                OrderTerm {
                    subject: None,
                    offset,
                },
            )
            | (
                OrderTerm {
                    subject: None,
                    offset,
                },
                factor,
            ) => (factor, offset),
            _ => return None,
        };
        Some((
            parse_math_term(remainder)?,
            Self {
                subject: factor.subject?,
                offset: factor.offset,
                coefficient,
                on_left,
            },
        ))
    }

    pub(super) fn fix_in(&self, graph: &mut Graph, goal: &mut OrderAtom) -> Option<()> {
        let node = graph.node(&self.subject)?;
        let value = graph.lower_endpoint(node)?;
        // Keep the subject at the value used to evaluate the product while the
        // solver chooses values for the remaining subjects and all call results.
        graph.edges.push(Edge {
            from: 0,
            to: node,
            weight: value.clone(),
        });
        graph.edges.push(Edge {
            from: node,
            to: 0,
            weight: value.negate(),
        });
        let side = if self.on_left {
            &mut goal.left
        } else {
            &mut goal.right
        };
        side.offset = side
            .offset
            .add(&value.add(&self.offset).mul(&self.coefficient));
        Some(())
    }
}

impl Graph {
    /// An edge `u -> v` of weight `w` requires `u >= v - w`. Propagate the
    /// carrier minima backwards via reverse CSR SPFA to obtain the least feasible
    /// value of the chosen subject. Inconsistent graphs return `None`.
    fn lower_endpoint(&self, node: usize) -> Option<BigInt> {
        let count = self.subjects.len() + 1;
        let mut lower = Vec::with_capacity(count);
        lower.push(BigInt::zero());
        for (_, value_type) in &self.subjects {
            lower.push(value_type.minimum_big()?);
        }
        let incoming = EdgeRows::by_target(count, &self.edges);

        let mut path_lengths = vec![0usize; count];
        let mut in_queue = vec![true; count];
        let mut worklist: std::collections::VecDeque<usize> = (0..count).collect();
        while let Some(to_node) = worklist.pop_front() {
            in_queue[to_node] = false;
            for &edge_index in incoming.row(to_node) {
                let edge = &self.edges[edge_index];
                let candidate = lower[to_node].sub(&edge.weight);
                if candidate > lower[edge.from] {
                    lower[edge.from] = candidate;
                    let next_length = path_lengths[to_node] + 1;
                    if next_length >= count {
                        return None;
                    }
                    path_lengths[edge.from] = next_length;
                    if !in_queue[edge.from] {
                        in_queue[edge.from] = true;
                        worklist.push_back(edge.from);
                    }
                }
            }
        }
        lower.get(node).cloned()
    }
}
