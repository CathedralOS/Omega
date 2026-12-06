//! For a failed bound such as `rest + count * 100 <= 999`, try a concrete
//! counter value and let the order graph find the remainder. The caller
//! validates the assignment against the original weighted bound and premises.

use super::{
    AtomRelation, BigInt, CounterexampleSubject, Edge, Graph, IntegerMathTerm, IntegerType,
    OrderAtom, OrderTerm, Proposition, parse_math_term,
};

pub(super) struct WeightedTerm {
    pub(super) subject: (CounterexampleSubject, IntegerType),
    offset: BigInt,
    coefficient: BigInt,
    on_left: bool,
}

impl WeightedTerm {
    pub(super) fn split_goal(goal: &Proposition) -> Option<(OrderAtom, Self)> {
        let (left, right, relation) = match goal {
            Proposition::IntegerMathLessThan(left, right) => (left, right, AtomRelation::LessThan),
            Proposition::IntegerMathLessOrEqual(left, right) => {
                (left, right, AtomRelation::LessOrEqual)
            }
            _ => return None,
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
        let IntegerMathTerm::Add(a, b) = sum else {
            return None;
        };
        let (remainder, product) = if matches!(a.as_ref(), IntegerMathTerm::Multiply(..)) {
            (b, a)
        } else {
            (a, b)
        };
        let IntegerMathTerm::Multiply(a, b) = product.as_ref() else {
            return None;
        };
        let (factor, coefficient) = match (parse_math_term(a)?, parse_math_term(b)?) {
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
    /// carrier minima backwards to obtain the least feasible value of the
    /// chosen subject. The ordinary solver rejects inconsistent constraints.
    fn lower_endpoint(&self, node: usize) -> Option<BigInt> {
        let mut lower = Vec::with_capacity(self.subjects.len() + 1);
        lower.push(BigInt::zero());
        for (_, ty) in &self.subjects {
            lower.push(ty.minimum_big()?);
        }
        for _ in 0..self.subjects.len() {
            let mut changed = false;
            for edge in &self.edges {
                let candidate = lower[edge.to].sub(&edge.weight);
                if candidate > lower[edge.from] {
                    lower[edge.from] = candidate;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        lower.get(node).cloned()
    }
}
