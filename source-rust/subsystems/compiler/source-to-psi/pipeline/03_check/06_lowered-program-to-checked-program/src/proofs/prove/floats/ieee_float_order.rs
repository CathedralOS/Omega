// Support for `floats`: searches positive IEEE-754 order and equality chains
// over a flat CSR graph and refutes exact complements or impossible literal cycles.

use super::super::{
    PrimitiveJudgment, ProofNode, ProofRule, Proposition, Prover, ScalarTerm, decide_primitive,
    ex_falso, node, primitive,
};
use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};
use std::collections::VecDeque;
use std::sync::Arc;

struct Order<'a> {
    left: &'a ScalarTerm,
    right: &'a ScalarTerm,
    strict: bool,
}

fn order(proposition: &Proposition, format: IeeeFloatFormat) -> Option<Order<'_>> {
    let Proposition::ScalarIeeeFloatComparison {
        kind,
        format: actual,
        left,
        right,
    } = proposition
    else {
        return None;
    };
    if *actual != format {
        return None;
    }
    let strict = match kind {
        IeeeFloatComparisonKind::LessThan => true,
        IeeeFloatComparisonKind::LessOrEqual => false,
        IeeeFloatComparisonKind::Equal
        | IeeeFloatComparisonKind::NotEqual
        | IeeeFloatComparisonKind::NotLessThan
        | IeeeFloatComparisonKind::NotLessOrEqual => return None,
    };
    Some(Order {
        left,
        right,
        strict,
    })
}

/// Directed order edges supplied by one IEEE comparison premise.
/// `a == b` implies both `a <= b` and `b <= a` for every IEEE value (false for NaN).
fn order_edges(proposition: &Proposition, format: IeeeFloatFormat) -> [Option<Order<'_>>; 2] {
    let Proposition::ScalarIeeeFloatComparison {
        kind,
        format: actual,
        left,
        right,
    } = proposition
    else {
        return [None, None];
    };
    if *actual != format {
        return [None, None];
    }
    match kind {
        IeeeFloatComparisonKind::LessThan => [
            Some(Order {
                left,
                right,
                strict: true,
            }),
            None,
        ],
        IeeeFloatComparisonKind::LessOrEqual => [
            Some(Order {
                left,
                right,
                strict: false,
            }),
            None,
        ],
        IeeeFloatComparisonKind::Equal => [
            Some(Order {
                left,
                right,
                strict: false,
            }),
            Some(Order {
                left: right,
                right: left,
                strict: false,
            }),
        ],
        IeeeFloatComparisonKind::NotEqual
        | IeeeFloatComparisonKind::NotLessThan
        | IeeeFloatComparisonKind::NotLessOrEqual => [None, None],
    }
}

fn relation(
    format: IeeeFloatFormat,
    left: ScalarTerm,
    right: ScalarTerm,
    strict: bool,
) -> Proposition {
    Proposition::ScalarIeeeFloatComparison {
        kind: if strict {
            IeeeFloatComparisonKind::LessThan
        } else {
            IeeeFloatComparisonKind::LessOrEqual
        },
        format,
        left,
        right,
    }
}

enum Step {
    Fact(usize),
    Closed(Proposition),
}

struct DenseOrderEdge {
    target_node: usize, // Dense index into `OrderGraph::nodes`.
    strict: bool,       // True for `<`, false for `<=` (and `==` edges).
    step: Step,         // Premise recipe; only materialized if this edge lands on the winning path.
}

// Flat dense-node CSR adjacency graph for positive IEEE order search. Mirrors
// `proofs/floats/ieee_float_order.omg` so graph construction avoids per-node
// heap vectors, and BFS tracks `(node, strict)` reachability in a flat
// `2 * node_count` bool table without cloning terms or binary-searching per hop.
struct OrderGraph<'a> {
    nodes: Vec<&'a ScalarTerm>, // Strictly sorted unique endpoints; lookup is `binary_search`.
    edge_offsets: Vec<usize>,   // CSR row offsets (`nodes.len() + 1`) into `edges`.
    edges: Vec<DenseOrderEdge>, // Outgoing edges grouped by source node in insertion order.
}

impl<'a> OrderGraph<'a> {
    fn from_raw_edges(raw_edges: Vec<(&'a ScalarTerm, &'a ScalarTerm, bool, Step)>) -> Self {
        if raw_edges.is_empty() {
            return Self {
                nodes: Vec::new(),
                edge_offsets: Vec::new(),
                edges: Vec::new(),
            };
        }
        let mut nodes = Vec::with_capacity(raw_edges.len() * 2);
        for &(from, to, _, _) in &raw_edges {
            nodes.push(from);
            nodes.push(to);
        }
        nodes.sort_unstable();
        nodes.dedup();

        let node_count = nodes.len();
        let mut indexed_edges = Vec::with_capacity(raw_edges.len());
        let mut out_degrees = vec![0usize; node_count];
        for (from, to, strict, step) in raw_edges {
            let from_node = nodes
                .binary_search(&from)
                .expect("edge source endpoint interned");
            let target_node = nodes
                .binary_search(&to)
                .expect("edge target endpoint interned");
            out_degrees[from_node] += 1;
            indexed_edges.push((from_node, target_node, strict, step));
        }

        let mut edge_offsets = Vec::with_capacity(node_count + 1);
        let mut running_offset = 0usize;
        for &degree in &out_degrees {
            edge_offsets.push(running_offset);
            running_offset += degree;
        }
        edge_offsets.push(running_offset);

        let mut edges: Vec<Option<DenseOrderEdge>> = (0..running_offset).map(|_| None).collect();
        let mut write_cursors = edge_offsets[..node_count].to_vec();
        for (from_node, target_node, strict, step) in indexed_edges {
            let write_pos = write_cursors[from_node];
            edges[write_pos] = Some(DenseOrderEdge {
                target_node,
                strict,
                step,
            });
            write_cursors[from_node] = write_pos + 1;
        }
        let edges = edges
            .into_iter()
            .map(|slot| slot.expect("CSR slot filled"))
            .collect();

        Self {
            nodes,
            edge_offsets,
            edges,
        }
    }

    fn node_index(&self, term: &ScalarTerm) -> Option<usize> {
        self.nodes.binary_search(&term).ok()
    }
}

struct DenseReached {
    node: usize,             // Dense index into `OrderGraph::nodes`.
    strict: bool,            // Whether any edge on the path from `start_node` was strict (`<`).
    previous: Option<usize>, // Parent index in `reached` (`None` at the root).
    edge_index: usize,       // Index into `OrderGraph::edges` that reached this state.
}

impl Prover<'_> {
    /// A bridge is usable only when the kernel decides that exact literal
    /// comparison. No host float or integer ordering supplies a proof here.
    fn ieee_literal_bridge(
        &self,
        format: IeeeFloatFormat,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<(Proposition, bool)> {
        if !matches!(
            (left, right),
            (
                ScalarTerm::IeeeFloatLiteral(_),
                ScalarTerm::IeeeFloatLiteral(_)
            )
        ) {
            return None;
        }
        for strict in [true, false] {
            let proposition = relation(format, left.clone(), right.clone(), strict);
            if decide_primitive(
                self.context,
                &proposition,
                PrimitiveJudgment::ClosedIeeeFloatRelation,
            )
            .is_ok()
            {
                return Some((proposition, strict));
            }
        }
        None
    }

    fn ieee_chain_proof(
        &self,
        goal: &Proposition,
        graph: &OrderGraph<'_>,
        reached: &[DenseReached],
        mut parent: usize,
        final_edge_index: usize,
    ) -> ProofNode {
        let mut edge_indices = vec![final_edge_index];
        while let Some(previous) = reached[parent].previous {
            edge_indices.push(reached[parent].edge_index);
            parent = previous;
        }
        let premises = edge_indices
            .into_iter()
            .rev()
            .map(|edge_index| match &graph.edges[edge_index].step {
                Step::Fact(index) => self.facts[*index].proof_arc(&self.facts),
                Step::Closed(proposition) => Arc::new(primitive(
                    proposition.clone(),
                    PrimitiveJudgment::ClosedIeeeFloatRelation,
                )),
            })
            .collect();
        node(goal.clone(), ProofRule::IeeeFloatOrderChain(premises))
    }

    /// Refute only actual IEEE premises: exact logical complements, or a
    /// positive order cycle whose literal endpoint the kernel decides false.
    /// Every edge and both complement premises retain their own proof recipes.
    pub(in crate::proofs::prove) fn refute_ieee_relations(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let ieee_indices = self.bound_facts().ieee_float_facts();
        if ieee_indices.is_empty() {
            return None;
        }
        let mut formats: Vec<_> = ieee_indices
            .iter()
            .filter_map(|&index| match self.facts[index].proposition() {
                Proposition::ScalarIeeeFloatComparison { format, .. } => Some(*format),
                Proposition::Implication { premise, .. } => match premise.as_ref() {
                    Proposition::ScalarIeeeFloatComparison { format, .. } => Some(*format),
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
                    | Proposition::ModelSpecificWritten { .. } => None,
                },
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
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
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
                | Proposition::ModelSpecificWritten { .. } => None,
            })
            .collect();
        if formats.is_empty() {
            return None;
        }
        if formats.len() > 1 {
            if !formats.is_sorted() {
                formats.sort();
            }
            formats.dedup();
        }
        // The fixed fact roster is indexed and each format's graph prepared
        // once; all complement and literal-cycle queries reuse those indexes.
        // Only float comparisons can ever match `prove_positive`.
        let mut exact: Vec<(&Proposition, usize)> = ieee_indices
            .iter()
            .filter_map(|&index| {
                let proposition = self.facts[index].proposition();
                matches!(proposition, Proposition::ScalarIeeeFloatComparison { .. })
                    .then_some((proposition, index))
            })
            .collect();
        if exact.len() > 1 {
            exact.sort_unstable_by(|left, right| left.0.cmp(right.0).then(right.1.cmp(&left.1)));
            exact.dedup_by(|left, right| left.0 == right.0);
        }
        let graphs: Vec<(IeeeFloatFormat, OrderGraph<'_>)> = formats
            .into_iter()
            .filter_map(|format| {
                self.ieee_order_graph(format, &[])
                    .map(|graph| (format, graph))
            })
            .collect();
        let prove_positive = |positive: &Proposition| {
            if let Ok(fact_index) = exact.binary_search_by(|(key, _)| (*key).cmp(positive)) {
                return Some(self.facts[exact[fact_index].1].proof(&self.facts));
            }
            let Proposition::ScalarIeeeFloatComparison { kind, format, .. } = positive else {
                return None;
            };
            if *kind == IeeeFloatComparisonKind::Equal {
                return self.ieee_equality(positive);
            }
            let graph = graphs
                .iter()
                .find(|(graph_format, _)| graph_format == format)
                .map(|(_, graph)| graph)?;
            self.ieee_order_from_graph(positive, graph)
        };
        let mut attempted_cycles = AttemptedCycleSet::new();
        for &index in ieee_indices {
            if self.facts[index].axiom.is_some() {
                continue;
            }
            let fact = self.facts[index].proposition();
            if let Proposition::Implication {
                premise,
                conclusion,
            } = fact
                && **conclusion == Proposition::Falsehood
                && matches!(**premise, Proposition::ScalarIeeeFloatComparison { .. })
                && let Some(premise) = prove_positive(premise)
            {
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: self.facts[index].proof_arc(&self.facts),
                        premise: Arc::new(premise),
                    },
                );
                return Some(ex_falso(absurd, goal));
            }
            let Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } = fact
            else {
                continue;
            };
            if matches!(
                kind,
                IeeeFloatComparisonKind::NotEqual
                    | IeeeFloatComparisonKind::NotLessThan
                    | IeeeFloatComparisonKind::NotLessOrEqual
            ) {
                let positive = Proposition::ScalarIeeeFloatComparison {
                    kind: kind.negated(),
                    format: *format,
                    left: left.clone(),
                    right: right.clone(),
                };
                if let Some(premise) = prove_positive(&positive) {
                    let negation = node(
                        Proposition::Implication {
                            premise: Box::new(positive),
                            conclusion: Box::new(Proposition::Falsehood),
                        },
                        ProofRule::PredicateDenotation {
                            premise: self.facts[index].proof_arc(&self.facts),
                        },
                    );
                    let absurd = node(
                        Proposition::Falsehood,
                        ProofRule::ImplicationElimination {
                            implication: Arc::new(negation),
                            premise: Arc::new(premise),
                        },
                    );
                    return Some(ex_falso(absurd, goal));
                }
            }
            for edge in order_edges(fact, *format).into_iter().flatten() {
                let (endpoint, literal_value) = match (edge.left, edge.right) {
                    (ScalarTerm::IeeeFloatLiteral(value), _) => (edge.left, *value),
                    (_, ScalarTerm::IeeeFloatLiteral(value)) => (edge.right, *value),
                    (
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::Value { .. }
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::Boolean(..)
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
                        | ScalarTerm::IntegerEqual { .. }
                        | ScalarTerm::IntegerLessThan { .. }
                        | ScalarTerm::IntegerLessOrEqual { .. }
                        | ScalarTerm::IntegerBitwiseAnd { .. }
                        | ScalarTerm::IntegerBitwiseNot { .. }
                        | ScalarTerm::IntegerWiden { .. }
                        | ScalarTerm::IntegerExactCast { .. }
                        | ScalarTerm::IntegerBitwiseOr { .. }
                        | ScalarTerm::IntegerBitwiseXor { .. }
                        | ScalarTerm::WrappingIntegerShiftLeft { .. }
                        | ScalarTerm::WrappingIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerShiftLeft { .. }
                        | ScalarTerm::ExactIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerAdd { .. }
                        | ScalarTerm::ExactIntegerSubtract { .. }
                        | ScalarTerm::ExactIntegerMultiply { .. }
                        | ScalarTerm::ExactIntegerDivide { .. }
                        | ScalarTerm::ExactIntegerRemainder { .. }
                        | ScalarTerm::WrappingIntegerDivide { .. }
                        | ScalarTerm::WrappingIntegerRemainder { .. }
                        | ScalarTerm::SaturatingIntegerDivide { .. }
                        | ScalarTerm::SaturatingIntegerRemainder { .. }
                        | ScalarTerm::Integer { .. }
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. },
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::Value { .. }
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::Boolean(..)
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
                        | ScalarTerm::IntegerEqual { .. }
                        | ScalarTerm::IntegerLessThan { .. }
                        | ScalarTerm::IntegerLessOrEqual { .. }
                        | ScalarTerm::IntegerBitwiseAnd { .. }
                        | ScalarTerm::IntegerBitwiseNot { .. }
                        | ScalarTerm::IntegerWiden { .. }
                        | ScalarTerm::IntegerExactCast { .. }
                        | ScalarTerm::IntegerBitwiseOr { .. }
                        | ScalarTerm::IntegerBitwiseXor { .. }
                        | ScalarTerm::WrappingIntegerShiftLeft { .. }
                        | ScalarTerm::WrappingIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerShiftLeft { .. }
                        | ScalarTerm::ExactIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerAdd { .. }
                        | ScalarTerm::ExactIntegerSubtract { .. }
                        | ScalarTerm::ExactIntegerMultiply { .. }
                        | ScalarTerm::ExactIntegerDivide { .. }
                        | ScalarTerm::ExactIntegerRemainder { .. }
                        | ScalarTerm::WrappingIntegerDivide { .. }
                        | ScalarTerm::WrappingIntegerRemainder { .. }
                        | ScalarTerm::SaturatingIntegerDivide { .. }
                        | ScalarTerm::SaturatingIntegerRemainder { .. }
                        | ScalarTerm::Integer { .. }
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. },
                    ) => continue,
                };
                if !attempted_cycles.insert(*format, literal_value) {
                    continue;
                }
                let cycle = relation(*format, endpoint.clone(), endpoint.clone(), true);
                let negation = Proposition::Implication {
                    premise: Box::new(cycle.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                };
                if decide_primitive(
                    self.context,
                    &negation,
                    PrimitiveJudgment::ClosedIeeeFloatRelation,
                )
                .is_err()
                {
                    continue;
                }
                if let Some(premise) = graphs
                    .iter()
                    .find(|(graph_format, _)| graph_format == format)
                    .and_then(|(_, graph)| self.ieee_order_from_graph(&cycle, graph))
                {
                    let absurd = node(
                        Proposition::Falsehood,
                        ProofRule::ImplicationElimination {
                            implication: Arc::new(primitive(
                                negation,
                                PrimitiveJudgment::ClosedIeeeFloatRelation,
                            )),
                            premise: Arc::new(premise),
                        },
                    );
                    return Some(ex_falso(absurd, goal));
                }
            }
        }
        None
    }

    fn ieee_order_graph<'g>(
        &'g self,
        format: IeeeFloatFormat,
        extra_literals: &[&'g ScalarTerm],
    ) -> Option<OrderGraph<'g>> {
        let mut raw_edges: Vec<(&'g ScalarTerm, &'g ScalarTerm, bool, Step)> = Vec::new();
        let mut literals: Vec<&'g ScalarTerm> = Vec::new();
        let mut record_literal = |term: &'g ScalarTerm| {
            if matches!(term, ScalarTerm::IeeeFloatLiteral(_)) {
                literals.push(term);
            }
        };
        for &term in extra_literals {
            record_literal(term);
        }
        for &index in self.bound_facts().ieee_float_facts() {
            for edge in order_edges(self.facts[index].proposition(), format)
                .into_iter()
                .flatten()
            {
                record_literal(edge.left);
                record_literal(edge.right);
                raw_edges.push((edge.left, edge.right, edge.strict, Step::Fact(index)));
            }
        }
        if literals.len() > 1 {
            if !literals.is_sorted() {
                literals.sort_unstable();
            }
            literals.dedup();
            // Sort only literals whose self-order the kernel decides. This excludes
            // NaNs without inventing a total IEEE order. Adjacent bridges suffice
            // for all literal bounds, avoiding a quadratic comparison table.
            let mut literals: Vec<&'g ScalarTerm> = literals
                .into_iter()
                .filter(|term| self.ieee_literal_bridge(format, term, term).is_some())
                .collect();
            if literals.len() > 1 {
                literals.sort_by(|left, right| {
                    match self.ieee_literal_bridge(format, left, right) {
                        Some((_, true)) => std::cmp::Ordering::Less,
                        Some((_, false))
                            if self
                                .ieee_literal_bridge(format, right, left)
                                .is_some_and(|(_, strict)| strict) =>
                        {
                            std::cmp::Ordering::Greater
                        }
                        Some((_, false)) => left.cmp(right),
                        None => std::cmp::Ordering::Greater,
                    }
                });
                for pair in literals.windows(2) {
                    let (proposition, strict) =
                        self.ieee_literal_bridge(format, pair[0], pair[1])?;
                    raw_edges.push((pair[0], pair[1], strict, Step::Closed(proposition)));
                    // Distinct presented zeros compare equal in either direction.
                    if !strict {
                        let (proposition, strict) =
                            self.ieee_literal_bridge(format, pair[1], pair[0])?;
                        raw_edges.push((pair[1], pair[0], strict, Step::Closed(proposition)));
                    }
                }
            }
        }
        Some(OrderGraph::from_raw_edges(raw_edges))
    }

    pub(in crate::proofs::prove) fn ieee_float_order(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } = goal
        else {
            return None;
        };
        if self.float_endpoint_has_no_order_edges(left)
            || self.float_endpoint_has_no_order_edges(right)
        {
            return None;
        }
        if *kind == IeeeFloatComparisonKind::Equal {
            return self.ieee_equality(goal);
        }
        let desired = order(goal, *format)?;
        let graph = self.ieee_order_graph(*format, &[desired.left, desired.right])?;
        self.ieee_order_from_graph(goal, &graph)
    }

    /// O(1) bitmask check: every positive IEEE order/equality edge in `OrderGraph`
    /// sets `FLOAT_FACT_NON_NAN` on its `ScalarTerm::Value` endpoints in `BoundFacts`.
    /// A tracked float value without `NON_NAN` has zero incident edges in `OrderGraph`.
    #[inline]
    fn float_endpoint_has_no_order_edges(&self, term: &ScalarTerm) -> bool {
        let ScalarTerm::Value {
            id,
            scalar_type: semantic_vocabulary::ScalarType::IeeeFloat(_),
        } = term
        else {
            return false;
        };
        let bound_facts = self.bound_facts();
        bound_facts.tracks_float_value(*id) && !bound_facts.float_facts(*id).is_non_nan()
    }

    /// `left == right` through a chain of IEEE equality premises, joined by
    /// literal equalities the kernel decides, such as `-0.0 == 0.0`. Order
    /// premises carry no equality on (`a <= b` and `b <= a` hold of no NaN, but
    /// the kernel accepts an equality chain only from equalities), and a NaN
    /// literal equals nothing, itself included.
    fn ieee_equality(&self, goal: &Proposition) -> Option<ProofNode> {
        let Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::Equal,
            format,
            left,
            right,
        } = goal
        else {
            return None;
        };
        let equality = |left: &ScalarTerm, right: &ScalarTerm| {
            let (left, right) = if left <= right {
                (left, right)
            } else {
                (right, left)
            };
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format: *format,
                left: left.clone(),
                right: right.clone(),
            }
        };
        let mut raw_edges: Vec<(&ScalarTerm, &ScalarTerm, bool, Step)> = Vec::new();
        let mut literals: Vec<&ScalarTerm> = [left, right]
            .into_iter()
            .filter(|term| matches!(term, ScalarTerm::IeeeFloatLiteral(_)))
            .collect();
        for &index in self.bound_facts().ieee_float_facts() {
            if let Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format: actual,
                left,
                right,
            } = self.facts[index].proposition()
                && actual == format
            {
                raw_edges.push((left, right, false, Step::Fact(index)));
                raw_edges.push((right, left, false, Step::Fact(index)));
                for term in [left, right] {
                    if matches!(term, ScalarTerm::IeeeFloatLiteral(_)) {
                        literals.push(term);
                    }
                }
            }
        }
        if literals.len() > 1 {
            if !literals.is_sorted() {
                literals.sort_unstable();
            }
            literals.dedup();
            for (position, &first) in literals.iter().enumerate() {
                for &second in &literals[position + 1..] {
                    let bridge = equality(first, second);
                    if decide_primitive(
                        self.context,
                        &bridge,
                        PrimitiveJudgment::ClosedIeeeFloatRelation,
                    )
                    .is_ok()
                    {
                        raw_edges.push((first, second, false, Step::Closed(bridge.clone())));
                        raw_edges.push((second, first, false, Step::Closed(bridge)));
                    }
                }
            }
        }
        if raw_edges.is_empty() {
            return None;
        }
        let graph = OrderGraph::from_raw_edges(raw_edges);
        let left_node = graph.node_index(left)?;
        let right_node = graph.node_index(right)?;

        // Breadth-first from `left_node` over dense node indices; `parent[node]`
        // records `(previous_node, edge_index)` so the chain reconstructs in O(path_len).
        let mut visited = vec![false; graph.nodes.len()];
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; graph.nodes.len()];
        visited[left_node] = true;
        let mut pending = VecDeque::from([left_node]);
        while let Some(current_node) = pending.pop_front() {
            if current_node == right_node && current_node != left_node {
                break;
            }
            let edge_start = graph.edge_offsets[current_node];
            let edge_end = graph.edge_offsets[current_node + 1];
            for (offset, edge) in graph.edges[edge_start..edge_end].iter().enumerate() {
                let next_node = edge.target_node;
                if !visited[next_node] {
                    visited[next_node] = true;
                    parent[next_node] = Some((current_node, edge_start + offset));
                    pending.push_back(next_node);
                }
            }
        }
        let mut edge_indices = Vec::new();
        let mut current_node = right_node;
        while let Some((previous_node, edge_index)) = parent[current_node] {
            edge_indices.push(edge_index);
            current_node = previous_node;
            if current_node == left_node {
                break;
            }
        }
        if edge_indices.is_empty() || current_node != left_node {
            return None;
        }
        let premises = edge_indices
            .into_iter()
            .rev()
            .map(|edge_index| match &graph.edges[edge_index].step {
                Step::Fact(index) => self.facts[*index].proof_arc(&self.facts),
                Step::Closed(proposition) => Arc::new(primitive(
                    proposition.clone(),
                    PrimitiveJudgment::ClosedIeeeFloatRelation,
                )),
            })
            .collect();
        Some(node(goal.clone(), ProofRule::IeeeFloatOrderChain(premises)))
    }

    fn ieee_order_from_graph(
        &self,
        goal: &Proposition,
        graph: &OrderGraph<'_>,
    ) -> Option<ProofNode> {
        let Proposition::ScalarIeeeFloatComparison { format, .. } = goal else {
            return None;
        };
        let desired = order(goal, *format)?;
        let start_node = graph.node_index(desired.left)?;
        let target_node = graph.node_index(desired.right)?;
        let mut reached = vec![DenseReached {
            node: start_node,
            strict: false,
            previous: None,
            edge_index: 0,
        }];
        let mut pending = VecDeque::from([0usize]);
        let mut seen = vec![false; graph.nodes.len() * 2];
        seen[start_node * 2] = true;
        while let Some(position) = pending.pop_front() {
            let current_node = reached[position].node;
            let current_strict = reached[position].strict;
            let edge_start = graph.edge_offsets[current_node];
            let edge_end = graph.edge_offsets[current_node + 1];
            for (offset, edge) in graph.edges[edge_start..edge_end].iter().enumerate() {
                let edge_index = edge_start + offset;
                let next_strict = current_strict || edge.strict;
                if edge.target_node == target_node && (!desired.strict || next_strict) {
                    return Some(
                        self.ieee_chain_proof(goal, graph, &reached, position, edge_index),
                    );
                }
                let seen_slot = edge.target_node * 2 + usize::from(next_strict);
                if !seen[seen_slot] {
                    seen[seen_slot] = true;
                    let next_pos = reached.len();
                    reached.push(DenseReached {
                        node: edge.target_node,
                        strict: next_strict,
                        previous: Some(position),
                        edge_index,
                    });
                    pending.push_back(next_pos);
                }
            }
        }
        None
    }
}

const INLINE_ATTEMPTED_CYCLE_LIMIT: usize = 16;

type AttemptedCycleKey = (u8, u64);

fn attempted_cycle_key(format: IeeeFloatFormat, literal: IeeeFloatValue) -> AttemptedCycleKey {
    let format_bit = match format {
        IeeeFloatFormat::Binary32 => 0u8,
        IeeeFloatFormat::Binary64 => 1u8,
    };
    let (value_bit, raw_bits) = match literal {
        IeeeFloatValue::Binary32(bits) => (0u8, u64::from(bits)),
        IeeeFloatValue::Binary64(bits) => (1u8, bits),
    };
    ((format_bit << 1) | value_bit, raw_bits)
}

fn attempted_cycle_hash(key: AttemptedCycleKey) -> usize {
    let format_wide = key.0 as u64;
    let low_bits = key.1 & 4_294_967_295u64;
    let high_bits = key.1 >> 32;
    let mut mixed = key.1 ^ (low_bits << 17) ^ (high_bits << 23) ^ (format_wide << 7);
    mixed ^= mixed >> 33;
    mixed ^= mixed >> 16;
    mixed as usize
}

// Small inline set of `(format, literal)` cycle probes already tested during
// `refute_ieee_relations`, spilling to a power-of-two open-addressed table at
// 70% load once more than `INLINE_ATTEMPTED_CYCLE_LIMIT` literals appear.
enum AttemptedCycleSet {
    Inline {
        entries: [AttemptedCycleKey; INLINE_ATTEMPTED_CYCLE_LIMIT],
        count: usize, // Active prefix in `entries[..count]`.
    },
    Spilled {
        slots: Vec<Option<AttemptedCycleKey>>, // Power-of-two length for bitmask probing.
        occupied_count: usize,                 // Maintained under 70% load (`* 10 < len * 7`).
    },
}

impl AttemptedCycleSet {
    fn new() -> Self {
        Self::Inline {
            entries: [(0, 0); INLINE_ATTEMPTED_CYCLE_LIMIT],
            count: 0,
        }
    }

    fn insert(&mut self, format: IeeeFloatFormat, literal: IeeeFloatValue) -> bool {
        let key = attempted_cycle_key(format, literal);
        match self {
            Self::Inline { entries, count } => {
                for existing in &entries[..*count] {
                    if *existing == key {
                        return false;
                    }
                }
                if *count < INLINE_ATTEMPTED_CYCLE_LIMIT {
                    entries[*count] = key;
                    *count += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for existing in &entries[..*count] {
                    insert_attempted_cycle_slot(&mut slots, *existing);
                }
                let inserted = insert_attempted_cycle_slot(&mut slots, key);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().copied().flatten() {
                        insert_attempted_cycle_slot(&mut grown, existing);
                    }
                    *slots = grown;
                }
                let inserted = insert_attempted_cycle_slot(slots, key);
                if inserted {
                    *occupied_count += 1;
                }
                inserted
            }
        }
    }
}

fn insert_attempted_cycle_slot(
    slots: &mut [Option<AttemptedCycleKey>],
    key: AttemptedCycleKey,
) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = attempted_cycle_hash(key) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some(key);
                return true;
            }
            Some(existing) if existing == key => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue, ScalarTerm, ScalarType, ValueId};

    use super::{AttemptedCycleSet, OrderGraph, Step};

    #[test]
    fn attempted_cycle_set_handles_inline_spill_growth_and_formats() {
        let mut attempted = AttemptedCycleSet::new();
        for item_index in (0u64..80).rev() {
            let bits = 0x3ff0_0000_0000_0000u64 + item_index;
            assert!(attempted.insert(IeeeFloatFormat::Binary64, IeeeFloatValue::Binary64(bits)));
            assert!(!attempted.insert(IeeeFloatFormat::Binary64, IeeeFloatValue::Binary64(bits)));
        }
        // Binary32 and Binary64 entries with equal low bits remain distinct.
        for item_index in 0u32..40 {
            let bits32 = 0x3f80_0000u32 + item_index;
            assert!(attempted.insert(IeeeFloatFormat::Binary32, IeeeFloatValue::Binary32(bits32)));
            assert!(!attempted.insert(IeeeFloatFormat::Binary32, IeeeFloatValue::Binary32(bits32)));
            assert!(attempted.insert(
                IeeeFloatFormat::Binary64,
                IeeeFloatValue::Binary64(u64::from(bits32))
            ));
        }
    }

    fn float_var(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).expect("non-zero value id"),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        )
    }

    #[test]
    fn order_graph_csr_interns_sorted_nodes_and_preserves_outgoing_order() {
        let source_variable = float_var(3);
        let intermediate_variable = float_var(1);
        let sink_variable = float_var(2);

        let graph = OrderGraph::from_raw_edges(vec![
            (
                &source_variable,
                &intermediate_variable,
                false,
                Step::Fact(10),
            ),
            (&intermediate_variable, &sink_variable, true, Step::Fact(20)),
            (&source_variable, &sink_variable, true, Step::Fact(30)),
        ]);

        assert_eq!(graph.nodes.len(), 3);
        let source_id = graph.node_index(&source_variable).expect("a interned");
        let intermediate_id = graph
            .node_index(&intermediate_variable)
            .expect("b interned");
        let sink_id = graph.node_index(&sink_variable).expect("c interned");

        let source_edges =
            &graph.edges[graph.edge_offsets[source_id]..graph.edge_offsets[source_id + 1]];
        assert_eq!(source_edges.len(), 2);
        assert_eq!(source_edges[0].target_node, intermediate_id);
        assert!(!source_edges[0].strict);
        assert_eq!(source_edges[1].target_node, sink_id);
        assert!(source_edges[1].strict);

        let intermediate_edges = &graph.edges
            [graph.edge_offsets[intermediate_id]..graph.edge_offsets[intermediate_id + 1]];
        assert_eq!(intermediate_edges.len(), 1);
        assert_eq!(intermediate_edges[0].target_node, sink_id);
        assert!(intermediate_edges[0].strict);

        let sink_edges = &graph.edges[graph.edge_offsets[sink_id]..graph.edge_offsets[sink_id + 1]];
        assert!(sink_edges.is_empty());
    }
}
