//! Search only positive IEEE order edges and kernel-decided literal bridges.
//! Parent links retain the actual premise recipes; only the selected path is
//! expanded into a proof evidence record. Ordered and NaN-inclusive complements remain
//! different predicates throughout this search.

use super::super::{
    PrimitiveJudgment, ProofNode, ProofRule, Proposition, Prover, ScalarTerm, decide_primitive,
    ex_falso, node, primitive,
};
use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat};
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
        _ => return None,
    };
    Some(Order {
        left,
        right,
        strict,
    })
}

/// Directed order edges supplied by one IEEE comparison premise.
/// `a == b` implies both `a <= b` and `b <= a` for every IEEE value (false for NaN).
fn order_edges(proposition: &Proposition, format: IeeeFloatFormat) -> Vec<Order<'_>> {
    let Proposition::ScalarIeeeFloatComparison {
        kind,
        format: actual,
        left,
        right,
    } = proposition
    else {
        return Vec::new();
    };
    if *actual != format {
        return Vec::new();
    }
    match kind {
        IeeeFloatComparisonKind::LessThan => vec![Order {
            left,
            right,
            strict: true,
        }],
        IeeeFloatComparisonKind::LessOrEqual => vec![Order {
            left,
            right,
            strict: false,
        }],
        IeeeFloatComparisonKind::Equal => vec![
            Order {
                left,
                right,
                strict: false,
            },
            Order {
                left: right,
                right: left,
                strict: false,
            },
        ],
        _ => Vec::new(),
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

struct Edge {
    endpoint: ScalarTerm,
    strict: bool,
    step: Step,
}

struct OrderGraph {
    entries: Vec<(ScalarTerm, Vec<Edge>)>,
}

impl OrderGraph {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn push_edge(&mut self, left: ScalarTerm, edge: Edge) {
        match self.entries.binary_search_by(|(key, _)| key.cmp(&left)) {
            Ok(pos) => self.entries[pos].1.push(edge),
            Err(pos) => self.entries.insert(pos, (left, vec![edge])),
        }
    }

    fn get(&self, left: &ScalarTerm) -> Option<&[Edge]> {
        self.entries
            .binary_search_by(|(key, _)| key.cmp(left))
            .ok()
            .map(|pos| self.entries[pos].1.as_slice())
    }
}

struct Reached {
    endpoint: ScalarTerm,
    strict: bool,
    previous: Option<usize>,
    steps: Vec<Step>,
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
        reached: &[Reached],
        mut parent: usize,
        tail: &[Step],
    ) -> ProofNode {
        let mut groups = vec![tail];
        while let Some(previous) = reached[parent].previous {
            groups.push(reached[parent].steps.as_slice());
            parent = previous;
        }
        let premises = groups
            .into_iter()
            .rev()
            .flat_map(|steps| steps.iter())
            .map(|step| match step {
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
        let mut formats: Vec<_> = self
            .facts
            .iter()
            .filter_map(|fact| match fact.proposition() {
                Proposition::ScalarIeeeFloatComparison { format, .. } => Some(*format),
                Proposition::Implication { premise, .. } => match premise.as_ref() {
                    Proposition::ScalarIeeeFloatComparison { format, .. } => Some(*format),
                    _ => None,
                },
                _ => None,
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
        let mut exact: Vec<(&Proposition, usize)> = self
            .facts
            .iter()
            .enumerate()
            .filter_map(|(index, fact)| {
                let proposition = fact.proposition();
                matches!(proposition, Proposition::ScalarIeeeFloatComparison { .. })
                    .then_some((proposition, index))
            })
            .collect();
        if exact.len() > 1 {
            exact.sort_unstable_by(|left, right| left.0.cmp(right.0).then(right.1.cmp(&left.1)));
            exact.dedup_by(|left, right| left.0 == right.0);
        }
        let graphs: Vec<(IeeeFloatFormat, OrderGraph)> = formats
            .into_iter()
            .filter_map(|format| {
                self.ieee_order_graph(format, &[])
                    .map(|graph| (format, graph))
            })
            .collect();
        let prove_positive = |positive: &Proposition| {
            if let Ok(pos) = exact.binary_search_by(|(key, _)| (*key).cmp(positive)) {
                return Some(self.facts[exact[pos].1].proof(&self.facts));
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
        let mut attempted_cycles: Vec<(IeeeFloatFormat, &ScalarTerm)> = Vec::new();
        for index in 0..self.facts.len() {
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
                        implication: Arc::new(self.facts[index].proof(&self.facts)),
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
                            premise: Arc::new(self.facts[index].proof(&self.facts)),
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
            for edge in order_edges(fact, *format) {
                let endpoint = if matches!(edge.left, ScalarTerm::IeeeFloatLiteral(_)) {
                    edge.left
                } else if matches!(edge.right, ScalarTerm::IeeeFloatLiteral(_)) {
                    edge.right
                } else {
                    continue;
                };
                match attempted_cycles.binary_search(&(*format, endpoint)) {
                    Ok(_) => continue,
                    Err(pos) => attempted_cycles.insert(pos, (*format, endpoint)),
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

    fn ieee_order_graph(
        &self,
        format: IeeeFloatFormat,
        extra_literals: &[&ScalarTerm],
    ) -> Option<OrderGraph> {
        let mut edges = OrderGraph::new();
        let mut literals = Vec::new();
        let mut record_literal = |term: &ScalarTerm| {
            if matches!(term, ScalarTerm::IeeeFloatLiteral(_)) {
                literals.push(term.clone());
            }
        };
        for term in extra_literals {
            record_literal(term);
        }
        for (index, fact) in self.facts.iter().enumerate() {
            for edge in order_edges(fact.proposition(), format) {
                record_literal(edge.left);
                record_literal(edge.right);
                edges.push_edge(
                    edge.left.clone(),
                    Edge {
                        endpoint: edge.right.clone(),
                        strict: edge.strict,
                        step: Step::Fact(index),
                    },
                );
            }
        }
        if literals.len() > 1 {
            if !literals.is_sorted() {
                literals.sort();
            }
            literals.dedup();
            // Sort only literals whose self-order the kernel decides. This excludes
            // NaNs without inventing a total IEEE order. Adjacent bridges suffice
            // for all literal bounds, avoiding a quadratic comparison table.
            let mut literals: Vec<_> = literals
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
                        self.ieee_literal_bridge(format, &pair[0], &pair[1])?;
                    edges.push_edge(
                        pair[0].clone(),
                        Edge {
                            endpoint: pair[1].clone(),
                            strict,
                            step: Step::Closed(proposition),
                        },
                    );
                    // Distinct presented zeros compare equal in either direction.
                    if !strict {
                        let (proposition, strict) =
                            self.ieee_literal_bridge(format, &pair[1], &pair[0])?;
                        edges.push_edge(
                            pair[1].clone(),
                            Edge {
                                endpoint: pair[0].clone(),
                                strict,
                                step: Step::Closed(proposition),
                            },
                        );
                    }
                }
            }
        }
        Some(edges)
    }

    pub(in crate::proofs::prove) fn ieee_float_order(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::ScalarIeeeFloatComparison { kind, format, .. } = goal else {
            return None;
        };
        if *kind == IeeeFloatComparisonKind::Equal {
            return self.ieee_equality(goal);
        }
        let desired = order(goal, *format)?;
        let graph = self.ieee_order_graph(*format, &[desired.left, desired.right])?;
        self.ieee_order_from_graph(goal, &graph)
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
        let mut graph: Vec<(&ScalarTerm, Vec<(&ScalarTerm, Step)>)> = Vec::new();
        fn push_edge<'t>(
            graph: &mut Vec<(&'t ScalarTerm, Vec<(&'t ScalarTerm, Step)>)>,
            from: &'t ScalarTerm,
            to: &'t ScalarTerm,
            step: Step,
        ) {
            match graph.binary_search_by(|(key, _)| (*key).cmp(from)) {
                Ok(pos) => graph[pos].1.push((to, step)),
                Err(pos) => graph.insert(pos, (from, vec![(to, step)])),
            }
        }
        let mut literals: Vec<&ScalarTerm> = [left, right]
            .into_iter()
            .filter(|term| matches!(term, ScalarTerm::IeeeFloatLiteral(_)))
            .collect();
        for (index, fact) in self.facts.iter().enumerate() {
            if let Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format: actual,
                left,
                right,
            } = fact.proposition()
                && actual == format
            {
                push_edge(&mut graph, left, right, Step::Fact(index));
                push_edge(&mut graph, right, left, Step::Fact(index));
                for term in [left, right] {
                    if matches!(term, ScalarTerm::IeeeFloatLiteral(_)) {
                        literals.push(term);
                    }
                }
            }
        }
        if literals.len() > 1 {
            if !literals.is_sorted() {
                literals.sort();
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
                        push_edge(&mut graph, first, second, Step::Closed(bridge.clone()));
                        push_edge(&mut graph, second, first, Step::Closed(bridge));
                    }
                }
            }
        }
        if graph.is_empty() {
            return None;
        }
        // Breadth-first from `left`; each reached term keeps the step that
        // reached it, so the chain reads from `left` to `right`.
        let mut reached: Vec<(&ScalarTerm, Option<(&ScalarTerm, &Step)>)> = vec![(left, None)];
        let mut pending = VecDeque::from([left]);
        while let Some(current) = pending.pop_front() {
            if current == right && current != left {
                break;
            }
            if let Ok(pos) = graph.binary_search_by(|(key, _)| (*key).cmp(current)) {
                for (next, step) in &graph[pos].1 {
                    if let Err(insert_at) = reached.binary_search_by(|(key, _)| (*key).cmp(next)) {
                        reached.insert(insert_at, (*next, Some((current, step))));
                        pending.push_back(*next);
                    }
                }
            }
        }
        let mut steps = Vec::new();
        let mut current = right;
        while let Ok(pos) = reached.binary_search_by(|(key, _)| (*key).cmp(current)) {
            let Some((previous, step)) = reached[pos].1 else {
                break;
            };
            steps.push(step);
            current = previous;
            if current == left {
                break;
            }
        }
        if steps.is_empty() || current != left {
            return None;
        }
        let premises = steps
            .into_iter()
            .rev()
            .map(|step| match step {
                Step::Fact(index) => self.facts[*index].proof_arc(&self.facts),
                Step::Closed(proposition) => Arc::new(primitive(
                    proposition.clone(),
                    PrimitiveJudgment::ClosedIeeeFloatRelation,
                )),
            })
            .collect();
        Some(node(goal.clone(), ProofRule::IeeeFloatOrderChain(premises)))
    }

    fn ieee_order_from_graph(&self, goal: &Proposition, edges: &OrderGraph) -> Option<ProofNode> {
        let Proposition::ScalarIeeeFloatComparison { format, .. } = goal else {
            return None;
        };
        let desired = order(goal, *format)?;
        let mut reached = vec![Reached {
            endpoint: desired.left.clone(),
            strict: false,
            previous: None,
            steps: Vec::new(),
        }];
        let mut pending = VecDeque::from([0]);
        let mut seen = vec![(desired.left.clone(), false)];
        let clone_step = |step: &Step| match step {
            Step::Fact(index) => Step::Fact(*index),
            Step::Closed(proposition) => Step::Closed(proposition.clone()),
        };
        while let Some(position) = pending.pop_front() {
            let Some(outgoing) = edges.get(&reached[position].endpoint) else {
                continue;
            };
            for edge in outgoing {
                let strict = reached[position].strict || edge.strict;
                if edge.endpoint == *desired.right && (!desired.strict || strict) {
                    let step = [clone_step(&edge.step)];
                    return Some(self.ieee_chain_proof(goal, &reached, position, &step));
                }
                if let Err(pos) = seen.binary_search_by(|(endpoint, seen_strict)| {
                    endpoint
                        .cmp(&edge.endpoint)
                        .then_with(|| seen_strict.cmp(&strict))
                }) {
                    seen.insert(pos, (edge.endpoint.clone(), strict));
                    let next = reached.len();
                    reached.push(Reached {
                        endpoint: edge.endpoint.clone(),
                        strict,
                        previous: Some(position),
                        steps: vec![clone_step(&edge.step)],
                    });
                    pending.push_back(next);
                }
            }
        }
        None
    }
}
